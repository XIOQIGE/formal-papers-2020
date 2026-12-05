module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey P. Shary, Behnam Moradi, "Solving
   interval linear least squares problems by PPS-methods", arXiv:2001.07146,
   https://arxiv.org/abs/2001.07146. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.NumericalAnalysis.IntervalArithmetic.RealInterval
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2001_07146.CornerExtrema
public import Papers.arxiv_2001_07146.IntervalMatrix

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sensitivity Analysis and Monotonicity Squeezing for Symmetric Interval Systems

This module formalizes Section 4.1 of Shary and Moradi
(*Solving interval linear least squares problems by PPS-methods*, `arXiv:2001.07146`) under standard
Lean axioms:

1. **Exact differentiation of linear system solutions**:
   Directional derivative of matrix inversion `t ↦ (Q + t • E)⁻¹` at `t = 0` (`-(Q⁻¹ * E * Q⁻¹)`),
   partial derivative of `t ↦ ((Q + t • E)⁻¹ *ᵥ r) ν`, exact symmetric matrix partial derivatives
   (`d/dq_{kl}` giving `-Y_{νk} x_l - Y_{νl} x_k` for `k ≠ l` and `-Y_{νk} x_k` for `k = l`),
   and right-hand side partial derivatives (`d/dr_k` giving `Y_{νk}`).
2. **Sound interval derivative enclosures**:
   Given an inverse interval matrix enclosure `Y` (`∀ Q ∈ Q_box, Q⁻¹ ∈ Y`) and a solution box
   `X` (`symSolSet Q_box r_box ⊆ X`), sound interval enclosures for the symmetric off-diagonal,
   diagonal, and right-hand side partial derivatives (`symDerivMatrixEnclosure`,
   `derivRhsEnclosure`), plus a concrete `1 × 1` counterexample refuting the negated RHS formula
   `-y_{νk}` in the source's second display equation.
3. **Monotonicity squeezing for symmetric interval systems**:
   `squeezeSymMatrix` (which squeezes symmetric pairs `(i, j)` and `(j, i)` together whenever the
   derivative enclosure has constant sign, leaving entries unsqueezed when `0` lies in its
   interior) and `squeezeRhs` (squeezing RHS entries to endpoints), preserving
   `IsLeast ((· ν) '' symSolSet Q r) l`, together with a `3 × 3` counterexample showing that
   unsymmetric squeezing can empty `symSolSet`.

## Main declarations

- `symMatrixBasis`, `hasDerivAt_inv_add_entry`,
  `hasDerivAt_inv_mulVec_add_coord`, `hasDerivAt_inv_mulVec_symPerturb_coord`,
  `hasDerivAt_inv_mulVec_symPerturb_at`, `hasDerivAt_inv_mulVec_rhs_coord`,
  `symMatrixPartialDeriv`, `rhsPartialDeriv`.
- `symDerivMatrixEnclosure`, `derivRhsEnclosure`, `mem_symDerivMatrixEnclosure`,
  `mem_derivRhsEnclosure`, `exists_counterexample_neg_rhs_deriv_enclosure`,
  `exists_counterexample_diag_sym_deriv_enclosure`.
- `squeezeSymMatrix`, `squeezeRhs`, `squeezeSymMatrix_isSymmetric`,
  `squeezeSymMatrix_subset`, `squeezeRhs_subset`,
  `isLeast_symSolSet_squeeze_iff`, `isLeast_symSolSet_squeeze`,
  `exists_counterexample_asymmetric_squeeze`.

## Source correspondence

From `SharyMoradi-IntervalLSQ-PPS.tex`:
- Section 4.1 (lines 1256–1458):
  - Equations `\eqref{QSqueeze}`–`\eqref{rSqueeze}`: `squeezeSymMatrix`, `squeezeRhs`,
    `isLeast_symSolSet_squeeze_iff`, `isLeast_symSolSet_squeeze`, and
    `exists_counterexample_asymmetric_squeeze`.
  - Lines 1332–1419: `hasDerivAt_inv_mulVec_symPerturb_coord`, `hasDerivAt_inv_mulVec_rhs_coord`,
    `symMatrixPartialDeriv`, `rhsPartialDeriv`.
  - Equation `\eqref{IntervalDeriv}`: `symDerivMatrixEnclosure`, `derivRhsEnclosure`,
    `mem_symDerivMatrixEnclosure`, `mem_derivRhsEnclosure`,
    `exists_counterexample_neg_rhs_deriv_enclosure`,
    `exists_counterexample_diag_sym_deriv_enclosure`.

## Formalization Notes

- Section 4.1, line 1386 writes `\partial x / \partial q_{kl} = -y_{\nu k} x_l - y_{\nu l} x_k`
  without the subscript `\nu` on the left and without noting that for `k = l` the derivative
  with respect to the single diagonal entry `q_{kk}` is `-y_{\nu k} x_k` rather than
  `-2 y_{\nu k} x_k`. Likewise on `k = l`, the duplicated enclosure in `\eqref{IntervalDeriv}`
  can fail to contain `-y_{\nu k} x_k` (refuted in
  `exists_counterexample_diag_sym_deriv_enclosure` on `1 · x = 1`).
- Section 4.1, line 1395 writes `\sum_j q_{ij} \partial x_j / \partial r_k + x_l = 1` for `i = k`
  with a stray `+ x_l` term.
- Section 4.1, eq. `\eqref{IntervalDeriv}` writes
  `\partial x_\nu(\mathbf{Q}, \mathbf{r}) / \partial r_k = -\mathbf{y}_{\nu k}` with an
  extraneous minus sign, inverting the monotonicity sign test in `\eqref{rSqueeze}` (refuted in
  `exists_counterexample_neg_rhs_deriv_enclosure` on `1 · x = [0, 1]`).
- Section 4.1, eq. `\eqref{QSqueeze}` defines `\tilde{\mathbf{q}}_{ij}` per entry without
  enforcing symmetry `\tilde{\mathbf{q}}_{ij} = \tilde{\mathbf{q}}_{ji}`; `squeezeSymMatrix`
  pairs `(i, j)` and `(j, i)` symmetrically.
-/

@[expose] public section

namespace Papers.arxiv_2001_07146

open Matrix NumericalAnalysis
open scoped Matrix

/-! ### Fréchet derivatives of matrix inversion and partial derivatives -/

section MatrixInversionBasis

variable {n : Type*} [DecidableEq n]

/-- Elementary symmetric perturbation matrix corresponding to entry `(k, l)`: equals the standard
single-entry matrix `E_{kk}` when `k = l`, and `E_{kl} + E_{lk}` when `k ≠ l`. -/
def symMatrixBasis (k l : n) : Matrix n n ℝ :=
  if k = l then Matrix.single k k 1 else Matrix.single k l 1 + Matrix.single l k 1

/-- Definitional expansion of `symMatrixBasis`. -/
theorem symMatrixBasis_def (k l : n) :
    symMatrixBasis k l =
      if k = l then Matrix.single k k 1 else Matrix.single k l 1 + Matrix.single l k 1 := rfl

/-- `symMatrixBasis k l` is always symmetric. -/
theorem symMatrixBasis_isSymm (k l : n) : (symMatrixBasis k l).IsSymm := by
  rw [symMatrixBasis_def]
  split_ifs with h
  · subst h; ext i j; simp only [Matrix.transpose_apply, Matrix.single_apply]; grind
  · ext i j; simp only [Matrix.transpose_apply, Matrix.add_apply, Matrix.single_apply]; grind

/-- `symMatrixBasis` is symmetric in its index pair `(k, l)`. -/
theorem symMatrixBasis_comm (k l : n) : symMatrixBasis k l = symMatrixBasis l k := by
  rw [symMatrixBasis_def, symMatrixBasis_def]
  split_ifs with h1 h2 h2
  · simp [h1]
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · exact add_comm _ _

/-- Entry formula for `symMatrixBasis k k` on the diagonal. -/
@[simp, grind =] theorem symMatrixBasis_self_apply (k i j : n) :
    symMatrixBasis k k i j = if i = k ∧ j = k then 1 else 0 := by
  simp only [symMatrixBasis_def, ↓reduceIte, Matrix.single_apply]
  grind

/-- Entry formula for `symMatrixBasis k l` when `k ≠ l`. -/
theorem symMatrixBasis_ne_apply {k l : n} (hkl : k ≠ l) (i j : n) :
    symMatrixBasis k l i j =
      (if i = k ∧ j = l then 1 else 0) + (if i = l ∧ j = k then 1 else 0) := by
  simp only [symMatrixBasis_def, hkl, ↓reduceIte, Matrix.add_apply, Matrix.single_apply]
  grind

/-- Perturbing a symmetric matrix by `t • symMatrixBasis k l` preserves symmetry. -/
theorem isSymm_add_smul_symMatrixBasis {Q : Matrix n n ℝ} (hQ : Q.IsSymm) (k l : n) (t : ℝ) :
    (Q + t • symMatrixBasis k l).IsSymm :=
  hQ.add ((symMatrixBasis_isSymm k l).smul t)

/-- `Q + t • symMatrixBasis k l` updates only `(k, l)` and `(l, k)` by adding `t`. -/
theorem add_smul_symMatrixBasis_apply (Q : Matrix n n ℝ) (k l : n) (t : ℝ) (i j : n) :
    (Q + t • symMatrixBasis k l) i j =
      Q i j + if (i = k ∧ j = l) ∨ (i = l ∧ j = k) then t else 0 := by
  rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, symMatrixBasis_def]
  split_ifs with hkl hij
  · subst hkl; simp only [Matrix.single_apply]; grind
  · subst hkl; simp only [Matrix.single_apply]; grind
  · simp only [Matrix.add_apply, Matrix.single_apply]; grind
  · simp only [Matrix.add_apply, Matrix.single_apply]; grind

/-- Replacing entries `(k, l)` and `(l, k)` of `Q` by `t` equals adding
`(t - Q k l) • symMatrixBasis k l` when `Q` is symmetric. -/
theorem symUpdateEntry_eq_add_smul {Q : Matrix n n ℝ} (hQ : Q.IsSymm) (k l : n) (t : ℝ) :
    (Matrix.of fun i j ↦ if (i = k ∧ j = l) ∨ (i = l ∧ j = k) then t else Q i j) =
      Q + (t - Q k l) • symMatrixBasis k l := by
  ext i j
  rw [Matrix.of_apply, add_smul_symMatrixBasis_apply]
  split_ifs with hij
  · rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · ring
    · have hsym : Q j i = Q i j := (hQ.apply j i).symm
      linarith
  · ring

end MatrixInversionBasis

section MatrixInversionDerivative

open scoped Topology

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Entrywise derivative of `t ↦ (Q + t • E)⁻¹ i j` at `t = 0`, in the canonical real
topology (free of scoped norm instances). -/
theorem hasDerivAt_inv_add_entry {Q : Matrix n n ℝ} (hQ : IsUnit Q) (E : Matrix n n ℝ)
    (i j : n) :
    HasDerivAt (fun t : ℝ ↦ (Q + t • E)⁻¹ i j) ((-(Q⁻¹ * E * Q⁻¹)) i j) 0 := by
  let _ : NormedRing (Matrix n n ℝ) := Matrix.linftyOpNormedRing (n := n) (α := ℝ)
  let _ : NormedAlgebra ℝ (Matrix n n ℝ) :=
    Matrix.linftyOpNormedAlgebra (n := n) (R := ℝ) (α := ℝ)
  have h2 := NormedRing.inverse_add_norm_diff_second_order hQ.unit
  have hinv : ∀ M : Matrix n n ℝ, M⁻¹ = Ring.inverse M := Matrix.nonsing_inv_eq_ringInverse
  have hUinv : (↑hQ.unit⁻¹ : Matrix n n ℝ) = Q⁻¹ := by
    rw [← Ring.inverse_unit hQ.unit, IsUnit.unit_spec, hinv]
  have hline : Filter.Tendsto (fun t : ℝ ↦ t • E) (𝓝 (0 : ℝ)) (𝓝 (0 : Matrix n n ℝ)) := by
    have h0 : Continuous fun t : ℝ ↦ t • E := continuous_id.smul continuous_const
    simpa using h0.tendsto 0
  have hcomp := h2.comp_tendsto hline
  have hbound : (fun t : ℝ ↦ ((Q + t • E)⁻¹ i j - Q⁻¹ i j - t * (-(Q⁻¹ * E * Q⁻¹)) i j)) =O[𝓝 0]
      fun t : ℝ ↦ ‖t • E‖ ^ 2 := by
    obtain ⟨c, hc⟩ := hcomp.bound
    refine Asymptotics.IsBigO.of_bound c ?_
    filter_upwards [hc] with t ht
    have hdiff : ((Q + t • E)⁻¹ i j - Q⁻¹ i j - t * (-(Q⁻¹ * E * Q⁻¹)) i j) =
        (((Q + t • E)⁻¹ - Q⁻¹ - t • (-(Q⁻¹ * E * Q⁻¹)))) i j := by
      simp [sub_eq_add_neg]
    rw [hdiff]
    refine (Matrix.norm_apply_le_linfty_opNorm _ i j).trans ?_
    simpa [Function.comp_def, hinv, hUinv, smul_neg, sub_neg_eq_add,
      Algebra.mul_smul_comm, Algebra.smul_mul_assoc, sub_eq_add_neg, add_assoc] using ht
  have hnorm : (fun t : ℝ ↦ ‖t • E‖ ^ 2) =o[𝓝 0] fun t : ℝ ↦ t := by
    have h1 : (fun t : ℝ ↦ t) =o[𝓝 (0 : ℝ)] fun _ : ℝ ↦ (1 : ℝ) :=
      Asymptotics.isLittleO_id_const (one_ne_zero : (1 : ℝ) ≠ 0)
    have hsq : (fun t : ℝ ↦ ‖t‖ ^ 2) =o[𝓝 (0 : ℝ)] fun t : ℝ ↦ t := by
      have hmul := (Asymptotics.isBigO_refl (fun t : ℝ ↦ t) (𝓝 (0 : ℝ))).mul_isLittleO h1
      simpa [pow_two, Real.norm_eq_abs, abs_mul_abs_self] using hmul.norm_left
    have hle : (fun t : ℝ ↦ ‖t • E‖ ^ 2) =O[𝓝 (0 : ℝ)] fun t : ℝ ↦ ‖t‖ ^ 2 := by
      refine Asymptotics.IsBigO.of_bound (‖E‖ ^ 2) (Filter.Eventually.of_forall fun t ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _), norm_smul]
      nlinarith [norm_nonneg t, norm_nonneg E, mul_pow ‖t‖ ‖E‖ 2]
    exact hle.trans_isLittleO hsq
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  simpa [zero_smul, add_zero, smul_eq_mul] using hbound.trans_isLittleO hnorm

/-- Directional derivative of `t ↦ ((Q + t • E)⁻¹ *ᵥ r) ν` at `t = 0`, yielding
`(-(Q⁻¹ * E * Q⁻¹) *ᵥ r) ν`. -/
theorem hasDerivAt_inv_mulVec_add_coord {Q : Matrix n n ℝ} (hQ : IsUnit Q) (E : Matrix n n ℝ)
    (r : n → ℝ) (ν : n) :
    HasDerivAt (fun t : ℝ ↦ ((Q + t • E)⁻¹ *ᵥ r) ν) ((-(Q⁻¹ * E * Q⁻¹) *ᵥ r) ν) 0 := by
  have hsum : ∀ i ∈ (Finset.univ : Finset n), HasDerivAt (fun t : ℝ ↦ (Q + t • E)⁻¹ ν i * r i)
      ((-(Q⁻¹ * E * Q⁻¹)) ν i * r i) 0 :=
    fun i _ ↦ (hasDerivAt_inv_add_entry hQ E ν i).mul_const (r i)
  simpa only [Matrix.mulVec, dotProduct, Finset.sum_apply] using HasDerivAt.fun_sum hsum

/-- Coordinate directional derivative of `t ↦ ((Q + t • symMatrixBasis k l)⁻¹ *ᵥ r) ν` at
`t = 0`: equals `-Q⁻¹ ν k * (Q⁻¹ *ᵥ r) l - Q⁻¹ ν l * (Q⁻¹ *ᵥ r) k` when `k ≠ l`, and
`-Q⁻¹ ν k * (Q⁻¹ *ᵥ r) k` when `k = l`. -/
theorem hasDerivAt_inv_mulVec_symPerturb_coord {Q : Matrix n n ℝ} (hQ : IsUnit Q)
    (k l ν : n) (r : n → ℝ) :
    HasDerivAt (fun t : ℝ ↦ ((Q + t • symMatrixBasis k l)⁻¹ *ᵥ r) ν)
      (if k = l then -(Q⁻¹ ν k) * (Q⁻¹ *ᵥ r) k
        else -(Q⁻¹ ν k) * (Q⁻¹ *ᵥ r) l - (Q⁻¹ ν l) * (Q⁻¹ *ᵥ r) k) 0 := by
  have hcoord := hasDerivAt_inv_mulVec_add_coord hQ (symMatrixBasis k l) r ν
  have hval : (-(Q⁻¹ * symMatrixBasis k l * Q⁻¹) *ᵥ r) ν =
      if k = l then -(Q⁻¹ ν k) * (Q⁻¹ *ᵥ r) k
        else -(Q⁻¹ ν k) * (Q⁻¹ *ᵥ r) l - (Q⁻¹ ν l) * (Q⁻¹ *ᵥ r) k := by
    rw [Matrix.neg_mulVec, Pi.neg_apply, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct]
    have hbasis : ∀ a : n, (symMatrixBasis k l *ᵥ (Q⁻¹ *ᵥ r)) a =
        (if k = l then if a = k then (Q⁻¹ *ᵥ r) k else 0
         else (if a = k then (Q⁻¹ *ᵥ r) l else 0) + (if a = l then (Q⁻¹ *ᵥ r) k else 0)) := by
      intro a
      rw [Matrix.mulVec, dotProduct, symMatrixBasis_def]
      by_cases hkl : k = l
      · subst hkl
        simp only [↓reduceIte, Matrix.single_apply]
        by_cases hak : a = k
        · subst hak
          simp only [↓reduceIte]
          rw [Finset.sum_eq_single a]
          · simp
          · intro j _ hj; simp [hj.symm]
          · intro ha; exact absurd (Finset.mem_univ a) ha
        · simp only [hak, ↓reduceIte]
          rw [Finset.sum_eq_zero]
          intro j _
          simp [Ne.symm hak]
      · simp only [hkl, ↓reduceIte]
        have hrewrite : (∑ x : n, (Matrix.single k l (1 : ℝ) + Matrix.single l k (1 : ℝ)) a x *
            (Q⁻¹ *ᵥ r) x) =
            (∑ x : n, (if a = k ∧ x = l then (Q⁻¹ *ᵥ r) x else 0)) +
            (∑ x : n, (if a = l ∧ x = k then (Q⁻¹ *ᵥ r) x else 0)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          simp only [Matrix.add_apply, Matrix.single_apply]
          grind
        rw [hrewrite]
        congr 1
        · by_cases ha : a = k
          · subst ha
            simp only [↓reduceIte]
            rw [Finset.sum_eq_single l]
            · simp
            · intro x _ hx; simp [hx]
            · intro hl; exact absurd (Finset.mem_univ l) hl
          · simp only [ha, ↓reduceIte]
            rw [Finset.sum_eq_zero]; intro x _; simp
        · by_cases ha : a = l
          · subst ha
            simp only [↓reduceIte]
            rw [Finset.sum_eq_single k]
            · simp
            · intro x _ hx; simp [hx]
            · intro hk; exact absurd (Finset.mem_univ k) hk
          · simp only [ha, ↓reduceIte]
            rw [Finset.sum_eq_zero]; intro x _; simp
    split_ifs with hkl
    · subst hkl
      have hsum : (∑ i : n, Q⁻¹ ν i * (symMatrixBasis k k *ᵥ (Q⁻¹ *ᵥ r)) i) =
          Q⁻¹ ν k * (Q⁻¹ *ᵥ r) k := by
        rw [Finset.sum_eq_single k]
        · rw [hbasis k]; simp
        · intro i _ hi; rw [hbasis i]; simp [hi]
        · intro hk; exact absurd (Finset.mem_univ k) hk
      rw [hsum]; ring
    · have hsum : (∑ i : n, Q⁻¹ ν i * (symMatrixBasis k l *ᵥ (Q⁻¹ *ᵥ r)) i) =
          Q⁻¹ ν k * (Q⁻¹ *ᵥ r) l + Q⁻¹ ν l * (Q⁻¹ *ᵥ r) k := by
        calc _ = ∑ i : n, Q⁻¹ ν i *
              ((if i = k then (Q⁻¹ *ᵥ r) l else 0) + (if i = l then (Q⁻¹ *ᵥ r) k else 0)) := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [hbasis i, ite_eq_right (fun h ↦ absurd h hkl)]
          _ = (∑ i : n, Q⁻¹ ν i * (if i = k then (Q⁻¹ *ᵥ r) l else 0)) +
              (∑ i : n, Q⁻¹ ν i * (if i = l then (Q⁻¹ *ᵥ r) k else 0)) := by
                simp_rw [mul_add]; exact Finset.sum_add_distrib
          _ = Q⁻¹ ν k * (Q⁻¹ *ᵥ r) l + Q⁻¹ ν l * (Q⁻¹ *ᵥ r) k := by
                congr 1
                · rw [Finset.sum_eq_single k]
                  · simp
                  · intro i _ hi; simp [hi]
                  · intro hk; exact absurd (Finset.mem_univ k) hk
                · rw [Finset.sum_eq_single l]
                  · simp
                  · intro i _ hi; simp [hi]
                  · intro hl; exact absurd (Finset.mem_univ l) hl
      rw [hsum]; ring
  rwa [hval] at hcoord

/-- Canonical formula for the `(k, l)` symmetric partial derivative of coordinate `ν` of `Q⁻¹ r`:
`-Q⁻¹ ν k * (Q⁻¹ *ᵥ r) k` when `k = l`, and `-Q⁻¹ ν k * (Q⁻¹ *ᵥ r) l - Q⁻¹ ν l * (Q⁻¹ *ᵥ r) k`
when `k ≠ l`. -/
noncomputable def symMatrixPartialDeriv (Q : Matrix n n ℝ) (r : n → ℝ) (k l ν : n) : ℝ :=
  if k = l then -(Q⁻¹ ν k) * (Q⁻¹ *ᵥ r) k
    else -(Q⁻¹ ν k) * (Q⁻¹ *ᵥ r) l - (Q⁻¹ ν l) * (Q⁻¹ *ᵥ r) k

/-- Definitional formula for `symMatrixPartialDeriv`. -/
theorem symMatrixPartialDeriv_def (Q : Matrix n n ℝ) (r : n → ℝ) (k l ν : n) :
    symMatrixPartialDeriv Q r k l ν =
      if k = l then -(Q⁻¹ ν k) * (Q⁻¹ *ᵥ r) k
        else -(Q⁻¹ ν k) * (Q⁻¹ *ᵥ r) l - (Q⁻¹ ν l) * (Q⁻¹ *ᵥ r) k := rfl

/-- `symMatrixPartialDeriv` is symmetric in `k` and `l`. -/
theorem symMatrixPartialDeriv_comm (Q : Matrix n n ℝ) (r : n → ℝ) (k l ν : n) :
    symMatrixPartialDeriv Q r k l ν = symMatrixPartialDeriv Q r l k ν := by
  rw [symMatrixPartialDeriv_def, symMatrixPartialDeriv_def]
  split_ifs with h1 h2 h2
  · simp [h1]
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · ring

/-- At any `t₀` where `Q + t₀ • symMatrixBasis k l` is invertible, the `t`-derivative of
`((Q + t • symMatrixBasis k l)⁻¹ *ᵥ r) ν` equals
`symMatrixPartialDeriv (Q + t₀ • symMatrixBasis k l) r k l ν`. -/
theorem hasDerivAt_inv_mulVec_symPerturb_at (Q : Matrix n n ℝ) (k l ν : n) (r : n → ℝ)
    (t₀ : ℝ) (hQt : IsUnit (Q + t₀ • symMatrixBasis k l)) :
    HasDerivAt (fun t : ℝ ↦ ((Q + t • symMatrixBasis k l)⁻¹ *ᵥ r) ν)
      (symMatrixPartialDeriv (Q + t₀ • symMatrixBasis k l) r k l ν) t₀ := by
  have h0 := hasDerivAt_inv_mulVec_symPerturb_coord hQt k l ν r
  let g : ℝ → ℝ := fun s ↦ ((Q + t₀ • symMatrixBasis k l + s • symMatrixBasis k l)⁻¹ *ᵥ r) ν
  let f : ℝ → ℝ := fun t ↦ t - t₀
  have h0_shifted : HasDerivAt g
      (symMatrixPartialDeriv (Q + t₀ • symMatrixBasis k l) r k l ν) (f t₀) := by
    dsimp only [g, f]
    rw [sub_self, symMatrixPartialDeriv_def]
    exact h0
  have hshift : HasDerivAt f 1 t₀ := by
    simpa only [f, id_eq] using (hasDerivAt_id t₀).sub_const t₀
  have hcomp : HasDerivAt (fun t ↦ g (f t))
      (symMatrixPartialDeriv (Q + t₀ • symMatrixBasis k l) r k l ν * 1) t₀ :=
    HasDerivAt.comp t₀ h0_shifted hshift
  have hfn : (fun t : ℝ ↦ g (f t)) =
      (fun t : ℝ ↦ ((Q + t • symMatrixBasis k l)⁻¹ *ᵥ r) ν) := by
    ext t
    dsimp only [g, f]
    congr 2
    rw [add_assoc, ← add_smul, add_sub_cancel]
  rw [← hfn]
  simpa only [mul_one] using hcomp

/-- Canonical formula for the partial derivative of `(Q⁻¹ *ᵥ r) ν` with respect to `r_k`:
equals `Q⁻¹ ν k`. -/
noncomputable def rhsPartialDeriv (Q : Matrix n n ℝ) (k ν : n) : ℝ := Q⁻¹ ν k

/-- Definitional formula for `rhsPartialDeriv`. -/
theorem rhsPartialDeriv_def (Q : Matrix n n ℝ) (k ν : n) :
    rhsPartialDeriv Q k ν = Q⁻¹ ν k := rfl

/-- Exact derivative of `(Q⁻¹ *ᵥ Function.update r k t) ν` with respect to `t` at any `t₀`:
equals `rhsPartialDeriv Q k ν = Q⁻¹ ν k` (with positive sign, correcting the negated `-y_{νk}`
sign formula). -/
theorem hasDerivAt_inv_mulVec_rhs_coord (Q : Matrix n n ℝ) (r : n → ℝ) (k ν : n) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (Q⁻¹ *ᵥ Function.update r k t) ν)
      (rhsPartialDeriv Q k ν) t₀ := by
  have haff : (fun t : ℝ ↦ (Q⁻¹ *ᵥ Function.update r k t) ν) =
      (fun t : ℝ ↦ Q⁻¹ ν k * t + (Q⁻¹ *ᵥ Function.update r k 0) ν) := by
    ext t
    have hupd : Function.update r k t = t • Pi.single k (1 : ℝ) + Function.update r k 0 := by
      ext j
      rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.update_apply, Function.update_apply,
        Pi.single_apply]
      split_ifs <;> simp
    rw [hupd, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    congr 1
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single k]
    · simp [mul_comm]
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  rw [haff, rhsPartialDeriv_def]
  have hlin : HasDerivAt (fun t : ℝ ↦ Q⁻¹ ν k * t + (Q⁻¹ *ᵥ Function.update r k 0) ν)
      (Q⁻¹ ν k * 1) t₀ :=
    ((hasDerivAt_id t₀).const_mul (Q⁻¹ ν k)).add_const ((Q⁻¹ *ᵥ Function.update r k 0) ν)
  simpa only [mul_one] using hlin

end MatrixInversionDerivative

/-! ### Sound interval derivative enclosures -/

section IntervalDerivativeEnclosures

/-- Interval enclosure of the symmetric partial derivative `symMatrixPartialDeriv Q r k l ν`
using an inverse interval matrix `Y` (`∀ Q ∈ Q_box, Q⁻¹ ∈ Y`) and a solution enclosure `X`
(`symSolSet Q_box r_box ⊆ X`). Uses the non-duplicated formula `-Y_{νk} X_k` on the diagonal
`k = l` and `-Y_{νk} X_l - Y_{νl} X_k` off the diagonal (`k ≠ l`). -/
def symDerivMatrixEnclosure {n : Type*} [DecidableEq n]
    (Y : Matrix n n RealInterval) (X : n → RealInterval) (k l ν : n) : RealInterval :=
  if k = l then (Y ν k).mul (X k) |>.neg
  else ((Y ν k).mul (X l) |>.neg).sub ((Y ν l).mul (X k))

/-- Interval enclosure of the right-hand side partial derivative `rhsPartialDeriv Q k ν = Q⁻¹ ν k`:
simply `Y ν k` (with positive sign, correcting the extraneous minus sign `-y_{νk}`). -/
def derivRhsEnclosure {n : Type*} (Y : Matrix n n RealInterval) (k ν : n) : RealInterval :=
  Y ν k

/-- Definitional formula for `symDerivMatrixEnclosure`. -/
theorem symDerivMatrixEnclosure_def {n : Type*} [DecidableEq n]
    (Y : Matrix n n RealInterval) (X : n → RealInterval) (k l ν : n) :
    symDerivMatrixEnclosure Y X k l ν =
      if k = l then (Y ν k).mul (X k) |>.neg
      else ((Y ν k).mul (X l) |>.neg).sub ((Y ν l).mul (X k)) := rfl

/-- Definitional formula for `derivRhsEnclosure`. -/
theorem derivRhsEnclosure_def {n : Type*} (Y : Matrix n n RealInterval) (k ν : n) :
    derivRhsEnclosure Y k ν = Y ν k := rfl

/-- `symDerivMatrixEnclosure` is symmetric in `k` and `l`. -/
theorem symDerivMatrixEnclosure_comm {n : Type*} [DecidableEq n]
    (Y : Matrix n n RealInterval) (X : n → RealInterval) (k l ν : n) :
    symDerivMatrixEnclosure Y X k l ν = symDerivMatrixEnclosure Y X l k ν := by
  rw [symDerivMatrixEnclosure_def, symDerivMatrixEnclosure_def]
  split_ifs with h1 h2 h2
  · simp [h1]
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · ext <;> simp only [RealInterval.sub_lo, RealInterval.sub_hi, RealInterval.neg_lo,
      RealInterval.neg_hi] <;> ring

section Soundness

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Soundness of `symDerivMatrixEnclosure`: for any `Q` and `r` with `Q⁻¹ ∈ Y` and `Q⁻¹ *ᵥ r ∈ X`,
`symMatrixPartialDeriv Q r k l ν` belongs to `symDerivMatrixEnclosure Y X k l ν`. -/
theorem mem_symDerivMatrixEnclosure {Y : Matrix n n RealInterval} {X : n → RealInterval}
    {Q : Matrix n n ℝ} {r : n → ℝ}
    (hY : ∀ i j, (Y i j).mem (Q⁻¹ i j)) (hX : ∀ i, (X i).mem ((Q⁻¹ *ᵥ r) i))
    (k l ν : n) :
    (symDerivMatrixEnclosure Y X k l ν).mem (symMatrixPartialDeriv Q r k l ν) := by
  rw [symDerivMatrixEnclosure_def, symMatrixPartialDeriv_def]
  split_ifs with hkl
  · have hm := RealInterval.mem_neg (RealInterval.mem_mul (hY ν k) (hX k))
    simpa [neg_mul] using hm
  · have h1 := RealInterval.mem_neg (RealInterval.mem_mul (hY ν k) (hX l))
    have h2 := RealInterval.mem_mul (hY ν l) (hX k)
    have hs := RealInterval.mem_sub h1 h2
    simpa [sub_eq_add_neg, neg_mul] using hs

/-- Soundness of `derivRhsEnclosure`: for any `Q` with `Q⁻¹ ∈ Y`,
`rhsPartialDeriv Q k ν` belongs to `derivRhsEnclosure Y k ν`. -/
theorem mem_derivRhsEnclosure {Y : Matrix n n RealInterval} {Q : Matrix n n ℝ}
    (hY : ∀ i j, (Y i j).mem (Q⁻¹ i j)) (k ν : n) :
    (derivRhsEnclosure Y k ν).mem (rhsPartialDeriv Q k ν) :=
  hY ν k

end Soundness

/-- **Counterexample to the negated RHS derivative enclosure `-y_{νk}`**:
on the `1 × 1` identity system `1 · x = [0, 1]` with `Y = [[1, 1]]`, the exact RHS derivative
equals `1`, which does not belong to `(Y 0 0).neg = [-1, -1]`, and using `-Y` to squeeze
selects the maximum `x = 1` instead of the minimum `x = 0`. -/
theorem exists_counterexample_neg_rhs_deriv_enclosure :
    ∃ (Q : Matrix (Fin 1) (Fin 1) ℝ) (Y : Matrix (Fin 1) (Fin 1) RealInterval)
      (b : Fin 1 → RealInterval),
      IsUnit Q ∧ Q.IsSymm ∧ (∀ i j, (Y i j).mem (Q⁻¹ i j)) ∧
      ¬ ((Y 0 0).neg.mem (rhsPartialDeriv Q 0 0)) ∧
      ((Y 0 0).neg.hi ≤ 0 ∧
        IsLeast ((fun x : Fin 1 → ℝ ↦ x 0) '' symSolSet (IntervalMatrix.singletonMatrix Q) b) 0 ∧
        ¬ IsLeast ((fun x : Fin 1 → ℝ ↦ x 0) '' symSolSet (IntervalMatrix.singletonMatrix Q) b)
          ((Q⁻¹ *ᵥ fun i ↦ (b i).hi) 0)) := by
  let Q : Matrix (Fin 1) (Fin 1) ℝ := 1
  let Y : Matrix (Fin 1) (Fin 1) RealInterval := Matrix.of ![ ![RealInterval.singleton 1] ]
  let b : Fin 1 → RealInterval := ![⟨0, 1, by norm_num⟩]
  have hQunit : IsUnit Q := isUnit_one
  have hQsymm : Q.IsSymm := Matrix.isSymm_one
  have hY : ∀ i j, (Y i j).mem (Q⁻¹ i j) := fun i j ↦ by
    fin_cases i; fin_cases j; simp [Y, Q]
  have hnot : ¬ ((Y 0 0).neg.mem (rhsPartialDeriv Q 0 0)) := by
    simp [Y, Q, rhsPartialDeriv_def, RealInterval.mem_def]
  have hle0 : (Y 0 0).neg.hi ≤ 0 := by simp [Y]
  have hleast0 : IsLeast ((fun x : Fin 1 → ℝ ↦ x 0) ''
      symSolSet (IntervalMatrix.singletonMatrix Q) b) 0 := by
    refine ⟨⟨0, ⟨1, 0, ?_, ?_, Matrix.isSymm_one, Matrix.mulVec_zero _⟩, rfl⟩, ?_⟩
    · intro i j; fin_cases i; fin_cases j; simp [Q]
    · intro i; fin_cases i; simp [b, RealInterval.mem_def]
    · rintro y ⟨x, ⟨M, v, hM, hv, -, hMx⟩, rfl⟩
      have hM00 : M 0 0 = 1 := by simpa [Q] using hM 0 0
      have hv0 : 0 ≤ v 0 := (hv 0).1
      have hmul : M 0 0 * x 0 = v 0 := by simpa [Matrix.mulVec, dotProduct] using congrFun hMx 0
      rw [hM00, one_mul] at hmul
      linarith
  have hnot_hi : ¬ IsLeast ((fun x : Fin 1 → ℝ ↦ x 0) ''
      symSolSet (IntervalMatrix.singletonMatrix Q) b) ((Q⁻¹ *ᵥ fun i ↦ (b i).hi) 0) := by
    intro hleast1
    have heq := hleast1.unique hleast0
    simp [Q, b, Matrix.mulVec, dotProduct] at heq
  exact ⟨Q, Y, b, hQunit, hQsymm, hY, hnot, hle0, hleast0, hnot_hi⟩

/-- **Counterexample to the duplicated diagonal derivative enclosure**:
on the `1 × 1` identity system `1 · x = 1` with `Y = [[1, 1]]` and `X = [[1, 1]]`, the exact
diagonal partial derivative equals `-1`, which lies outside the duplicated enclosure
`-Y 0 0 * X 0 - Y 0 0 * X 0 = [-2, -2]`. -/
theorem exists_counterexample_diag_sym_deriv_enclosure :
    ∃ (Q : Matrix (Fin 1) (Fin 1) ℝ) (r : Fin 1 → ℝ)
      (Y : Matrix (Fin 1) (Fin 1) RealInterval) (X : Fin 1 → RealInterval),
      IsUnit Q ∧ Q.IsSymm ∧ (∀ i j, (Y i j).mem (Q⁻¹ i j)) ∧
      (∀ i, (X i).mem ((Q⁻¹ *ᵥ r) i)) ∧
      ¬ (((Y 0 0).mul (X 0) |>.neg).sub ((Y 0 0).mul (X 0))).mem
        (symMatrixPartialDeriv Q r 0 0 0) := by
  let Q : Matrix (Fin 1) (Fin 1) ℝ := 1
  let r : Fin 1 → ℝ := ![1]
  let Y : Matrix (Fin 1) (Fin 1) RealInterval := Matrix.of ![ ![RealInterval.singleton 1] ]
  let X : Fin 1 → RealInterval := ![RealInterval.singleton 1]
  have hQunit : IsUnit Q := isUnit_one
  have hQsymm : Q.IsSymm := Matrix.isSymm_one
  have hY : ∀ i j, (Y i j).mem (Q⁻¹ i j) := fun i j ↦ by
    fin_cases i; fin_cases j; simp [Y, Q]
  have hX : ∀ i, (X i).mem ((Q⁻¹ *ᵥ r) i) := fun i ↦ by
    fin_cases i; simp [X, Q, r]
  have hnot : ¬ (((Y 0 0).mul (X 0) |>.neg).sub ((Y 0 0).mul (X 0))).mem
      (symMatrixPartialDeriv Q r 0 0 0) := by
    have hval : symMatrixPartialDeriv Q r 0 0 0 = -1 := by
      simp [symMatrixPartialDeriv_def, Q, r]
    have hlo : (((Y 0 0).mul (X 0) |>.neg).sub ((Y 0 0).mul (X 0))).lo = -2 := by
      simp [Y, X, RealInterval.sub_lo, RealInterval.neg_lo, RealInterval.mul_hi]
      norm_num
    have hhi : (((Y 0 0).mul (X 0) |>.neg).sub ((Y 0 0).mul (X 0))).hi = -2 := by
      simp [Y, X, RealInterval.sub_hi, RealInterval.neg_hi, RealInterval.mul_lo]
      norm_num
    rw [hval, RealInterval.mem_def, hlo, hhi]
    norm_num
  exact ⟨Q, r, Y, X, hQunit, hQsymm, hY, hX, hnot⟩

end IntervalDerivativeEnclosures

/-! ### Monotonicity test and symmetric squeezing -/

section MonotonicitySqueezeDefs

variable {n : Type*}

/-- Symmetric monotonicity squeeze operator `\tilde{\mathbf{Q}}` on a symmetric interval matrix
`Q`: if the symmetric derivative enclosure `D k l` satisfies `0 ≤ (D k l).lo` (monotone
nondecreasing in `q_{kl}`), squeeze both `(k, l)` and `(l, k)` entries to the singleton lower
endpoint; if `(D k l).hi ≤ 0` (monotone nonincreasing), squeeze both to the singleton upper
endpoint; otherwise retain `Q k l`. -/
noncomputable def squeezeSymMatrix (Q : Matrix n n RealInterval) (D : n → n → RealInterval) :
    Matrix n n RealInterval :=
  Matrix.of fun k l ↦
    if 0 ≤ (D k l).lo then RealInterval.singleton (Q k l).lo
    else if (D k l).hi ≤ 0 then RealInterval.singleton (Q k l).hi
    else Q k l

/-- Monotonicity squeeze operator `\tilde{\mathbf{r}}` on an interval RHS vector `r`: if the
derivative enclosure `Dr k` satisfies `0 ≤ (Dr k).lo`, squeeze `r k` to its lower endpoint; if
`(Dr k).hi ≤ 0`, squeeze `r k` to its upper endpoint; otherwise retain `r k`. -/
noncomputable def squeezeRhs (r : n → RealInterval) (Dr : n → RealInterval) : n → RealInterval :=
  fun k ↦
    if 0 ≤ (Dr k).lo then RealInterval.singleton (r k).lo
    else if (Dr k).hi ≤ 0 then RealInterval.singleton (r k).hi
    else r k

/-- `squeezeSymMatrix Q D` is symmetric whenever `Q` and `D` are symmetric. -/
theorem squeezeSymMatrix_isSymmetric {Q : Matrix n n RealInterval} {D : n → n → RealInterval}
    (hQ : ∀ i j, Q i j = Q j i) (hD : ∀ i j, D i j = D j i) :
    ∀ i j, squeezeSymMatrix Q D i j = squeezeSymMatrix Q D j i := fun i j ↦ by
  simp only [squeezeSymMatrix, Matrix.of_apply, hQ i j, hD i j]

/-- `squeezeSymMatrix Q D` is an interval subset of `Q`. -/
theorem squeezeSymMatrix_subset (Q : Matrix n n RealInterval) (D : n → n → RealInterval) :
    ∀ i j x, (squeezeSymMatrix Q D i j).mem x → (Q i j).mem x := by
  intro i j x hx
  simp only [squeezeSymMatrix, Matrix.of_apply] at hx
  split_ifs at hx
  · rw [RealInterval.mem_singleton] at hx; rw [hx]; exact (Q i j).mem_lo
  · rw [RealInterval.mem_singleton] at hx; rw [hx]; exact (Q i j).mem_hi
  · exact hx

/-- `squeezeRhs r Dr` is an interval subset of `r`. -/
theorem squeezeRhs_subset (r : n → RealInterval) (Dr : n → RealInterval) :
    ∀ i y, (squeezeRhs r Dr i).mem y → (r i).mem y := by
  intro i y hy
  simp only [squeezeRhs] at hy
  split_ifs at hy
  · rw [RealInterval.mem_singleton] at hy; rw [hy]; exact (r i).mem_lo
  · rw [RealInterval.mem_singleton] at hy; rw [hy]; exact (r i).mem_hi
  · exact hy

private lemma symUpdateEntry_mem {A : Matrix n n RealInterval} (hAsym : ∀ i j, A i j = A j i)
    {M : Matrix n n ℝ} (hM : ∀ i j, (A i j).mem (M i j)) {k l : n} {t : ℝ}
    (ht : (A k l).mem t) [DecidableEq n] :
    ∀ i j, (A i j).mem
      (Matrix.of (fun i j ↦ if (i = k ∧ j = l) ∨ (i = l ∧ j = k) then t else M i j) i j) := by
  intro i j
  rw [Matrix.of_apply]
  split_ifs with hij
  · rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ht
    · rw [hAsym i j]; exact ht
  · exact hM i j

private lemma symUpdateEntry_isSymm {M : Matrix n n ℝ} (hM : M.IsSymm) (k l : n) (t : ℝ)
    [DecidableEq n] :
    (Matrix.of (fun i j ↦ if (i = k ∧ j = l) ∨ (i = l ∧ j = k) then t else M i j)).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.of_apply]
  split_ifs with h1 h2 h2
  · rfl
  · exfalso; apply h2; tauto
  · exfalso; apply h1; tauto
  · exact (hM.apply j i).symm

end MonotonicitySqueezeDefs

section MonotonicitySqueeze

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma sym_squeeze_step {A : Matrix n n RealInterval} {b : n → RealInterval}
    (hAsym : ∀ i j, A i j = A j i)
    (hreg : ∀ M : Matrix n n ℝ, (∀ i j, (A i j).mem (M i j)) → M.IsSymm → IsUnit M)
    (D : n → n → RealInterval) (ν : n)
    (hDsound : ∀ (M : Matrix n n ℝ) (v : n → ℝ) (k l : n),
      (∀ i j, (A i j).mem (M i j)) → M.IsSymm → (∀ i, (b i).mem (v i)) →
        (D k l).mem (symMatrixPartialDeriv M v k l ν))
    (M : Matrix n n ℝ) (v : n → ℝ)
    (hM : ∀ i j, (A i j).mem (M i j)) (hMsym : M.IsSymm) (hv : ∀ i, (b i).mem (v i))
    (k l : n) :
    let Mt := Matrix.of fun i j ↦
      if (i = k ∧ j = l) ∨ (i = l ∧ j = k) then
        if 0 ≤ (D k l).lo then (A k l).lo
        else if (D k l).hi ≤ 0 then (A k l).hi
        else M k l
      else M i j
    (∀ i j, (A i j).mem (Mt i j)) ∧ Mt.IsSymm ∧ ((Mt⁻¹ *ᵥ v) ν ≤ (M⁻¹ *ᵥ v) ν) := by
  intro Mt
  have hMt_mem : ∀ i j, (A i j).mem (Mt i j) := by
    refine symUpdateEntry_mem hAsym hM ?_
    split_ifs
    · exact (A k l).mem_lo
    · exact (A k l).mem_hi
    · exact hM k l
  have hMt_sym : Mt.IsSymm := symUpdateEntry_isSymm hMsym k l _
  refine ⟨hMt_mem, hMt_sym, ?_⟩
  let base : Matrix n n ℝ :=
    Matrix.of fun i j ↦ if (i = k ∧ j = l) ∨ (i = l ∧ j = k) then 0 else M i j
  have hbase_sym : base.IsSymm := symUpdateEntry_isSymm hMsym k l 0
  have hline_eq : ∀ t : ℝ, base + t • symMatrixBasis k l =
      Matrix.of fun i j ↦ if (i = k ∧ j = l) ∨ (i = l ∧ j = k) then t else M i j := fun t ↦ by
    ext i j
    rw [Matrix.of_apply, add_smul_symMatrixBasis_apply]
    simp only [base, Matrix.of_apply]
    split_ifs <;> ring
  have hM_eq : base + M k l • symMatrixBasis k l = M := by
    rw [hline_eq]; ext i j; simp only [Matrix.of_apply]; split_ifs with h
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact hMsym.apply i j
    · rfl
  let f : ℝ → ℝ := fun t ↦ ((base + t • symMatrixBasis k l)⁻¹ *ᵥ v) ν
  have hderiv : ∀ t ∈ Set.Icc (A k l).lo (A k l).hi,
      HasDerivAt f (symMatrixPartialDeriv (base + t • symMatrixBasis k l) v k l ν) t := by
    intro t ht
    have hmem_t : ∀ i j, (A i j).mem ((base + t • symMatrixBasis k l) i j) := by
      rw [hline_eq]; exact symUpdateEntry_mem hAsym hM ((RealInterval.mem_Icc_iff _ _).mpr ht)
    have hunit_t : IsUnit (base + t • symMatrixBasis k l) :=
      hreg _ hmem_t (isSymm_add_smul_symMatrixBasis hbase_sym k l t)
    exact hasDerivAt_inv_mulVec_symPerturb_at base k l ν v t hunit_t
  have hcont : ContinuousOn f (Set.Icc (A k l).lo (A k l).hi) :=
    fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt
  have hMkl : M k l ∈ Set.Icc (A k l).lo (A k l).hi := (RealInterval.mem_Icc_iff _ _).mp (hM k l)
  by_cases hpos : 0 ≤ (D k l).lo
  · have hmono : MonotoneOn f (Set.Icc (A k l).lo (A k l).hi) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) hcont ?_ ?_
      · intro t ht
        exact (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht' : t ∈ Set.Icc (A k l).lo (A k l).hi := interior_subset ht
        have hmem_t : ∀ i j, (A i j).mem ((base + t • symMatrixBasis k l) i j) := by
          rw [hline_eq]
          exact symUpdateEntry_mem hAsym hM ((RealInterval.mem_Icc_iff _ _).mpr ht')
        have hsym_t := isSymm_add_smul_symMatrixBasis hbase_sym k l t
        have hDt := hDsound _ v k l hmem_t hsym_t hv
        rw [(hderiv t ht').deriv]
        exact hpos.trans hDt.1
    have hMt_eq : base + (A k l).lo • symMatrixBasis k l = Mt := by
      rw [hline_eq]; ext i j; simp [Mt, hpos]
    have hle := hmono ⟨le_rfl, (A k l).le⟩ hMkl hMkl.1
    simpa [f, hMt_eq, hM_eq] using hle
  · by_cases hneg : (D k l).hi ≤ 0
    · have hanti : AntitoneOn f (Set.Icc (A k l).lo (A k l).hi) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) hcont ?_ ?_
        · intro t ht
          exact (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
        · intro t ht
          have ht' : t ∈ Set.Icc (A k l).lo (A k l).hi := interior_subset ht
          have hmem_t : ∀ i j, (A i j).mem ((base + t • symMatrixBasis k l) i j) := by
            rw [hline_eq]
            exact symUpdateEntry_mem hAsym hM ((RealInterval.mem_Icc_iff _ _).mpr ht')
          have hsym_t := isSymm_add_smul_symMatrixBasis hbase_sym k l t
          have hDt := hDsound _ v k l hmem_t hsym_t hv
          rw [(hderiv t ht').deriv]
          exact hDt.2.trans hneg
      have hMt_eq : base + (A k l).hi • symMatrixBasis k l = Mt := by
        rw [hline_eq]; ext i j; simp [Mt, hpos, hneg]
      have hle := hanti hMkl ⟨(A k l).le, le_rfl⟩ hMkl.2
      simpa [f, hMt_eq, hM_eq] using hle
    · have hMt_eq : Mt = M := by
        ext i j; simp only [Mt, Matrix.of_apply, hpos, ↓reduceIte, hneg]; split_ifs with hij
        · rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · exact hMsym.apply i j
        · rfl
      rw [hMt_eq]

private lemma rhs_squeeze_step {A : Matrix n n RealInterval} {b : n → RealInterval}
    (Dr : n → RealInterval) (ν : n)
    (hDrsound : ∀ (M : Matrix n n ℝ) (k : n),
      (∀ i j, (A i j).mem (M i j)) → M.IsSymm → (Dr k).mem (rhsPartialDeriv M k ν))
    (M : Matrix n n ℝ) (v : n → ℝ)
    (hM : ∀ i j, (A i j).mem (M i j)) (hMsym : M.IsSymm) (hv : ∀ i, (b i).mem (v i))
    (k : n) :
    let vk := if 0 ≤ (Dr k).lo then (b k).lo else if (Dr k).hi ≤ 0 then (b k).hi else v k
    let vt := Function.update v k vk
    (∀ i, (b i).mem (vt i)) ∧ ((M⁻¹ *ᵥ vt) ν ≤ (M⁻¹ *ᵥ v) ν) := by
  intro vk vt
  have hvt : ∀ i, (b i).mem (vt i) := fun i ↦ by
    by_cases hik : i = k
    · subst hik; simp only [vt, Function.update_self, vk]
      split_ifs
      · exact (b i).mem_lo
      · exact (b i).mem_hi
      · exact hv i
    · simp [vt, hik, hv i]
  refine ⟨hvt, ?_⟩
  let f : ℝ → ℝ := fun t ↦ (M⁻¹ *ᵥ Function.update v k t) ν
  have hderiv : ∀ t : ℝ, HasDerivAt f (rhsPartialDeriv M k ν) t :=
    fun t ↦ hasDerivAt_inv_mulVec_rhs_coord M v k ν t
  have hDrk := hDrsound M k hM hMsym
  have hvk_mem : v k ∈ Set.Icc (b k).lo (b k).hi := (RealInterval.mem_Icc_iff _ _).mp (hv k)
  by_cases hpos : 0 ≤ (Dr k).lo
  · have hmono : Monotone f :=
      monotone_of_deriv_nonneg (fun t ↦ (hderiv t).differentiableAt)
        (fun t ↦ by rw [(hderiv t).deriv]; exact hpos.trans hDrk.1)
    have hle := hmono hvk_mem.1
    simpa [f, vt, vk, hpos] using hle
  · by_cases hneg : (Dr k).hi ≤ 0
    · have hanti : Antitone f :=
        antitone_of_deriv_nonpos (fun t ↦ (hderiv t).differentiableAt)
          (fun t ↦ by rw [(hderiv t).deriv]; exact hDrk.2.trans hneg)
      have hle := hanti hvk_mem.2
      simpa [f, vt, vk, hpos, hneg] using hle
    · simp [vt, vk, hpos, hneg]

private lemma exists_squeezeSym_pair_chain {A : Matrix n n RealInterval} {b : n → RealInterval}
    (hAsym : ∀ i j, A i j = A j i)
    (hreg : ∀ M : Matrix n n ℝ, (∀ i j, (A i j).mem (M i j)) → M.IsSymm → IsUnit M)
    (D : n → n → RealInterval) (hDsym : ∀ i j, D i j = D j i) (ν : n)
    (hDsound : ∀ (M : Matrix n n ℝ) (v : n → ℝ) (k l : n),
      (∀ i j, (A i j).mem (M i j)) → M.IsSymm → (∀ i, (b i).mem (v i)) →
        (D k l).mem (symMatrixPartialDeriv M v k l ν))
    (s : Finset (n × n)) :
    ∀ M : Matrix n n ℝ, ∀ v : n → ℝ,
      (∀ i j, (A i j).mem (M i j)) → M.IsSymm → (∀ i, (b i).mem (v i)) →
      ∃ M' : Matrix n n ℝ,
        (∀ i j, (A i j).mem (M' i j)) ∧ M'.IsSymm ∧
        (∀ p ∈ s, (squeezeSymMatrix A D p.1 p.2).mem (M' p.1 p.2) ∧
          (squeezeSymMatrix A D p.2 p.1).mem (M' p.2 p.1)) ∧
        ((M'⁻¹ *ᵥ v) ν ≤ (M⁻¹ *ᵥ v) ν) := by
  refine Finset.induction_on s ?_ ?_
  · intro M v hM hMsym _
    exact ⟨M, hM, hMsym, fun _ hp ↦ absurd hp (Finset.notMem_empty _), le_rfl⟩
  · intro ⟨k, l⟩ s hkl ih M v hM hMsym hv
    obtain ⟨M', hM'_mem, hM'_sym, hM'_sq, hM'_le⟩ := ih M v hM hMsym hv
    have hstep := sym_squeeze_step hAsym hreg D ν hDsound M' v hM'_mem hM'_sym hv k l
    dsimp only at hstep
    let Mt : Matrix n n ℝ := Matrix.of fun i j ↦
      if (i = k ∧ j = l) ∨ (i = l ∧ j = k) then
        if 0 ≤ (D k l).lo then (A k l).lo
        else if (D k l).hi ≤ 0 then (A k l).hi
        else M' k l
      else M' i j
    have hMt_pair : (squeezeSymMatrix A D k l).mem (Mt k l) ∧
        (squeezeSymMatrix A D l k).mem (Mt l k) := by
      have hkl_mem : (squeezeSymMatrix A D k l).mem (Mt k l) := by
        rw [squeezeSymMatrix, Matrix.of_apply]
        have hMtkl : Mt k l =
            if 0 ≤ (D k l).lo then (A k l).lo
            else if (D k l).hi ≤ 0 then (A k l).hi
            else M' k l := by simp [Mt]
        rw [hMtkl]
        split_ifs
        · exact (RealInterval.mem_singleton _ _).mpr rfl
        · exact (RealInterval.mem_singleton _ _).mpr rfl
        · exact hM'_mem k l
      have hlk_mem : (squeezeSymMatrix A D l k).mem (Mt l k) := by
        rw [squeezeSymMatrix_isSymmetric hAsym hDsym l k]
        have hsymMt : Mt l k = Mt k l := by
          change (Matrix.of fun i j ↦
            if (i = k ∧ j = l) ∨ (i = l ∧ j = k) then
              if 0 ≤ (D k l).lo then (A k l).lo
              else if (D k l).hi ≤ 0 then (A k l).hi
              else M' k l
            else M' i j) l k = Mt k l
          simp only [Mt, Matrix.of_apply]
          split_ifs <;> try rfl
          all_goals tauto
        rw [hsymMt]
        exact hkl_mem
      exact ⟨hkl_mem, hlk_mem⟩
    refine ⟨Mt, hstep.1, hstep.2.1, ?_, hstep.2.2.trans hM'_le⟩
    intro ⟨i, j⟩ hp
    rcases Finset.mem_insert.mp hp with hp_eq | hps
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp_eq
      exact hMt_pair
    · by_cases hij : (i = k ∧ j = l) ∨ (i = l ∧ j = k)
      · rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hMt_pair
        · exact ⟨hMt_pair.2, hMt_pair.1⟩
      · have hij' : ¬ ((j = k ∧ i = l) ∨ (j = l ∧ i = k)) := by tauto
        have hMt1 : Mt i j = M' i j := by simp [Mt, hij]
        have hMt2 : Mt j i = M' j i := by simp [Mt, hij']
        rw [hMt1, hMt2]
        exact hM'_sq (i, j) hps

private lemma exists_squeezeRhs_chain {A : Matrix n n RealInterval} {b : n → RealInterval}
    (Dr : n → RealInterval) (ν : n)
    (hDrsound : ∀ (M : Matrix n n ℝ) (k : n),
      (∀ i j, (A i j).mem (M i j)) → M.IsSymm → (Dr k).mem (rhsPartialDeriv M k ν))
    (s : Finset n) :
    ∀ M : Matrix n n ℝ, ∀ v : n → ℝ,
      (∀ i j, (A i j).mem (M i j)) → M.IsSymm → (∀ i, (b i).mem (v i)) →
      ∃ v' : n → ℝ,
        (∀ i, (b i).mem (v' i)) ∧
        (∀ i ∈ s, (squeezeRhs b Dr i).mem (v' i)) ∧
        ((M⁻¹ *ᵥ v') ν ≤ (M⁻¹ *ᵥ v) ν) := by
  refine Finset.induction_on s ?_ ?_
  · intro M v _ _ hv
    exact ⟨v, hv, fun _ hi ↦ absurd hi (Finset.notMem_empty _), le_rfl⟩
  · intro k s hk ih M v hM hMsym hv
    obtain ⟨v', hv'_mem, hv'_sq, hv'_le⟩ := ih M v hM hMsym hv
    have hstep := rhs_squeeze_step Dr ν hDrsound M v' hM hMsym hv'_mem k
    dsimp only at hstep
    let vk := if 0 ≤ (Dr k).lo then (b k).lo else if (Dr k).hi ≤ 0 then (b k).hi else v' k
    let vt := Function.update v' k vk
    refine ⟨vt, hstep.1, ?_, hstep.2.trans hv'_le⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | his
    · simp only [vt, Function.update_self, vk, squeezeRhs]
      split_ifs
      · exact (RealInterval.mem_singleton _ _).mpr rfl
      · exact (RealInterval.mem_singleton _ _).mpr rfl
      · exact hv'_mem i
    · have hik : i ≠ k := fun h ↦ hk (h ▸ his)
      simpa [vt, hik] using hv'_sq i his

/-- **Preservation of minimum coordinate under symmetric monotonicity squeezing**:
for any regular symmetric interval system `A x = b` with sound symmetric matrix derivative
enclosures `D` (symmetric in `k, l`) and RHS derivative enclosures `Dr`, the coordinate minimum
over `symSolSet (squeezeSymMatrix A D) (squeezeRhs b Dr)` equals the coordinate minimum over
`symSolSet A b`. -/
theorem isLeast_symSolSet_squeeze_iff {A : Matrix n n RealInterval} {b : n → RealInterval}
    (hAsym : ∀ i j, A i j = A j i)
    (hreg : ∀ M : Matrix n n ℝ, (∀ i j, (A i j).mem (M i j)) → M.IsSymm → IsUnit M)
    (D : n → n → RealInterval) (Dr : n → RealInterval) (hDsym : ∀ i j, D i j = D j i) (ν : n)
    (hDsound : ∀ (M : Matrix n n ℝ) (v : n → ℝ) (k l : n),
      (∀ i j, (A i j).mem (M i j)) → M.IsSymm → (∀ i, (b i).mem (v i)) →
        (D k l).mem (symMatrixPartialDeriv M v k l ν))
    (hDrsound : ∀ (M : Matrix n n ℝ) (k : n),
      (∀ i j, (A i j).mem (M i j)) → M.IsSymm → (Dr k).mem (rhsPartialDeriv M k ν))
    (l : ℝ) :
    IsLeast ((fun x : n → ℝ ↦ x ν) '' symSolSet (squeezeSymMatrix A D) (squeezeRhs b Dr)) l ↔
      IsLeast ((fun x : n → ℝ ↦ x ν) '' symSolSet A b) l := by
  have hsub : symSolSet (squeezeSymMatrix A D) (squeezeRhs b Dr) ⊆ symSolSet A b :=
    symSolSet_mono (squeezeSymMatrix_subset A D) (squeezeRhs_subset b Dr)
  have hAsym_sq : ∀ i j, squeezeSymMatrix A D i j = squeezeSymMatrix A D j i :=
    squeezeSymMatrix_isSymmetric hAsym hDsym
  have hreg_sq : ∀ M : Matrix n n ℝ,
      (∀ i j, (squeezeSymMatrix A D i j).mem (M i j)) → M.IsSymm → IsUnit M :=
    fun M hM hsym ↦ hreg M (fun i j ↦ squeezeSymMatrix_subset A D i j _ (hM i j)) hsym
  constructor
  · intro hl_sq
    obtain ⟨l₀, hl₀⟩ := exists_isLeast_symSolSet b hAsym hreg ν
    obtain ⟨x₀, hx₀, hx₀l⟩ := hl₀.1
    rw [symSolSet_eq_iUnion_inv_mulVec b hreg] at hx₀
    obtain ⟨M₀, v₀, hM₀, hv₀, hM₀sym, rfl⟩ := hx₀
    obtain ⟨M', hM'_mem, hM'_sym, hM'_sq, hM'_le⟩ :=
      exists_squeezeSym_pair_chain hAsym hreg D hDsym ν hDsound Finset.univ M₀ v₀ hM₀ hM₀sym hv₀
    obtain ⟨v', _, hv'_sq, hv'_le⟩ :=
      exists_squeezeRhs_chain Dr ν hDrsound Finset.univ M' v₀ hM'_mem hM'_sym hv₀
    have hM'_in : ∀ i j, (squeezeSymMatrix A D i j).mem (M' i j) :=
      fun i j ↦ (hM'_sq (i, j) (Finset.mem_univ (i, j))).1
    have hv'_in : ∀ i, (squeezeRhs b Dr i).mem (v' i) :=
      fun i ↦ hv'_sq i (Finset.mem_univ i)
    have hle_sq : l ≤ (M'⁻¹ *ᵥ v') ν :=
      le_inv_mulVec_of_isLeast_symSolSet hreg_sq hl_sq hM'_in hM'_sym hv'_in
    have hl_le_l₀ : l ≤ l₀ := hle_sq.trans (hv'_le.trans (hM'_le.trans hx₀l.le))
    obtain ⟨x_sq, hx_sq, hx_sq_l⟩ := hl_sq.1
    have hl₀_le_l : l₀ ≤ l := hl₀.2 ⟨x_sq, hsub hx_sq, hx_sq_l⟩
    have heq : l = l₀ := le_antisymm hl_le_l₀ hl₀_le_l
    simpa [heq] using hl₀
  · intro hl
    obtain ⟨l_sq, hl_sq⟩ := exists_isLeast_symSolSet (squeezeRhs b Dr) hAsym_sq hreg_sq ν
    obtain ⟨x₀, hx₀, hx₀l⟩ := hl.1
    rw [symSolSet_eq_iUnion_inv_mulVec b hreg] at hx₀
    obtain ⟨M₀, v₀, hM₀, hv₀, hM₀sym, rfl⟩ := hx₀
    obtain ⟨M', hM'_mem, hM'_sym, hM'_sq, hM'_le⟩ :=
      exists_squeezeSym_pair_chain hAsym hreg D hDsym ν hDsound Finset.univ M₀ v₀ hM₀ hM₀sym hv₀
    obtain ⟨v', _, hv'_sq, hv'_le⟩ :=
      exists_squeezeRhs_chain Dr ν hDrsound Finset.univ M' v₀ hM'_mem hM'_sym hv₀
    have hM'_in : ∀ i j, (squeezeSymMatrix A D i j).mem (M' i j) :=
      fun i j ↦ (hM'_sq (i, j) (Finset.mem_univ (i, j))).1
    have hv'_in : ∀ i, (squeezeRhs b Dr i).mem (v' i) :=
      fun i ↦ hv'_sq i (Finset.mem_univ i)
    have hle_sq : l_sq ≤ (M'⁻¹ *ᵥ v') ν :=
      le_inv_mulVec_of_isLeast_symSolSet hreg_sq hl_sq hM'_in hM'_sym hv'_in
    have h_sq_le_l : l_sq ≤ l := hle_sq.trans (hv'_le.trans (hM'_le.trans hx₀l.le))
    obtain ⟨x_sq, hx_sq, hx_sq_l⟩ := hl_sq.1
    have hl_le_sq : l ≤ l_sq := hl.2 ⟨x_sq, hsub hx_sq, hx_sq_l⟩
    have heq : l_sq = l := le_antisymm h_sq_le_l hl_le_sq
    simpa [heq] using hl_sq

/-- Direct corollary of `isLeast_symSolSet_squeeze_iff`: squeezing a regular symmetric system by
sound symmetric derivative enclosures preserves the minimum coordinate value. -/
theorem isLeast_symSolSet_squeeze {A : Matrix n n RealInterval} {b : n → RealInterval}
    (hAsym : ∀ i j, A i j = A j i)
    (hreg : ∀ M : Matrix n n ℝ, (∀ i j, (A i j).mem (M i j)) → M.IsSymm → IsUnit M)
    (Y : Matrix n n RealInterval) (X : n → RealInterval) (ν : n)
    (hY : ∀ M : Matrix n n ℝ, (∀ i j, (A i j).mem (M i j)) → M.IsSymm →
      ∀ i j, (Y i j).mem (M⁻¹ i j))
    (hX : ∀ M : Matrix n n ℝ, ∀ v : n → ℝ,
      (∀ i j, (A i j).mem (M i j)) → M.IsSymm → (∀ i, (b i).mem (v i)) →
      ∀ i, (X i).mem ((M⁻¹ *ᵥ v) i))
    {l : ℝ}
    (hl : IsLeast ((fun x : n → ℝ ↦ x ν) '' symSolSet A b) l) :
    IsLeast ((fun x : n → ℝ ↦ x ν) '' symSolSet
      (squeezeSymMatrix A (fun k l ↦ symDerivMatrixEnclosure Y X k l ν))
      (squeezeRhs b (fun k ↦ derivRhsEnclosure Y k ν))) l := by
  refine (isLeast_symSolSet_squeeze_iff hAsym hreg
    (fun k l ↦ symDerivMatrixEnclosure Y X k l ν)
    (fun k ↦ derivRhsEnclosure Y k ν)
    (fun k l ↦ symDerivMatrixEnclosure_comm Y X k l ν) ν ?_ ?_ l).mpr hl
  · intro M v k l hM hMsym hv
    exact mem_symDerivMatrixEnclosure (hY M hM hMsym) (hX M v hM hMsym hv) k l ν
  · intro M k hM hMsym
    exact mem_derivRhsEnclosure (hY M hM hMsym) k ν

/-- **Counterexample to unsymmetric entrywise squeezing**:
even when `A` is symmetric and regular, `b` is a nonzero box, and `D` soundly encloses both the
symmetric partial derivatives `symMatrixPartialDeriv M v k l ν` and the entrywise derivatives
`-(M⁻¹ ν k * (M⁻¹ *ᵥ v) l)` over symmetric `M ∈ A` and `v ∈ b`, squeezing `(0, 1)` and `(1, 0)`
independently via an asymmetric enclosure matrix `D` can force `M 0 1 = -1` and `M 1 0 = 1`,
making `symSolSet` empty. -/
theorem exists_counterexample_asymmetric_squeeze :
    ∃ (A : Matrix (Fin 3) (Fin 3) RealInterval) (b : Fin 3 → RealInterval)
      (D : Matrix (Fin 3) (Fin 3) RealInterval) (ν : Fin 3),
      (∀ i j, A i j = A j i) ∧
      (∀ M : Matrix (Fin 3) (Fin 3) ℝ, (∀ i j, (A i j).mem (M i j)) → M.IsSymm → IsUnit M) ∧
      (∀ (M : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → ℝ) (k l : Fin 3),
        (∀ i j, (A i j).mem (M i j)) → M.IsSymm → (∀ i, (b i).mem (v i)) →
          (D k l).mem (symMatrixPartialDeriv M v k l ν) ∧
          (D k l).mem (-(M⁻¹ ν k * (M⁻¹ *ᵥ v) l))) ∧
      symSolSet (squeezeSymMatrix A (fun i j ↦ D i j)) b = ∅ := by
  let A : Matrix (Fin 3) (Fin 3) RealInterval :=
    Matrix.of ![
      ![RealInterval.singleton 2, ⟨-1, 1, by norm_num⟩, RealInterval.singleton 0],
      ![⟨-1, 1, by norm_num⟩, RealInterval.singleton 2, RealInterval.singleton 0],
      ![RealInterval.singleton 0, RealInterval.singleton 0, RealInterval.singleton 1]
    ]
  let b : Fin 3 → RealInterval :=
    ![RealInterval.singleton 0, RealInterval.singleton 0, RealInterval.singleton 1]
  let D : Matrix (Fin 3) (Fin 3) RealInterval :=
    Matrix.of fun k l ↦
      if k = 0 ∧ l = 1 then ⟨0, 1, zero_le_one⟩
      else if k = 1 ∧ l = 0 then ⟨-1, 0, by norm_num⟩
      else if k = 2 ∧ l = 2 then RealInterval.singleton (-1)
      else RealInterval.singleton 0
  have hAsym : ∀ i j, A i j = A j i := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> rfl
  have hreg : ∀ M : Matrix (Fin 3) (Fin 3) ℝ,
      (∀ i j, (A i j).mem (M i j)) → M.IsSymm → IsUnit M := by
    intro M hM _
    rw [← Matrix.mulVec_injective_iff_isUnit]
    change Function.Injective M.mulVecLin
    rw [injective_iff_map_eq_zero M.mulVecLin]
    intro x hx
    change M *ᵥ x = 0 at hx
    have h00 : M 0 0 = 2 := by simpa [A] using hM 0 0
    have h01 : -1 ≤ M 0 1 ∧ M 0 1 ≤ 1 := by simpa [A, RealInterval.mem_def] using hM 0 1
    have h02 : M 0 2 = 0 := by simpa [A] using hM 0 2
    have h10 : -1 ≤ M 1 0 ∧ M 1 0 ≤ 1 := by simpa [A, RealInterval.mem_def] using hM 1 0
    have h11 : M 1 1 = 2 := by simpa [A] using hM 1 1
    have h12 : M 1 2 = 0 := by simpa [A] using hM 1 2
    have h20 : M 2 0 = 0 := by simpa [A] using hM 2 0
    have h21 : M 2 1 = 0 := by simpa [A] using hM 2 1
    have h22 : M 2 2 = 1 := by simpa [A] using hM 2 2
    have eq0 : 2 * x 0 + M 0 1 * x 1 = 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, h00, h02] using congrFun hx 0
    have eq1 : M 1 0 * x 0 + 2 * x 1 = 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, h11, h12] using congrFun hx 1
    have hx2 : x 2 = 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, h20, h21, h22] using congrFun hx 2
    have hcomb : (4 - M 0 1 * M 1 0) * x 0 = 0 := by linear_combination 2 * eq0 - M 0 1 * eq1
    have hpos : 0 < 4 - M 0 1 * M 1 0 := by nlinarith [h01.1, h01.2, h10.1, h10.2]
    have hx0 : x 0 = 0 := (mul_eq_zero.mp hcomb).resolve_left hpos.ne'
    have hx1 : x 1 = 0 := by rw [hx0, mul_zero, zero_add] at eq1; linarith
    ext i; fin_cases i <;> assumption
  have hDsound : ∀ (M : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → ℝ) (k l : Fin 3),
      (∀ i j, (A i j).mem (M i j)) → M.IsSymm → (∀ i, (b i).mem (v i)) →
        (D k l).mem (symMatrixPartialDeriv M v k l 2) ∧
        (D k l).mem (-(M⁻¹ 2 k * (M⁻¹ *ᵥ v) l)) := by
    intro M v k l hM hMsym hv
    have hMunit : IsUnit M := hreg M hM hMsym
    have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hMunit
    have h02 : M 0 2 = 0 := by simpa [A] using hM 0 2
    have h12 : M 1 2 = 0 := by simpa [A] using hM 1 2
    have h22 : M 2 2 = 1 := by simpa [A] using hM 2 2
    have hv0 : v 0 = 0 := by simpa [b] using hv 0
    have hv1 : v 1 = 0 := by simpa [b] using hv 1
    have hv2 : v 2 = 1 := by simpa [b] using hv 2
    have hv_eq : v = ![0, 0, 1] := by ext i; fin_cases i <;> simp [hv0, hv1, hv2]
    have he2_eq : (Pi.single (2 : Fin 3) (1 : ℝ)) = ![0, 0, 1] := funext fun i ↦ by
      fin_cases i <;> simp
    have hMe2 : M *ᵥ (Pi.single (2 : Fin 3) (1 : ℝ)) = Pi.single (2 : Fin 3) (1 : ℝ) := by
      rw [he2_eq]; ext i; fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, h02, h12, h22]
    have hMinv_col2 : M⁻¹ *ᵥ (Pi.single (2 : Fin 3) (1 : ℝ)) = Pi.single (2 : Fin 3) (1 : ℝ) := by
      calc M⁻¹ *ᵥ Pi.single (2 : Fin 3) (1 : ℝ)
          = M⁻¹ *ᵥ (M *ᵥ Pi.single (2 : Fin 3) (1 : ℝ)) := by rw [hMe2]
        _ = (M⁻¹ * M) *ᵥ Pi.single (2 : Fin 3) (1 : ℝ) := by rw [Matrix.mulVec_mulVec]
        _ = Pi.single (2 : Fin 3) (1 : ℝ) := by
            rw [Matrix.nonsing_inv_mul M hdet, Matrix.one_mulVec]
    have hMinv_e2 : ∀ j : Fin 3, M⁻¹ j 2 = if j = 2 then 1 else 0 := fun j ↦ by
      have hc := congrFun hMinv_col2 j
      have hmul : (M⁻¹ *ᵥ Pi.single (2 : Fin 3) (1 : ℝ)) j = M⁻¹ j 2 := by
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      rw [hmul] at hc
      fin_cases j <;> simpa using hc
    have hMinv_sym : (M⁻¹)ᵀ = M⁻¹ := by
      rw [Matrix.transpose_nonsing_inv, hMsym.eq]
    have hMinv_row2 : ∀ j : Fin 3, M⁻¹ 2 j = if j = 2 then 1 else 0 := fun j ↦ by
      have htr : (M⁻¹)ᵀ j 2 = M⁻¹ j 2 := congrFun (congrFun hMinv_sym j) 2
      simpa [Matrix.transpose_apply] using htr.trans (hMinv_e2 j)
    have hMinv_v : M⁻¹ *ᵥ v = ![0, 0, 1] := by
      rw [hv_eq, ← he2_eq, hMinv_col2]
    have hsol0 : (M⁻¹ *ᵥ v) 0 = 0 := by simp [hMinv_v]
    have hsol1 : (M⁻¹ *ᵥ v) 1 = 0 := by simp [hMinv_v]
    have hsol2 : (M⁻¹ *ᵥ v) 2 = 1 := by simp [hMinv_v]
    have hr0 : M⁻¹ 2 0 = 0 := by simpa using hMinv_row2 0
    have hr1 : M⁻¹ 2 1 = 0 := by simpa using hMinv_row2 1
    have hr2 : M⁻¹ 2 2 = 1 := by simpa using hMinv_row2 2
    fin_cases k <;> fin_cases l <;>
      simp [D, symMatrixPartialDeriv_def, RealInterval.mem_def, hr0, hr1, hr2,
        hsol0, hsol1, hsol2]
  refine ⟨A, b, D, 2, hAsym, hreg, hDsound, ?_⟩
  rw [Set.eq_empty_iff_forall_notMem]
  rintro x ⟨M, _, hM, -, hMsym, -⟩
  have h01 : M 0 1 = -1 := by
    have h := hM 0 1
    have hD01 : 0 ≤ (D 0 1).lo := by simp [D]
    simp only [squeezeSymMatrix, Matrix.of_apply, hD01, ↓reduceIte, RealInterval.mem_singleton]
      at h
    simpa [A] using h
  have h10 : M 1 0 = 1 := by
    have h := hM 1 0
    have hD10lo : ¬ 0 ≤ (D 1 0).lo := by simp [D]
    have hD10hi : (D 1 0).hi ≤ 0 := by simp [D]
    simp only [squeezeSymMatrix, Matrix.of_apply, hD10lo, ↓reduceIte, hD10hi,
      RealInterval.mem_singleton] at h
    simpa [A] using h
  have heq : M 1 0 = M 0 1 := hMsym.apply 0 1
  linarith

end MonotonicitySqueeze

end Papers.arxiv_2001_07146
