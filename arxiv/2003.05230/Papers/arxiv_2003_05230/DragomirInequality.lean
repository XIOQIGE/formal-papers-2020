/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yang Huang, Yongtao Li, Lihua Feng,
   Weijun Liu, "Inequalities for generalized matrix function and inner product",
   arXiv:2003.05230 (v2), https://arxiv.org/abs/2003.05230 (Journal of Mathematical Inequalities
   16(1), 143-156, 2022, DOI: 10.7153/jmi-2022-16-11). Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import TauCeti.Analysis.Matrix.PosSemidef.Basic

/-!
# Positivity of `3 × 3` Matrices and Dragomir's Inequality (`arXiv:2003.05230v2`, Section 3)

This module formalizes Section 3 ("Positivity and Dragomir's inequality") of Yang Huang,
Yongtao Li, Lihua Feng, and Weijun Liu, *Inequalities for generalized matrix function and inner
product* (`arXiv:2003.05230v2`, 2022), covering:

1. **Positive semidefiniteness of `3 × 3` trace, determinant, and real-part Gram matrices**:
   `gramTraceMatrix3` and `gramDetMatrix3` for triples of rectangular complex matrices (Eq. (12)),
   together with `realPartGram3Vec`, `realPartGram3`, and `realPartGram3Complex` for triples of
   vectors (Eq. (13)).
2. **Entrywise modulus preservation on `3 × 3` positive semidefinite matrices (Lemma 3.1) and its
   sharpness**: `entrywiseNorm` and `entrywiseAbs` preserve `Matrix.PosSemidef` on `3 × 3` complex
   matrices (`posSemidef_entrywiseNorm_fin_three`, `posSemidef_entrywiseAbs_fin_three`), while
   `remarkMatrixB` refutes the `3 × 3` converse (`det = -4`) and `remarkMatrixC` refutes the
   `4 × 4` analogue (`det |C| = -364`). Applying Lemma 3.1 to Gram matrices yields Corollary 3.2:
   positive semidefiniteness of `modulusGram3Vec`, `modulusGram3`, and `modulusGram3Complex`.
3. **Characterization of the signed `3 × 3` triangle Gram matrix (Proposition 3.3)**:
   for `u + w = v` in a real inner product space, `signedTriangleGram u v w` satisfies the exact
   three-square quadratic-form identity
   `x ⬝ᵥ (signedTriangleGram u v w) *ᵥ x =
     ⟪u, v⟫_ℝ * (x 0 + x 1) ^ 2 + ⟪w, v⟫_ℝ * (x 1 + x 2) ^ 2 - ⟪u, w⟫_ℝ * (x 0 + x 2) ^ 2`
   and determinant formula `(signedTriangleGram u v w).det = -4 * ⟪u, w⟫_ℝ * ⟪u, v⟫_ℝ * ⟪w, v⟫_ℝ`,
   yielding the necessary and sufficient condition
   `(signedTriangleGram u v w).PosSemidef ↔ ⟪u, w⟫_ℝ ≤ 0 ∧ 0 ≤ ⟪u, v⟫_ℝ ∧ 0 ≤ ⟪w, v⟫_ℝ`
   along with a non-collinear planar counterexample (`prop43_counterexample_fin_two`) when
   `⟪u, w⟫_ℝ > 0`.
4. **Dragomir's inner-product inequality (Theorem 3.4) and unit-vector equivalences**:
   `dragomir_ineq` in arbitrary real or complex inner product spaces (proving the stronger Remark
   form), the unit-vector modulus inequality `unit_modulus_ineq` (Eq. (16)), Zhang's unit-vector
   real-part inequality `zhang_unit_ineq` (Eq. (17)), and their mutual equivalence
   (`unit_modulus_ineq_of_zhang_unit_ineq`, `zhang_unit_ineq_of_forall_unit_modulus_ineq`,
   `forall_unit_modulus_ineq_iff_forall_zhang_unit_ineq`).

## Main declarations

* `Papers.arxiv_2003_05230.gramTraceMatrix3`,
  `Papers.arxiv_2003_05230.posSemidef_gramTraceMatrix3`,
  `Papers.arxiv_2003_05230.gramDetMatrix3`, `Papers.arxiv_2003_05230.posSemidef_gramDetMatrix3`
* `Papers.arxiv_2003_05230.realPartGram3Vec`,
  `Papers.arxiv_2003_05230.posSemidef_realPartGram3Vec`,
  `Papers.arxiv_2003_05230.realPartGram3`, `Papers.arxiv_2003_05230.posSemidef_realPartGram3`,
  `Papers.arxiv_2003_05230.realPartGram3Complex`,
  `Papers.arxiv_2003_05230.posSemidef_realPartGram3Complex`
* `Papers.arxiv_2003_05230.entrywiseNorm`, `Papers.arxiv_2003_05230.entrywiseAbs`,
  `Papers.arxiv_2003_05230.posSemidef_entrywiseNorm_fin_three`,
  `Papers.arxiv_2003_05230.posSemidef_entrywiseAbs_fin_three`
* `Papers.arxiv_2003_05230.remarkMatrixB`,
  `Papers.arxiv_2003_05230.posSemidef_entrywiseAbs_remarkMatrixB`,
  `Papers.arxiv_2003_05230.det_remarkMatrixB`,
  `Papers.arxiv_2003_05230.not_posSemidef_remarkMatrixB`
* `Papers.arxiv_2003_05230.remarkMatrixC`, `Papers.arxiv_2003_05230.posSemidef_remarkMatrixC`,
  `Papers.arxiv_2003_05230.det_entrywiseAbs_remarkMatrixC`,
  `Papers.arxiv_2003_05230.not_posSemidef_entrywiseAbs_remarkMatrixC`
* `Papers.arxiv_2003_05230.modulusGram3Vec`,
  `Papers.arxiv_2003_05230.posSemidef_modulusGram3Vec`,
  `Papers.arxiv_2003_05230.modulusGram3`, `Papers.arxiv_2003_05230.posSemidef_modulusGram3`,
  `Papers.arxiv_2003_05230.modulusGram3Complex`,
  `Papers.arxiv_2003_05230.posSemidef_modulusGram3Complex`
* `Papers.arxiv_2003_05230.signedTriangleGram`,
  `Papers.arxiv_2003_05230.dotProduct_signedTriangleGram_mulVec_of_add_eq`,
  `Papers.arxiv_2003_05230.det_signedTriangleGram_of_add_eq`,
  `Papers.arxiv_2003_05230.posSemidef_signedTriangleGram_iff`,
  `Papers.arxiv_2003_05230.signedTriangleGramFin`,
  `Papers.arxiv_2003_05230.posSemidef_signedTriangleGramFin_iff`,
  `Papers.arxiv_2003_05230.prop43_counterexample_fin_two`
* `Papers.arxiv_2003_05230.dragomir_ineq`, `Papers.arxiv_2003_05230.unit_modulus_ineq`,
  `Papers.arxiv_2003_05230.zhang_unit_ineq`,
  `Papers.arxiv_2003_05230.unit_modulus_ineq_of_zhang_unit_ineq`,
  `Papers.arxiv_2003_05230.zhang_unit_ineq_of_forall_unit_modulus_ineq`,
  `Papers.arxiv_2003_05230.forall_unit_modulus_ineq_iff_forall_zhang_unit_ineq`

## Source correspondence

* `arXiv:2003.05230v2` (`main.tex`), Section 3 (lines 469–730):
  - Eq. (12) (lines 477–482) -> `gramTraceMatrix3`, `posSemidef_gramTraceMatrix3`,
    `gramDetMatrix3`, `posSemidef_gramDetMatrix3`
  - Eq. (13) (lines 493–499) -> `realPartGram3Vec`, `posSemidef_realPartGram3Vec`,
    `realPartGram3`, `posSemidef_realPartGram3`, `realPartGram3Complex`,
    `posSemidef_realPartGram3Complex`
  - Lemma 3.1 (Eq. (14), lines 518–571) -> `entrywiseNorm`, `entrywiseAbs`,
    `posSemidef_entrywiseNorm_fin_three`, `posSemidef_entrywiseAbs_fin_three`
  - Section 3 Remark (lines 574–587) -> `remarkMatrixB`, `posSemidef_entrywiseAbs_remarkMatrixB`,
    `det_remarkMatrixB`, `not_posSemidef_remarkMatrixB`, `remarkMatrixC`,
    `posSemidef_remarkMatrixC`, `det_entrywiseAbs_remarkMatrixC`,
    `not_posSemidef_entrywiseAbs_remarkMatrixC`
  - Corollary 3.2 (lines 589–602) -> `modulusGram3Vec`, `posSemidef_modulusGram3Vec`,
    `modulusGram3`, `posSemidef_modulusGram3`, `modulusGram3Complex`,
    `posSemidef_modulusGram3Complex`
  - Proposition 3.3 (lines 606–647) -> `signedTriangleGram`,
    `dotProduct_signedTriangleGram_mulVec_of_add_eq`, `det_signedTriangleGram_of_add_eq`,
    `posSemidef_signedTriangleGram_iff`, `signedTriangleGramFin`,
    `posSemidef_signedTriangleGramFin_iff`, `prop43_counterexample_fin_two`
  - Theorem 3.4 (Eqs. (15)–(16), lines 662–699) and Section 3 Remark (Eq. (17), lines 703–729) ->
    `dragomir_ineq`, `unit_modulus_ineq`, `zhang_unit_ineq`,
    `unit_modulus_ineq_of_zhang_unit_ineq`, `zhang_unit_ineq_of_forall_unit_modulus_ineq`,
    `forall_unit_modulus_ineq_iff_forall_zhang_unit_ineq`

## Formalization notes

* **Proposition 3.3 (Section 3, `main.tex:606-647`)**: For vectors `u, v, w` in a real inner
  product space satisfying `u + w = v`, `signedTriangleGram u v w` has quadratic form
  `⟪u, v⟫_ℝ * (x 0 + x 1) ^ 2 + ⟪w, v⟫_ℝ * (x 1 + x 2) ^ 2 - ⟪u, w⟫_ℝ * (x 0 + x 2) ^ 2`
  and determinant `-4 * ⟪u, w⟫_ℝ * ⟪u, v⟫_ℝ * ⟪w, v⟫_ℝ` (in the proof's angle notation with
  $\alpha + \beta + \gamma = \pi$, $\det R = 4 \cos \alpha \cos \beta \cos \gamma$). Accordingly,
  `signedTriangleGram u v w` is positive semidefinite if and only if
  `⟪u, w⟫_ℝ ≤ 0 ∧ 0 ≤ ⟪u, v⟫_ℝ ∧ 0 ≤ ⟪w, v⟫_ℝ` (`posSemidef_signedTriangleGram_iff`). For the
  non-collinear planar triple `u = (1, 0)`, `w = (1, 1)`, `v = (2, 1)` in `ℝ²`, `u + w = v` holds
  while `(signedTriangleGram u v w).det = -24 < 0` (`prop43_counterexample_fin_two`).
* **Theorem 3.4 & Section 3 Remark (`main.tex:662-729`)**: `dragomir_ineq` proves the stronger
  Remark form `‖⟪u, w⟫_𝕜 * ⟪w, v⟫_𝕜 - ⟪u, v⟫_𝕜 * ⟪w, w⟫_𝕜‖ ^ 2 ≤ RHS` directly over any
  `[RCLike 𝕜]`, which implies Eq. (15) via the reverse triangle inequality. The unit-vector
  modulus inequality (Eq. (16), `unit_modulus_ineq`) and Zhang's real-part inequality (Eq. (17),
  `zhang_unit_ineq`) are globally equivalent across all triples of unit vectors
  (`forall_unit_modulus_ineq_iff_forall_zhang_unit_ineq`).
-/

@[expose] public section

open Matrix
open scoped InnerProductSpace ComplexOrder ComplexConjugate

namespace Papers.arxiv_2003_05230

/-! ### Private algebraic helpers for real-to-complex positive semidefiniteness -/

private lemma posSemidef_map_complexOfReal_iff {n : Type*} [Finite n] (A : Matrix n n ℝ) :
    (A.map Complex.ofReal).PosSemidef ↔ A.PosSemidef := by
  have := Fintype.ofFinite n
  rw [Matrix.posSemidef_iff_dotProduct_mulVec, Matrix.posSemidef_iff_dotProduct_mulVec]
  have hHerm : (A.map Complex.ofReal).IsHermitian ↔ A.IsHermitian := by
    simp [Matrix.IsHermitian, ← Matrix.ext_iff]
  refine ⟨fun ⟨hH, hQ⟩ ↦ ⟨hHerm.mp hH, fun x ↦ ?_⟩, fun ⟨hH, hQ⟩ ↦ ⟨hHerm.mpr hH, fun z ↦ ?_⟩⟩
  · have hz := hQ (fun i ↦ (x i : ℂ))
    have heq : star (fun i ↦ (x i : ℂ)) ⬝ᵥ (A.map Complex.ofReal) *ᵥ (fun i ↦ (x i : ℂ)) =
        ((star x ⬝ᵥ A *ᵥ x : ℝ) : ℂ) := by
      simp [dotProduct, Matrix.mulVec, Complex.ofReal_sum, Complex.ofReal_mul]
    rw [heq] at hz
    exact ((RCLike.nonneg_iff (K := ℂ)).mp hz).1
  · have hsymm : ∀ i j, A i j = A j i := fun i j ↦ by
      simpa using congr_fun (congr_fun hH.eq j) i
    let x : n → ℝ := fun i ↦ (z i).re
    let y : n → ℝ := fun i ↦ (z i).im
    have hskew : (∑ i : n, ∑ j : n, A i j * (x i * y j - y i * x j)) = 0 := by
      have hswap : (∑ i : n, ∑ j : n, A i j * (y i * x j)) =
          ∑ i : n, ∑ j : n, A i j * (x i * y j) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hsymm j i]; ring
      simp_rw [mul_sub, Finset.sum_sub_distrib, hswap, sub_self]
    have heq : star z ⬝ᵥ (A.map Complex.ofReal) *ᵥ z =
        ((star x ⬝ᵥ A *ᵥ x + star y ⬝ᵥ A *ᵥ y : ℝ) : ℂ) := by
      apply Complex.ext
      · simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.map_apply, Finset.mul_sum,
          Complex.re_sum, Complex.ofReal_re, star_trivial, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        have hre : (star (z i) * ((A i j : ℂ) * z j)).re =
            x i * (A i j * x j) + y i * (A i j * y j) := by
          simp only [Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re,
            Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, x, y]
          ring
        exact hre
      · simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.map_apply, Finset.mul_sum,
          Complex.im_sum, Complex.ofReal_im]
        have him : (∑ i : n, ∑ j : n, (star (z i) * ((A i j : ℂ) * z j)).im) =
            ∑ i : n, ∑ j : n, A i j * (x i * y j - y i * x j) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [Complex.star_def, Complex.mul_im, Complex.mul_re, Complex.conj_re,
            Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, x, y]
          ring
        rw [him, hskew]
    rw [heq]
    exact (RCLike.nonneg_iff (K := ℂ)).mpr ⟨add_nonneg (hQ x) (hQ y), by simp⟩

/-! ### `3 × 3` Trace, Determinant, and Real-Part Gram Matrices -/

section GramMatrices3

/-- The `3 × 3` trace Gram matrix `[(M_i)ᴴ * M_j].trace` associated with three complex `κ × ν`
matrices `X, Y, Z`. -/
noncomputable def gramTraceMatrix3 {κ ν : Type*} [Fintype κ] [Fintype ν]
    (X Y Z : Matrix κ ν ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j : Fin 3 ↦ ((![X, Y, Z] i)ᴴ * ![X, Y, Z] j).trace

/-- Definitional equation for `gramTraceMatrix3`. -/
theorem gramTraceMatrix3_def {κ ν : Type*} [Fintype κ] [Fintype ν]
    (X Y Z : Matrix κ ν ℂ) :
    gramTraceMatrix3 X Y Z =
      Matrix.of fun i j : Fin 3 ↦ ((![X, Y, Z] i)ᴴ * ![X, Y, Z] j).trace :=
  rfl

/-- Entrywise evaluation of `gramTraceMatrix3`. -/
@[simp, grind =]
theorem gramTraceMatrix3_apply {κ ν : Type*} [Fintype κ] [Fintype ν]
    (X Y Z : Matrix κ ν ℂ) (i j : Fin 3) :
    gramTraceMatrix3 X Y Z i j = ((![X, Y, Z] i)ᴴ * ![X, Y, Z] j).trace :=
  rfl

/-- For any three rectangular complex matrices `X, Y, Z` of the same finite dimensions, the `3 × 3`
trace Gram matrix `gramTraceMatrix3 X Y Z` is positive semidefinite. -/
theorem posSemidef_gramTraceMatrix3 {κ ν : Type*} [Fintype κ] [Fintype ν]
    (X Y Z : Matrix κ ν ℂ) : (gramTraceMatrix3 X Y Z).PosSemidef := by
  have heq : gramTraceMatrix3 X Y Z = ∑ s : ν, ∑ r : κ,
      Matrix.of fun i j : Fin 3 ↦ star (![X, Y, Z] i r s) * ![X, Y, Z] j r s := by
    ext i j; simp [gramTraceMatrix3_apply, Matrix.trace, Matrix.mul_apply, Matrix.sum_apply]
  rw [heq]
  exact Matrix.posSemidef_sum Finset.univ fun s _ ↦
    Matrix.posSemidef_sum Finset.univ fun r _ ↦
      TauCeti.posSemidef_rankOne fun i : Fin 3 ↦ ![X, Y, Z] i r s

/-- The `3 × 3` determinant Gram matrix `[(M_i)ᴴ * M_j].det` associated with three `k × l` complex
matrices `X, Y, Z`. -/
noncomputable def gramDetMatrix3 {k l : ℕ}
    (X Y Z : Matrix (Fin k) (Fin l) ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j : Fin 3 ↦ ((![X, Y, Z] i)ᴴ * ![X, Y, Z] j).det

/-- Definitional equation for `gramDetMatrix3`. -/
theorem gramDetMatrix3_def {k l : ℕ} (X Y Z : Matrix (Fin k) (Fin l) ℂ) :
    gramDetMatrix3 X Y Z =
      Matrix.of fun i j : Fin 3 ↦ ((![X, Y, Z] i)ᴴ * ![X, Y, Z] j).det :=
  rfl

/-- Entrywise evaluation of `gramDetMatrix3`. -/
@[simp, grind =]
theorem gramDetMatrix3_apply {k l : ℕ} (X Y Z : Matrix (Fin k) (Fin l) ℂ) (i j : Fin 3) :
    gramDetMatrix3 X Y Z i j = ((![X, Y, Z] i)ᴴ * ![X, Y, Z] j).det :=
  rfl

/-- For all `k, l : ℕ` and any three `k × l` complex matrices `X, Y, Z`, the `3 × 3` determinant
Gram matrix `gramDetMatrix3 X Y Z` is positive semidefinite. -/
theorem posSemidef_gramDetMatrix3 {k l : ℕ}
    (X Y Z : Matrix (Fin k) (Fin l) ℂ) : (gramDetMatrix3 X Y Z).PosSemidef := by
  have heq : gramDetMatrix3 X Y Z = ∑ e : Fin l ↪o Fin k, Matrix.of fun i j : Fin 3 ↦
      star ((![X, Y, Z] i).submatrix e id).det * ((![X, Y, Z] j).submatrix e id).det := by
    ext i j
    rw [gramDetMatrix3_apply, Matrix.det_mul_eq_sum_fin_orderEmb, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    have hsub : ((![X, Y, Z] i)ᴴ).submatrix id e = ((![X, Y, Z] i).submatrix e id)ᴴ := by
      ext r s; simp
    rw [Matrix.of_apply, hsub, Matrix.det_conjTranspose]
  rw [heq]
  exact Matrix.posSemidef_sum Finset.univ fun e _ ↦
    TauCeti.posSemidef_rankOne fun i : Fin 3 ↦ ((![X, Y, Z] i).submatrix e id).det

/-- The real `3 × 3` Gram matrix of real parts `(star u_i ⬝ᵥ u_j).re` for three complex column
vectors `u, v, w : n → ℂ`. -/
noncomputable def realPartGram3Vec {n : Type*} [Fintype n]
    (u v w : n → ℂ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j : Fin 3 ↦ (star (![u, v, w] i) ⬝ᵥ ![u, v, w] j).re

/-- Definitional equation for `realPartGram3Vec`. -/
theorem realPartGram3Vec_def {n : Type*} [Fintype n] (u v w : n → ℂ) :
    realPartGram3Vec u v w =
      Matrix.of fun i j : Fin 3 ↦ (star (![u, v, w] i) ⬝ᵥ ![u, v, w] j).re :=
  rfl

/-- Entrywise evaluation of `realPartGram3Vec`. -/
@[simp, grind =]
theorem realPartGram3Vec_apply {n : Type*} [Fintype n] (u v w : n → ℂ) (i j : Fin 3) :
    realPartGram3Vec u v w i j = (star (![u, v, w] i) ⬝ᵥ ![u, v, w] j).re :=
  rfl

/-- For any three complex column vectors `u, v, w : n → ℂ` over a finite index type `n`, the `3 × 3`
matrix of real parts `realPartGram3Vec u v w` is positive semidefinite. -/
theorem posSemidef_realPartGram3Vec {n : Type*} [Fintype n]
    (u v w : n → ℂ) : (realPartGram3Vec u v w).PosSemidef := by
  have heq : realPartGram3Vec u v w = ∑ k : n,
      ((Matrix.of fun i j : Fin 3 ↦ star (![u, v, w] i k).re * (![u, v, w] j k).re) +
        Matrix.of fun i j : Fin 3 ↦ star (![u, v, w] i k).im * (![u, v, w] j k).im) := by
    ext i j
    simp only [realPartGram3Vec_apply, dotProduct, Pi.star_apply, Complex.re_sum,
      Matrix.sum_apply, Matrix.add_apply, Matrix.of_apply, star_trivial]
    exact Finset.sum_congr rfl fun k _ ↦ by simp
  rw [heq]
  exact Matrix.posSemidef_sum Finset.univ fun k _ ↦
    (TauCeti.posSemidef_rankOne fun i : Fin 3 ↦ (![u, v, w] i k).re).add
      (TauCeti.posSemidef_rankOne fun i : Fin 3 ↦ (![u, v, w] i k).im)

/-- The real `3 × 3` Gram matrix with `(i, j)`-entry `RCLike.re ⟪u_i, u_j⟫_𝕜` for three vectors
`u, v, w` in an inner product space over `𝕜`. -/
noncomputable def realPartGram3 (𝕜 : Type*) {V : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    (u v w : V) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j : Fin 3 ↦ RCLike.re ⟪![u, v, w] i, ![u, v, w] j⟫_𝕜

/-- Definitional equation for `realPartGram3`. -/
theorem realPartGram3_def (𝕜 : Type*) {V : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup V] [InnerProductSpace 𝕜 V] (u v w : V) :
    realPartGram3 𝕜 u v w =
      Matrix.of fun i j : Fin 3 ↦ RCLike.re ⟪![u, v, w] i, ![u, v, w] j⟫_𝕜 :=
  rfl

/-- Entrywise evaluation of `realPartGram3`. -/
@[simp, grind =]
theorem realPartGram3_apply (𝕜 : Type*) {V : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup V] [InnerProductSpace 𝕜 V] (u v w : V) (i j : Fin 3) :
    realPartGram3 𝕜 u v w i j = RCLike.re ⟪![u, v, w] i, ![u, v, w] j⟫_𝕜 :=
  rfl

/-- For any three vectors `u, v, w` in an inner product space over `𝕜`, the real `3 × 3` matrix
`realPartGram3 𝕜 u v w` of real parts of pairwise inner products is positive semidefinite. -/
theorem posSemidef_realPartGram3 (𝕜 : Type*) {V : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup V] [InnerProductSpace 𝕜 V] (u v w : V) :
    (realPartGram3 𝕜 u v w).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (by ext i j; simp [inner_re_symm]) fun x ↦ ?_
  let xK : Fin 3 → 𝕜 := fun i ↦ (x i : 𝕜)
  have hnonneg := (Matrix.posSemidef_gram 𝕜 ![u, v, w]).re_dotProduct_nonneg xK
  have heq : RCLike.re (star xK ⬝ᵥ (Matrix.gram 𝕜 ![u, v, w]) *ᵥ xK) =
      star x ⬝ᵥ (realPartGram3 𝕜 u v w) *ᵥ x := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.gram_apply, realPartGram3_apply,
      Finset.mul_sum, map_sum, star_trivial, xK]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [RCLike.star_def, RCLike.conj_ofReal, RCLike.re_ofReal_mul, mul_comm _ (x j : 𝕜),
      RCLike.re_ofReal_mul]
    ring
  rwa [← heq]

/-- The complex `3 × 3` Gram matrix with `(i, j)`-entry `(RCLike.re ⟪u_i, u_j⟫_𝕜 : ℂ)` for three
vectors `u, v, w` in an inner product space over `𝕜`. -/
noncomputable def realPartGram3Complex (𝕜 : Type*) {V : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    (u v w : V) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j : Fin 3 ↦ (RCLike.re ⟪![u, v, w] i, ![u, v, w] j⟫_𝕜 : ℂ)

/-- Definitional equation for `realPartGram3Complex`. -/
theorem realPartGram3Complex_def (𝕜 : Type*) {V : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup V] [InnerProductSpace 𝕜 V] (u v w : V) :
    realPartGram3Complex 𝕜 u v w =
      Matrix.of fun i j : Fin 3 ↦ (RCLike.re ⟪![u, v, w] i, ![u, v, w] j⟫_𝕜 : ℂ) :=
  rfl

/-- Entrywise evaluation of `realPartGram3Complex`. -/
@[simp, grind =]
theorem realPartGram3Complex_apply (𝕜 : Type*) {V : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup V] [InnerProductSpace 𝕜 V] (u v w : V) (i j : Fin 3) :
    realPartGram3Complex 𝕜 u v w i j = (RCLike.re ⟪![u, v, w] i, ![u, v, w] j⟫_𝕜 : ℂ) :=
  rfl

/-- Viewing `realPartGram3 𝕜 u v w` as a `3 × 3` complex matrix preserves positive
semidefiniteness. -/
theorem posSemidef_realPartGram3Complex (𝕜 : Type*) {V : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup V] [InnerProductSpace 𝕜 V] (u v w : V) :
    (realPartGram3Complex 𝕜 u v w).PosSemidef := by
  have heq : realPartGram3Complex 𝕜 u v w = (realPartGram3 𝕜 u v w).map Complex.ofReal := by
    ext i j; rfl
  rw [heq, posSemidef_map_complexOfReal_iff]
  exact posSemidef_realPartGram3 𝕜 u v w

end GramMatrices3

/-! ### Entrywise Modulus of `3 × 3` Positive Semidefinite Matrices and Counterexamples -/

section EntrywiseAbs

/-- The real matrix obtained from a complex matrix `A` by taking the norm `‖A i j‖` of each
entry. -/
noncomputable def entrywiseNorm {m n : Type*} (A : Matrix m n ℂ) : Matrix m n ℝ :=
  Matrix.of fun i j ↦ ‖A i j‖

/-- Definitional equation for `entrywiseNorm`. -/
theorem entrywiseNorm_def {m n : Type*} (A : Matrix m n ℂ) :
    entrywiseNorm A = Matrix.of fun i j ↦ ‖A i j‖ :=
  rfl

/-- Entrywise evaluation of `entrywiseNorm`. -/
@[simp, grind =]
theorem entrywiseNorm_apply {m n : Type*} (A : Matrix m n ℂ) (i : m) (j : n) :
    entrywiseNorm A i j = ‖A i j‖ :=
  rfl

/-- The complex matrix obtained from a complex matrix `A` by replacing each entry with its complex
cast modulus `(‖A i j‖ : ℂ)`. -/
noncomputable def entrywiseAbs {m n : Type*} (A : Matrix m n ℂ) : Matrix m n ℂ :=
  Matrix.of fun i j ↦ (‖A i j‖ : ℂ)

/-- Definitional equation for `entrywiseAbs`. -/
theorem entrywiseAbs_def {m n : Type*} (A : Matrix m n ℂ) :
    entrywiseAbs A = Matrix.of fun i j ↦ (‖A i j‖ : ℂ) :=
  rfl

/-- Entrywise evaluation of `entrywiseAbs`. -/
@[simp, grind =]
theorem entrywiseAbs_apply {m n : Type*} (A : Matrix m n ℂ) (i : m) (j : n) :
    entrywiseAbs A i j = (‖A i j‖ : ℂ) :=
  rfl

private noncomputable def unitPhase {𝕜 : Type*} [RCLike 𝕜] (w : 𝕜) : 𝕜 :=
  if w = 0 then 1 else star w / (‖w‖ : 𝕜)

private lemma norm_unitPhase {𝕜 : Type*} [RCLike 𝕜] (w : 𝕜) : ‖unitPhase w‖ = 1 := by
  unfold unitPhase
  split_ifs with hw
  · simp
  · rw [norm_div, norm_star, RCLike.norm_ofReal, abs_norm, div_self (norm_ne_zero_iff.mpr hw)]

private lemma mul_unitPhase {𝕜 : Type*} [RCLike 𝕜] (w : 𝕜) : w * unitPhase w = (‖w‖ : 𝕜) := by
  unfold unitPhase
  split_ifs with hw
  · simp [hw]
  · have hnw : (‖w‖ : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw)
    rw [mul_div_assoc', RCLike.star_def, RCLike.mul_conj, sq, mul_div_cancel_right₀ _ hnw]

private lemma star_unitPhase_mul_self {𝕜 : Type*} [RCLike 𝕜] (w : 𝕜) :
    star (unitPhase w) * unitPhase w = 1 := by
  rw [mul_comm, RCLike.star_def, RCLike.mul_conj, norm_unitPhase, RCLike.ofReal_one, one_pow]

private lemma re_offDiag_unitPhase {𝕜 : Type*} [RCLike 𝕜] (a b : ℝ) (w : 𝕜) :
    RCLike.re (star (a : 𝕜) * (w * ((b : 𝕜) * unitPhase w))) = a * ‖w‖ * b := by
  have hmul : star (a : 𝕜) * (w * ((b : 𝕜) * unitPhase w)) = ((a * ‖w‖ * b : ℝ) : 𝕜) := by
    calc
      star (a : 𝕜) * (w * ((b : 𝕜) * unitPhase w)) = (a : 𝕜) * (b : 𝕜) * (w * unitPhase w) := by
        rw [RCLike.star_def, RCLike.conj_ofReal]; ring
      _ = ((a * ‖w‖ * b : ℝ) : 𝕜) := by rw [mul_unitPhase]; push_cast; ring
  rw [hmul, RCLike.ofReal_re]

private lemma re_diag_unitPhase {𝕜 : Type*} [RCLike 𝕜] {n : Type*} {B : Matrix n n 𝕜}
    (hB : B.PosSemidef) (i : n) (a : ℝ) (u : 𝕜) (hu : star u * u = 1) :
    RCLike.re (star ((a : 𝕜) * u) * (B i i * ((a : 𝕜) * u))) = a * ‖B i i‖ * a := by
  obtain ⟨r, hr, hBii⟩ := RCLike.nonneg_iff_exists_ofReal.mp (hB.diag_nonneg (i := i))
  have hmul : star ((a : 𝕜) * u) * (B i i * ((a : 𝕜) * u)) = (a ^ 2 : ℝ) * B i i := by
    calc
      star ((a : 𝕜) * u) * (B i i * ((a : 𝕜) * u)) = ((a : 𝕜) ^ 2 * (star u * u)) * B i i := by
        rw [star_mul, RCLike.star_def, RCLike.conj_ofReal, ← RCLike.star_def]; ring
      _ = (a ^ 2 : ℝ) * B i i := by rw [hu, mul_one, RCLike.ofReal_pow]
  rw [hmul, RCLike.re_ofReal_mul, ← hBii, RCLike.ofReal_re, RCLike.norm_ofReal, abs_of_nonneg hr]
  ring

private lemma re_conj_swap_entry {𝕜 : Type*} [RCLike 𝕜] {n : Type*} {B : Matrix n n 𝕜}
    (hB : B.IsHermitian) (i j : n) (u v : 𝕜) :
    RCLike.re (star v * (B j i * u)) = RCLike.re (star u * (B i j * v)) := by
  have hconj : star v * (B j i * u) = star (star u * (B i j * v)) := by
    rw [(hB.apply j i).symm]; simp only [star_mul, star_star]; ring
  rw [hconj, RCLike.star_def, RCLike.conj_re]

private lemma quadForm_entrywiseNorm_nonneg_of_mul_nonneg {𝕜 : Type*} [RCLike 𝕜]
    {B : Matrix (Fin 3) (Fin 3) 𝕜} (hB : B.PosSemidef) {y : Fin 3 → ℝ} (hy : 0 ≤ y 1 * y 2) :
    0 ≤ star y ⬝ᵥ (Matrix.of fun i j : Fin 3 ↦ ‖B i j‖) *ᵥ y := by
  let u₁ : 𝕜 := unitPhase (B 0 1)
  let u₂ : 𝕜 := unitPhase (B 0 2)
  let z : Fin 3 → 𝕜 := ![(y 0 : 𝕜), (y 1 : 𝕜) * u₁, (y 2 : 𝕜) * u₂]
  have hz : 0 ≤ RCLike.re (star z ⬝ᵥ B *ᵥ z) := hB.re_dotProduct_nonneg z
  have hsymm : ∀ i j, ‖B j i‖ = ‖B i j‖ := fun i j ↦ by rw [(hB.isHermitian.apply j i).symm]; simp
  have h01 : RCLike.re (star (z 0) * (B 0 1 * z 1)) = y 0 * ‖B 0 1‖ * y 1 :=
    re_offDiag_unitPhase (y 0) (y 1) (B 0 1)
  have h10 : RCLike.re (star (z 1) * (B 1 0 * z 0)) = y 1 * ‖B 1 0‖ * y 0 := by
    rw [re_conj_swap_entry hB.isHermitian, h01, hsymm 0 1]; ring
  have h02 : RCLike.re (star (z 0) * (B 0 2 * z 2)) = y 0 * ‖B 0 2‖ * y 2 :=
    re_offDiag_unitPhase (y 0) (y 2) (B 0 2)
  have h20 : RCLike.re (star (z 2) * (B 2 0 * z 0)) = y 2 * ‖B 2 0‖ * y 0 := by
    rw [re_conj_swap_entry hB.isHermitian, h02, hsymm 0 2]; ring
  have h00 : RCLike.re (star (z 0) * (B 0 0 * z 0)) = y 0 * ‖B 0 0‖ * y 0 := by
    simpa [z] using re_diag_unitPhase hB 0 (y 0) 1 (by simp)
  have h11 : RCLike.re (star (z 1) * (B 1 1 * z 1)) = y 1 * ‖B 1 1‖ * y 1 :=
    re_diag_unitPhase hB 1 (y 1) u₁ (star_unitPhase_mul_self _)
  have h22 : RCLike.re (star (z 2) * (B 2 2 * z 2)) = y 2 * ‖B 2 2‖ * y 2 :=
    re_diag_unitPhase hB 2 (y 2) u₂ (star_unitPhase_mul_self _)
  have h12_bound : RCLike.re (star (z 1) * (B 1 2 * z 2)) ≤ y 1 * ‖B 1 2‖ * y 2 := by
    have hmul : star (z 1) * (B 1 2 * z 2) = (y 1 * y 2 : ℝ) * (star u₁ * B 1 2 * u₂) := by
      change star ((y 1 : 𝕜) * u₁) * (B 1 2 * ((y 2 : 𝕜) * u₂)) = _
      rw [star_mul, RCLike.star_def, RCLike.conj_ofReal, ← RCLike.star_def, RCLike.ofReal_mul]; ring
    have hre : RCLike.re (star u₁ * B 1 2 * u₂) ≤ ‖B 1 2‖ :=
      (RCLike.re_le_norm _).trans_eq (by
        rw [norm_mul, norm_mul, norm_star, norm_unitPhase, norm_unitPhase, one_mul, mul_one])
    rw [hmul, RCLike.re_ofReal_mul]
    linarith [mul_le_mul_of_nonneg_left hre hy]
  have h21_bound : RCLike.re (star (z 2) * (B 2 1 * z 1)) ≤ y 2 * ‖B 2 1‖ * y 1 := by
    rw [re_conj_swap_entry hB.isHermitian, hsymm 1 2]; linarith
  have hexpand_z : RCLike.re (star z ⬝ᵥ B *ᵥ z) =
      RCLike.re (star (z 0) * (B 0 0 * z 0)) + RCLike.re (star (z 0) * (B 0 1 * z 1)) +
        RCLike.re (star (z 0) * (B 0 2 * z 2)) + RCLike.re (star (z 1) * (B 1 0 * z 0)) +
        RCLike.re (star (z 1) * (B 1 1 * z 1)) + RCLike.re (star (z 1) * (B 1 2 * z 2)) +
        RCLike.re (star (z 2) * (B 2 0 * z 0)) + RCLike.re (star (z 2) * (B 2 1 * z 1)) +
        RCLike.re (star (z 2) * (B 2 2 * z 2)) := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Pi.star_apply, mul_add, map_add]; ring
  have hexpand_y : star y ⬝ᵥ (Matrix.of fun i j : Fin 3 ↦ ‖B i j‖) *ᵥ y =
      y 0 * ‖B 0 0‖ * y 0 + y 0 * ‖B 0 1‖ * y 1 + y 0 * ‖B 0 2‖ * y 2 +
        y 1 * ‖B 1 0‖ * y 0 + y 1 * ‖B 1 1‖ * y 1 + y 1 * ‖B 1 2‖ * y 2 +
        y 2 * ‖B 2 0‖ * y 0 + y 2 * ‖B 2 1‖ * y 1 + y 2 * ‖B 2 2‖ * y 2 := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Matrix.of_apply, Pi.star_apply,
      star_trivial]
    ring
  linarith

private lemma quadForm_entrywiseNorm_swap {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix (Fin 3) (Fin 3) 𝕜} (hA : A.PosSemidef) {x : Fin 3 → ℝ} (a b : Fin 3)
    (hσ : 0 ≤ (x ∘ Equiv.swap a b) 1 * (x ∘ Equiv.swap a b) 2) :
    0 ≤ star x ⬝ᵥ (Matrix.of fun i j : Fin 3 ↦ ‖A i j‖) *ᵥ x := by
  let σ : Equiv.Perm (Fin 3) := Equiv.swap a b
  have hsub := quadForm_entrywiseNorm_nonneg_of_mul_nonneg (hA.submatrix σ) hσ
  have heq : star (x ∘ σ) ⬝ᵥ (Matrix.of fun i j : Fin 3 ↦ ‖(A.submatrix σ σ) i j‖) *ᵥ (x ∘ σ) =
      star x ⬝ᵥ (Matrix.of fun i j : Fin 3 ↦ ‖A i j‖) *ᵥ x := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Matrix.of_apply,
      Matrix.submatrix_apply, Function.comp_apply, Finset.mul_sum]
    rw [← Equiv.sum_comp σ]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Equiv.sum_comp σ]
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [σ, Equiv.swap_apply_self]
  rwa [heq] at hsub

private lemma posSemidef_entrywiseNorm_rclike_fin_three {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix (Fin 3) (Fin 3) 𝕜} (hA : A.PosSemidef) :
    (Matrix.of fun i j : Fin 3 ↦ ‖A i j‖).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · ext i j; simp [(hA.isHermitian.apply j i).symm]
  · have hpigeon : 0 ≤ x 1 * x 2 ∨ 0 ≤ x 0 * x 2 ∨ 0 ≤ x 0 * x 1 := by
      rcases le_total 0 (x 0) with h0 | h0 <;> rcases le_total 0 (x 1) with h1 | h1 <;>
        rcases le_total 0 (x 2) with h2 | h2
      · exact Or.inl (mul_nonneg h1 h2)
      · exact Or.inr (Or.inr (mul_nonneg h0 h1))
      · exact Or.inr (Or.inl (mul_nonneg h0 h2))
      · exact Or.inl (mul_nonneg_of_nonpos_of_nonpos h1 h2)
      · exact Or.inl (mul_nonneg h1 h2)
      · exact Or.inr (Or.inl (mul_nonneg_of_nonpos_of_nonpos h0 h2))
      · exact Or.inr (Or.inr (mul_nonneg_of_nonpos_of_nonpos h0 h1))
      · exact Or.inl (mul_nonneg_of_nonpos_of_nonpos h1 h2)
    rcases hpigeon with h12 | h02 | h01
    · exact quadForm_entrywiseNorm_nonneg_of_mul_nonneg hA h12
    · exact quadForm_entrywiseNorm_swap hA 0 1
        (by simpa only [Function.comp_apply, show (Equiv.swap (0 : Fin 3) 1) 1 = 0 by decide,
          show (Equiv.swap (0 : Fin 3) 1) 2 = 2 by decide] using h02)
    · exact quadForm_entrywiseNorm_swap hA 0 2
        (by simpa only [Function.comp_apply, show (Equiv.swap (0 : Fin 3) 2) 1 = 1 by decide,
          show (Equiv.swap (0 : Fin 3) 2) 2 = 0 by decide, mul_comm] using h01)

/-- If `A` is a `3 × 3` positive semidefinite complex matrix, then its real entrywise norm matrix
`entrywiseNorm A` is positive semidefinite. -/
theorem posSemidef_entrywiseNorm_fin_three {A : Matrix (Fin 3) (Fin 3) ℂ}
    (hA : A.PosSemidef) : (entrywiseNorm A).PosSemidef :=
  posSemidef_entrywiseNorm_rclike_fin_three hA

/-- If `A` is a `3 × 3` positive semidefinite complex matrix, then its complex entrywise modulus
matrix `entrywiseAbs A` is positive semidefinite. -/
theorem posSemidef_entrywiseAbs_fin_three {A : Matrix (Fin 3) (Fin 3) ℂ}
    (hA : A.PosSemidef) : (entrywiseAbs A).PosSemidef := by
  have heq : entrywiseAbs A = (entrywiseNorm A).map Complex.ofReal := by ext i j; rfl
  rw [heq, posSemidef_map_complexOfReal_iff]
  exact posSemidef_entrywiseNorm_fin_three hA

/-- The `3 × 3` symmetric matrix with `1` on the main diagonal and `-1` off the diagonal, witnessing
that positive semidefiniteness of `entrywiseAbs B` does not imply positive semidefiniteness of `B`.
-/
def remarkMatrixB : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j : Fin 3 ↦ if i = j then 1 else -1

/-- Definitional equation for `remarkMatrixB`. -/
theorem remarkMatrixB_def :
    remarkMatrixB = Matrix.of fun i j : Fin 3 ↦ if i = j then 1 else -1 :=
  rfl

/-- Entrywise evaluation of `remarkMatrixB`. -/
@[simp, grind =]
theorem remarkMatrixB_apply (i j : Fin 3) :
    remarkMatrixB i j = if i = j then 1 else -1 :=
  rfl

/-- The entrywise modulus of `remarkMatrixB` is the all-ones `3 × 3` matrix and is therefore
positive semidefinite. -/
theorem posSemidef_entrywiseAbs_remarkMatrixB : (entrywiseAbs remarkMatrixB).PosSemidef := by
  have heq : entrywiseAbs remarkMatrixB = fun _ _ : Fin 3 ↦ (1 : ℂ) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  exact heq ▸ TauCeti.posSemidef_const_one

/-- The determinant of `remarkMatrixB` equals `-4`. -/
theorem det_remarkMatrixB : remarkMatrixB.det = -4 := by
  rw [Matrix.det_fin_three]; norm_num [remarkMatrixB_apply]

/-- The matrix `remarkMatrixB` is not positive semidefinite. -/
theorem not_posSemidef_remarkMatrixB : ¬ remarkMatrixB.PosSemidef := fun hB ↦ by
  have hdet := hB.re_det_nonneg; rw [det_remarkMatrixB] at hdet; norm_num at hdet

/-- The `4 × 4` symmetric matrix `[[10, 3, -2, 1], [3, 10, 0, 9], [-2, 0, 10, 4], [1, 9, 4, 10]]`,
witnessing that entrywise modulus need not preserve positive semidefiniteness on `4 × 4` matrices.
-/
def remarkMatrixC : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j : Fin 4 ↦
    ![![10, 3, -2, 1], ![3, 10, 0, 9], ![-2, 0, 10, 4], ![1, 9, 4, 10]] i j

/-- Definitional equation for `remarkMatrixC`. -/
theorem remarkMatrixC_def :
    remarkMatrixC = Matrix.of fun i j : Fin 4 ↦
      ![![10, 3, -2, 1], ![3, 10, 0, 9], ![-2, 0, 10, 4], ![1, 9, 4, 10]] i j :=
  rfl

/-- Entrywise evaluation of `remarkMatrixC`. -/
@[simp, grind =]
theorem remarkMatrixC_apply (i j : Fin 4) :
    remarkMatrixC i j =
      ![![10, 3, -2, 1], ![3, 10, 0, 9], ![-2, 0, 10, 4], ![1, 9, 4, 10]] i j :=
  rfl

/-- The `4 × 4` matrix `remarkMatrixC` is positive semidefinite. -/
theorem posSemidef_remarkMatrixC : remarkMatrixC.PosSemidef := by
  let cReal : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of fun i j : Fin 4 ↦
      ![![10, 3, -2, 1], ![3, 10, 0, 9], ![-2, 0, 10, 4], ![1, 9, 4, 10]] i j
  have hmap : remarkMatrixC = cReal.map Complex.ofReal := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [remarkMatrixC_apply, cReal]
  rw [hmap, posSemidef_map_complexOfReal_iff]
  let v₀ : Fin 4 → ℝ := fun j ↦ ![10, 3, -2, 1] j
  let v₁ : Fin 4 → ℝ := fun j ↦ ![0, 91, 6, 87] j
  let v₂ : Fin 4 → ℝ := fun j ↦ ![0, 0, 29, 11] j
  let v₃ : Fin 4 → ℝ := fun j ↦ ![0, 0, 0, 1] j
  have heq : cReal =
      (1 / 10 : ℝ) • Matrix.of (fun i j : Fin 4 ↦ star (v₀ i) * v₀ j) +
        (1 / 910 : ℝ) • Matrix.of (fun i j : Fin 4 ↦ star (v₁ i) * v₁ j) +
        (30 / 2639 : ℝ) • Matrix.of (fun i j : Fin 4 ↦ star (v₂ i) * v₂ j) +
        (6 / 29 : ℝ) • Matrix.of (fun i j : Fin 4 ↦ star (v₃ i) * v₃ j) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [cReal, v₀, v₁, v₂, v₃, Matrix.add_apply, Matrix.smul_apply,
        Matrix.of_apply, smul_eq_mul, star_trivial] <;>
      norm_num
  rw [heq]
  exact (((TauCeti.posSemidef_rankOne v₀).smul (by positivity)).add
    ((TauCeti.posSemidef_rankOne v₁).smul (by positivity))).add
    ((TauCeti.posSemidef_rankOne v₂).smul (by positivity)) |>.add
    ((TauCeti.posSemidef_rankOne v₃).smul (by positivity))

/-- The entrywise modulus of `remarkMatrixC` has determinant `-364`. -/
theorem det_entrywiseAbs_remarkMatrixC : (entrywiseAbs remarkMatrixC).det = -364 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Fin.isValue, entrywiseAbs_apply, remarkMatrixC_apply, Matrix.submatrix_apply,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Matrix.det_fin_three]
  norm_num [Fin.succAbove]

/-- The entrywise modulus of `remarkMatrixC` is not positive semidefinite. -/
theorem not_posSemidef_entrywiseAbs_remarkMatrixC : ¬ (entrywiseAbs remarkMatrixC).PosSemidef :=
  fun hC ↦ by
    have hdet := hC.re_det_nonneg; rw [det_entrywiseAbs_remarkMatrixC] at hdet; norm_num at hdet

/-- The `3 × 3` complex matrix of inner-product moduli `(‖star u_i ⬝ᵥ u_j‖ : ℂ)` for three complex
column vectors `u, v, w : n → ℂ`. -/
noncomputable def modulusGram3Vec {n : Type*} [Fintype n]
    (u v w : n → ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j : Fin 3 ↦ (‖star (![u, v, w] i) ⬝ᵥ ![u, v, w] j‖ : ℂ)

/-- Definitional equation for `modulusGram3Vec`. -/
theorem modulusGram3Vec_def {n : Type*} [Fintype n] (u v w : n → ℂ) :
    modulusGram3Vec u v w =
      Matrix.of fun i j : Fin 3 ↦ (‖star (![u, v, w] i) ⬝ᵥ ![u, v, w] j‖ : ℂ) :=
  rfl

/-- Entrywise evaluation of `modulusGram3Vec`. -/
@[simp, grind =]
theorem modulusGram3Vec_apply {n : Type*} [Fintype n] (u v w : n → ℂ) (i j : Fin 3) :
    modulusGram3Vec u v w i j = (‖star (![u, v, w] i) ⬝ᵥ ![u, v, w] j‖ : ℂ) :=
  rfl

/-- For any three complex column vectors `u, v, w : n → ℂ` over a finite index type `n`, the `3 × 3`
matrix of moduli `modulusGram3Vec u v w` is positive semidefinite. -/
theorem posSemidef_modulusGram3Vec {n : Type*} [Fintype n]
    (u v w : n → ℂ) : (modulusGram3Vec u v w).PosSemidef := by
  let G : Matrix (Fin 3) (Fin 3) ℂ :=
    Matrix.of fun i j : Fin 3 ↦ star (![u, v, w] i) ⬝ᵥ ![u, v, w] j
  have hG_eq : G = ∑ k : n, Matrix.of fun i j : Fin 3 ↦ star (![u, v, w] i k) * ![u, v, w] j k := by
    ext i j; simp [G, dotProduct, Matrix.sum_apply]
  have hG : G.PosSemidef := hG_eq ▸ Matrix.posSemidef_sum Finset.univ fun k _ ↦
    TauCeti.posSemidef_rankOne fun i : Fin 3 ↦ ![u, v, w] i k
  exact posSemidef_entrywiseAbs_fin_three hG

/-- The real `3 × 3` Gram matrix of inner-product norms `‖⟪u_i, u_j⟫_𝕜‖` for three vectors `u, v, w`
in an inner product space over `𝕜`. -/
noncomputable def modulusGram3 (𝕜 : Type*) {V : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    (u v w : V) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j : Fin 3 ↦ ‖⟪![u, v, w] i, ![u, v, w] j⟫_𝕜‖

/-- Definitional equation for `modulusGram3`. -/
theorem modulusGram3_def (𝕜 : Type*) {V : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup V] [InnerProductSpace 𝕜 V] (u v w : V) :
    modulusGram3 𝕜 u v w = Matrix.of fun i j : Fin 3 ↦ ‖⟪![u, v, w] i, ![u, v, w] j⟫_𝕜‖ :=
  rfl

/-- Entrywise evaluation of `modulusGram3`. -/
@[simp, grind =]
theorem modulusGram3_apply (𝕜 : Type*) {V : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup V] [InnerProductSpace 𝕜 V] (u v w : V) (i j : Fin 3) :
    modulusGram3 𝕜 u v w i j = ‖⟪![u, v, w] i, ![u, v, w] j⟫_𝕜‖ :=
  rfl

/-- For any three vectors `u, v, w` in an inner product space over `𝕜`, the real `3 × 3` matrix of
inner-product moduli `modulusGram3 𝕜 u v w` is positive semidefinite. -/
theorem posSemidef_modulusGram3 (𝕜 : Type*) {V : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup V] [InnerProductSpace 𝕜 V] (u v w : V) :
    (modulusGram3 𝕜 u v w).PosSemidef :=
  posSemidef_entrywiseNorm_rclike_fin_three (Matrix.posSemidef_gram 𝕜 ![u, v, w])

/-- The complex `3 × 3` Gram matrix of inner-product norms `(‖⟪u_i, u_j⟫_𝕜‖ : ℂ)` for three vectors
`u, v, w` in an inner product space over `𝕜`. -/
noncomputable def modulusGram3Complex (𝕜 : Type*) {V : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    (u v w : V) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j : Fin 3 ↦ (‖⟪![u, v, w] i, ![u, v, w] j⟫_𝕜‖ : ℂ)

/-- Definitional equation for `modulusGram3Complex`. -/
theorem modulusGram3Complex_def (𝕜 : Type*) {V : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup V] [InnerProductSpace 𝕜 V] (u v w : V) :
    modulusGram3Complex 𝕜 u v w =
      Matrix.of fun i j : Fin 3 ↦ (‖⟪![u, v, w] i, ![u, v, w] j⟫_𝕜‖ : ℂ) :=
  rfl

/-- Entrywise evaluation of `modulusGram3Complex`. -/
@[simp, grind =]
theorem modulusGram3Complex_apply (𝕜 : Type*) {V : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup V] [InnerProductSpace 𝕜 V] (u v w : V) (i j : Fin 3) :
    modulusGram3Complex 𝕜 u v w i j = (‖⟪![u, v, w] i, ![u, v, w] j⟫_𝕜‖ : ℂ) :=
  rfl

/-- Viewing `modulusGram3 𝕜 u v w` as a `3 × 3` complex matrix preserves positive
semidefiniteness. -/
theorem posSemidef_modulusGram3Complex (𝕜 : Type*) {V : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup V] [InnerProductSpace 𝕜 V] (u v w : V) :
    (modulusGram3Complex 𝕜 u v w).PosSemidef := by
  have heq : modulusGram3Complex 𝕜 u v w = (modulusGram3 𝕜 u v w).map Complex.ofReal := by
    ext i j; rfl
  rw [heq, posSemidef_map_complexOfReal_iff]
  exact posSemidef_modulusGram3 𝕜 u v w

end EntrywiseAbs

/-! ### Signed `3 × 3` Triangle Gram Matrix and Sharp Positivity Criterion -/

section SignedTriangleGram

/-- The signed `3 × 3` Gram matrix `[[⟪u, u⟫, ⟪u, v⟫, -⟪u, w⟫], [⟪v, u⟫, ⟪v, v⟫, ⟪v, w⟫],
[-⟪w, u⟫, ⟪w, v⟫, ⟪w, w⟫]]` associated with three vectors `u, v, w` in a real inner product space.
-/
noncomputable def signedTriangleGram {V : Type*} [SeminormedAddCommGroup V] [InnerProductSpace ℝ V]
    (u v w : V) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j : Fin 3 ↦
    if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then -⟪![u, v, w] i, ![u, v, w] j⟫_ℝ
    else ⟪![u, v, w] i, ![u, v, w] j⟫_ℝ

/-- Definitional equation for `signedTriangleGram`. -/
theorem signedTriangleGram_def {V : Type*} [SeminormedAddCommGroup V] [InnerProductSpace ℝ V]
    (u v w : V) :
    signedTriangleGram u v w = Matrix.of fun i j : Fin 3 ↦
      if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then -⟪![u, v, w] i, ![u, v, w] j⟫_ℝ
      else ⟪![u, v, w] i, ![u, v, w] j⟫_ℝ :=
  rfl

/-- Entrywise evaluation of `signedTriangleGram`. -/
@[simp, grind =]
theorem signedTriangleGram_apply {V : Type*} [SeminormedAddCommGroup V] [InnerProductSpace ℝ V]
    (u v w : V) (i j : Fin 3) :
    signedTriangleGram u v w i j =
      if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then -⟪![u, v, w] i, ![u, v, w] j⟫_ℝ
      else ⟪![u, v, w] i, ![u, v, w] j⟫_ℝ :=
  rfl

private lemma isHermitian_signedTriangleGram {V : Type*} [SeminormedAddCommGroup V]
    [InnerProductSpace ℝ V] (u v w : V) : (signedTriangleGram u v w).IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [signedTriangleGram_apply, real_inner_comm]

/-- When `u + w = v` in a real inner product space, the quadratic form of `signedTriangleGram u v w`
decomposes into the weighted three-square identity
`⟪u, v⟫_ℝ * (x 0 + x 1) ^ 2 + ⟪w, v⟫_ℝ * (x 1 + x 2) ^ 2 + (-⟪u, w⟫_ℝ) * (x 0 + x 2) ^ 2`. -/
theorem dotProduct_signedTriangleGram_mulVec_of_add_eq {V : Type*} [SeminormedAddCommGroup V]
    [InnerProductSpace ℝ V] {u v w : V} (h : u + w = v) (x : Fin 3 → ℝ) :
    x ⬝ᵥ (signedTriangleGram u v w).mulVec x =
      ⟪u, v⟫_ℝ * (x 0 + x 1) ^ 2 + ⟪w, v⟫_ℝ * (x 1 + x 2) ^ 2 +
        (-⟪u, w⟫_ℝ) * (x 0 + x 2) ^ 2 := by
  subst h
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Fin.isValue, signedTriangleGram_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  simp only [Fin.reduceEq, and_self, and_false, false_and, or_self, or_false, false_or, ↓reduceIte,
    inner_add_left, inner_add_right, real_inner_comm w u]
  ring

/-- When `u + w = v` in a real inner product space, the determinant of `signedTriangleGram u v w`
equals `-4 * ⟪u, w⟫_ℝ * ⟪u, v⟫_ℝ * ⟪w, v⟫_ℝ`. -/
theorem det_signedTriangleGram_of_add_eq {V : Type*} [SeminormedAddCommGroup V]
    [InnerProductSpace ℝ V] {u v w : V} (h : u + w = v) :
    (signedTriangleGram u v w).det = -4 * ⟪u, w⟫_ℝ * ⟪u, v⟫_ℝ * ⟪w, v⟫_ℝ := by
  subst h
  rw [Matrix.det_fin_three]
  simp only [Fin.isValue, signedTriangleGram_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Fin.reduceEq, and_self, and_false, false_and, or_self, or_false, false_or,
    ↓reduceIte, inner_add_left, inner_add_right, real_inner_comm w u]
  ring

/-- For vectors `u, v, w` in a real inner product space satisfying `u + w = v`, the signed `3 × 3`
Gram matrix `signedTriangleGram u v w` is positive semidefinite if and only if
`⟪u, w⟫_ℝ ≤ 0 ∧ 0 ≤ ⟪u, v⟫_ℝ ∧ 0 ≤ ⟪w, v⟫_ℝ`. -/
theorem posSemidef_signedTriangleGram_iff {V : Type*} [SeminormedAddCommGroup V]
    [InnerProductSpace ℝ V] {u v w : V} (h : u + w = v) :
    (signedTriangleGram u v w).PosSemidef ↔
      ⟪u, w⟫_ℝ ≤ 0 ∧ 0 ≤ ⟪u, v⟫_ℝ ∧ 0 ≤ ⟪w, v⟫_ℝ := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨_, hQ⟩ ↦ ?_,
    fun ⟨huw, huv, hwv⟩ ↦ ⟨isHermitian_signedTriangleGram u v w, fun x ↦ ?_⟩⟩
  · have h₁ := hQ ![1, 1, -1]; have h₂ := hQ ![-1, 1, 1]; have h₃ := hQ ![1, -1, 1]
    rw [star_trivial, dotProduct_signedTriangleGram_mulVec_of_add_eq h] at h₁ h₂ h₃
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h₁ h₂ h₃
    exact ⟨by linarith, by linarith, by linarith⟩
  · rw [star_trivial, dotProduct_signedTriangleGram_mulVec_of_add_eq h]
    nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 1 + x 2), sq_nonneg (x 0 + x 2)]

/-- Coordinate specialization of `signedTriangleGram` to standard dot products on `Fin n → ℝ`. -/
def signedTriangleGramFin {n : ℕ} (u v w : Fin n → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j : Fin 3 ↦
    if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then -(![u, v, w] i ⬝ᵥ ![u, v, w] j)
    else ![u, v, w] i ⬝ᵥ ![u, v, w] j

/-- Definitional equation for `signedTriangleGramFin`. -/
theorem signedTriangleGramFin_def {n : ℕ} (u v w : Fin n → ℝ) :
    signedTriangleGramFin u v w = Matrix.of fun i j : Fin 3 ↦
      if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then -(![u, v, w] i ⬝ᵥ ![u, v, w] j)
      else ![u, v, w] i ⬝ᵥ ![u, v, w] j :=
  rfl

/-- Entrywise evaluation of `signedTriangleGramFin`. -/
@[simp, grind =]
theorem signedTriangleGramFin_apply {n : ℕ} (u v w : Fin n → ℝ) (i j : Fin 3) :
    signedTriangleGramFin u v w i j =
      if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then -(![u, v, w] i ⬝ᵥ ![u, v, w] j)
      else ![u, v, w] i ⬝ᵥ ![u, v, w] j :=
  rfl

/-- For coordinate vectors `u, v, w : Fin n → ℝ` satisfying `u + w = v`, the signed `3 × 3` Gram
matrix `signedTriangleGramFin u v w` is positive semidefinite if and only if
`u ⬝ᵥ w ≤ 0 ∧ 0 ≤ u ⬝ᵥ v ∧ 0 ≤ w ⬝ᵥ v`. -/
theorem posSemidef_signedTriangleGramFin_iff {n : ℕ} {u v w : Fin n → ℝ} (h : u + w = v) :
    (signedTriangleGramFin u v w).PosSemidef ↔
      u ⬝ᵥ w ≤ 0 ∧ 0 ≤ u ⬝ᵥ v ∧ 0 ≤ w ⬝ᵥ v := by
  let uL : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 u
  let vL : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
  let wL : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 w
  have hLP : uL + wL = vL := by ext k; exact congr_fun h k
  have hinner : ∀ a b : Fin n → ℝ, ⟪WithLp.toLp 2 a, WithLp.toLp 2 b⟫_ℝ = a ⬝ᵥ b := fun a b ↦ by
    simp [PiLp.inner_apply, dotProduct, mul_comm]
  have hmat : signedTriangleGramFin u v w = signedTriangleGram uL vL wL := by
    ext i j
    have hvec : ∀ t : Fin 3, ![uL, vL, wL] t = WithLp.toLp 2 (![u, v, w] t) := fun t ↦ by
      fin_cases t <;> rfl
    rw [signedTriangleGramFin_apply, signedTriangleGram_apply, hvec i, hvec j, hinner]
  rw [hmat, posSemidef_signedTriangleGram_iff hLP, hinner, hinner, hinner]

/-- Concrete non-collinear planar counterexample on `EuclideanSpace ℝ (Fin 2)`: the vectors
`u = !₂[1, 0]`, `w = !₂[1, 1]`, and `v = !₂[2, 1]` are linearly independent (`u, w`), satisfy
`u + w = v`, and yield `(signedTriangleGram u v w).det = -24` and
`¬ (signedTriangleGram u v w).PosSemidef`. -/
theorem prop43_counterexample_fin_two :
    let u : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    let w : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
    let v : EuclideanSpace ℝ (Fin 2) := !₂[2, 1]
    u + w = v ∧ LinearIndependent ℝ ![u, w] ∧
      (signedTriangleGram u v w).det = -24 ∧
      ¬ (signedTriangleGram u v w).PosSemidef := by
  intro u w v
  have hadd : u + w = v := by
    ext i
    fin_cases i <;> norm_num [u, w, v]
  have hli : LinearIndependent ℝ ![u, w] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h0 := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hc
    have h1 := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hc
    simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, u, w] at h0 h1
    fin_cases i
    · change c 0 = 0
      linarith
    · change c 1 = 0
      linarith
  have hdet : (signedTriangleGram u v w).det = -24 := by
    rw [det_signedTriangleGram_of_add_eq hadd]
    simp only [PiLp.inner_apply, Fin.sum_univ_two, Fin.isValue, RCLike.inner_apply, conj_trivial,
      u, v, w]
    norm_num
  have hnot : ¬ (signedTriangleGram u v w).PosSemidef := by
    intro hpsd
    have hd := hpsd.det_nonneg
    linarith
  exact ⟨hadd, hli, hdet, hnot⟩

end SignedTriangleGram

/-! ### Dragomir's Inequality and Equivalence of Unit-Vector Inequalities -/

section Dragomir

private lemma inner_mul_inner_rev {𝕜 V : Type*} [RCLike 𝕜] [SeminormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] (x y : V) :
    ⟪x, y⟫_𝕜 * ⟪y, x⟫_𝕜 = (‖⟪x, y⟫_𝕜‖ : 𝕜) ^ 2 := by
  rw [← inner_conj_symm y x, RCLike.mul_conj]

private lemma norm_sq_orthResidual_scaled (𝕜 : Type*) {V : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup V] [InnerProductSpace 𝕜 V] (x w : V) :
    ‖⟪w, w⟫_𝕜 • x - ⟪w, x⟫_𝕜 • w‖ ^ 2 = ‖w‖ ^ 2 * (‖w‖ ^ 2 * ‖x‖ ^ 2 - ‖⟪w, x⟫_𝕜‖ ^ 2) := by
  let c : 𝕜 := ⟪w, w⟫_𝕜
  have hc_eq : c = (‖w‖ : 𝕜) ^ 2 := inner_self_eq_norm_sq_to_K w
  have hc_star : star c = c := by rw [hc_eq, RCLike.star_def, map_pow, RCLike.conj_ofReal]
  let x₁ : V := c • x - ⟪w, x⟫_𝕜 • w
  have hwx₁ : ⟪w, x₁⟫_𝕜 = 0 := by simp only [x₁, c, inner_sub_right, inner_smul_right]; ring
  have hinner : ⟪x₁, x₁⟫_𝕜 = c * (c * ⟪x, x⟫_𝕜 - ⟪w, x⟫_𝕜 * ⟪x, w⟫_𝕜) := by
    calc
      ⟪x₁, x₁⟫_𝕜 = star c * ⟪x, x₁⟫_𝕜 - star ⟪w, x⟫_𝕜 * ⟪w, x₁⟫_𝕜 := by
        simp only [x₁, inner_sub_left, inner_smul_left, RCLike.star_def]
      _ = c * (c * ⟪x, x⟫_𝕜 - ⟪w, x⟫_𝕜 * ⟪x, w⟫_𝕜) := by
        rw [hc_star, hwx₁, mul_zero, sub_zero]; simp only [x₁, inner_sub_right, inner_smul_right]
  change ‖x₁‖ ^ 2 = _
  rw [norm_sq_eq_re_inner (𝕜 := 𝕜), hinner, hc_eq, inner_self_eq_norm_sq_to_K x,
    inner_mul_inner_rev w x]
  simp only [← RCLike.ofReal_pow, ← RCLike.ofReal_sub, ← RCLike.ofReal_mul, RCLike.ofReal_re]

private lemma norm_sq_orthResidual_unit (𝕜 : Type*) {V : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup V] [InnerProductSpace 𝕜 V] {x w : V} (hx : ‖x‖ = 1) (hw : ‖w‖ = 1) :
    ‖x - ⟪w, x⟫_𝕜 • w‖ ^ 2 = 1 - ‖⟪w, x⟫_𝕜‖ ^ 2 := by
  have h := norm_sq_orthResidual_scaled 𝕜 x w
  have hww : ⟪w, w⟫_𝕜 = 1 := by rw [inner_self_eq_norm_sq_to_K, hw]; simp
  rw [hww, one_smul, hx, hw] at h
  linarith

/-- **Dragomir's inequality.** For any three vectors `u, v, w` in an inner product space over a real
or complex scalar field `𝕜`,
`‖⟪u, w⟫_𝕜 * ⟪w, v⟫_𝕜 - ⟪u, v⟫_𝕜 * ⟪w, w⟫_𝕜‖ ^ 2 ≤
  (‖u‖ ^ 2 * ‖w‖ ^ 2 - ‖⟪u, w⟫_𝕜‖ ^ 2) * (‖w‖ ^ 2 * ‖v‖ ^ 2 - ‖⟪w, v⟫_𝕜‖ ^ 2)`. -/
theorem dragomir_ineq {𝕜 V : Type*} [RCLike 𝕜] [SeminormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] (u v w : V) :
    ‖⟪u, w⟫_𝕜 * ⟪w, v⟫_𝕜 - ⟪u, v⟫_𝕜 * ⟪w, w⟫_𝕜‖ ^ 2 ≤
      (‖u‖ ^ 2 * ‖w‖ ^ 2 - ‖⟪u, w⟫_𝕜‖ ^ 2) * (‖w‖ ^ 2 * ‖v‖ ^ 2 - ‖⟪w, v⟫_𝕜‖ ^ 2) := by
  by_cases hw0 : ‖w‖ = 0
  · have huw : ⟪u, w⟫_𝕜 = 0 := norm_eq_zero.mp <| le_antisymm
      ((norm_inner_le_norm u w).trans_eq (by rw [hw0, mul_zero])) (norm_nonneg _)
    simp [hw0, huw]
  · have hw_pos : 0 < ‖w‖ ^ 4 := by positivity
    let c : 𝕜 := ⟪w, w⟫_𝕜
    have hc_eq : c = (‖w‖ : 𝕜) ^ 2 := inner_self_eq_norm_sq_to_K w
    have hc_star : star c = c := by rw [hc_eq, RCLike.star_def, map_pow, RCLike.conj_ofReal]
    have hc_norm : ‖c‖ = ‖w‖ ^ 2 := by rw [hc_eq, norm_pow, RCLike.norm_ofReal, abs_norm]
    let u₁ : V := c • u - ⟪w, u⟫_𝕜 • w
    let v₁ : V := c • v - ⟪w, v⟫_𝕜 • w
    have hwv₁ : ⟪w, v₁⟫_𝕜 = 0 := by simp only [v₁, c, inner_sub_right, inner_smul_right]; ring
    have hu₁v₁ : ⟪u₁, v₁⟫_𝕜 = -c * (⟪u, w⟫_𝕜 * ⟪w, v⟫_𝕜 - ⟪u, v⟫_𝕜 * ⟪w, w⟫_𝕜) := by
      calc
        ⟪u₁, v₁⟫_𝕜 = star c * ⟪u, v₁⟫_𝕜 - star ⟪w, u⟫_𝕜 * ⟪w, v₁⟫_𝕜 := by
          simp only [u₁, inner_sub_left, inner_smul_left, RCLike.star_def]
        _ = c * (c * ⟪u, v⟫_𝕜 - ⟪w, v⟫_𝕜 * ⟪u, w⟫_𝕜) := by
          rw [hc_star, hwv₁, mul_zero, sub_zero]; simp only [v₁, inner_sub_right, inner_smul_right]
        _ = -c * (⟪u, w⟫_𝕜 * ⟪w, v⟫_𝕜 - ⟪u, v⟫_𝕜 * ⟪w, w⟫_𝕜) := by simp only [c]; ring
    have hu₁_sq : ‖u₁‖ ^ 2 = ‖w‖ ^ 2 * (‖u‖ ^ 2 * ‖w‖ ^ 2 - ‖⟪u, w⟫_𝕜‖ ^ 2) := by
      have h := norm_sq_orthResidual_scaled 𝕜 u w
      rw [norm_inner_symm w u, mul_comm (‖w‖ ^ 2) (‖u‖ ^ 2)] at h
      exact h
    have hv₁_sq : ‖v₁‖ ^ 2 = ‖w‖ ^ 2 * (‖w‖ ^ 2 * ‖v‖ ^ 2 - ‖⟪w, v⟫_𝕜‖ ^ 2) :=
      norm_sq_orthResidual_scaled 𝕜 v w
    have hcs : ‖⟪u₁, v₁⟫_𝕜‖ ^ 2 ≤ ‖u₁‖ ^ 2 * ‖v₁‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm u₁ v₁) 2).trans_eq (mul_pow _ _ 2)
    have hlhs : ‖⟪u₁, v₁⟫_𝕜‖ ^ 2 =
        ‖w‖ ^ 4 * ‖⟪u, w⟫_𝕜 * ⟪w, v⟫_𝕜 - ⟪u, v⟫_𝕜 * ⟪w, w⟫_𝕜‖ ^ 2 := by
      rw [hu₁v₁, norm_mul, norm_neg, hc_norm]; ring
    rw [hlhs, hu₁_sq, hv₁_sq] at hcs
    exact le_of_mul_le_mul_left (by linarith) hw_pos

/-- For unit vectors `u, v, w` in an inner product space over `𝕜`,
`‖⟪u, v⟫_𝕜‖ ^ 2 + ‖⟪v, w⟫_𝕜‖ ^ 2 + ‖⟪w, u⟫_𝕜‖ ^ 2 ≤
  1 + 2 * ‖⟪u, v⟫_𝕜‖ * ‖⟪v, w⟫_𝕜‖ * ‖⟪w, u⟫_𝕜‖`. -/
theorem unit_modulus_ineq {𝕜 V : Type*} [RCLike 𝕜] [SeminormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] {u v w : V} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    ‖⟪u, v⟫_𝕜‖ ^ 2 + ‖⟪v, w⟫_𝕜‖ ^ 2 + ‖⟪w, u⟫_𝕜‖ ^ 2 ≤
      1 + 2 * ‖⟪u, v⟫_𝕜‖ * ‖⟪v, w⟫_𝕜‖ * ‖⟪w, u⟫_𝕜‖ := by
  have hdet := (posSemidef_modulusGram3 𝕜 u v w).det_nonneg
  rw [Matrix.det_fin_three] at hdet
  simp only [Fin.isValue, modulusGram3_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at hdet
  have huu : ‖⟪u, u⟫_𝕜‖ = 1 := by rw [inner_self_eq_norm_sq_to_K, hu]; norm_num
  have hvv : ‖⟪v, v⟫_𝕜‖ = 1 := by rw [inner_self_eq_norm_sq_to_K, hv]; norm_num
  have hww : ‖⟪w, w⟫_𝕜‖ = 1 := by rw [inner_self_eq_norm_sq_to_K, hw]; norm_num
  rw [huu, hvv, hww, norm_inner_symm v u, norm_inner_symm u w, norm_inner_symm w v] at hdet
  nlinarith

/-- **Zhang's unit-vector inequality.** For unit vectors `u, v, w` in an inner product space over
`𝕜`,
`‖⟪u, v⟫_𝕜‖ ^ 2 + ‖⟪v, w⟫_𝕜‖ ^ 2 + ‖⟪w, u⟫_𝕜‖ ^ 2 ≤
  1 + 2 * RCLike.re (⟪u, v⟫_𝕜 * ⟪v, w⟫_𝕜 * ⟪w, u⟫_𝕜)`. -/
theorem zhang_unit_ineq {𝕜 V : Type*} [RCLike 𝕜] [SeminormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] {u v w : V} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    ‖⟪u, v⟫_𝕜‖ ^ 2 + ‖⟪v, w⟫_𝕜‖ ^ 2 + ‖⟪w, u⟫_𝕜‖ ^ 2 ≤
      1 + 2 * RCLike.re (⟪u, v⟫_𝕜 * ⟪v, w⟫_𝕜 * ⟪w, u⟫_𝕜) := by
  have hdet := (Matrix.posSemidef_gram 𝕜 ![u, v, w]).re_det_nonneg
  rw [Matrix.det_fin_three] at hdet
  simp only [Fin.isValue, Matrix.gram_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at hdet
  have huu : ⟪u, u⟫_𝕜 = 1 := by rw [inner_self_eq_norm_sq_to_K, hu]; simp
  have hvv : ⟪v, v⟫_𝕜 = 1 := by rw [inner_self_eq_norm_sq_to_K, hv]; simp
  have hww : ⟪w, w⟫_𝕜 = 1 := by rw [inner_self_eq_norm_sq_to_K, hw]; simp
  have hcycle : ⟪u, w⟫_𝕜 * ⟪v, u⟫_𝕜 * ⟪w, v⟫_𝕜 =
      (starRingEnd 𝕜) (⟪u, v⟫_𝕜 * ⟪v, w⟫_𝕜 * ⟪w, u⟫_𝕜) := by
    rw [← inner_conj_symm u w, ← inner_conj_symm v u, ← inner_conj_symm w v]
    simp only [map_mul]; ring
  rw [huu, hvv, hww] at hdet
  have halg : 1 * 1 * 1 - 1 * ⟪v, w⟫_𝕜 * ⟪w, v⟫_𝕜 - ⟪u, v⟫_𝕜 * ⟪v, u⟫_𝕜 * 1 +
      ⟪u, v⟫_𝕜 * ⟪v, w⟫_𝕜 * ⟪w, u⟫_𝕜 + ⟪u, w⟫_𝕜 * ⟪v, u⟫_𝕜 * ⟪w, v⟫_𝕜 -
      ⟪u, w⟫_𝕜 * 1 * ⟪w, u⟫_𝕜 =
      1 + (⟪u, v⟫_𝕜 * ⟪v, w⟫_𝕜 * ⟪w, u⟫_𝕜 + ⟪u, w⟫_𝕜 * ⟪v, u⟫_𝕜 * ⟪w, v⟫_𝕜) -
        (⟪u, v⟫_𝕜 * ⟪v, u⟫_𝕜 + ⟪v, w⟫_𝕜 * ⟪w, v⟫_𝕜 + ⟪u, w⟫_𝕜 * ⟪w, u⟫_𝕜) := by ring
  rw [halg, hcycle, inner_mul_inner_rev u v, inner_mul_inner_rev v w, inner_mul_inner_rev u w,
    norm_inner_symm u w] at hdet
  simp only [← RCLike.ofReal_pow, map_sub, map_add, RCLike.one_re, RCLike.conj_re,
    RCLike.ofReal_re] at hdet
  linarith

/-- Pointwise deduction of the unit-vector modulus inequality from Zhang's real-part inequality. -/
theorem unit_modulus_ineq_of_zhang_unit_ineq {𝕜 V : Type*} [RCLike 𝕜] [SeminormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] {u v w : V}
    (hzhang : ‖⟪u, v⟫_𝕜‖ ^ 2 + ‖⟪v, w⟫_𝕜‖ ^ 2 + ‖⟪w, u⟫_𝕜‖ ^ 2 ≤
      1 + 2 * RCLike.re (⟪u, v⟫_𝕜 * ⟪v, w⟫_𝕜 * ⟪w, u⟫_𝕜)) :
    ‖⟪u, v⟫_𝕜‖ ^ 2 + ‖⟪v, w⟫_𝕜‖ ^ 2 + ‖⟪w, u⟫_𝕜‖ ^ 2 ≤
      1 + 2 * ‖⟪u, v⟫_𝕜‖ * ‖⟪v, w⟫_𝕜‖ * ‖⟪w, u⟫_𝕜‖ := by
  have hre : RCLike.re (⟪u, v⟫_𝕜 * ⟪v, w⟫_𝕜 * ⟪w, u⟫_𝕜) ≤
      ‖⟪u, v⟫_𝕜‖ * ‖⟪v, w⟫_𝕜‖ * ‖⟪w, u⟫_𝕜‖ :=
    (RCLike.re_le_norm _).trans_eq (by rw [norm_mul, norm_mul])
  linarith

/-- Converse implication of the unit-vector equivalence: assuming the unit-vector modulus inequality
holds for all triples of unit vectors in `V`, Zhang's real-part inequality holds for every triple of
unit vectors `u, v, w` in `V`. -/
theorem zhang_unit_ineq_of_forall_unit_modulus_ineq {𝕜 V : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    (h9 : ∀ x y z : V, ‖x‖ = 1 → ‖y‖ = 1 → ‖z‖ = 1 →
      ‖⟪x, y⟫_𝕜‖ ^ 2 + ‖⟪y, z⟫_𝕜‖ ^ 2 + ‖⟪z, x⟫_𝕜‖ ^ 2 ≤
        1 + 2 * ‖⟪x, y⟫_𝕜‖ * ‖⟪y, z⟫_𝕜‖ * ‖⟪z, x⟫_𝕜‖)
    {u v w : V} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    ‖⟪u, v⟫_𝕜‖ ^ 2 + ‖⟪v, w⟫_𝕜‖ ^ 2 + ‖⟪w, u⟫_𝕜‖ ^ 2 ≤
      1 + 2 * RCLike.re (⟪u, v⟫_𝕜 * ⟪v, w⟫_𝕜 * ⟪w, u⟫_𝕜) := by
  let u' : V := u - ⟪w, u⟫_𝕜 • w
  let v' : V := v - ⟪w, v⟫_𝕜 • w
  have hww : ⟪w, w⟫_𝕜 = 1 := by rw [inner_self_eq_norm_sq_to_K, hw]; simp
  have hwu' : ⟪w, u'⟫_𝕜 = 0 := by
    simp only [u', inner_sub_right, inner_smul_right, hww, mul_one, sub_self]
  have hwv' : ⟪w, v'⟫_𝕜 = 0 := by
    simp only [v', inner_sub_right, inner_smul_right, hww, mul_one, sub_self]
  have hu'_sq : ‖u'‖ ^ 2 = 1 - ‖⟪w, u⟫_𝕜‖ ^ 2 := norm_sq_orthResidual_unit 𝕜 hu hw
  have hv'_sq : ‖v'‖ ^ 2 = 1 - ‖⟪v, w⟫_𝕜‖ ^ 2 := by
    rw [norm_inner_symm v w]; exact norm_sq_orthResidual_unit 𝕜 hv hw
  have hu'v'_eq : ⟪u', v'⟫_𝕜 = ⟪u, v⟫_𝕜 - ⟪u, w⟫_𝕜 * ⟪w, v⟫_𝕜 := by
    calc
      ⟪u', v'⟫_𝕜 = ⟪u, v'⟫_𝕜 - (starRingEnd 𝕜) ⟪w, u⟫_𝕜 * ⟪w, v'⟫_𝕜 := by
        simp only [u', inner_sub_left, inner_smul_left]
      _ = ⟪u, v⟫_𝕜 - ⟪u, w⟫_𝕜 * ⟪w, v⟫_𝕜 := by
        rw [hwv', mul_zero, sub_zero]; simp only [v', inner_sub_right, inner_smul_right]; ring
  have hkey : ‖⟪u', v'⟫_𝕜‖ ^ 2 ≤ ‖u'‖ ^ 2 * ‖v'‖ ^ 2 := by
    by_cases hu0 : ‖u'‖ = 0
    · have hz : ⟪u', v'⟫_𝕜 = 0 := norm_eq_zero.mp <| le_antisymm
        ((norm_inner_le_norm u' v').trans_eq (by rw [hu0, zero_mul])) (norm_nonneg _)
      simp [hu0, hz]
    · by_cases hv0 : ‖v'‖ = 0
      · have hz : ⟪u', v'⟫_𝕜 = 0 := norm_eq_zero.mp <| le_antisymm
          ((norm_inner_le_norm u' v').trans_eq (by rw [hv0, mul_zero])) (norm_nonneg _)
        simp [hv0, hz]
      · let x : V := ((‖u'‖ : 𝕜)⁻¹) • u'
        let y : V := ((‖v'‖ : 𝕜)⁻¹) • v'
        have hx : ‖x‖ = 1 := by
          rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_norm, inv_mul_cancel₀ hu0]
        have hy : ‖y‖ = 1 := by
          rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_norm, inv_mul_cancel₀ hv0]
        have hwx : ⟪w, x⟫_𝕜 = 0 := by rw [inner_smul_right, hwu', mul_zero]
        have hyw : ⟪y, w⟫_𝕜 = 0 := by
          rw [← inner_conj_symm y w, inner_smul_right, hwv', mul_zero, map_zero]
        have hxy_bound := h9 x y w hx hy hw
        rw [hyw, hwx, norm_zero] at hxy_bound
        have hxy_le_one : ‖⟪x, y⟫_𝕜‖ ^ 2 ≤ 1 := by linarith
        have hxy_norm : ‖⟪x, y⟫_𝕜‖ = ‖u'‖⁻¹ * ‖v'‖⁻¹ * ‖⟪u', v'⟫_𝕜‖ := by
          simp only [x, y, inner_smul_left, inner_smul_right, map_inv₀, RCLike.conj_ofReal,
            norm_mul, norm_inv, RCLike.norm_ofReal, abs_norm]; ring
        have hmul := mul_le_mul_of_nonneg_left hxy_le_one (by positivity : 0 ≤ ‖u'‖ ^ 2 * ‖v'‖ ^ 2)
        have hcancel : (‖u'‖ ^ 2 * ‖v'‖ ^ 2) * ‖⟪x, y⟫_𝕜‖ ^ 2 = ‖⟪u', v'⟫_𝕜‖ ^ 2 := by
          rw [hxy_norm]; field_simp [hu0, hv0]
        linarith
  have hnorm_sub : ‖⟪u, v⟫_𝕜 - ⟪u, w⟫_𝕜 * ⟪w, v⟫_𝕜‖ ^ 2 =
      ‖⟪u, v⟫_𝕜‖ ^ 2 + ‖⟪w, u⟫_𝕜‖ ^ 2 * ‖⟪v, w⟫_𝕜‖ ^ 2 -
        2 * RCLike.re (⟪u, v⟫_𝕜 * ⟪v, w⟫_𝕜 * ⟪w, u⟫_𝕜) := by
    let a : 𝕜 := ⟪u, v⟫_𝕜
    let b : 𝕜 := ⟪u, w⟫_𝕜 * ⟪w, v⟫_𝕜
    have hsq : ‖a - b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 - 2 * RCLike.re (a * (starRingEnd 𝕜) b) := by
      rw [← RCLike.normSq_eq_def', ← RCLike.normSq_eq_def', ← RCLike.normSq_eq_def',
        RCLike.normSq_sub]
    have hb_norm : ‖b‖ ^ 2 = ‖⟪w, u⟫_𝕜‖ ^ 2 * ‖⟪v, w⟫_𝕜‖ ^ 2 := by
      simp only [b, norm_mul, norm_inner_symm u w, norm_inner_symm w v]; ring
    have hab_conj : a * (starRingEnd 𝕜) b = ⟪u, v⟫_𝕜 * ⟪v, w⟫_𝕜 * ⟪w, u⟫_𝕜 := by
      simp only [a, b, map_mul, inner_conj_symm]; ring
    rw [hsq, hb_norm, hab_conj]
  rw [hu'v'_eq, hnorm_sub, hu'_sq, hv'_sq] at hkey
  linarith

/-- Global mutual equivalence of the unit-vector modulus inequality and Zhang's unit-vector
real-part inequality on any inner product space `V` over `𝕜`. -/
theorem forall_unit_modulus_ineq_iff_forall_zhang_unit_ineq
    (𝕜 V : Type*) [RCLike 𝕜] [SeminormedAddCommGroup V] [InnerProductSpace 𝕜 V] :
    (∀ u v w : V, ‖u‖ = 1 → ‖v‖ = 1 → ‖w‖ = 1 →
      ‖⟪u, v⟫_𝕜‖ ^ 2 + ‖⟪v, w⟫_𝕜‖ ^ 2 + ‖⟪w, u⟫_𝕜‖ ^ 2 ≤
        1 + 2 * ‖⟪u, v⟫_𝕜‖ * ‖⟪v, w⟫_𝕜‖ * ‖⟪w, u⟫_𝕜‖) ↔
    (∀ u v w : V, ‖u‖ = 1 → ‖v‖ = 1 → ‖w‖ = 1 →
      ‖⟪u, v⟫_𝕜‖ ^ 2 + ‖⟪v, w⟫_𝕜‖ ^ 2 + ‖⟪w, u⟫_𝕜‖ ^ 2 ≤
        1 + 2 * RCLike.re (⟪u, v⟫_𝕜 * ⟪v, w⟫_𝕜 * ⟪w, u⟫_𝕜)) :=
  ⟨fun h9 _ _ _ hu hv hw ↦ zhang_unit_ineq_of_forall_unit_modulus_ineq h9 hu hv hw,
    fun hZ u v w hu hv hw ↦ unit_modulus_ineq_of_zhang_unit_ineq (hZ u v w hu hv hw)⟩

end Dragomir

end Papers.arxiv_2003_05230
