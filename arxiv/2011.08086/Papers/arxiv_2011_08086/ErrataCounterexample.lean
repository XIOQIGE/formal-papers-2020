module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hossein Faridian, "A Note on Projective
   Modules", arXiv:2011.08086 (v1), https://arxiv.org/abs/2011.08086v1. Original paper copyright (c)
   2020 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Rat.Defs
public import Papers.arxiv_2011_08086.Preliminaries

import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.RingTheory.SimpleModule.Basic
import Papers.arxiv_2011_08086.MainResults

/-!
# Counterexample to the Noncommutative First Assertion of Theorem 3.8

Formalization of a concrete counterexample on canonical carriers to the unguarded first
assertion of Theorem 3.8 in Hossein Faridian, *A Note on Projective Modules*
(`main.tex`, `arXiv:2011.08086v1`, lines 562–565), verified
under standard Lean axioms.

## Mathematical summary

In `arXiv:2011.08086v1`, Section 1 (line 184) states the standing convention that $R$ is an
associative unital ring (not assumed commutative) and all modules are left unitary $R$-modules.
Theorem 3.8 asserts that for any left perfect ring $R$ and any two maximal left
ideals $\mathfrak{m}, \mathfrak{n}$ of $R$, one has $P_R(R/\mathfrak{m}) \cong P_R(R/\mathfrak{n})$
if and only if $\mathfrak{m} = \mathfrak{n}$.

While the second sentence of Theorem 3.8 (a bijection between isomorphism classes of
indecomposable projective left $R$-modules and isomorphism classes of simple left $R$-modules)
holds over every left perfect ring via $P_R(R/\mathfrak{m}) \cong P_R(R/\mathfrak{n}) \iff
R/\mathfrak{m} \cong R/\mathfrak{n}$, the strict equality $\mathfrak{m} = \mathfrak{n}$ fails
over noncommutative left perfect rings:

- Take $R = M_2(\mathbb{Q})$, which is a noncommutative left perfect ring
  (`Ring.isLeftPerfect_matrix_two_rat`).
- Let $\mathfrak{m}_0 = \{A \in M_2(\mathbb{Q}) \mid A_{0,0} = 0 \land A_{1,0} = 0\}$ be the
  left ideal of matrices with zero first column, and let
  $\mathfrak{m}_1 = \{A \in M_2(\mathbb{Q}) \mid A_{0,1} = 0 \land A_{1,1} = 0\}$ be the left
  ideal of matrices with zero second column.
- Both $\mathfrak{m}_0$ and $\mathfrak{m}_1$ are maximal left ideals of $M_2(\mathbb{Q})$, and
  $\mathfrak{m}_0 \neq \mathfrak{m}_1$ (as witnessed by the matrix unit $E_{0,0}$).
- Right multiplication by the involutive permutation matrix $J = \begin{pmatrix} 0 & 1 \\ 1 & 0
  \end{pmatrix}$ defines a left $R$-module automorphism of $M_2(\mathbb{Q})$ swapping the two
  columns and mapping $\mathfrak{m}_0$ onto $\mathfrak{m}_1$, inducing a left $R$-linear
  isomorphism $R/\mathfrak{m}_0 \simeq_R R/\mathfrak{m}_1$.
- Uniqueness of projective covers up to $R$-linear isomorphism therefore yields
  $P_R(R/\mathfrak{m}_0) \simeq_R P_R(R/\mathfrak{m}_1)$ despite $\mathfrak{m}_0 \neq
  \mathfrak{m}_1$.

## Main declarations

- `Papers.arxiv_2011_08086.maximalLeftIdealZeroCol0`,
  `Papers.arxiv_2011_08086.maximalLeftIdealZeroCol1`: the two maximal left ideals of
  `Matrix (Fin 2) (Fin 2) ℚ` with vanishing first or second column.
- `Papers.arxiv_2011_08086.mem_maximalLeftIdealZeroCol0_iff`,
  `Papers.arxiv_2011_08086.mem_maximalLeftIdealZeroCol1_iff`: membership characterizations.
- `Papers.arxiv_2011_08086.maximalLeftIdealZeroCol0_isMaximal`,
  `Papers.arxiv_2011_08086.maximalLeftIdealZeroCol1_isMaximal`: maximality of both left ideals.
- `Papers.arxiv_2011_08086.maximalLeftIdealZeroCol0_ne_maximalLeftIdealZeroCol1`: distinctness
  of the two maximal left ideals.
- `Papers.arxiv_2011_08086.nonempty_linearEquiv_quotient_zeroCols`: existence of a left
  `Matrix (Fin 2) (Fin 2) ℚ`-linear equivalence between the two simple cyclic quotients.
- `Papers.arxiv_2011_08086.nonempty_linearEquiv_projCoverObj_zeroCols`: existence of a left
  `Matrix (Fin 2) (Fin 2) ℚ`-linear equivalence between the chosen projective covers
  `projCoverObj R (R ⧸ maximalLeftIdealZeroCol0)` and
  `projCoverObj R (R ⧸ maximalLeftIdealZeroCol1)`.
- `Papers.arxiv_2011_08086.exists_noncomm_leftPerfect_counterexample_witness`: bundled
  noncommutative left perfect non-vacuity and counterexample witness over
  `Matrix (Fin 2) (Fin 2) ℚ`.
- `Papers.arxiv_2011_08086.theorem_3_8_noncomm_counterexample`: refutation of the unguarded
  noncommutative biconditional over left perfect rings.

## Source correspondence

- Informal source `main.tex` (`arXiv:2011.08086v1`), Section 1
  (line 184) and Section 3, Theorem 3.8 (lines 562–565).

## Formalization notes

Under the paper's standing convention (`main.tex`, line 184) that $R$ is an associative unital
ring not assumed commutative, the first sentence of Theorem 3.8 (lines 562–565) asserts
$P_R(R/\mathfrak{m}) \cong P_R(R/\mathfrak{n}) \iff \mathfrak{m} = \mathfrak{n}$ for maximal left
ideals $\mathfrak{m}, \mathfrak{n}$ of a left perfect ring $R$. Over $R = M_2(\mathbb{Q})$, this
file proves $\mathfrak{m}_0 \neq \mathfrak{m}_1$ while $P_R(R/\mathfrak{m}_0) \simeq_R
P_R(R/\mathfrak{m}_1)$. Both repaired equivalences (`theorem_3_8_iff_linearEquiv` and
`theorem_3_8_comm`) and the full bijection (`indecProjEquivSimple`, `theorem_3_8_bijection`,
`theorem_1_2`) are proved in `Papers.arxiv_2011_08086.MainResults`; see
`README.md` (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_2011_08086

open Matrix

/-! ### 1. Maximal left ideals of `Matrix (Fin 2) (Fin 2) ℚ` with a zero column -/

section ZeroColumnLeftIdeals

/-- The left ideal of `Matrix (Fin 2) (Fin 2) ℚ` consisting of matrices whose first column is
zero. -/
def maximalLeftIdealZeroCol0 : Ideal (Matrix (Fin 2) (Fin 2) ℚ) where
  carrier := {A | A 0 0 = 0 ∧ A 1 0 = 0}
  add_mem' {A B} hA hB :=
    ⟨by simp [hA.1, hB.1], by simp [hA.2, hB.2]⟩
  zero_mem' := ⟨rfl, rfl⟩
  smul_mem' A {B} hB := by
    change (A * B) 0 0 = 0 ∧ (A * B) 1 0 = 0
    simp [Matrix.mul_apply, hB.1, hB.2]

/-- The left ideal of `Matrix (Fin 2) (Fin 2) ℚ` consisting of matrices whose second column is
zero. -/
def maximalLeftIdealZeroCol1 : Ideal (Matrix (Fin 2) (Fin 2) ℚ) where
  carrier := {A | A 0 1 = 0 ∧ A 1 1 = 0}
  add_mem' {A B} hA hB :=
    ⟨by simp [hA.1, hB.1], by simp [hA.2, hB.2]⟩
  zero_mem' := ⟨rfl, rfl⟩
  smul_mem' A {B} hB := by
    change (A * B) 0 1 = 0 ∧ (A * B) 1 1 = 0
    simp [Matrix.mul_apply, hB.1, hB.2]

/-- Membership characterization for `maximalLeftIdealZeroCol0`. -/
@[simp, grind =]
theorem mem_maximalLeftIdealZeroCol0_iff {A : Matrix (Fin 2) (Fin 2) ℚ} :
    A ∈ maximalLeftIdealZeroCol0 ↔ A 0 0 = 0 ∧ A 1 0 = 0 :=
  Iff.rfl

/-- Membership characterization for `maximalLeftIdealZeroCol1`. -/
@[simp, grind =]
theorem mem_maximalLeftIdealZeroCol1_iff {A : Matrix (Fin 2) (Fin 2) ℚ} :
    A ∈ maximalLeftIdealZeroCol1 ↔ A 0 1 = 0 ∧ A 1 1 = 0 :=
  Iff.rfl

/-- Explicit `2 × 2` rational matrix constructor from its four entries. -/
def mat2 (a00 a01 a10 a11 : ℚ) : Matrix (Fin 2) (Fin 2) ℚ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then a00 else a01) else (if j = 0 then a10 else a11)

/-- Entry `(0, 0)` of `mat2`. -/
@[simp]
theorem mat2_00 (a00 a01 a10 a11 : ℚ) : mat2 a00 a01 a10 a11 0 0 = a00 := rfl

/-- Entry `(0, 1)` of `mat2`. -/
@[simp]
theorem mat2_01 (a00 a01 a10 a11 : ℚ) : mat2 a00 a01 a10 a11 0 1 = a01 := rfl

/-- Entry `(1, 0)` of `mat2`. -/
@[simp]
theorem mat2_10 (a00 a01 a10 a11 : ℚ) : mat2 a00 a01 a10 a11 1 0 = a10 := rfl

/-- Entry `(1, 1)` of `mat2`. -/
@[simp]
theorem mat2_11 (a00 a01 a10 a11 : ℚ) : mat2 a00 a01 a10 a11 1 1 = a11 := rfl

/-- The involutive `2 × 2` column-swap permutation matrix over `ℚ`. -/
def swapColMatrix : Matrix (Fin 2) (Fin 2) ℚ :=
  mat2 0 1 1 0

/-- Squaring `swapColMatrix` yields the identity matrix. -/
@[simp]
theorem swapColMatrix_mul_swapColMatrix :
    swapColMatrix * swapColMatrix = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [swapColMatrix, Matrix.mul_apply]

private lemma mul_swapColMatrix_entries (A : Matrix (Fin 2) (Fin 2) ℚ) :
    (A * swapColMatrix) 0 0 = A 0 1 ∧ (A * swapColMatrix) 1 0 = A 1 1 ∧
      (A * swapColMatrix) 0 1 = A 0 0 ∧ (A * swapColMatrix) 1 1 = A 1 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [swapColMatrix, Matrix.mul_apply]

/-- Right multiplication by `swapColMatrix` as a left `Matrix (Fin 2) (Fin 2) ℚ`-linear
automorphism of `Matrix (Fin 2) (Fin 2) ℚ`. -/
def swapColsLinearEquiv :
    Matrix (Fin 2) (Fin 2) ℚ ≃ₗ[Matrix (Fin 2) (Fin 2) ℚ] Matrix (Fin 2) (Fin 2) ℚ where
  toFun A := A * swapColMatrix
  map_add' A B := add_mul A B swapColMatrix
  map_smul' A B := mul_assoc A B swapColMatrix
  invFun A := A * swapColMatrix
  left_inv A := by dsimp; rw [mul_assoc, swapColMatrix_mul_swapColMatrix, mul_one]
  right_inv A := by dsimp; rw [mul_assoc, swapColMatrix_mul_swapColMatrix, mul_one]

/-- Right multiplication by `swapColMatrix` maps `maximalLeftIdealZeroCol0` onto
`maximalLeftIdealZeroCol1`. -/
theorem map_maximalLeftIdealZeroCol0_swapCols :
    Submodule.map swapColsLinearEquiv.toLinearMap maximalLeftIdealZeroCol0 =
      maximalLeftIdealZeroCol1 := by
  ext B
  simp only [Submodule.mem_map, LinearEquiv.coe_coe, mem_maximalLeftIdealZeroCol0_iff,
    mem_maximalLeftIdealZeroCol1_iff]
  constructor
  · rintro ⟨A, ⟨h0, h1⟩, rfl⟩
    obtain ⟨_, _, h01, h11⟩ := mul_swapColMatrix_entries A
    exact ⟨h01.trans h0, h11.trans h1⟩
  · rintro ⟨h0, h1⟩
    refine ⟨B * swapColMatrix, ?_, ?_⟩
    · obtain ⟨h00, h10, _, _⟩ := mul_swapColMatrix_entries B
      exact ⟨h00.trans h0, h10.trans h1⟩
    · dsimp [swapColsLinearEquiv]
      rw [mul_assoc, swapColMatrix_mul_swapColMatrix, mul_one]

private lemma e00_mem_ideal_of_notMem_zeroCol0 {J : Ideal (Matrix (Fin 2) (Fin 2) ℚ)}
    (hIJ : maximalLeftIdealZeroCol0 ≤ J) {X : Matrix (Fin 2) (Fin 2) ℚ}
    (hX_not : X ∉ maximalLeftIdealZeroCol0) (hXJ : X ∈ J) :
    mat2 1 0 0 0 ∈ J := by
  rw [mem_maximalLeftIdealZeroCol0_iff, not_and_or] at hX_not
  rcases hX_not with h00 | h10
  · let c : ℚ := (X 0 0)⁻¹
    have hmul : mat2 c 0 0 0 * X ∈ J := J.mul_mem_left (mat2 c 0 0 0) hXJ
    have hrem : mat2 0 (c * X 0 1) 0 0 ∈ J :=
      hIJ (by simp [mem_maximalLeftIdealZeroCol0_iff])
    have heq : mat2 c 0 0 0 * X - mat2 0 (c * X 0 1) 0 0 = mat2 1 0 0 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [c, Matrix.mul_apply, inv_mul_cancel₀ h00]
    exact heq ▸ J.sub_mem hmul hrem
  · let c : ℚ := (X 1 0)⁻¹
    have hmul : mat2 0 c 0 0 * X ∈ J := J.mul_mem_left (mat2 0 c 0 0) hXJ
    have hrem : mat2 0 (c * X 1 1) 0 0 ∈ J :=
      hIJ (by simp [mem_maximalLeftIdealZeroCol0_iff])
    have heq : mat2 0 c 0 0 * X - mat2 0 (c * X 1 1) 0 0 = mat2 1 0 0 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [c, Matrix.mul_apply, inv_mul_cancel₀ h10]
    exact heq ▸ J.sub_mem hmul hrem

/-- The left ideal `maximalLeftIdealZeroCol0` of matrices with zero first column is a maximal
left ideal of `Matrix (Fin 2) (Fin 2) ℚ`. -/
theorem maximalLeftIdealZeroCol0_isMaximal : maximalLeftIdealZeroCol0.IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨?_, fun J X hIJ hX_not hXJ ↦ ?_⟩
  · simp [mem_maximalLeftIdealZeroCol0_iff]
  · have he00 : mat2 1 0 0 0 ∈ J :=
      e00_mem_ideal_of_notMem_zeroCol0 hIJ hX_not hXJ
    have he11 : mat2 0 0 0 1 ∈ J :=
      hIJ (by simp [mem_maximalLeftIdealZeroCol0_iff])
    have hone : mat2 1 0 0 0 + mat2 0 0 0 1 = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    exact hone ▸ J.add_mem he00 he11

/-- The quotient of `Matrix (Fin 2) (Fin 2) ℚ` by `maximalLeftIdealZeroCol0` is left
`Matrix (Fin 2) (Fin 2) ℚ`-linearly equivalent to the quotient by
`maximalLeftIdealZeroCol1`. -/
noncomputable def quotientZeroCol0EquivZeroCol1 :
    ((Matrix (Fin 2) (Fin 2) ℚ) ⧸ maximalLeftIdealZeroCol0) ≃ₗ[Matrix (Fin 2) (Fin 2) ℚ]
      ((Matrix (Fin 2) (Fin 2) ℚ) ⧸ maximalLeftIdealZeroCol1) :=
  Submodule.Quotient.equiv maximalLeftIdealZeroCol0 maximalLeftIdealZeroCol1
    swapColsLinearEquiv map_maximalLeftIdealZeroCol0_swapCols

/-- Existence of a left `Matrix (Fin 2) (Fin 2) ℚ`-linear equivalence between the two cyclic
quotients `R ⧸ maximalLeftIdealZeroCol0` and `R ⧸ maximalLeftIdealZeroCol1`. -/
theorem nonempty_linearEquiv_quotient_zeroCols :
    Nonempty (((Matrix (Fin 2) (Fin 2) ℚ) ⧸ maximalLeftIdealZeroCol0) ≃ₗ[Matrix (Fin 2) (Fin 2) ℚ]
      ((Matrix (Fin 2) (Fin 2) ℚ) ⧸ maximalLeftIdealZeroCol1)) :=
  ⟨quotientZeroCol0EquivZeroCol1⟩

/-- The left ideal `maximalLeftIdealZeroCol1` of matrices with zero second column is a maximal
left ideal of `Matrix (Fin 2) (Fin 2) ℚ`. -/
theorem maximalLeftIdealZeroCol1_isMaximal : maximalLeftIdealZeroCol1.IsMaximal := by
  have hsimple0 : IsSimpleModule (Matrix (Fin 2) (Fin 2) ℚ)
      ((Matrix (Fin 2) (Fin 2) ℚ) ⧸ maximalLeftIdealZeroCol0) :=
    isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp maximalLeftIdealZeroCol0_isMaximal)
  have hsimple1 : IsSimpleModule (Matrix (Fin 2) (Fin 2) ℚ)
      ((Matrix (Fin 2) (Fin 2) ℚ) ⧸ maximalLeftIdealZeroCol1) :=
    quotientZeroCol0EquivZeroCol1.isSimpleModule_iff.mp hsimple0
  exact Ideal.isMaximal_def.mpr (isSimpleModule_iff_isCoatom.mp hsimple1)

/-- The two maximal left ideals `maximalLeftIdealZeroCol0` and `maximalLeftIdealZeroCol1` are
distinct, as witnessed by the elementary matrix unit `E_{0,0}`. -/
theorem maximalLeftIdealZeroCol0_ne_maximalLeftIdealZeroCol1 :
    maximalLeftIdealZeroCol0 ≠ maximalLeftIdealZeroCol1 := by
  intro heq
  have hmem : mat2 1 0 0 0 ∈ maximalLeftIdealZeroCol1 := by
    simp [mem_maximalLeftIdealZeroCol1_iff]
  rw [← heq, mem_maximalLeftIdealZeroCol0_iff, mat2_00] at hmem
  norm_num at hmem

end ZeroColumnLeftIdeals

/-! ### 2. Isomorphic projective covers and refutation over `Matrix (Fin 2) (Fin 2) ℚ` -/

section Counterexample

/-- The chosen projective covers of `(Matrix (Fin 2) (Fin 2) ℚ) ⧸ maximalLeftIdealZeroCol0` and
`(Matrix (Fin 2) (Fin 2) ℚ) ⧸ maximalLeftIdealZeroCol1` are left
`Matrix (Fin 2) (Fin 2) ℚ`-linearly isomorphic. -/
theorem nonempty_linearEquiv_projCoverObj_zeroCols :
    Nonempty (projCoverObj (Matrix (Fin 2) (Fin 2) ℚ)
        ((Matrix (Fin 2) (Fin 2) ℚ) ⧸ maximalLeftIdealZeroCol0) ≃ₗ[Matrix (Fin 2) (Fin 2) ℚ]
      projCoverObj (Matrix (Fin 2) (Fin 2) ℚ)
        ((Matrix (Fin 2) (Fin 2) ℚ) ⧸ maximalLeftIdealZeroCol1)) := by
  let R := Matrix (Fin 2) (Fin 2) ℚ
  have _ : Ring.IsLeftPerfect R := Ring.isLeftPerfect_matrix_two_rat.1
  let e := quotientZeroCol0EquivZeroCol1
  let π : projCoverObj R (R ⧸ maximalLeftIdealZeroCol0) →ₗ[R]
      (R ⧸ maximalLeftIdealZeroCol1) :=
    e.toLinearMap ∘ₗ projCoverMap R (R ⧸ maximalLeftIdealZeroCol0)
  have hπ : TauCeti.IsProjectiveCover π :=
    isProjectiveCover_projCoverMap.of_semilinearEquiv (LinearEquiv.refl R _) e fun _ ↦ rfl
  obtain ⟨φ, _⟩ := exists_linearEquiv_projCoverObj_of_isProjectiveCover hπ
  exact ⟨φ⟩

/-- Bundled noncommutative left perfect non-vacuity and counterexample witness: `R = M_2(ℚ)` is a
noncommutative associative left perfect ring admitting an indecomposable projective left module and
two distinct maximal left ideals `m ≠ n` whose simple quotients have `R`-linearly isomorphic
projective covers. -/
theorem exists_noncomm_leftPerfect_counterexample_witness :
    ∃ (R : Type) (_ : Ring R) (_ : Ring.IsLeftPerfect R),
      (∃ A B : R, A * B ≠ B * A) ∧
      (∃ (P : Type) (_ : AddCommGroup P) (_ : Module R P),
        Nontrivial P ∧ Module.Projective R P ∧ TauCeti.IsIndecomposableModule R P) ∧
      (∃ (m n : Ideal R) (_ : m.IsMaximal) (_ : n.IsMaximal),
        m ≠ n ∧ Nonempty (projCoverObj R (R ⧸ m) ≃ₗ[R] projCoverObj R (R ⧸ n))) := by
  let R := Matrix (Fin 2) (Fin 2) ℚ
  obtain ⟨hPerf, hNoncomm⟩ := Ring.isLeftPerfect_matrix_two_rat
  have _ : Ring.IsLeftPerfect R := hPerf
  have hm₀ : maximalLeftIdealZeroCol0.IsMaximal := maximalLeftIdealZeroCol0_isMaximal
  have hm₁ : maximalLeftIdealZeroCol1.IsMaximal := maximalLeftIdealZeroCol1_isMaximal
  have _ : IsSimpleModule R (R ⧸ maximalLeftIdealZeroCol0) :=
    isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp hm₀)
  have _ : Nontrivial (R ⧸ maximalLeftIdealZeroCol0) :=
    IsSimpleModule.nontrivial R (R ⧸ maximalLeftIdealZeroCol0)
  have hntCov : Nontrivial (projCoverObj R (R ⧸ maximalLeftIdealZeroCol0)) :=
    nontrivial_projCoverObj
  have hindCov : TauCeti.IsIndecomposableModule R
      (projCoverObj R (R ⧸ maximalLeftIdealZeroCol0)) :=
    (corollary_3_2 (R := R) (M := R ⧸ maximalLeftIdealZeroCol0)).mp isHollow_of_isSimpleModule
  exact ⟨R, inferInstance, hPerf, hNoncomm,
    ⟨projCoverObj R (R ⧸ maximalLeftIdealZeroCol0), inferInstance, inferInstance, hntCov,
      instProjectiveProjCoverObj, hindCov⟩,
    ⟨maximalLeftIdealZeroCol0, maximalLeftIdealZeroCol1, hm₀, hm₁,
      maximalLeftIdealZeroCol0_ne_maximalLeftIdealZeroCol1,
      nonempty_linearEquiv_projCoverObj_zeroCols⟩⟩

/-- Counterexample showing that over an arbitrary (possibly noncommutative) left perfect ring `R`,
two maximal left ideals `m` and `n` can satisfy
`projCoverObj R (R ⧸ m) ≃ₗ[R] projCoverObj R (R ⧸ n)` without `m = n`. -/
theorem theorem_3_8_noncomm_counterexample :
    ¬ ∀ (R : Type) [Ring R] [Ring.IsLeftPerfect R] (m n : Ideal R) [m.IsMaximal] [n.IsMaximal],
      Nonempty (projCoverObj R (R ⧸ m) ≃ₗ[R] projCoverObj R (R ⧸ n)) ↔ m = n := by
  intro hall
  have _ : Ring.IsLeftPerfect (Matrix (Fin 2) (Fin 2) ℚ) := Ring.isLeftPerfect_matrix_two_rat.1
  have _ : maximalLeftIdealZeroCol0.IsMaximal := maximalLeftIdealZeroCol0_isMaximal
  have _ : maximalLeftIdealZeroCol1.IsMaximal := maximalLeftIdealZeroCol1_isMaximal
  have heq : maximalLeftIdealZeroCol0 = maximalLeftIdealZeroCol1 :=
    ((hall (Matrix (Fin 2) (Fin 2) ℚ) maximalLeftIdealZeroCol0 maximalLeftIdealZeroCol1).mp
      nonempty_linearEquiv_projCoverObj_zeroCols)
  exact maximalLeftIdealZeroCol0_ne_maximalLeftIdealZeroCol1 heq

end Counterexample

end Papers.arxiv_2011_08086
