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

public import Papers.arxiv_2003_05230.Proposition21

import TauCeti.Analysis.Matrix.PosSemidef.Basic

/-!
# Partial Matrix Functions and Theorem 2.3 Loewner Inequalities (`arXiv:2003.05230v2`, Section 2)

This module formalizes Section 2 ("Partial Generalized Matrix Functions") of Yang Huang,
Yongtao Li, Lihua Feng, and Weijun Liu, *Inequalities for generalized matrix function and inner
product* (`arXiv:2003.05230v2`, 2022) — covering Lemma 2.1, Lemma 2.2, Theorem 2.3, Corollary 2.4,
and Corollary 2.5, together with additional supporting block Loewner inequalities for
$\mathrm{tr}, p_r, e_r, s_r$ (with Section 2 Remark and Section 1 specializations formalized in
`Papers.arxiv_2003_05230.BlockCorollaries`):

1. **Block extraction, block transpose, and partial matrix functions (Section 2,
   `main.tex:226-247`)**:
   - `blockEntry A i j`: the `(i, j)`-th `n × n` block $A_{ij}$ of
     $A \in \mathbb{M}_m(\mathbb{M}_n)$.
   - `crossBlockEntry A r s`: the cross-block `m × m` matrix $B_{rs} = [a_{rs}^{ij}]_{i,j=1}^m$.
   - `blockTranspose A`: the commutation-permuted matrix $\widetilde{A} = [B_{rs}]_{r,s=1}^n \in
     \mathbb{M}_n(\mathbb{M}_m)$, satisfying $\widetilde{\widetilde{A}} = A$ and
     $\widetilde{A} \ge 0 \iff A \ge 0$.
   - `firstPartialFun`, `secondPartialFun`, `firstPartialMatrixFun`, `secondPartialMatrixFun`:
     the first and second partial matrix functions $\Gamma_1(A) = [\Gamma(B_{rs})]_{r,s=1}^n$ and
     $\Gamma_2(A) = [\Gamma(A_{ij})]_{i,j=1}^m$, specializing to $\mathrm{tr}_1, \mathrm{tr}_2$
     for $\Gamma = \mathrm{tr}$, $\det_1, \det_2$ for $\Gamma = \det$, and
     $(\mathrm{d}_\chi^G)_1, (\mathrm{d}_\chi^G)_2$ for $\Gamma = \mathrm{d}_\chi^G$.
2. **Positivity of partial matrix functions (Section 2, `main.tex:250-262`, plus supporting)**:
   - Positivity of $\Gamma_1(A)$ and $\Gamma_2(A)$ for any positive semidefinite block matrix
     $A \in \mathbb{M}_m(\mathbb{M}_n)$ and $\Gamma \in \{\mathrm{tr}, \det, \mathrm{per},
     \mathrm{d}_\chi^G, p_r, e_r, s_r\}$.
3. **Three-matrix tensor-power inequality (Lemma 2.1, Eq. (9), `main.tex:283-291`)**:
   - Loewner inequality $\otimes^r(A+B+C) + \otimes^r A + \otimes^r B + \otimes^r C \ge
     \otimes^r(A+B) + \otimes^r(A+C) + \otimes^r(B+C)$ for positive semidefinite matrices
     $A, B, C$ and $r \ge 1$, together with supporting analogues for $\wedge^r$ and $\vee^r$.
4. **Principal submatrix property for block Kronecker powers (Lemma 2.2, `main.tex:336-341`)**:
   - `blockTensorPowerEmbed` and `secondPartialMatrixFun_tensorPower_eq_submatrix`, showing that
     $[\otimes^r A_{ij}]_{i,j=1}^m$ is a principal submatrix of $\otimes^r A$.
5. **Unified block-matrix Loewner inequalities (Theorem 2.3, Corollaries 2.4–2.5)**:
   - Four-term Loewner inequalities for $(\mathrm{d}_\chi^G)_1, (\mathrm{d}_\chi^G)_2$ (Theorem 2.3,
     Eqs. (10)–(11)), $\det_1, \det_2$ (Corollary 2.4), $\mathrm{per}_1, \mathrm{per}_2$
     (Corollary 2.5), and supporting extensions for $\mathrm{tr}, p_r, e_r, s_r$.

## Main declarations

* `Papers.arxiv_2003_05230.blockEntry`, `Papers.arxiv_2003_05230.crossBlockEntry`,
  `Papers.arxiv_2003_05230.blockTranspose`,
  `Papers.arxiv_2003_05230.posSemidef_blockTranspose_iff`,
  `Papers.arxiv_2003_05230.firstPartialFun`, `Papers.arxiv_2003_05230.secondPartialFun`,
  `Papers.arxiv_2003_05230.firstPartialMatrixFun`,
  `Papers.arxiv_2003_05230.secondPartialMatrixFun`
* Positivity (`main.tex:250-262` and supporting):
  `Papers.arxiv_2003_05230.posSemidef_firstPartialFun_trace`,
  `Papers.arxiv_2003_05230.posSemidef_secondPartialFun_trace`,
  `Papers.arxiv_2003_05230.posSemidef_firstPartialFun_det`,
  `Papers.arxiv_2003_05230.posSemidef_secondPartialFun_det`,
  `Papers.arxiv_2003_05230.posSemidef_firstPartialFun_permanent`,
  `Papers.arxiv_2003_05230.posSemidef_secondPartialFun_permanent`,
  `Papers.arxiv_2003_05230.posSemidef_firstPartialFun_genMatrixFun`,
  `Papers.arxiv_2003_05230.posSemidef_secondPartialFun_genMatrixFun`,
  `Papers.arxiv_2003_05230.posSemidef_firstPartialFun_powerSumTrace`,
  `Papers.arxiv_2003_05230.posSemidef_secondPartialFun_powerSumTrace`,
  `Papers.arxiv_2003_05230.posSemidef_firstPartialFun_elemSymmTrace`,
  `Papers.arxiv_2003_05230.posSemidef_secondPartialFun_elemSymmTrace`,
  `Papers.arxiv_2003_05230.posSemidef_firstPartialFun_completeSymmTrace`,
  `Papers.arxiv_2003_05230.posSemidef_secondPartialFun_completeSymmTrace`
* Lemmas 2.1 & 2.2: `Papers.arxiv_2003_05230.tensorPower_three_ineq`,
  `Papers.arxiv_2003_05230.antisymmPower_three_ineq`,
  `Papers.arxiv_2003_05230.symmPower_three_ineq`,
  `Papers.arxiv_2003_05230.blockTensorPowerEmbed`,
  `Papers.arxiv_2003_05230.secondPartialMatrixFun_tensorPower_eq_submatrix`,
  `Papers.arxiv_2003_05230.posSemidef_secondPartialMatrixFun_tensorPower`
* Theorem 2.3, Corollaries 2.4–2.5 & supporting:
  `Papers.arxiv_2003_05230.firstPartialFun_three_ineq_genMatrixFun`,
  `Papers.arxiv_2003_05230.secondPartialFun_three_ineq_genMatrixFun`,
  `Papers.arxiv_2003_05230.firstPartialFun_three_ineq_det`,
  `Papers.arxiv_2003_05230.secondPartialFun_three_ineq_det`,
  `Papers.arxiv_2003_05230.firstPartialFun_three_ineq_permanent`,
  `Papers.arxiv_2003_05230.secondPartialFun_three_ineq_permanent`,
  `Papers.arxiv_2003_05230.firstPartialFun_three_ineq_trace`,
  `Papers.arxiv_2003_05230.secondPartialFun_three_ineq_trace`,
  `Papers.arxiv_2003_05230.firstPartialFun_three_ineq_powerSumTrace`,
  `Papers.arxiv_2003_05230.secondPartialFun_three_ineq_powerSumTrace`,
  `Papers.arxiv_2003_05230.firstPartialFun_three_ineq_elemSymmTrace`,
  `Papers.arxiv_2003_05230.secondPartialFun_three_ineq_elemSymmTrace`,
  `Papers.arxiv_2003_05230.firstPartialFun_three_ineq_completeSymmTrace`,
  `Papers.arxiv_2003_05230.secondPartialFun_three_ineq_completeSymmTrace`

## Source correspondence

* `arXiv:2003.05230v2` (`main.tex`), Section 2 (lines 201–464):
  - Partial matrix functions & block transpose (lines 226–247) -> `blockEntry`, `crossBlockEntry`,
    `blockTranspose`, `firstPartialFun`, `secondPartialFun`, `firstPartialMatrixFun`,
    `secondPartialMatrixFun`
  - Positivity of partial matrix functions (lines 250–262) -> `posSemidef_firstPartialFun_*`,
    `posSemidef_secondPartialFun_*`
  - Lemma 2.1 (Eq. (9), lines 283–291) -> `tensorPower_three_ineq` (plus supporting
    `antisymmPower_three_ineq`, `symmPower_three_ineq`)
  - Lemma 2.2 (lines 336–341) -> `blockTensorPowerEmbed`,
    `secondPartialMatrixFun_tensorPower_eq_submatrix`,
    `posSemidef_secondPartialMatrixFun_tensorPower`
  - Theorem 2.3 (Eqs. (10)–(11), lines 346–369) -> `firstPartialFun_three_ineq_genMatrixFun`,
    `secondPartialFun_three_ineq_genMatrixFun`
  - Corollary 2.4 (lines 400–417) -> `firstPartialFun_three_ineq_det`,
    `secondPartialFun_three_ineq_det`
  - Corollary 2.5 (lines 446–463) -> `firstPartialFun_three_ineq_permanent`,
    `secondPartialFun_three_ineq_permanent`

## Formalization notes

* **Corollary 2.5 (Section 2, `main.tex:454`)**: The printed second inequality contains a
  copy-paste typographical slip writing $\mathrm{det}_2 B$ in place of $\mathrm{per}_2 B$; the
  proof (`main.tex:459-463`) sets $G = S_n$ and $\chi \equiv 1$ in Theorem 2.3, giving the
  permanent inequality proved in `secondPartialFun_three_ineq_permanent`. See `README.md`.
-/

public section

noncomputable section

open Finset Matrix
open scoped BigOperators Kronecker MatrixOrder ComplexOrder

namespace Papers.arxiv_2003_05230

/-! ### Block extraction, block transpose, and partial matrix functions (Definition 3.1) -/

section PartialMatrixDefs

private lemma posSemidef_reindex {α β : Type*} (e : α ≃ β) {M : Matrix α α ℂ} :
    (M.reindex e e).PosSemidef ↔ M.PosSemidef := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hsub : M = (M.reindex e e).submatrix e e := by
      ext i j; simp [Matrix.reindex_apply]
    rw [hsub]
    exact h.submatrix e
  · have hsub : M.reindex e e = M.submatrix e.symm e.symm := by
      ext i j; simp [Matrix.reindex_apply]
    rw [hsub]
    exact h.submatrix e.symm

/-- The `(i, j)`-th `n × n` block $A_{ij}$ of a block matrix
$A \in \mathbb{M}_m(\mathbb{M}_n)$. -/
def blockEntry {m n : ℕ} {R : Type*} (A : Matrix (Fin m × Fin n) (Fin m × Fin n) R)
    (i j : Fin m) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun r s : Fin n ↦ A (i, r) (j, s)

/-- Definitional equation for `blockEntry`. -/
theorem blockEntry_def {m n : ℕ} {R : Type*} (A : Matrix (Fin m × Fin n) (Fin m × Fin n) R)
    (i j : Fin m) :
    blockEntry A i j = Matrix.of fun r s : Fin n ↦ A (i, r) (j, s) := by
  unfold blockEntry; rfl

/-- Entrywise evaluation of `blockEntry`. -/
@[simp, grind =]
theorem blockEntry_apply {m n : ℕ} {R : Type*} (A : Matrix (Fin m × Fin n) (Fin m × Fin n) R)
    (i j : Fin m) (r s : Fin n) :
    blockEntry A i j r s = A (i, r) (j, s) := by
  unfold blockEntry; rfl

/-- The cross-block `m × m` matrix $G_{rs} = [a_{rs}^{ij}]_{i,j=1}^m$ formed by the `(r, s)`
entries across all `m × m` blocks of $A \in \mathbb{M}_m(\mathbb{M}_n)$. -/
def crossBlockEntry {m n : ℕ} {R : Type*} (A : Matrix (Fin m × Fin n) (Fin m × Fin n) R)
    (r s : Fin n) : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i j : Fin m ↦ A (i, r) (j, s)

/-- Definitional equation for `crossBlockEntry`. -/
theorem crossBlockEntry_def {m n : ℕ} {R : Type*} (A : Matrix (Fin m × Fin n) (Fin m × Fin n) R)
    (r s : Fin n) :
    crossBlockEntry A r s = Matrix.of fun i j : Fin m ↦ A (i, r) (j, s) := by
  unfold crossBlockEntry; rfl

/-- Entrywise evaluation of `crossBlockEntry`. -/
@[simp, grind =]
theorem crossBlockEntry_apply {m n : ℕ} {R : Type*} (A : Matrix (Fin m × Fin n) (Fin m × Fin n) R)
    (r s : Fin n) (i j : Fin m) :
    crossBlockEntry A r s i j = A (i, r) (j, s) := by
  unfold crossBlockEntry; rfl

/-- The block transpose $\widetilde{A} = [G_{rs}]_{r,s=1}^n \in \mathbb{M}_n(\mathbb{M}_m)$ of
$A \in \mathbb{M}_m(\mathbb{M}_n)$, obtained by reindexing along `Equiv.prodComm`. -/
def blockTranspose {m n : ℕ} {R : Type*} (A : Matrix (Fin m × Fin n) (Fin m × Fin n) R) :
    Matrix (Fin n × Fin m) (Fin n × Fin m) R :=
  A.reindex (Equiv.prodComm (Fin m) (Fin n)) (Equiv.prodComm (Fin m) (Fin n))

/-- Definitional equation for `blockTranspose`. -/
theorem blockTranspose_def {m n : ℕ} {R : Type*} (A : Matrix (Fin m × Fin n) (Fin m × Fin n) R) :
    blockTranspose A =
      A.reindex (Equiv.prodComm (Fin m) (Fin n)) (Equiv.prodComm (Fin m) (Fin n)) := by
  unfold blockTranspose; rfl

/-- Entrywise evaluation of `blockTranspose`. -/
@[simp, grind =]
theorem blockTranspose_apply {m n : ℕ} {R : Type*} (A : Matrix (Fin m × Fin n) (Fin m × Fin n) R)
    (r s : Fin n) (i j : Fin m) :
    blockTranspose A (r, i) (s, j) = A (i, r) (j, s) := by
  unfold blockTranspose; rfl

/-- Applying `blockTranspose` twice recovers the original block matrix: $\widetilde{\widetilde{A}}
= A$. -/
@[simp]
theorem blockTranspose_blockTranspose {m n : ℕ} {R : Type*}
    (A : Matrix (Fin m × Fin n) (Fin m × Fin n) R) :
    blockTranspose (blockTranspose A) = A := by
  ext ⟨i, r⟩ ⟨j, s⟩
  simp [blockTranspose_apply]

/-- `blockTranspose` is additive. -/
@[simp]
theorem blockTranspose_add {m n : ℕ} {R : Type*} [Add R]
    (A B : Matrix (Fin m × Fin n) (Fin m × Fin n) R) :
    blockTranspose (A + B) = blockTranspose A + blockTranspose B := by
  ext ⟨r, i⟩ ⟨s, j⟩
  simp [blockTranspose_apply]

/-- `blockTranspose` preserves and reflects positive semidefiniteness (since it is a permutation
similarity). -/
theorem posSemidef_blockTranspose_iff {m n : ℕ}
    {A : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ} :
    (blockTranspose A).PosSemidef ↔ A.PosSemidef := by
  rw [blockTranspose_def]
  exact posSemidef_reindex (Equiv.prodComm (Fin m) (Fin n))

/-- The first partial matrix function $\Gamma_1(A) = [\Gamma(G_{rs})]_{r,s=1}^n \in \mathbb{M}_n$
for a scalar matrix functional $\Gamma : \mathbb{M}_m \to S$. -/
def firstPartialFun {m n : ℕ} {R S : Type*} (Γ : Matrix (Fin m) (Fin m) R → S)
    (A : Matrix (Fin m × Fin n) (Fin m × Fin n) R) : Matrix (Fin n) (Fin n) S :=
  Matrix.of fun r s : Fin n ↦ Γ (crossBlockEntry A r s)

/-- Definitional equation for `firstPartialFun`. -/
theorem firstPartialFun_def {m n : ℕ} {R S : Type*} (Γ : Matrix (Fin m) (Fin m) R → S)
    (A : Matrix (Fin m × Fin n) (Fin m × Fin n) R) :
    firstPartialFun Γ A = Matrix.of fun r s : Fin n ↦ Γ (crossBlockEntry A r s) := by
  unfold firstPartialFun; rfl

/-- Entrywise evaluation of `firstPartialFun`. -/
@[simp, grind =]
theorem firstPartialFun_apply {m n : ℕ} {R S : Type*} (Γ : Matrix (Fin m) (Fin m) R → S)
    (A : Matrix (Fin m × Fin n) (Fin m × Fin n) R) (r s : Fin n) :
    firstPartialFun Γ A r s = Γ (crossBlockEntry A r s) := by
  unfold firstPartialFun; rfl

/-- The second partial matrix function $\Gamma_2(A) = [\Gamma(A_{ij})]_{i,j=1}^m \in \mathbb{M}_m$
for a scalar matrix functional $\Gamma : \mathbb{M}_n \to S$. -/
def secondPartialFun {m n : ℕ} {R S : Type*} (Γ : Matrix (Fin n) (Fin n) R → S)
    (A : Matrix (Fin m × Fin n) (Fin m × Fin n) R) : Matrix (Fin m) (Fin m) S :=
  Matrix.of fun i j : Fin m ↦ Γ (blockEntry A i j)

/-- Definitional equation for `secondPartialFun`. -/
theorem secondPartialFun_def {m n : ℕ} {R S : Type*} (Γ : Matrix (Fin n) (Fin n) R → S)
    (A : Matrix (Fin m × Fin n) (Fin m × Fin n) R) :
    secondPartialFun Γ A = Matrix.of fun i j : Fin m ↦ Γ (blockEntry A i j) := by
  unfold secondPartialFun; rfl

/-- Entrywise evaluation of `secondPartialFun`. -/
@[simp, grind =]
theorem secondPartialFun_apply {m n : ℕ} {R S : Type*} (Γ : Matrix (Fin n) (Fin n) R → S)
    (A : Matrix (Fin m × Fin n) (Fin m × Fin n) R) (i j : Fin m) :
    secondPartialFun Γ A i j = Γ (blockEntry A i j) := by
  unfold secondPartialFun; rfl

/-- Exchange identity $\Gamma_1(A) = \Gamma_2(\widetilde{A})$. -/
theorem firstPartialFun_eq_secondPartialFun_blockTranspose {m n : ℕ} {R S : Type*}
    (Γ : Matrix (Fin m) (Fin m) R → S)
    (A : Matrix (Fin m × Fin n) (Fin m × Fin n) R) :
    firstPartialFun Γ A = secondPartialFun Γ (blockTranspose A) := by
  ext r s
  simp only [firstPartialFun_apply, secondPartialFun_apply]
  congr 1

/-- The first partial matrix function $\Gamma_1(A) = [\Gamma(G_{rs})]_{r,s=1}^n \in
\mathbb{M}_n(\mathbb{M}_q)$ for a matrix-valued map $\Gamma : \mathbb{M}_m \to \mathbb{M}_q$. -/
def firstPartialMatrixFun {m n : ℕ} {α R S : Type*}
    (Γ : Matrix (Fin m) (Fin m) R → Matrix α α S)
    (A : Matrix (Fin m × Fin n) (Fin m × Fin n) R) :
    Matrix (Fin n × α) (Fin n × α) S :=
  Matrix.of fun p q : Fin n × α ↦ Γ (crossBlockEntry A p.1 q.1) p.2 q.2

/-- Definitional equation for `firstPartialMatrixFun`. -/
theorem firstPartialMatrixFun_def {m n : ℕ} {α R S : Type*}
    (Γ : Matrix (Fin m) (Fin m) R → Matrix α α S)
    (A : Matrix (Fin m × Fin n) (Fin m × Fin n) R) :
    firstPartialMatrixFun Γ A =
      Matrix.of fun p q : Fin n × α ↦ Γ (crossBlockEntry A p.1 q.1) p.2 q.2 := by
  unfold firstPartialMatrixFun; rfl

/-- Entrywise evaluation of `firstPartialMatrixFun`. -/
@[simp, grind =]
theorem firstPartialMatrixFun_apply {m n : ℕ} {α R S : Type*}
    (Γ : Matrix (Fin m) (Fin m) R → Matrix α α S)
    (A : Matrix (Fin m × Fin n) (Fin m × Fin n) R) (r s : Fin n) (a b : α) :
    firstPartialMatrixFun Γ A (r, a) (s, b) = Γ (crossBlockEntry A r s) a b := by
  unfold firstPartialMatrixFun; rfl

/-- The second partial matrix function $\Gamma_2(A) = [\Gamma(A_{ij})]_{i,j=1}^m \in
\mathbb{M}_m(\mathbb{M}_q)$ for a matrix-valued map $\Gamma : \mathbb{M}_n \to \mathbb{M}_q$. -/
def secondPartialMatrixFun {m n : ℕ} {α R S : Type*}
    (Γ : Matrix (Fin n) (Fin n) R → Matrix α α S)
    (A : Matrix (Fin m × Fin n) (Fin m × Fin n) R) :
    Matrix (Fin m × α) (Fin m × α) S :=
  Matrix.of fun p q : Fin m × α ↦ Γ (blockEntry A p.1 q.1) p.2 q.2

/-- Definitional equation for `secondPartialMatrixFun`. -/
theorem secondPartialMatrixFun_def {m n : ℕ} {α R S : Type*}
    (Γ : Matrix (Fin n) (Fin n) R → Matrix α α S)
    (A : Matrix (Fin m × Fin n) (Fin m × Fin n) R) :
    secondPartialMatrixFun Γ A =
      Matrix.of fun p q : Fin m × α ↦ Γ (blockEntry A p.1 q.1) p.2 q.2 := by
  unfold secondPartialMatrixFun; rfl

/-- Entrywise evaluation of `secondPartialMatrixFun`. -/
@[simp, grind =]
theorem secondPartialMatrixFun_apply {m n : ℕ} {α R S : Type*}
    (Γ : Matrix (Fin n) (Fin n) R → Matrix α α S)
    (A : Matrix (Fin m × Fin n) (Fin m × Fin n) R) (i j : Fin m) (a b : α) :
    secondPartialMatrixFun Γ A (i, a) (j, b) = Γ (blockEntry A i j) a b := by
  unfold secondPartialMatrixFun; rfl

/-- When $\Gamma = \mathrm{tr}$, `firstPartialFun` coincides with `firstPartialTrace`. -/
@[simp]
theorem firstPartialFun_trace {m n : ℕ} {R : Type*} [AddCommMonoid R]
    (A : Matrix (Fin m × Fin n) (Fin m × Fin n) R) :
    firstPartialFun Matrix.trace A = firstPartialTrace A := by
  ext r s
  simp [firstPartialFun_apply, firstPartialTrace_apply, crossBlockEntry_apply, Matrix.trace]

/-- When $\Gamma = \mathrm{tr}$, `secondPartialFun` coincides with `secondPartialTrace`. -/
@[simp]
theorem secondPartialFun_trace {m n : ℕ} {R : Type*} [AddCommMonoid R]
    (A : Matrix (Fin m × Fin n) (Fin m × Fin n) R) :
    secondPartialFun Matrix.trace A = secondPartialTrace A := by
  ext i j
  simp [secondPartialFun_apply, secondPartialTrace_apply, blockEntry_apply, Matrix.trace]

end PartialMatrixDefs

/-! ### Three-matrix tensor-power inequality (Lemma 2.1, Eq. (9)) -/

section Lemma33

/-- **Lemma 2.1 (Eq. (9))**: For positive semidefinite matrices `A, B, C` of the same size and
every integer `1 ≤ r`,
$$\otimes^r(A+B+C) + \otimes^r A + \otimes^r B + \otimes^r C \ge
\otimes^r(A+B) + \otimes^r(A+C) + \otimes^r(B+C).$$ -/
theorem tensorPower_three_ineq {n : ℕ} {A B C : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hC : C.PosSemidef) {r : ℕ} (hr : 1 ≤ r) :
    tensorPower r (A + B) + tensorPower r (A + C) + tensorPower r (B + C) ≤
      tensorPower r (A + B + C) + tensorPower r A + tensorPower r B + tensorPower r C := by
  rw [Matrix.le_iff]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hr)
  induction k with
  | zero =>
    have heq : tensorPower 1 (A + B + C) + tensorPower 1 A + tensorPower 1 B + tensorPower 1 C -
        (tensorPower 1 (A + B) + tensorPower 1 (A + C) + tensorPower 1 (B + C)) = 0 := by
      ext v u
      simp only [tensorPower_apply, Fin.prod_univ_one, Matrix.sub_apply, Matrix.add_apply,
        Matrix.zero_apply]
      ring
    rw [heq]
    exact Matrix.PosSemidef.zero
  | succ k ih =>
    have hk1 : 1 ≤ k + 1 := Nat.succ_pos k
    let e := (Fin.consEquiv (fun _ : Fin (k + 1 + 1) ↦ Fin n)).symm
    rw [← posSemidef_reindex e]
    have hsplit : Matrix.reindex e e (tensorPower (k + 1 + 1) (A + B + C) +
        tensorPower (k + 1 + 1) A + tensorPower (k + 1 + 1) B + tensorPower (k + 1 + 1) C -
        (tensorPower (k + 1 + 1) (A + B) + tensorPower (k + 1 + 1) (A + C) +
          tensorPower (k + 1 + 1) (B + C))) =
        ((A + B + C) ⊗ₖ tensorPower (k + 1) (A + B + C)) +
          (A ⊗ₖ tensorPower (k + 1) A) + (B ⊗ₖ tensorPower (k + 1) B) +
          (C ⊗ₖ tensorPower (k + 1) C) -
        (((A + B) ⊗ₖ tensorPower (k + 1) (A + B)) +
          ((A + C) ⊗ₖ tensorPower (k + 1) (A + C)) +
          ((B + C) ⊗ₖ tensorPower (k + 1) (B + C))) := by
      ext ⟨i, v⟩ ⟨j, u⟩
      have hcons : ∀ (a : Fin n) (w : Fin (k + 1) → Fin n),
          (Fin.consEquiv (fun _ : Fin (k + 1 + 1) ↦ Fin n)) (a, w) = Fin.cons a w := fun _ _ ↦ rfl
      simp only [e, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.sub_apply,
        Matrix.add_apply, tensorPower_apply, Matrix.kroneckerMap_apply, Equiv.symm_symm,
        hcons, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [hsplit]
    let S := A + B + C
    let Δ := tensorPower (k + 1) S + tensorPower (k + 1) A + tensorPower (k + 1) B +
        tensorPower (k + 1) C -
      (tensorPower (k + 1) (A + B) + tensorPower (k + 1) (A + C) + tensorPower (k + 1) (B + C))
    let R₁ := C ⊗ₖ (tensorPower (k + 1) (A + B) - (tensorPower (k + 1) A + tensorPower (k + 1) B))
    let R₂ := B ⊗ₖ (tensorPower (k + 1) (A + C) - (tensorPower (k + 1) A + tensorPower (k + 1) C))
    let R₃ := A ⊗ₖ (tensorPower (k + 1) (B + C) - (tensorPower (k + 1) B + tensorPower (k + 1) C))
    have hid : (S ⊗ₖ tensorPower (k + 1) S) + (A ⊗ₖ tensorPower (k + 1) A) +
        (B ⊗ₖ tensorPower (k + 1) B) + (C ⊗ₖ tensorPower (k + 1) C) -
        (((A + B) ⊗ₖ tensorPower (k + 1) (A + B)) +
          ((A + C) ⊗ₖ tensorPower (k + 1) (A + C)) +
          ((B + C) ⊗ₖ tensorPower (k + 1) (B + C))) =
        (S ⊗ₖ Δ) + R₁ + R₂ + R₃ := by
      ext p q
      simp only [Δ, S, R₁, R₂, R₃, Matrix.sub_apply, Matrix.add_apply, Matrix.kroneckerMap_apply]
      ring
    rw [hid]
    have hΔ : Δ.PosSemidef := ih hk1
    have hS : S.PosSemidef := (hA.add hB).add hC
    have hR₁ : R₁.PosSemidef :=
      hC.kronecker (Matrix.le_iff.mp (tensorPower_superadd hA hB hk1))
    have hR₂ : R₂.PosSemidef :=
      hB.kronecker (Matrix.le_iff.mp (tensorPower_superadd hA hC hk1))
    have hR₃ : R₃.PosSemidef :=
      hA.kronecker (Matrix.le_iff.mp (tensorPower_superadd hB hC hk1))
    exact (((hS.kronecker hΔ).add hR₁).add hR₂).add hR₃

/-- Supporting analogue of Lemma 2.1 for $\wedge^r$: for positive semidefinite matrices `A, B, C`
and `1 ≤ r`,
$$\wedge^r(A+B+C) + \wedge^r A + \wedge^r B + \wedge^r C \ge
\wedge^r(A+B) + \wedge^r(A+C) + \wedge^r(B+C).$$ -/
theorem antisymmPower_three_ineq {n : ℕ} {A B C : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hC : C.PosSemidef) {r : ℕ} (hr : 1 ≤ r) :
    antisymmPower r (A + B) + antisymmPower r (A + C) + antisymmPower r (B + C) ≤
      antisymmPower r (A + B + C) + antisymmPower r A + antisymmPower r B + antisymmPower r C := by
  rw [Matrix.le_iff]
  simp only [antisymmPower_eq_conj]
  have hid : (antisymmIsoEmbed r n)ᴴ * tensorPower r (A + B + C) * antisymmIsoEmbed r n +
      (antisymmIsoEmbed r n)ᴴ * tensorPower r A * antisymmIsoEmbed r n +
      (antisymmIsoEmbed r n)ᴴ * tensorPower r B * antisymmIsoEmbed r n +
      (antisymmIsoEmbed r n)ᴴ * tensorPower r C * antisymmIsoEmbed r n -
      ((antisymmIsoEmbed r n)ᴴ * tensorPower r (A + B) * antisymmIsoEmbed r n +
        (antisymmIsoEmbed r n)ᴴ * tensorPower r (A + C) * antisymmIsoEmbed r n +
        (antisymmIsoEmbed r n)ᴴ * tensorPower r (B + C) * antisymmIsoEmbed r n) =
      (antisymmIsoEmbed r n)ᴴ *
        (tensorPower r (A + B + C) + tensorPower r A + tensorPower r B + tensorPower r C -
          (tensorPower r (A + B) + tensorPower r (A + C) + tensorPower r (B + C))) *
        antisymmIsoEmbed r n := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul]
  rw [hid]
  exact (Matrix.le_iff.mp (tensorPower_three_ineq hA hB hC hr)).conjTranspose_mul_mul_same
    (antisymmIsoEmbed r n)

/-- Supporting analogue of Lemma 2.1 for $\vee^r$: for positive semidefinite matrices `A, B, C`
and `1 ≤ r`,
$$\vee^r(A+B+C) + \vee^r A + \vee^r B + \vee^r C \ge
\vee^r(A+B) + \vee^r(A+C) + \vee^r(B+C).$$ -/
theorem symmPower_three_ineq {n : ℕ} {A B C : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hC : C.PosSemidef) {r : ℕ} (hr : 1 ≤ r) :
    symmPower r (A + B) + symmPower r (A + C) + symmPower r (B + C) ≤
      symmPower r (A + B + C) + symmPower r A + symmPower r B + symmPower r C := by
  rw [Matrix.le_iff]
  simp only [symmPower_def]
  have hid : (symmIsoEmbed r n)ᴴ * tensorPower r (A + B + C) * symmIsoEmbed r n +
      (symmIsoEmbed r n)ᴴ * tensorPower r A * symmIsoEmbed r n +
      (symmIsoEmbed r n)ᴴ * tensorPower r B * symmIsoEmbed r n +
      (symmIsoEmbed r n)ᴴ * tensorPower r C * symmIsoEmbed r n -
      ((symmIsoEmbed r n)ᴴ * tensorPower r (A + B) * symmIsoEmbed r n +
        (symmIsoEmbed r n)ᴴ * tensorPower r (A + C) * symmIsoEmbed r n +
        (symmIsoEmbed r n)ᴴ * tensorPower r (B + C) * symmIsoEmbed r n) =
      (symmIsoEmbed r n)ᴴ *
        (tensorPower r (A + B + C) + tensorPower r A + tensorPower r B + tensorPower r C -
          (tensorPower r (A + B) + tensorPower r (A + C) + tensorPower r (B + C))) *
        symmIsoEmbed r n := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul]
  rw [hid]
  exact (Matrix.le_iff.mp (tensorPower_three_ineq hA hB hC hr)).conjTranspose_mul_mul_same
    (symmIsoEmbed r n)

end Lemma33

/-! ### Principal submatrix property of block Kronecker powers (Lemma 2.2) -/

section Lemma34

/-- Canonical injective index embedding `(Fin m × (Fin r → Fin n)) ↪ (Fin r → Fin m × Fin n)`
for `1 ≤ r`, realizing $[\otimes^r A_{ij}]_{i,j=1}^m$ as a principal submatrix of $\otimes^r A$.
-/
def blockTensorPowerEmbed {m n r : ℕ} (hr : 1 ≤ r) :
    (Fin m × (Fin r → Fin n)) ↪ (Fin r → Fin m × Fin n) where
  toFun p k := (p.1, p.2 k)
  inj' := by
    rintro ⟨i₁, v₁⟩ ⟨i₂, v₂⟩ h
    have hi : i₁ = i₂ := congrArg (fun f ↦ (f ⟨0, hr⟩).1) h
    have hv : v₁ = v₂ := funext fun k ↦ congrArg (fun f ↦ (f k).2) h
    exact Prod.ext hi hv

/-- Evaluation of `blockTensorPowerEmbed`. -/
@[simp, grind =]
theorem blockTensorPowerEmbed_apply {m n r : ℕ} (hr : 1 ≤ r)
    (p : Fin m × (Fin r → Fin n)) (k : Fin r) :
    blockTensorPowerEmbed hr p k = (p.1, p.2 k) := by
  unfold blockTensorPowerEmbed; rfl

/-- **Lemma 2.2**: For any block matrix $A \in \mathbb{M}_m(\mathbb{M}_n)$ and `1 ≤ r`,
$[\otimes^r A_{ij}]_{i,j=1}^m$ is a principal submatrix of $\otimes^r A$. -/
theorem secondPartialMatrixFun_tensorPower_eq_submatrix {m n r : ℕ} {R : Type*} [CommMonoid R]
    (hr : 1 ≤ r) (A : Matrix (Fin m × Fin n) (Fin m × Fin n) R) :
    secondPartialMatrixFun (tensorPower r) A =
      (tensorPower r A).submatrix (blockTensorPowerEmbed hr) (blockTensorPowerEmbed hr) := by
  ext ⟨i, v⟩ ⟨j, u⟩
  simp [secondPartialMatrixFun_apply, tensorPower_apply, blockEntry_apply]

/-- If `M : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ` is positive semidefinite and `1 ≤ r`, then
`secondPartialMatrixFun (tensorPower r) M` is positive semidefinite. -/
theorem posSemidef_secondPartialMatrixFun_tensorPower {m n r : ℕ}
    {M : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ} (hM : M.PosSemidef) (hr : 1 ≤ r) :
    (secondPartialMatrixFun (tensorPower r) M).PosSemidef := by
  let e : Fin m × Fin n ≃ Fin (m * n) := finProdFinEquiv
  have hMe : (M.reindex e e).PosSemidef := (posSemidef_reindex e).mpr hM
  have hsub :
      (tensorPower r M).submatrix (blockTensorPowerEmbed hr) (blockTensorPowerEmbed hr) =
      (tensorPower r (M.reindex e e)).submatrix
        (fun p k ↦ e (blockTensorPowerEmbed hr p k))
        (fun p k ↦ e (blockTensorPowerEmbed hr p k)) := by
    ext p q
    simp [tensorPower_apply, Matrix.reindex_apply]
  rw [secondPartialMatrixFun_tensorPower_eq_submatrix hr, hsub]
  exact (posSemidef_tensorPower hMe r).submatrix _

end Lemma34

/-! ### Quadratic-form bridge from block Kronecker powers to partial functionals -/

section QuadraticBridge

private lemma quad_block_sum_eq {m n r : ℕ} {ι : Type*} [Fintype ι]
    (W : ι → (Fin r → Fin n) → ℂ)
    (K : Fin m → Fin m → Matrix (Fin r → Fin n) (Fin r → Fin n) ℂ) (x : Fin m → ℂ) :
    (∑ i : Fin m, star (x i) * ∑ j : Fin m, (∑ α : ι, star (W α) ⬝ᵥ (K i j *ᵥ W α)) * x j) =
      ∑ α : ι,
        let z : Fin m × (Fin r → Fin n) → ℂ := fun p ↦ x p.1 * W α p.2
        star z ⬝ᵥ ((Matrix.of fun p q : Fin m × (Fin r → Fin n) ↦ K p.1 q.1 p.2 q.2) *ᵥ z) := by
  dsimp only
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.of_apply,
    Finset.mul_sum, Finset.sum_mul, Fintype.sum_prod_type, star_mul']
  conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun u _ ↦ ?_
  ring

private lemma posSemidef_secondPartialFun_of_quadratic {m n r : ℕ} {ι : Type*} [Fintype ι]
    (hr : 1 ≤ r) (W : ι → (Fin r → Fin n) → ℂ)
    {M : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ} (hM : M.PosSemidef) :
    (secondPartialFun (fun X : Matrix (Fin n) (Fin n) ℂ ↦
      ∑ α : ι, star (W α) ⬝ᵥ (tensorPower r X *ᵥ W α)) M).PosSemidef := by
  have hblk : (secondPartialMatrixFun (tensorPower r) M).PosSemidef :=
    posSemidef_secondPartialMatrixFun_tensorPower hM hr
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, secondPartialFun_apply, star_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have hherm_blk : (tensorPower r (blockEntry M j i))ᴴ = tensorPower r (blockEntry M i j) := by
      ext v u
      simp only [Matrix.conjTranspose_apply, tensorPower_apply, blockEntry_apply, star_prod]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      exact hM.isHermitian.apply (i, v k) (j, u k)
    have hinner : star (star (W α) ⬝ᵥ (tensorPower r (blockEntry M j i) *ᵥ W α)) =
        star (W α) ⬝ᵥ ((tensorPower r (blockEntry M j i))ᴴ *ᵥ W α) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.conjTranspose_apply,
        Finset.mul_sum, star_sum, star_mul', star_star]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
      ring
    rw [hinner, hherm_blk]
  · have hR : secondPartialMatrixFun (tensorPower r) M =
        Matrix.of fun p q : Fin m × (Fin r → Fin n) ↦
          tensorPower r (blockEntry M p.1 q.1) p.2 q.2 := by
      ext ⟨i, v⟩ ⟨j, u⟩
      simp [secondPartialMatrixFun_apply]
    have hsum_eq : star x ⬝ᵥ
        (secondPartialFun (fun X : Matrix (Fin n) (Fin n) ℂ ↦
          ∑ α : ι, star (W α) ⬝ᵥ (tensorPower r X *ᵥ W α)) M *ᵥ x) =
        ∑ α : ι,
          let z : Fin m × (Fin r → Fin n) → ℂ := fun p ↦ x p.1 * W α p.2
          star z ⬝ᵥ (secondPartialMatrixFun (tensorPower r) M *ᵥ z) := by
      rw [hR]
      simpa only [dotProduct, Matrix.mulVec, Pi.star_apply, secondPartialFun_apply] using
        quad_block_sum_eq W (fun i j ↦ tensorPower r (blockEntry M i j)) x
    rw [hsum_eq]
    refine Finset.sum_nonneg fun α _ ↦ ?_
    exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp hblk).2
      (fun p : Fin m × (Fin r → Fin n) ↦ x p.1 * W α p.2)

/-- Quadratic-form representation of `powerSumTrace r` via standard basis tensors. -/
theorem powerSumTrace_eq_quadratic {n : ℕ} (r : ℕ) (X : Matrix (Fin n) (Fin n) ℂ) :
    powerSumTrace r X =
      ∑ v : Fin r → Fin n, star (Pi.single v (1 : ℂ)) ⬝ᵥ (tensorPower r X *ᵥ Pi.single v 1) := by
  rw [← trace_tensorPower]
  simp only [Matrix.trace, Matrix.diag, dotProduct, Matrix.mulVec, Pi.star_apply]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Finset.sum_eq_single v]
  · rw [Finset.sum_eq_single v]
    · simp
    · intro u _ huv; simp [huv]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro w _ hwv; simp [hwv]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Quadratic-form representation of `elemSymmTrace r` via `antisymmIsoEmbed`. -/
theorem elemSymmTrace_eq_quadratic {n : ℕ} (r : ℕ) (X : Matrix (Fin n) (Fin n) ℂ) :
    elemSymmTrace r X =
      ∑ I : Fin r ↪o Fin n,
        star (fun v : Fin r → Fin n ↦ antisymmIsoEmbed r n v I) ⬝ᵥ
          (tensorPower r X *ᵥ fun v : Fin r → Fin n ↦ antisymmIsoEmbed r n v I) := by
  rw [elemSymmTrace_def, antisymmPower_eq_conj]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct,
    Matrix.mulVec, Pi.star_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  ring

/-- Quadratic-form representation of `completeSymmTrace r` via `symmIsoEmbed`. -/
theorem completeSymmTrace_eq_quadratic {n : ℕ} (r : ℕ) (X : Matrix (Fin n) (Fin n) ℂ) :
    completeSymmTrace r X =
      ∑ s : Sym (Fin n) r,
        star (fun v : Fin r → Fin n ↦ symmIsoEmbed r n v s) ⬝ᵥ
          (tensorPower r X *ᵥ fun v : Fin r → Fin n ↦ symmIsoEmbed r n v s) := by
  rw [completeSymmTrace_def, symmPower_def]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct,
    Matrix.mulVec, Pi.star_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  ring

private lemma posSemidef_secondPartialFun_powerSumTrace_aux {m n r : ℕ} (hr : 1 ≤ r)
    {M : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ} (hM : M.PosSemidef) :
    (secondPartialFun (powerSumTrace r) M).PosSemidef := by
  have heq : secondPartialFun (powerSumTrace r) M =
      secondPartialFun (fun X : Matrix (Fin n) (Fin n) ℂ ↦
        ∑ v : Fin r → Fin n,
          star (Pi.single v (1 : ℂ)) ⬝ᵥ (tensorPower r X *ᵥ Pi.single v 1)) M := by
    ext i j
    exact powerSumTrace_eq_quadratic r (blockEntry M i j)
  rw [heq]
  exact posSemidef_secondPartialFun_of_quadratic hr (fun v ↦ Pi.single v 1) hM

private lemma posSemidef_secondPartialFun_elemSymmTrace_aux {m n r : ℕ} (hr : 1 ≤ r)
    {M : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ} (hM : M.PosSemidef) :
    (secondPartialFun (elemSymmTrace r) M).PosSemidef := by
  have heq : secondPartialFun (elemSymmTrace r) M =
      secondPartialFun (fun X : Matrix (Fin n) (Fin n) ℂ ↦
        ∑ I : Fin r ↪o Fin n,
          star (fun v : Fin r → Fin n ↦ antisymmIsoEmbed r n v I) ⬝ᵥ
            (tensorPower r X *ᵥ fun v : Fin r → Fin n ↦ antisymmIsoEmbed r n v I)) M := by
    ext i j
    exact elemSymmTrace_eq_quadratic r (blockEntry M i j)
  rw [heq]
  exact posSemidef_secondPartialFun_of_quadratic hr (fun I v ↦ antisymmIsoEmbed r n v I) hM

private lemma posSemidef_secondPartialFun_completeSymmTrace_aux {m n r : ℕ} (hr : 1 ≤ r)
    {M : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ} (hM : M.PosSemidef) :
    (secondPartialFun (completeSymmTrace r) M).PosSemidef := by
  have heq : secondPartialFun (completeSymmTrace r) M =
      secondPartialFun (fun X : Matrix (Fin n) (Fin n) ℂ ↦
        ∑ s : Sym (Fin n) r,
          star (fun v : Fin r → Fin n ↦ symmIsoEmbed r n v s) ⬝ᵥ
            (tensorPower r X *ᵥ fun v : Fin r → Fin n ↦ symmIsoEmbed r n v s)) M := by
    ext i j
    exact completeSymmTrace_eq_quadratic r (blockEntry M i j)
  rw [heq]
  exact posSemidef_secondPartialFun_of_quadratic hr (fun s v ↦ symmIsoEmbed r n v s) hM

private lemma posSemidef_secondPartialFun_det_aux {m n : ℕ}
    {M : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ} (hM : M.PosSemidef) :
    (secondPartialFun Matrix.det M).PosSemidef := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have heq : secondPartialFun Matrix.det M = Matrix.of fun _ _ : Fin m ↦ (1 : ℂ) := by
      ext i j
      simp [secondPartialFun_apply]
    rw [heq]
    exact TauCeti.posSemidef_const_one
  · have heq : secondPartialFun Matrix.det M = secondPartialFun (elemSymmTrace n) M := by
      ext i j
      simp [secondPartialFun_apply]
    rw [heq]
    exact posSemidef_secondPartialFun_elemSymmTrace_aux hn hM

private lemma isIrreducible_trivial (G : Type*) [Group G] :
    Representation.IsIrreducible (Representation.trivial ℂ G ℂ) where
  exists_pair_ne := ⟨⊥, ⊤, fun h ↦ by
    have h1 : (1 : ℂ) ∈ (⊤ : Subrepresentation (Representation.trivial ℂ G ℂ)) := trivial
    rw [← h] at h1
    exact one_ne_zero h1⟩
  eq_bot_or_eq_top U := by
    by_cases hU : U = ⊥
    · exact Or.inl hU
    · refine Or.inr (le_antisymm le_top fun y _ ↦ ?_)
      have hne : ∃ x ∈ U, x ≠ (0 : ℂ) := by
        by_contra hall
        push Not at hall
        apply hU
        exact le_antisymm (fun x hx ↦ hall x hx) bot_le
      obtain ⟨x, hxU, hx0⟩ := hne
      have hsmul : (y / x) • x ∈ U.toSubmodule := U.toSubmodule.smul_mem (y / x) hxU
      rw [smul_eq_mul, div_mul_cancel₀ y hx0] at hsmul
      exact hsmul

private lemma posSemidef_secondPartialFun_genMatrixFun_aux {m n : ℕ}
    (G : Subgroup (Equiv.Perm (Fin n))) [Fintype G]
    {W : Type*} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (ρ : Representation ℂ G W) [Representation.IsIrreducible ρ]
    {M : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ} (hM : M.PosSemidef) :
    (secondPartialFun (genMatrixFun G (fun σ ↦ ρ.character σ)) M).PosSemidef := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have huniv : (Finset.univ : Finset G) = {1} :=
      Finset.eq_singleton_iff_unique_mem.mpr
        ⟨Finset.mem_univ 1, fun g _ ↦ Subtype.ext (Equiv.ext fun x ↦ x.elim0)⟩
    have heq : secondPartialFun (genMatrixFun G (fun σ ↦ ρ.character σ)) M =
        (Module.finrank ℂ W : ℂ) • (Matrix.of fun _ _ : Fin m ↦ (1 : ℂ)) := by
      ext i j
      simp only [secondPartialFun_apply, genMatrixFun_def, huniv, Finset.sum_singleton,
        ρ.char_one, Finset.univ_eq_empty, Finset.prod_empty, mul_one,
        Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    rw [heq]
    refine TauCeti.posSemidef_const_one.smul ?_
    exact Complex.nonneg_iff.mpr ⟨Nat.cast_nonneg _, by simp⟩
  · let eStar := symmetrizerVec G (Module.finrank ℂ W) (fun σ ↦ ρ.character σ)
    let c : ℂ := (Fintype.card G : ℂ) / (Module.finrank ℂ W : ℂ)
    have hc : 0 ≤ c := by
      rw [Complex.nonneg_iff]
      refine ⟨?_, ?_⟩
      · simp only [c, ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_re]
        positivity
      · simp only [c, ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_im]
    have hMT : Mᵀ.PosSemidef := hM.transpose
    have hquad_psd := posSemidef_secondPartialFun_of_quadratic hn (fun _ : Unit ↦ eStar) hMT
    have heq : secondPartialFun (genMatrixFun G (fun σ ↦ ρ.character σ)) M =
        c • (secondPartialFun (fun X : Matrix (Fin n) (Fin n) ℂ ↦
          ∑ _ : Unit, star eStar ⬝ᵥ (tensorPower n X *ᵥ eStar)) Mᵀ)ᵀ := by
      ext i j
      have hblkT : (blockEntry Mᵀ j i)ᵀ = blockEntry M i j := by
        ext r s; simp [blockEntry_apply, Matrix.transpose_apply]
      simp only [secondPartialFun_apply, Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul,
        Finset.univ_unique, Finset.sum_singleton, c, eStar]
      have hms := genMatrixFun_transpose_eq G ρ (blockEntry Mᵀ j i)
      rwa [hblkT] at hms
    rw [heq]
    exact hquad_psd.transpose.smul hc

private lemma posSemidef_secondPartialFun_permanent_aux {m n : ℕ}
    {M : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ} (hM : M.PosSemidef) :
    (secondPartialFun Matrix.permanent M).PosSemidef := by
  let G := (⊤ : Subgroup (Equiv.Perm (Fin n)))
  let : Fintype G := Subtype.fintype (fun _ ↦ True)
  let ρ := Representation.trivial ℂ G ℂ
  have hirr : Representation.IsIrreducible ρ := isIrreducible_trivial G
  have heq : secondPartialFun Matrix.permanent M =
      secondPartialFun (genMatrixFun G (fun σ ↦ ρ.character σ)) M := by
    ext i j
    have hchar : (fun σ : G ↦ ρ.character σ) = fun _ ↦ (1 : ℂ) := by
      ext σ
      have h1 : (Representation.trivial ℂ G ℂ) σ = 1 := rfl
      rw [Representation.character, h1, LinearMap.trace_one, Module.finrank_self, Nat.cast_one]
    simp only [secondPartialFun_apply, hchar]
    exact (genMatrixFun_top_one (blockEntry M i j)).symm
  rw [heq]
  exact posSemidef_secondPartialFun_genMatrixFun_aux G ρ hM

end QuadraticBridge

/-! ### Section 2: Positivity of $\Gamma_1(A)$ and $\Gamma_2(A)$ -/

section Proposition32

/-- Positivity of the first partial trace (Section 2, `main.tex:252-253`): if
$A \in \mathbb{M}_m(\mathbb{M}_n)$ is positive semidefinite, then $\mathrm{tr}_1(A) \ge 0$. -/
theorem posSemidef_firstPartialFun_trace {m n : ℕ}
    {A : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ} (hA : A.PosSemidef) :
    (firstPartialFun Matrix.trace A).PosSemidef := by
  rw [firstPartialFun_trace]
  exact posSemidef_firstPartialTrace hA

/-- Positivity of the second partial trace (Section 2, `main.tex:255-258`):
$\mathrm{tr}_2(A) \ge 0$. -/
theorem posSemidef_secondPartialFun_trace {m n : ℕ}
    {A : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ} (hA : A.PosSemidef) :
    (secondPartialFun Matrix.trace A).PosSemidef := by
  rw [secondPartialFun_trace]
  exact posSemidef_secondPartialTrace hA

/-- Positivity of the first partial determinant (Section 2): $\det_1(A) \ge 0$. -/
theorem posSemidef_firstPartialFun_det {m n : ℕ}
    {A : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ} (hA : A.PosSemidef) :
    (firstPartialFun Matrix.det A).PosSemidef :=
  posSemidef_secondPartialFun_det_aux (posSemidef_blockTranspose_iff.mpr hA)

/-- Positivity of the second partial determinant (Section 2, `main.tex:256-258`):
$\det_2(A) \ge 0$. -/
theorem posSemidef_secondPartialFun_det {m n : ℕ}
    {A : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ} (hA : A.PosSemidef) :
    (secondPartialFun Matrix.det A).PosSemidef :=
  posSemidef_secondPartialFun_det_aux hA

/-- Positivity of the first partial permanent (Section 2): $\mathrm{per}_1(A) \ge 0$. -/
theorem posSemidef_firstPartialFun_permanent {m n : ℕ}
    {A : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ} (hA : A.PosSemidef) :
    (firstPartialFun Matrix.permanent A).PosSemidef :=
  @posSemidef_secondPartialFun_permanent_aux n m (blockTranspose A)
    (posSemidef_blockTranspose_iff.mpr hA)

/-- Positivity of the second partial permanent (Section 2): $\mathrm{per}_2(A) \ge 0$. -/
theorem posSemidef_secondPartialFun_permanent {m n : ℕ}
    {A : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ} (hA : A.PosSemidef) :
    (secondPartialFun Matrix.permanent A).PosSemidef :=
  @posSemidef_secondPartialFun_permanent_aux m n A hA

/-- Positivity of the first partial generalized matrix function (Section 2):
$(\mathrm{d}_\chi^G)_1(A) \ge 0$. -/
theorem posSemidef_firstPartialFun_genMatrixFun {m n : ℕ}
    (G : Subgroup (Equiv.Perm (Fin m))) [Fintype G]
    {W : Type*} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (ρ : Representation ℂ G W) [Representation.IsIrreducible ρ]
    {A : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ} (hA : A.PosSemidef) :
    (firstPartialFun (genMatrixFun G (fun σ ↦ ρ.character σ)) A).PosSemidef :=
  posSemidef_secondPartialFun_genMatrixFun_aux G ρ (posSemidef_blockTranspose_iff.mpr hA)

/-- Positivity of the second partial generalized matrix function (Section 2, `main.tex:259-262`):
$(\mathrm{d}_\chi^G)_2(A) \ge 0$. -/
theorem posSemidef_secondPartialFun_genMatrixFun {m n : ℕ}
    (G : Subgroup (Equiv.Perm (Fin n))) [Fintype G]
    {W : Type*} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (ρ : Representation ℂ G W) [Representation.IsIrreducible ρ]
    {A : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ} (hA : A.PosSemidef) :
    (secondPartialFun (genMatrixFun G (fun σ ↦ ρ.character σ)) A).PosSemidef :=
  posSemidef_secondPartialFun_genMatrixFun_aux G ρ hA

/-- Supporting positivity for $\Gamma = p_r$ (first partial function): $(p_r)_1(A) \ge 0$. -/
theorem posSemidef_firstPartialFun_powerSumTrace {m n r : ℕ} (hr : 1 ≤ r)
    {A : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ} (hA : A.PosSemidef) :
    (firstPartialFun (powerSumTrace r) A).PosSemidef :=
  posSemidef_secondPartialFun_powerSumTrace_aux hr (posSemidef_blockTranspose_iff.mpr hA)

/-- Supporting positivity for $\Gamma = p_r$ (second partial function): $(p_r)_2(A) \ge 0$. -/
theorem posSemidef_secondPartialFun_powerSumTrace {m n r : ℕ} (hr : 1 ≤ r)
    {A : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ} (hA : A.PosSemidef) :
    (secondPartialFun (powerSumTrace r) A).PosSemidef :=
  posSemidef_secondPartialFun_powerSumTrace_aux hr hA

/-- Supporting positivity for $\Gamma = e_r$ (first partial function): $(e_r)_1(A) \ge 0$. -/
theorem posSemidef_firstPartialFun_elemSymmTrace {m n r : ℕ} (hr : 1 ≤ r)
    {A : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ} (hA : A.PosSemidef) :
    (firstPartialFun (elemSymmTrace r) A).PosSemidef :=
  posSemidef_secondPartialFun_elemSymmTrace_aux hr (posSemidef_blockTranspose_iff.mpr hA)

/-- Supporting positivity for $\Gamma = e_r$ (second partial function): $(e_r)_2(A) \ge 0$. -/
theorem posSemidef_secondPartialFun_elemSymmTrace {m n r : ℕ} (hr : 1 ≤ r)
    {A : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ} (hA : A.PosSemidef) :
    (secondPartialFun (elemSymmTrace r) A).PosSemidef :=
  posSemidef_secondPartialFun_elemSymmTrace_aux hr hA

/-- Supporting positivity for $\Gamma = s_r$ (first partial function): $(s_r)_1(A) \ge 0$. -/
theorem posSemidef_firstPartialFun_completeSymmTrace {m n r : ℕ} (hr : 1 ≤ r)
    {A : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ} (hA : A.PosSemidef) :
    (firstPartialFun (completeSymmTrace r) A).PosSemidef :=
  posSemidef_secondPartialFun_completeSymmTrace_aux hr (posSemidef_blockTranspose_iff.mpr hA)

/-- Supporting positivity for $\Gamma = s_r$ (second partial function): $(s_r)_2(A) \ge 0$. -/
theorem posSemidef_secondPartialFun_completeSymmTrace {m n r : ℕ} (hr : 1 ≤ r)
    {A : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ} (hA : A.PosSemidef) :
    (secondPartialFun (completeSymmTrace r) A).PosSemidef :=
  posSemidef_secondPartialFun_completeSymmTrace_aux hr hA

end Proposition32

/-! ### Theorem 2.3 (Eqs. (10)–(11)), Corollaries 2.4–2.5, and Supporting Extensions -/

section Theorem35

private lemma secondPartialFun_three_ineq_of_quadratic {m n r : ℕ} {ι : Type*} [Fintype ι]
    (hr : 1 ≤ r) (W : ι → (Fin r → Fin n) → ℂ)
    {A B C : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hC : C.PosSemidef) :
    let Γ := fun X : Matrix (Fin n) (Fin n) ℂ ↦
      ∑ α : ι, star (W α) ⬝ᵥ (tensorPower r X *ᵥ W α)
    secondPartialFun Γ (A + B) + secondPartialFun Γ (A + C) + secondPartialFun Γ (B + C) ≤
      secondPartialFun Γ (A + B + C) + secondPartialFun Γ A + secondPartialFun Γ B +
        secondPartialFun Γ C := by
  intro Γ
  rw [Matrix.le_iff]
  let e : Fin m × Fin n ≃ Fin (m * n) := finProdFinEquiv
  let Δe := tensorPower r (A.reindex e e + B.reindex e e + C.reindex e e) +
      tensorPower r (A.reindex e e) + tensorPower r (B.reindex e e) +
      tensorPower r (C.reindex e e) -
    (tensorPower r (A.reindex e e + B.reindex e e) +
      tensorPower r (A.reindex e e + C.reindex e e) +
      tensorPower r (B.reindex e e + C.reindex e e))
  have hΔe : Δe.PosSemidef :=
    Matrix.le_iff.mp (tensorPower_three_ineq
      ((posSemidef_reindex e).mpr hA)
      ((posSemidef_reindex e).mpr hB)
      ((posSemidef_reindex e).mpr hC) hr)
  have hblk : (secondPartialMatrixFun (tensorPower r) (A + B + C) +
      secondPartialMatrixFun (tensorPower r) A + secondPartialMatrixFun (tensorPower r) B +
      secondPartialMatrixFun (tensorPower r) C -
      (secondPartialMatrixFun (tensorPower r) (A + B) +
        secondPartialMatrixFun (tensorPower r) (A + C) +
        secondPartialMatrixFun (tensorPower r) (B + C))).PosSemidef := by
    have heq : secondPartialMatrixFun (tensorPower r) (A + B + C) +
        secondPartialMatrixFun (tensorPower r) A + secondPartialMatrixFun (tensorPower r) B +
        secondPartialMatrixFun (tensorPower r) C -
        (secondPartialMatrixFun (tensorPower r) (A + B) +
          secondPartialMatrixFun (tensorPower r) (A + C) +
          secondPartialMatrixFun (tensorPower r) (B + C)) =
        Δe.submatrix
          (fun p k ↦ e (blockTensorPowerEmbed hr p k))
          (fun p k ↦ e (blockTensorPowerEmbed hr p k)) := by
      ext ⟨i, v⟩ ⟨j, u⟩
      simp [Δe, secondPartialMatrixFun_apply, blockTensorPowerEmbed_apply, tensorPower_apply,
        blockEntry_apply, Matrix.reindex_apply]
    rw [heq]
    exact hΔe.submatrix _
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.add_apply,
      secondPartialFun_apply, Γ]
    have hherm : ∀ X : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ, X.PosSemidef →
        ∀ α : ι, star (star (W α) ⬝ᵥ (tensorPower r (blockEntry X j i) *ᵥ W α)) =
          star (W α) ⬝ᵥ (tensorPower r (blockEntry X i j) *ᵥ W α) := by
      intro X hX α
      have hconj : (tensorPower r (blockEntry X j i))ᴴ = tensorPower r (blockEntry X i j) := by
        ext v u
        simp only [Matrix.conjTranspose_apply, tensorPower_apply, blockEntry_apply, star_prod]
        exact Finset.prod_congr rfl fun k _ ↦ hX.isHermitian.apply (i, v k) (j, u k)
      have hinner : star (star (W α) ⬝ᵥ (tensorPower r (blockEntry X j i) *ᵥ W α)) =
          star (W α) ⬝ᵥ ((tensorPower r (blockEntry X j i))ᴴ *ᵥ W α) := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.conjTranspose_apply,
          Finset.mul_sum, star_sum, star_mul', star_star]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
        ring
      rw [hinner, hconj]
    simp only [star_sub, star_add, star_sum, hherm _ ((hA.add hB).add hC), hherm _ hA, hherm _ hB,
      hherm _ hC, hherm _ (hA.add hB), hherm _ (hA.add hC), hherm _ (hB.add hC)]
  · have hsum_eq : star x ⬝ᵥ
        ((secondPartialFun Γ (A + B + C) + secondPartialFun Γ A + secondPartialFun Γ B +
          secondPartialFun Γ C -
          (secondPartialFun Γ (A + B) + secondPartialFun Γ (A + C) + secondPartialFun Γ (B + C))) *ᵥ
          x) =
        ∑ α : ι,
          let z : Fin m × (Fin r → Fin n) → ℂ := fun p ↦ x p.1 * W α p.2
          star z ⬝ᵥ ((secondPartialMatrixFun (tensorPower r) (A + B + C) +
            secondPartialMatrixFun (tensorPower r) A + secondPartialMatrixFun (tensorPower r) B +
            secondPartialMatrixFun (tensorPower r) C -
            (secondPartialMatrixFun (tensorPower r) (A + B) +
              secondPartialMatrixFun (tensorPower r) (A + C) +
              secondPartialMatrixFun (tensorPower r) (B + C))) *ᵥ z) := by
      let K : Fin m → Fin m → Matrix (Fin r → Fin n) (Fin r → Fin n) ℂ := fun i j ↦
        tensorPower r (blockEntry (A + B + C) i j) + tensorPower r (blockEntry A i j) +
          tensorPower r (blockEntry B i j) + tensorPower r (blockEntry C i j) -
        (tensorPower r (blockEntry (A + B) i j) + tensorPower r (blockEntry (A + C) i j) +
          tensorPower r (blockEntry (B + C) i j))
      have hL : ∀ i j : Fin m,
          (secondPartialFun Γ (A + B + C) + secondPartialFun Γ A + secondPartialFun Γ B +
            secondPartialFun Γ C -
            (secondPartialFun Γ (A + B) + secondPartialFun Γ (A + C) +
              secondPartialFun Γ (B + C))) i j =
          ∑ α : ι, star (W α) ⬝ᵥ (K i j *ᵥ W α) := by
        intro i j
        simp only [Γ, K, Matrix.sub_apply, Matrix.add_apply, secondPartialFun_apply,
          Matrix.sub_mulVec, Matrix.add_mulVec, dotProduct_sub, dotProduct_add,
          ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      have hR : (secondPartialMatrixFun (tensorPower r) (A + B + C) +
          secondPartialMatrixFun (tensorPower r) A + secondPartialMatrixFun (tensorPower r) B +
          secondPartialMatrixFun (tensorPower r) C -
          (secondPartialMatrixFun (tensorPower r) (A + B) +
            secondPartialMatrixFun (tensorPower r) (A + C) +
            secondPartialMatrixFun (tensorPower r) (B + C))) =
          Matrix.of fun p q : Fin m × (Fin r → Fin n) ↦ K p.1 q.1 p.2 q.2 := by
        ext ⟨i, v⟩ ⟨j, u⟩
        simp [K, secondPartialMatrixFun_apply]
      rw [hR]
      simpa only [dotProduct, Matrix.mulVec, Pi.star_apply, hL] using quad_block_sum_eq W K x
    rw [hsum_eq]
    refine Finset.sum_nonneg fun α _ ↦ ?_
    exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp hblk).2
      (fun p : Fin m × (Fin r → Fin n) ↦ x p.1 * W α p.2)

/-- Supporting four-term block Loewner inequality ($\Gamma = p_r$, second partial function):
$(p_r)_2(A+B) + (p_r)_2(A+C) + (p_r)_2(B+C) \le (p_r)_2(A+B+C) + (p_r)_2(A) + (p_r)_2(B) +
(p_r)_2(C)$. -/
theorem secondPartialFun_three_ineq_powerSumTrace {m n r : ℕ} (hr : 1 ≤ r)
    {A B C : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hC : C.PosSemidef) :
    secondPartialFun (powerSumTrace r) (A + B) + secondPartialFun (powerSumTrace r) (A + C) +
        secondPartialFun (powerSumTrace r) (B + C) ≤
      secondPartialFun (powerSumTrace r) (A + B + C) + secondPartialFun (powerSumTrace r) A +
        secondPartialFun (powerSumTrace r) B + secondPartialFun (powerSumTrace r) C := by
  have heq : ∀ X : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ,
      secondPartialFun (powerSumTrace r) X =
        secondPartialFun (fun Y : Matrix (Fin n) (Fin n) ℂ ↦
          ∑ v : Fin r → Fin n,
            star (Pi.single v (1 : ℂ)) ⬝ᵥ (tensorPower r Y *ᵥ Pi.single v 1)) X :=
    fun X ↦ by ext i j; exact powerSumTrace_eq_quadratic r (blockEntry X i j)
  simp_rw [heq]
  exact secondPartialFun_three_ineq_of_quadratic hr (fun v ↦ Pi.single v 1) hA hB hC

/-- Supporting four-term block Loewner inequality ($\Gamma = p_r$, first partial function). -/
theorem firstPartialFun_three_ineq_powerSumTrace {m n r : ℕ} (hr : 1 ≤ r)
    {A B C : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hC : C.PosSemidef) :
    firstPartialFun (powerSumTrace r) (A + B) + firstPartialFun (powerSumTrace r) (A + C) +
        firstPartialFun (powerSumTrace r) (B + C) ≤
      firstPartialFun (powerSumTrace r) (A + B + C) + firstPartialFun (powerSumTrace r) A +
        firstPartialFun (powerSumTrace r) B + firstPartialFun (powerSumTrace r) C := by
  simp only [firstPartialFun_eq_secondPartialFun_blockTranspose, blockTranspose_add]
  exact secondPartialFun_three_ineq_powerSumTrace hr
    (posSemidef_blockTranspose_iff.mpr hA) (posSemidef_blockTranspose_iff.mpr hB)
    (posSemidef_blockTranspose_iff.mpr hC)

/-- Supporting four-term block Loewner inequality ($\Gamma = \mathrm{tr}$, second partial
function). -/
theorem secondPartialFun_three_ineq_trace {m n : ℕ}
    {A B C : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hC : C.PosSemidef) :
    secondPartialFun Matrix.trace (A + B) + secondPartialFun Matrix.trace (A + C) +
        secondPartialFun Matrix.trace (B + C) ≤
      secondPartialFun Matrix.trace (A + B + C) + secondPartialFun Matrix.trace A +
        secondPartialFun Matrix.trace B + secondPartialFun Matrix.trace C := by
  have heq : ∀ X : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ,
      secondPartialFun Matrix.trace X = secondPartialFun (powerSumTrace 1) X := by
    intro X; ext i j; simp [secondPartialFun_apply, powerSumTrace_def]
  simp_rw [heq]
  exact secondPartialFun_three_ineq_powerSumTrace (le_refl 1) hA hB hC

/-- Supporting four-term block Loewner inequality ($\Gamma = \mathrm{tr}$, first partial
function). -/
theorem firstPartialFun_three_ineq_trace {m n : ℕ}
    {A B C : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hC : C.PosSemidef) :
    firstPartialFun Matrix.trace (A + B) + firstPartialFun Matrix.trace (A + C) +
        firstPartialFun Matrix.trace (B + C) ≤
      firstPartialFun Matrix.trace (A + B + C) + firstPartialFun Matrix.trace A +
        firstPartialFun Matrix.trace B + firstPartialFun Matrix.trace C := by
  simp only [firstPartialFun_eq_secondPartialFun_blockTranspose, blockTranspose_add]
  exact secondPartialFun_three_ineq_trace
    (posSemidef_blockTranspose_iff.mpr hA) (posSemidef_blockTranspose_iff.mpr hB)
    (posSemidef_blockTranspose_iff.mpr hC)

/-- Supporting four-term block Loewner inequality ($\Gamma = e_r$, second partial function). -/
theorem secondPartialFun_three_ineq_elemSymmTrace {m n r : ℕ} (hr : 1 ≤ r)
    {A B C : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hC : C.PosSemidef) :
    secondPartialFun (elemSymmTrace r) (A + B) + secondPartialFun (elemSymmTrace r) (A + C) +
        secondPartialFun (elemSymmTrace r) (B + C) ≤
      secondPartialFun (elemSymmTrace r) (A + B + C) + secondPartialFun (elemSymmTrace r) A +
        secondPartialFun (elemSymmTrace r) B + secondPartialFun (elemSymmTrace r) C := by
  have heq : ∀ X : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ,
      secondPartialFun (elemSymmTrace r) X =
        secondPartialFun (fun Y : Matrix (Fin n) (Fin n) ℂ ↦
          ∑ I : Fin r ↪o Fin n,
            star (fun v : Fin r → Fin n ↦ antisymmIsoEmbed r n v I) ⬝ᵥ
              (tensorPower r Y *ᵥ fun v : Fin r → Fin n ↦ antisymmIsoEmbed r n v I)) X :=
    fun X ↦ by ext i j; exact elemSymmTrace_eq_quadratic r (blockEntry X i j)
  simp_rw [heq]
  exact secondPartialFun_three_ineq_of_quadratic hr (fun I v ↦ antisymmIsoEmbed r n v I) hA hB hC

/-- Supporting four-term block Loewner inequality ($\Gamma = e_r$, first partial function). -/
theorem firstPartialFun_three_ineq_elemSymmTrace {m n r : ℕ} (hr : 1 ≤ r)
    {A B C : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hC : C.PosSemidef) :
    firstPartialFun (elemSymmTrace r) (A + B) + firstPartialFun (elemSymmTrace r) (A + C) +
        firstPartialFun (elemSymmTrace r) (B + C) ≤
      firstPartialFun (elemSymmTrace r) (A + B + C) + firstPartialFun (elemSymmTrace r) A +
        firstPartialFun (elemSymmTrace r) B + firstPartialFun (elemSymmTrace r) C := by
  simp only [firstPartialFun_eq_secondPartialFun_blockTranspose, blockTranspose_add]
  exact secondPartialFun_three_ineq_elemSymmTrace hr
    (posSemidef_blockTranspose_iff.mpr hA) (posSemidef_blockTranspose_iff.mpr hB)
    (posSemidef_blockTranspose_iff.mpr hC)

/-- **Corollary 2.4 ($\Gamma = \det$, second partial function)**: four-term Loewner inequality
for $\det_2$. -/
theorem secondPartialFun_three_ineq_det {m n : ℕ}
    {A B C : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hC : C.PosSemidef) :
    secondPartialFun Matrix.det (A + B) + secondPartialFun Matrix.det (A + C) +
        secondPartialFun Matrix.det (B + C) ≤
      secondPartialFun Matrix.det (A + B + C) + secondPartialFun Matrix.det A +
        secondPartialFun Matrix.det B + secondPartialFun Matrix.det C := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h1 : ∀ X : Matrix (Fin m × Fin 0) (Fin m × Fin 0) ℂ,
        secondPartialFun Matrix.det X = Matrix.of fun _ _ : Fin m ↦ (1 : ℂ) := by
      intro X; ext i j; simp [secondPartialFun_apply]
    simp_rw [h1]
    rw [Matrix.le_iff]
    let J : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun _ _ ↦ 1
    have hid : ((J + J + J + J) - (J + J + J)) = J := by
      ext i j; simp [J]
    rw [hid]
    exact TauCeti.posSemidef_const_one
  · have heq : ∀ X : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ,
        secondPartialFun Matrix.det X = secondPartialFun (elemSymmTrace n) X := by
      intro X; ext i j; simp [secondPartialFun_apply]
    simp_rw [heq]
    exact secondPartialFun_three_ineq_elemSymmTrace hn hA hB hC

/-- **Corollary 2.4 ($\Gamma = \det$, first partial function)**: four-term Loewner inequality
for $\det_1$. -/
theorem firstPartialFun_three_ineq_det {m n : ℕ}
    {A B C : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hC : C.PosSemidef) :
    firstPartialFun Matrix.det (A + B) + firstPartialFun Matrix.det (A + C) +
        firstPartialFun Matrix.det (B + C) ≤
      firstPartialFun Matrix.det (A + B + C) + firstPartialFun Matrix.det A +
        firstPartialFun Matrix.det B + firstPartialFun Matrix.det C := by
  simp only [firstPartialFun_eq_secondPartialFun_blockTranspose, blockTranspose_add]
  exact secondPartialFun_three_ineq_det
    (posSemidef_blockTranspose_iff.mpr hA) (posSemidef_blockTranspose_iff.mpr hB)
    (posSemidef_blockTranspose_iff.mpr hC)

/-- Supporting four-term block Loewner inequality ($\Gamma = s_r$, second partial function). -/
theorem secondPartialFun_three_ineq_completeSymmTrace {m n r : ℕ} (hr : 1 ≤ r)
    {A B C : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hC : C.PosSemidef) :
    secondPartialFun (completeSymmTrace r) (A + B) +
        secondPartialFun (completeSymmTrace r) (A + C) +
        secondPartialFun (completeSymmTrace r) (B + C) ≤
      secondPartialFun (completeSymmTrace r) (A + B + C) +
        secondPartialFun (completeSymmTrace r) A +
        secondPartialFun (completeSymmTrace r) B +
        secondPartialFun (completeSymmTrace r) C := by
  have heq : ∀ X : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ,
      secondPartialFun (completeSymmTrace r) X =
        secondPartialFun (fun Y : Matrix (Fin n) (Fin n) ℂ ↦
          ∑ s : Sym (Fin n) r,
            star (fun v : Fin r → Fin n ↦ symmIsoEmbed r n v s) ⬝ᵥ
              (tensorPower r Y *ᵥ fun v : Fin r → Fin n ↦ symmIsoEmbed r n v s)) X :=
    fun X ↦ by ext i j; exact completeSymmTrace_eq_quadratic r (blockEntry X i j)
  simp_rw [heq]
  exact secondPartialFun_three_ineq_of_quadratic hr (fun s v ↦ symmIsoEmbed r n v s) hA hB hC

/-- Supporting four-term block Loewner inequality ($\Gamma = s_r$, first partial function). -/
theorem firstPartialFun_three_ineq_completeSymmTrace {m n r : ℕ} (hr : 1 ≤ r)
    {A B C : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hC : C.PosSemidef) :
    firstPartialFun (completeSymmTrace r) (A + B) + firstPartialFun (completeSymmTrace r) (A + C) +
        firstPartialFun (completeSymmTrace r) (B + C) ≤
      firstPartialFun (completeSymmTrace r) (A + B + C) + firstPartialFun (completeSymmTrace r) A +
        firstPartialFun (completeSymmTrace r) B + firstPartialFun (completeSymmTrace r) C := by
  simp only [firstPartialFun_eq_secondPartialFun_blockTranspose, blockTranspose_add]
  exact secondPartialFun_three_ineq_completeSymmTrace hr
    (posSemidef_blockTranspose_iff.mpr hA) (posSemidef_blockTranspose_iff.mpr hB)
    (posSemidef_blockTranspose_iff.mpr hC)

/-- **Theorem 2.3 (Eq. (11), $\Gamma = \mathrm{d}_\chi^G$, second partial function)**:
unified block inequality for $(\mathrm{d}_\chi^G)_2$. -/
theorem secondPartialFun_three_ineq_genMatrixFun {m n : ℕ}
    (G : Subgroup (Equiv.Perm (Fin n))) [Fintype G]
    {W : Type*} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (ρ : Representation ℂ G W) [Representation.IsIrreducible ρ]
    {A B C : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hC : C.PosSemidef) :
    secondPartialFun (genMatrixFun G (fun σ ↦ ρ.character σ)) (A + B) +
        secondPartialFun (genMatrixFun G (fun σ ↦ ρ.character σ)) (A + C) +
        secondPartialFun (genMatrixFun G (fun σ ↦ ρ.character σ)) (B + C) ≤
      secondPartialFun (genMatrixFun G (fun σ ↦ ρ.character σ)) (A + B + C) +
        secondPartialFun (genMatrixFun G (fun σ ↦ ρ.character σ)) A +
        secondPartialFun (genMatrixFun G (fun σ ↦ ρ.character σ)) B +
        secondPartialFun (genMatrixFun G (fun σ ↦ ρ.character σ)) C := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have huniv : (Finset.univ : Finset G) = {1} :=
      Finset.eq_singleton_iff_unique_mem.mpr
        ⟨Finset.mem_univ 1, fun g _ ↦ Subtype.ext (Equiv.ext fun x ↦ x.elim0)⟩
    have h1 : ∀ X : Matrix (Fin m × Fin 0) (Fin m × Fin 0) ℂ,
        secondPartialFun (genMatrixFun G (fun σ ↦ ρ.character σ)) X =
          (Module.finrank ℂ W : ℂ) • (Matrix.of fun _ _ : Fin m ↦ (1 : ℂ)) := by
      intro X; ext i j
      simp only [secondPartialFun_apply, genMatrixFun_def, huniv, Finset.sum_singleton,
        ρ.char_one, Finset.univ_eq_empty, Finset.prod_empty, mul_one,
        Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    simp_rw [h1]
    rw [Matrix.le_iff]
    let J : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun _ _ ↦ 1
    have hid : ((Module.finrank ℂ W : ℂ) • J + (Module.finrank ℂ W : ℂ) • J +
        (Module.finrank ℂ W : ℂ) • J + (Module.finrank ℂ W : ℂ) • J) -
        ((Module.finrank ℂ W : ℂ) • J + (Module.finrank ℂ W : ℂ) • J +
          (Module.finrank ℂ W : ℂ) • J) = (Module.finrank ℂ W : ℂ) • J := by
      ext i j; simp [J]
    rw [hid]
    refine TauCeti.posSemidef_const_one.smul ?_
    exact Complex.nonneg_iff.mpr ⟨Nat.cast_nonneg _, by simp⟩
  · let eStar := symmetrizerVec G (Module.finrank ℂ W) (fun σ ↦ ρ.character σ)
    let c : ℂ := (Fintype.card G : ℂ) / (Module.finrank ℂ W : ℂ)
    have hc : 0 ≤ c := by
      rw [Complex.nonneg_iff]
      refine ⟨?_, ?_⟩
      · simp only [c, ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_re]
        positivity
      · simp only [c, ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_im]
    have hq := secondPartialFun_three_ineq_of_quadratic hn (fun _ : Unit ↦ eStar)
      hA.transpose hB.transpose hC.transpose
    have hrewrite : ∀ X : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ,
        secondPartialFun (genMatrixFun G (fun σ ↦ ρ.character σ)) X =
          c • (secondPartialFun (fun Y : Matrix (Fin n) (Fin n) ℂ ↦
            ∑ _ : Unit, star eStar ⬝ᵥ (tensorPower n Y *ᵥ eStar)) Xᵀ)ᵀ := by
      intro X; ext i j
      have hblkT : (blockEntry Xᵀ j i)ᵀ = blockEntry X i j := by
        ext r s; simp [blockEntry_apply, Matrix.transpose_apply]
      simp only [secondPartialFun_apply, Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul,
        Finset.univ_unique, Finset.sum_singleton, c, eStar]
      have hms := genMatrixFun_transpose_eq G ρ (blockEntry Xᵀ j i)
      rwa [hblkT] at hms
    rw [hrewrite (A + B), hrewrite (A + C), hrewrite (B + C),
      hrewrite (A + B + C), hrewrite A, hrewrite B, hrewrite C]
    rw [Matrix.le_iff] at hq ⊢
    set Γ := fun Y : Matrix (Fin n) (Fin n) ℂ ↦ ∑ _ : Unit, star eStar ⬝ᵥ (tensorPower n Y *ᵥ eStar)
    have hid :
        c • (secondPartialFun Γ (A + B + C)ᵀ)ᵀ + c • (secondPartialFun Γ Aᵀ)ᵀ +
          c • (secondPartialFun Γ Bᵀ)ᵀ + c • (secondPartialFun Γ Cᵀ)ᵀ -
        (c • (secondPartialFun Γ (A + B)ᵀ)ᵀ + c • (secondPartialFun Γ (A + C)ᵀ)ᵀ +
          c • (secondPartialFun Γ (B + C)ᵀ)ᵀ) =
        c • ((secondPartialFun Γ (Aᵀ + Bᵀ + Cᵀ) + secondPartialFun Γ Aᵀ +
          secondPartialFun Γ Bᵀ + secondPartialFun Γ Cᵀ -
          (secondPartialFun Γ (Aᵀ + Bᵀ) + secondPartialFun Γ (Aᵀ + Cᵀ) +
            secondPartialFun Γ (Bᵀ + Cᵀ)))ᵀ) := by
      ext i j; simp [Matrix.transpose_add]; ring
    rw [hid]
    exact hq.transpose.smul hc

/-- **Theorem 2.3 (Eq. (10), $\Gamma = \mathrm{d}_\chi^G$, first partial function)**:
unified block inequality for $(\mathrm{d}_\chi^G)_1$. -/
theorem firstPartialFun_three_ineq_genMatrixFun {m n : ℕ}
    (G : Subgroup (Equiv.Perm (Fin m))) [Fintype G]
    {W : Type*} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (ρ : Representation ℂ G W) [Representation.IsIrreducible ρ]
    {A B C : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hC : C.PosSemidef) :
    firstPartialFun (genMatrixFun G (fun σ ↦ ρ.character σ)) (A + B) +
        firstPartialFun (genMatrixFun G (fun σ ↦ ρ.character σ)) (A + C) +
        firstPartialFun (genMatrixFun G (fun σ ↦ ρ.character σ)) (B + C) ≤
      firstPartialFun (genMatrixFun G (fun σ ↦ ρ.character σ)) (A + B + C) +
        firstPartialFun (genMatrixFun G (fun σ ↦ ρ.character σ)) A +
        firstPartialFun (genMatrixFun G (fun σ ↦ ρ.character σ)) B +
        firstPartialFun (genMatrixFun G (fun σ ↦ ρ.character σ)) C := by
  simp only [firstPartialFun_eq_secondPartialFun_blockTranspose, blockTranspose_add]
  exact secondPartialFun_three_ineq_genMatrixFun G ρ
    (posSemidef_blockTranspose_iff.mpr hA) (posSemidef_blockTranspose_iff.mpr hB)
    (posSemidef_blockTranspose_iff.mpr hC)

/-- **Corollary 2.5 ($\Gamma = \mathrm{per}$, second partial function)**: four-term Loewner
inequality for $\mathrm{per}_2$ (repairing the printed $\mathrm{det}_2 B$ typo at
`main.tex:454`). -/
theorem secondPartialFun_three_ineq_permanent {m n : ℕ}
    {A B C : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hC : C.PosSemidef) :
    secondPartialFun Matrix.permanent (A + B) + secondPartialFun Matrix.permanent (A + C) +
        secondPartialFun Matrix.permanent (B + C) ≤
      secondPartialFun Matrix.permanent (A + B + C) + secondPartialFun Matrix.permanent A +
        secondPartialFun Matrix.permanent B + secondPartialFun Matrix.permanent C := by
  let G := (⊤ : Subgroup (Equiv.Perm (Fin n)))
  let : Fintype G := Subtype.fintype (fun _ ↦ True)
  let ρ := Representation.trivial ℂ G ℂ
  have hirr : Representation.IsIrreducible ρ := isIrreducible_trivial G
  have heq : ∀ X : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ,
      secondPartialFun Matrix.permanent X =
        secondPartialFun (genMatrixFun G (fun σ ↦ ρ.character σ)) X := by
    intro X; ext i j
    have hchar : (fun σ : G ↦ ρ.character σ) = fun _ ↦ (1 : ℂ) := by
      ext σ
      have h1 : (Representation.trivial ℂ G ℂ) σ = 1 := rfl
      rw [Representation.character, h1, LinearMap.trace_one, Module.finrank_self, Nat.cast_one]
    simp only [secondPartialFun_apply, hchar]
    exact (genMatrixFun_top_one (blockEntry X i j)).symm
  simp_rw [heq]
  exact secondPartialFun_three_ineq_genMatrixFun G ρ hA hB hC

/-- **Corollary 2.5 ($\Gamma = \mathrm{per}$, first partial function)**: four-term Loewner
inequality for $\mathrm{per}_1$. -/
theorem firstPartialFun_three_ineq_permanent {m n : ℕ}
    {A B C : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hC : C.PosSemidef) :
    firstPartialFun Matrix.permanent (A + B) + firstPartialFun Matrix.permanent (A + C) +
        firstPartialFun Matrix.permanent (B + C) ≤
      firstPartialFun Matrix.permanent (A + B + C) + firstPartialFun Matrix.permanent A +
        firstPartialFun Matrix.permanent B + firstPartialFun Matrix.permanent C := by
  simp only [firstPartialFun_eq_secondPartialFun_blockTranspose, blockTranspose_add]
  exact secondPartialFun_three_ineq_permanent
    (posSemidef_blockTranspose_iff.mpr hA) (posSemidef_blockTranspose_iff.mpr hB)
    (posSemidef_blockTranspose_iff.mpr hC)

end Theorem35

end Papers.arxiv_2003_05230
