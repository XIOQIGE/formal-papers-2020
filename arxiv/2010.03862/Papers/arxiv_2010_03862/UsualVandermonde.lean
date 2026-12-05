module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Moucouf, S. Zriaa, "New approaches for
   solving linear confluent Vandermonde systems and inverse of their corresponding matrices via
   Taylor's expansion", arXiv:2010.03862 (v1), https://arxiv.org/abs/2010.03862. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Polynomial.Vieta
public import Papers.arxiv_2010_03862.ConfluentInverse

/-!
# Explicit Inverse of Usual Vandermonde Matrices, Linear Systems, and Companion Diagonalization

This module formalizes under standard Lean axioms the specialization of the confluent
Vandermonde inversion theory to usual column-power Vandermonde matrices, connecting Taylor
derivatives of Lagrange basis polynomials, elementary symmetric polynomials, companion matrix
diagonalization, nonsingular linear Vandermonde systems, and the explicit $4 \times 4$ symbolic
example:

1. The usual column-power Vandermonde matrix `usualVandermonde` as the transpose of
   `Matrix.vandermonde`, its determinant and unit characterizations, and its exact reindexed
   specialization bridge from `confluentVandermonde α (fun _ ↦ 1)`.
2. Elementary symmetric polynomials `elemSymmNodes` and node-deleted elementary symmetric
   polynomials `elemSymmDeleted`, Vieta expansions of nodal and deleted-nodal products, the
   canonical-basis coefficient formula for `Lagrange.basis`, and the explicit entrywise inverse
   formula for `(usualVandermonde α)⁻¹` over any field.
3. The Taylor-derivative inverse matrix `usualVandermondeInv`, its specialization bridge from
   `confluentVandermondeInv α (fun _ ↦ 1)`, and the two-sided matrix inversion identities over a
   field of characteristic zero.
4. Characteristic polynomial, Vandermonde column eigenvectors, intertwining, and diagonalization
   $C_P = V \, \mathrm{diag}(\alpha_1, \ldots, \alpha_k) \, V^{-1}$ for the companion matrix of
   $\prod_{j=1}^k (X - \alpha_j)$, together with the unit-multiplicity specialization of
   `confluentJordanForm`.
5. Closed-form Taylor-derivative and matrix-vector solution formulas for nonsingular linear
   Vandermonde systems $\sum_{i=1}^k \alpha_i^n x_i = u_n$.
6. Symbolic verification of the $4 \times 4$ Vandermonde example `exampleUsualMatrix`, factored
   and canonical-basis expansions of its four Lagrange basis polynomials, entrywise verification
   of `exampleUsualInvMatrix`, and a concrete rational witness
   `exampleUsual_s4_display_typo_counterexample` for the quadratic coefficient of $s_4$.

## Main declarations

- `Papers.arxiv_2010_03862.usualVandermonde`,
  `Papers.arxiv_2010_03862.det_usualVandermonde`,
  `Papers.arxiv_2010_03862.isUnit_usualVandermonde_iff`,
  `Papers.arxiv_2010_03862.confluentVandermonde_ones_reindex_eq_usualVandermonde`: usual
  column-power Vandermonde matrix, determinant/invertibility criteria, and confluent
  specialization bridge.
- `Papers.arxiv_2010_03862.elemSymmNodes`,
  `Papers.arxiv_2010_03862.elemSymmDeleted`,
  `Papers.arxiv_2010_03862.coeff_lagrangeBasis_eq_elemSymmDeleted`,
  `Papers.arxiv_2010_03862.usualVandermonde_inv_apply_eq_coeff_lagrangeBasis`,
  `Papers.arxiv_2010_03862.usualVandermonde_inv_apply_eq_elemSymmDeleted`: elementary symmetric
  polynomials of full and deleted node sets, Lagrange basis coefficients, and El-Mikkawy's
  entrywise Vandermonde inverse formula over arbitrary fields.
- `Papers.arxiv_2010_03862.usualVandermondeInv`,
  `Papers.arxiv_2010_03862.confluentVandermondeInv_ones_reindex_eq_usualVandermondeInv`,
  `Papers.arxiv_2010_03862.usualVandermonde_mul_inv`,
  `Papers.arxiv_2010_03862.usualVandermondeInv_mul`,
  `Papers.arxiv_2010_03862.usualVandermonde_inv`: Taylor-derivative inverse of the usual
  Vandermonde matrix deduced as the unit-multiplicity specialization of `confluentVandermondeInv`.
- `Papers.arxiv_2010_03862.charpoly_monicCompanion_prod_X_sub_C`,
  `Papers.arxiv_2010_03862.monicCompanion_prod_mulVec_vandermondeCol`,
  `Papers.arxiv_2010_03862.monicCompanion_prod_mul_usualVandermonde`,
  `Papers.arxiv_2010_03862.monicCompanion_prod_eq_conj_diagonal`,
  `Papers.arxiv_2010_03862.confluentJordanForm_ones_reindex_eq_diagonal`: companion matrix
  eigenvectors and Vandermonde diagonalization.
- `Papers.arxiv_2010_03862.usualVandermonde_system_eq_mulVec`,
  `Papers.arxiv_2010_03862.usualVandermonde_system_iff`: explicit closed-form solver for
  nonsingular linear Vandermonde systems.
- `Papers.arxiv_2010_03862.exampleUsualMatrix`,
  `Papers.arxiv_2010_03862.exampleUsualInvMatrix`,
  `Papers.arxiv_2010_03862.exampleUsualMatrix_inv`,
  `Papers.arxiv_2010_03862.exampleUsual_s4_display_typo_counterexample`: symbolic $4 \times 4$
  Vandermonde matrix, Lagrange expansions, explicit inverse, and display-typo witness.

## Source correspondence

- `arXiv:2010.03862v1` (`main.tex`, lines 425–439 and 465–473, equations (3.1)–(3.2) and
  (3.7)–(3.8)): `usualVandermonde`, `det_usualVandermonde`, `isUnit_usualVandermonde_iff`,
  `confluentVandermonde_ones_reindex_eq_usualVandermonde`.
- `arXiv:2010.03862v1` (`main.tex`, lines 441–464):
  `elemSymmNodes`, `elemSymmDeleted`, `coeff_lagrangeBasis_eq_elemSymmDeleted`,
  `usualVandermonde_inv_apply_eq_elemSymmDeleted`.
- `arXiv:2010.03862v1` (`main.tex`, lines 474–504, Corollary 3.1):
  `usualVandermondeInv`, `confluentVandermondeInv_ones_reindex_eq_usualVandermondeInv`,
  `usualVandermonde_mul_inv`, `usualVandermondeInv_mul`, `usualVandermonde_inv`.
- `arXiv:2010.03862v1` (`main.tex`, lines 505–519, Remark 3.2):
  `charpoly_monicCompanion_prod_X_sub_C`, `monicCompanion_prod_mulVec_vandermondeCol`,
  `monicCompanion_prod_mul_usualVandermonde`, `monicCompanion_prod_eq_conj_diagonal`,
  `confluentJordanForm_ones_reindex_eq_diagonal`.
- `arXiv:2010.03862v1` (`main.tex`, lines 520–541, Proposition 3.3):
  `usualVandermonde_system_eq_mulVec`, `usualVandermonde_system_iff`.
- `arXiv:2010.03862v1` (`main.tex`, lines 548–584, Example 3.5):
  `exampleUsualMatrix`, `exampleUsual_lagrangeBasis_zero`, `exampleUsual_lagrangeBasis_one`,
  `exampleUsual_lagrangeBasis_two`, `exampleUsual_lagrangeBasis_three`,
  `exampleUsual_s4_display_typo_counterexample`, `exampleUsualInvMatrix`,
  `exampleUsualMatrix_mul_inv`, `exampleUsualInvMatrix_mul`, `exampleUsualMatrix_inv`.

## Formalization Notes

- In `arXiv:2010.03862v1` (`main.tex`, line 573, Example 3.5),
  the intermediate canonical-basis expansion of
  $s_4(x)[P] = \frac{(x - \alpha_1)(x - \alpha_2)(x - \alpha_3)}{(\alpha_4 - \alpha_1)
  (\alpha_4 - \alpha_2)(\alpha_4 - \alpha_3)}$ prints the quadratic numerator term as
  $-(\alpha_1 + \alpha_2 + \alpha_4) x^2$ instead of $-(\alpha_1 + \alpha_2 + \alpha_3) x^2$,
  while the final inverse matrix on line 582 already records the true $(4, 3)$ entry
  $\frac{-(\alpha_1 + \alpha_2 + \alpha_3)}{(\alpha_4 - \alpha_1)(\alpha_4 - \alpha_2)
  (\alpha_4 - \alpha_3)}$. We formalize the mathematically true expansion in
  `exampleUsual_lagrangeBasis_three` and witness the discrepancy at $\alpha = (1, 2, 3, 4)$ over
  $\mathbb{Q}$ in `exampleUsual_s4_display_typo_counterexample`. See `README.md`
  (`## Formalization Notes`) for details.
-/

public section

open Polynomial
open scoped BigOperators Matrix

namespace Papers.arxiv_2010_03862

/-! ### 1. Usual column-power Vandermonde matrix and confluent specialization bridge -/

section UsualVandermondeDefs

/-- The usual $k \times k$ column-power Vandermonde matrix associated with nodes
$\alpha : \mathrm{Fin}\,k \to F$, whose $(i, j)$ entry is $\alpha_j^i$, defined as the transpose
of `Matrix.vandermonde α`. -/
def usualVandermonde {F : Type*} [CommRing F] {k : ℕ} (α : Fin k → F) :
    Matrix (Fin k) (Fin k) F :=
  (Matrix.vandermonde α)ᵀ

/-- Definitional unfolding of `usualVandermonde`. -/
theorem usualVandermonde_def {F : Type*} [CommRing F] {k : ℕ} (α : Fin k → F) :
    usualVandermonde α = (Matrix.vandermonde α)ᵀ := by rfl

@[simp, grind =]
theorem usualVandermonde_apply {F : Type*} [CommRing F] {k : ℕ} (α : Fin k → F) (i j : Fin k) :
    usualVandermonde α i j = (α j) ^ i.val := by
  rw [usualVandermonde_def, Matrix.transpose_apply, Matrix.vandermonde_apply]

/-- The transpose of `usualVandermonde α` recovers Mathlib's row-power `Matrix.vandermonde α`. -/
@[simp, grind =]
theorem transpose_usualVandermonde {F : Type*} [CommRing F] {k : ℕ} (α : Fin k → F) :
    (usualVandermonde α)ᵀ = Matrix.vandermonde α := by
  rw [usualVandermonde_def, Matrix.transpose_transpose]

/-- Determinant formula $\det V = \prod_{i < j} (\alpha_j - \alpha_i)$ for the usual column-power
Vandermonde matrix over any commutative ring. -/
theorem det_usualVandermonde {F : Type*} [CommRing F] {k : ℕ} (α : Fin k → F) :
    (usualVandermonde α).det = ∏ i : Fin k, ∏ j ∈ Finset.Ioi i, (α j - α i) := by
  rw [usualVandermonde_def, Matrix.det_transpose, Matrix.det_vandermonde]

/-- Over an integral domain, the determinant of `usualVandermonde α` is nonzero if and only if the
nodes $\alpha$ are pairwise distinct. -/
theorem det_usualVandermonde_ne_zero_iff {F : Type*} [CommRing F] [IsDomain F] {k : ℕ}
    {α : Fin k → F} :
    (usualVandermonde α).det ≠ 0 ↔ Function.Injective α := by
  rw [usualVandermonde_def, Matrix.det_transpose, Matrix.det_vandermonde_ne_zero_iff]

/-- Over a field, `usualVandermonde α` is invertible if and only if $\alpha$ is injective. -/
@[simp, grind =]
theorem isUnit_usualVandermonde_iff {F : Type*} [Field F] {k : ℕ} {α : Fin k → F} :
    IsUnit (usualVandermonde α) ↔ Function.Injective α := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_usualVandermonde_ne_zero_iff]

/-- When all multiplicities equal $1$, `nodePoly α (fun _ ↦ 1)` reduces to the monic nodal product
$\prod_{i=0}^{k-1} (X - \alpha_i)$. -/
theorem nodePoly_ones_eq_prod {F : Type*} [CommRing F] {k : ℕ} (α : Fin k → F) :
    nodePoly α (fun _ : Fin k ↦ 1) = ∏ i : Fin k, (X - C (α i)) := by
  rw [nodePoly_def]
  simp only [pow_one]

/-- When all multiplicities equal $1$, `cofactorPoly α (fun _ ↦ 1) j` reduces to the deleted nodal
product $\prod_{i \ne j} (X - \alpha_i)$. -/
theorem cofactorPoly_ones_eq_prod {F : Type*} [CommRing F] {k : ℕ} (α : Fin k → F) (j : Fin k) :
    cofactorPoly α (fun _ : Fin k ↦ 1) j = ∏ i ∈ Finset.univ.erase j, (X - C (α i)) := by
  rw [cofactorPoly_def]
  simp only [pow_one]

private theorem finCongr_symm_eq_finSigmaFinEquiv_ones {k : ℕ} (j : Fin k) :
    (finCongr (by simp : ∑ _ : Fin k, 1 = k)).symm j =
      finSigmaFinEquiv (n := fun _ : Fin k ↦ 1) ⟨j, ⟨0, Nat.one_pos⟩⟩ := by
  ext
  simp

/-- Specializing `confluentVandermonde α (fun _ ↦ 1)` to unit multiplicities and reindexing along
$\sum_{i=0}^{k-1} 1 = k$ recovers `usualVandermonde α`. -/
theorem confluentVandermonde_ones_reindex_eq_usualVandermonde {F : Type*} [CommRing F] {k : ℕ}
    (α : Fin k → F) :
    Matrix.reindex (finCongr (by simp : ∑ _ : Fin k, 1 = k))
      (finCongr (by simp : ∑ _ : Fin k, 1 = k))
      (confluentVandermonde α (fun _ : Fin k ↦ 1)) = usualVandermonde α := by
  ext i j
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, finCongr_symm_eq_finSigmaFinEquiv_ones j,
    confluentVandermonde_apply_finSigmaFinEquiv_eq_choose_mul_pow, usualVandermonde_apply]
  simp

end UsualVandermondeDefs

/-! ### 2. Elementary symmetric polynomial inverse formula for usual Vandermonde matrices -/

section ElemSymmInverse

/-- The $r$-th elementary symmetric polynomial $\sigma_r(\alpha_0, \ldots, \alpha_{k-1})$ of the
nodes $\alpha : \mathrm{Fin}\,k \to F$. -/
noncomputable def elemSymmNodes {F : Type*} [CommSemiring F] {k : ℕ} (α : Fin k → F) (r : ℕ) :
    F :=
  (Finset.univ.val.map α).esymm r

/-- Definitional unfolding of `elemSymmNodes`. -/
theorem elemSymmNodes_def {F : Type*} [CommSemiring F] {k : ℕ} (α : Fin k → F) (r : ℕ) :
    elemSymmNodes α r = (Finset.univ.val.map α).esymm r := by rfl

@[simp, grind =]
theorem elemSymmNodes_zero {F : Type*} [CommSemiring F] {k : ℕ} (α : Fin k → F) :
    elemSymmNodes α 0 = 1 := by
  rw [elemSymmNodes_def, Multiset.esymm_zero]

/-- Subset-sum expansion $\sigma_r(\alpha) = \sum_{|t| = r} \prod_{j \in t} \alpha_j$ of
`elemSymmNodes`. -/
theorem elemSymmNodes_eq_sum_powersetCard {F : Type*} [CommSemiring F] {k : ℕ}
    (α : Fin k → F) (r : ℕ) :
    elemSymmNodes α r = ∑ t ∈ (Finset.univ : Finset (Fin k)).powersetCard r, ∏ j ∈ t, α j := by
  rw [elemSymmNodes_def, Finset.esymm_map_val]

/-- The first elementary symmetric polynomial $\sigma_1(\alpha)$ is the sum of the nodes. -/
theorem elemSymmNodes_one {F : Type*} [CommSemiring F] {k : ℕ} (α : Fin k → F) :
    elemSymmNodes α 1 = ∑ j : Fin k, α j := by
  rw [elemSymmNodes_eq_sum_powersetCard, Finset.powersetCard_one, Finset.sum_map]
  simp

/-- The $k$-th elementary symmetric polynomial $\sigma_k(\alpha)$ is the product of all $k$
nodes. -/
theorem elemSymmNodes_top {F : Type*} [CommSemiring F] {k : ℕ} (α : Fin k → F) :
    elemSymmNodes α k = ∏ j : Fin k, α j := by
  rw [elemSymmNodes_eq_sum_powersetCard]
  have hp : (Finset.univ : Finset (Fin k)).powersetCard k = {Finset.univ} := by
    simpa [Finset.card_fin] using (Finset.univ : Finset (Fin k)).powersetCard_self
  rw [hp, Finset.sum_singleton]

/-- For $r > k$, `elemSymmNodes α r` vanishes. -/
theorem elemSymmNodes_eq_zero_of_lt {F : Type*} [CommSemiring F] {k : ℕ} (α : Fin k → F)
    {r : ℕ} (hr : k < r) :
    elemSymmNodes α r = 0 := by
  rw [elemSymmNodes_def, Multiset.esymm_of_card_lt]
  simpa using hr

/-- Vieta's expansion $\prod_{j=0}^{k-1} (X - \alpha_j) = \sum_{r=0}^k (-1)^r \sigma_r(\alpha)
X^{k - r}$ in terms of `elemSymmNodes`. -/
theorem prod_X_sub_C_eq_sum_elemSymmNodes {F : Type*} [CommRing F] {k : ℕ} (α : Fin k → F) :
    (∏ j : Fin k, (X - C (α j))) =
      ∑ r ∈ Finset.range (k + 1), (-1 : F[X]) ^ r * (C (elemSymmNodes α r) * X ^ (k - r)) := by
  let s : Multiset F := Finset.univ.val.map α
  have hcard : Multiset.card s = k := by simp [s]
  have hprod : (∏ j : Fin k, (X - C (α j))) = (s.map fun t ↦ X - C t).prod := by
    rw [Finset.prod_eq_multiset_prod]
    dsimp only [s]
    rw [Multiset.map_map]
    rfl
  rw [hprod, Multiset.prod_X_sub_X_eq_sum_esymm, hcard]
  rfl

/-- Coefficient formula for the nodal product $\prod_{j=0}^{k-1} (X - \alpha_j)$ in terms of
`elemSymmNodes`. -/
theorem coeff_prod_X_sub_C_eq_elemSymmNodes {F : Type*} [CommRing F] {k : ℕ} (α : Fin k → F)
    {r : ℕ} (hr : r ≤ k) :
    (∏ j : Fin k, (X - C (α j))).coeff r = (-1 : F) ^ (k - r) * elemSymmNodes α (k - r) := by
  let s : Multiset F := Finset.univ.val.map α
  have hcard : Multiset.card s = k := by simp [s]
  have hprod : (∏ j : Fin k, (X - C (α j))) = (s.map fun t ↦ X - C t).prod := by
    rw [Finset.prod_eq_multiset_prod]
    dsimp only [s]
    rw [Multiset.map_map]
    rfl
  rw [hprod, Multiset.prod_X_sub_C_coeff s (by omega), hcard, elemSymmNodes_def]

/-- The $r$-th elementary symmetric polynomial $\sigma_r(j)$ of the $k - 1$ nodes obtained by
omitting node $j$ from $\alpha : \mathrm{Fin}\,k \to F$. -/
noncomputable def elemSymmDeleted {F : Type*} [CommSemiring F] {k : ℕ} (α : Fin k → F)
    (j : Fin k) (r : ℕ) : F :=
  ((Finset.univ.erase j).val.map α).esymm r

/-- Definitional unfolding of `elemSymmDeleted`. -/
theorem elemSymmDeleted_def {F : Type*} [CommSemiring F] {k : ℕ} (α : Fin k → F) (j : Fin k)
    (r : ℕ) :
    elemSymmDeleted α j r = ((Finset.univ.erase j).val.map α).esymm r := by rfl

@[simp, grind =]
theorem elemSymmDeleted_zero {F : Type*} [CommSemiring F] {k : ℕ} (α : Fin k → F) (j : Fin k) :
    elemSymmDeleted α j 0 = 1 := by
  rw [elemSymmDeleted_def, Multiset.esymm_zero]

/-- Subset-sum expansion $\sigma_r(j) = \sum_{t \subseteq \{0, \ldots, k-1\} \setminus \{j\},\,
|t| = r} \prod_{i \in t} \alpha_i$ of `elemSymmDeleted`. -/
theorem elemSymmDeleted_eq_sum_powersetCard {F : Type*} [CommSemiring F] {k : ℕ}
    (α : Fin k → F) (j : Fin k) (r : ℕ) :
    elemSymmDeleted α j r =
      ∑ t ∈ (Finset.univ.erase j).powersetCard r, ∏ i ∈ t, α i := by
  rw [elemSymmDeleted_def, Finset.esymm_map_val]

/-- For $r = 1$, $\sigma_1(j) = \sum_{i \ne j} \alpha_i$. -/
theorem elemSymmDeleted_one {F : Type*} [CommSemiring F] {k : ℕ} (α : Fin k → F) (j : Fin k) :
    elemSymmDeleted α j 1 = ∑ i ∈ Finset.univ.erase j, α i := by
  rw [elemSymmDeleted_eq_sum_powersetCard, Finset.powersetCard_one, Finset.sum_map]
  simp

/-- For $r = k - 1$, $\sigma_{k - 1}(j) = \prod_{i \ne j} \alpha_i$. -/
theorem elemSymmDeleted_pred {F : Type*} [CommSemiring F] {k : ℕ} (α : Fin k → F) (j : Fin k) :
    elemSymmDeleted α j (k - 1) = ∏ i ∈ Finset.univ.erase j, α i := by
  rw [elemSymmDeleted_eq_sum_powersetCard]
  have hcard : (Finset.univ.erase j).card = k - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]
  rw [← hcard, Finset.powersetCard_self, Finset.sum_singleton]

/-- Coefficient formula for the deleted nodal product $\prod_{p \ne i} (X - \alpha_p)$ in terms of
`elemSymmDeleted`. -/
theorem coeff_prod_X_sub_C_erase_eq_elemSymmDeleted {F : Type*} [CommRing F] {k : ℕ}
    (α : Fin k → F) (i j : Fin k) :
    (∏ p ∈ Finset.univ.erase i, (X - C (α p))).coeff j.val =
      (-1 : F) ^ (k + (j.val + 1)) * elemSymmDeleted α i (k - (j.val + 1)) := by
  let s : Multiset F := (Finset.univ.erase i).val.map α
  have hcard : Multiset.card s = k - 1 := by
    simp [s]
  have hj_le : j.val ≤ Multiset.card s := by have := j.isLt; omega
  have hprod : (∏ p ∈ Finset.univ.erase i, (X - C (α p))) = (s.map fun t ↦ X - C t).prod := by
    simp [s, Finset.prod_eq_multiset_prod, Multiset.map_map]
  have hsub : Multiset.card s - j.val = k - (j.val + 1) := by omega
  have hsign : (-1 : F) ^ (k - (j.val + 1)) = (-1 : F) ^ (k + (j.val + 1)) := by
    have hexp : k + (j.val + 1) = (k - (j.val + 1)) + 2 * (j.val + 1) := by
      have := j.isLt; omega
    rw [hexp, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
  rw [hprod, Multiset.prod_X_sub_C_coeff s hj_le, hsub, hsign, elemSymmDeleted_def]

/-- Factored numerator-over-denominator representation of `Lagrange.basis Finset.univ α i`. -/
theorem lagrangeBasis_univ_eq_C_inv_prod_mul_prod {F : Type*} [Field F] {k : ℕ}
    (α : Fin k → F) (i : Fin k) :
    Lagrange.basis Finset.univ α i =
      C ((∏ p ∈ Finset.univ.erase i, (α i - α p))⁻¹) *
        ∏ p ∈ Finset.univ.erase i, (X - C (α p)) := by
  rw [Lagrange.basis_eq_prod_sub_inv_mul_nodal_div (Finset.mem_univ i),
    ← Lagrange.nodal_erase_eq_nodal_div (Finset.mem_univ i),
    Lagrange.nodalWeight_eq_eval_nodal_erase_inv, Lagrange.eval_nodal, Lagrange.nodal_eq]

/-- Over an integral domain, the denominator $\prod_{p \ne i} (\alpha_i - \alpha_p)$ is nonzero
whenever $\alpha$ is injective. -/
theorem prod_sub_erase_ne_zero {F : Type*} [CommRing F] [IsDomain F] {k : ℕ}
    {α : Fin k → F} (hα : Function.Injective α) (i : Fin k) :
    ∏ p ∈ Finset.univ.erase i, (α i - α p) ≠ 0 := by
  rw [Finset.prod_ne_zero_iff]
  intro p hp
  exact sub_ne_zero.mpr (hα.ne (Finset.mem_erase.mp hp).1.symm)

/-- Explicit canonical-basis coefficient formula for `Lagrange.basis Finset.univ α i` in terms of
`elemSymmDeleted`:
$$(s_i).{\mathrm{coeff}}\,j =
  \frac{(-1)^{k + (j + 1)} \, \sigma_{k - (j + 1)}(i)}{\prod_{p \ne i} (\alpha_i - \alpha_p)}.$$ -/
theorem coeff_lagrangeBasis_eq_elemSymmDeleted {F : Type*} [Field F] {k : ℕ}
    (α : Fin k → F) (i j : Fin k) :
    (Lagrange.basis Finset.univ α i).coeff j.val =
      (-1 : F) ^ (k + (j.val + 1)) * elemSymmDeleted α i (k - (j.val + 1)) /
        ∏ p ∈ Finset.univ.erase i, (α i - α p) := by
  rw [lagrangeBasis_univ_eq_C_inv_prod_mul_prod, Polynomial.coeff_C_mul,
    coeff_prod_X_sub_C_erase_eq_elemSymmDeleted, inv_mul_eq_div]

private theorem matrix_coeff_lagrangeBasis_mul_usualVandermonde {F : Type*} [Field F] {k : ℕ}
    {α : Fin k → F} (hα : Function.Injective α) :
    (Matrix.of fun i j : Fin k ↦ (Lagrange.basis Finset.univ α i).coeff j.val) *
      usualVandermonde α = 1 := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.of_apply, usualVandermonde_apply]
  rw [Fin.sum_univ_eq_sum_range
    (fun r ↦ (Lagrange.basis Finset.univ α i).coeff r * (α j) ^ r)]
  have hdeg : (Lagrange.basis Finset.univ α i).natDegree < k := by
    rw [Lagrange.natDegree_basis hα.injOn (Finset.mem_univ i), Finset.card_fin]
    exact Nat.sub_lt i.pos Nat.one_pos
  rw [← Polynomial.eval_eq_sum_range' hdeg (α j)]
  by_cases hij : i = j
  · subst hij
    rw [Lagrange.eval_basis_self hα.injOn (Finset.mem_univ i), Matrix.one_apply_eq]
  · rw [Lagrange.eval_basis_of_ne hij (Finset.mem_univ j), Matrix.one_apply_ne hij]

/-- Over any field (in arbitrary characteristic), when $\alpha$ is injective, the $(i, j)$ entry
of `(usualVandermonde α)⁻¹` equals the $j$-th coefficient of the Lagrange basis polynomial
`Lagrange.basis Finset.univ α i`. -/
theorem usualVandermonde_inv_apply_eq_coeff_lagrangeBasis {F : Type*} [Field F] {k : ℕ}
    {α : Fin k → F} (hα : Function.Injective α) (i j : Fin k) :
    (usualVandermonde α)⁻¹ i j = (Lagrange.basis Finset.univ α i).coeff j.val := by
  have hinv : (usualVandermonde α)⁻¹ =
      Matrix.of fun r c : Fin k ↦ (Lagrange.basis Finset.univ α r).coeff c.val :=
    Matrix.inv_eq_left_inv (matrix_coeff_lagrangeBasis_mul_usualVandermonde hα)
  rw [hinv, Matrix.of_apply]

/-- Elementary symmetric polynomial formula for the entries of `(usualVandermonde α)⁻¹` over any
field with distinct nodes $\alpha$:
$$(V^{-1})_{i, j} =
  \frac{(-1)^{k + (j + 1)} \, \sigma_{k - (j + 1)}(i)}{\prod_{p \ne i} (\alpha_i - \alpha_p)}.$$ -/
theorem usualVandermonde_inv_apply_eq_elemSymmDeleted {F : Type*} [Field F] {k : ℕ}
    {α : Fin k → F} (hα : Function.Injective α) (i j : Fin k) :
    (usualVandermonde α)⁻¹ i j =
      (-1 : F) ^ (k + (j.val + 1)) * elemSymmDeleted α i (k - (j.val + 1)) /
        ∏ p ∈ Finset.univ.erase i, (α i - α p) := by
  rw [usualVandermonde_inv_apply_eq_coeff_lagrangeBasis hα,
    coeff_lagrangeBasis_eq_elemSymmDeleted]

end ElemSymmInverse

/-! ### 3. Taylor-derivative inverse of usual Vandermonde matrices -/

section TaylorDerivativeInverse

/-- The explicit Taylor-derivative inverse matrix of `usualVandermonde α`, whose $(i, j)$ entry is
$(j!)^{-1} (s_i)^{(j)}(0)$ where
$s_i = \mathrm{Lagrange.basis}\,\mathrm{Finset.univ}\,\alpha\,i$. -/
noncomputable def usualVandermondeInv {F : Type*} [Field F] {k : ℕ} (α : Fin k → F) :
    Matrix (Fin k) (Fin k) F :=
  Matrix.of fun i j ↦
    ((j.val.factorial : F))⁻¹ *
      (Polynomial.derivative^[j.val] (Lagrange.basis Finset.univ α i)).eval 0

/-- Definitional unfolding of `usualVandermondeInv`. -/
theorem usualVandermondeInv_def {F : Type*} [Field F] {k : ℕ} (α : Fin k → F) :
    usualVandermondeInv α = Matrix.of fun i j ↦
      ((j.val.factorial : F))⁻¹ *
        (Polynomial.derivative^[j.val] (Lagrange.basis Finset.univ α i)).eval 0 := by rfl

@[simp, grind =]
theorem usualVandermondeInv_apply {F : Type*} [Field F] {k : ℕ} (α : Fin k → F) (i j : Fin k) :
    usualVandermondeInv α i j =
      ((j.val.factorial : F))⁻¹ *
        (Polynomial.derivative^[j.val] (Lagrange.basis Finset.univ α i)).eval 0 := by rfl

/-- Over a field of characteristic zero, the $(i, j)$ entry of `usualVandermondeInv α` equals the
$j$-th coefficient of `Lagrange.basis Finset.univ α i`. -/
theorem usualVandermondeInv_apply_eq_coeff {F : Type*} [Field F] [CharZero F] {k : ℕ}
    (α : Fin k → F) (i j : Fin k) :
    usualVandermondeInv α i j = (Lagrange.basis Finset.univ α i).coeff j.val := by
  rw [usualVandermondeInv_apply, ← coeff_eq_inv_factorial_mul_iterDeriv_eval_zero]

/-- Over a field of characteristic zero, each entry of `usualVandermondeInv α` coincides with the
deleted elementary symmetric polynomial ratio. -/
theorem usualVandermondeInv_apply_eq_elemSymmDeleted {F : Type*} [Field F] [CharZero F] {k : ℕ}
    (α : Fin k → F) (i j : Fin k) :
    usualVandermondeInv α i j =
      (-1 : F) ^ (k + (j.val + 1)) * elemSymmDeleted α i (k - (j.val + 1)) /
        ∏ p ∈ Finset.univ.erase i, (α i - α p) := by
  rw [usualVandermondeInv_apply_eq_coeff, coeff_lagrangeBasis_eq_elemSymmDeleted]

/-- Specializing `confluentVandermondeInv α (fun _ ↦ 1)` to unit multiplicities and reindexing
along $\sum_{i=0}^{k-1} 1 = k$ recovers `usualVandermondeInv α`. -/
theorem confluentVandermondeInv_ones_reindex_eq_usualVandermondeInv {F : Type*} [Field F] {k : ℕ}
    (α : Fin k → F) :
    Matrix.reindex (finCongr (by simp : ∑ _ : Fin k, 1 = k))
      (finCongr (by simp : ∑ _ : Fin k, 1 = k))
      (confluentVandermondeInv α (fun _ : Fin k ↦ 1)) = usualVandermondeInv α := by
  ext i j
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, finCongr_symm_eq_finSigmaFinEquiv_ones i,
    confluentVandermondeInv_apply_finSigmaFinEquiv, confluentInvBlock_apply,
    hermiteBasisPoly_ones_eq_lagrangeBasis, usualVandermondeInv_apply]
  simp

private theorem reindex_mul_reindex {l l' R : Type*} [Fintype l] [Fintype l']
    [NonUnitalNonAssocSemiring R] (e : l ≃ l') (A B : Matrix l l R) :
    Matrix.reindex e e A * Matrix.reindex e e B = Matrix.reindex e e (A * B) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp e.symm fun r ↦ A (e.symm i) r * B r (e.symm j)

private theorem reindex_one_eq_one {l l' R : Type*} [DecidableEq l] [DecidableEq l']
    [Zero R] [One R] (e : l ≃ l') :
    Matrix.reindex e e (1 : Matrix l l R) = 1 := by
  ext i j
  simp [Matrix.one_apply]

/-- Right-inverse identity $V \, V^{-1} = I_k$ for `usualVandermonde α` and
`usualVandermondeInv α` over a field of characteristic zero with distinct nodes $\alpha$, deduced
from `confluentVandermonde_mul_inv`. -/
theorem usualVandermonde_mul_inv {F : Type*} [Field F] [CharZero F] {k : ℕ}
    {α : Fin k → F} (hα : Function.Injective α) :
    usualVandermonde α * usualVandermondeInv α = 1 := by
  rw [← confluentVandermonde_ones_reindex_eq_usualVandermonde α,
    ← confluentVandermondeInv_ones_reindex_eq_usualVandermondeInv α,
    reindex_mul_reindex, confluentVandermonde_mul_inv hα (fun _ ↦ Nat.one_pos),
    reindex_one_eq_one]

/-- Left-inverse identity $V^{-1} \, V = I_k$ for `usualVandermondeInv α` and
`usualVandermonde α` over a field of characteristic zero with distinct nodes $\alpha$, deduced
from `confluentVandermondeInv_mul`. -/
theorem usualVandermondeInv_mul {F : Type*} [Field F] [CharZero F] {k : ℕ}
    {α : Fin k → F} (hα : Function.Injective α) :
    usualVandermondeInv α * usualVandermonde α = 1 := by
  rw [← confluentVandermonde_ones_reindex_eq_usualVandermonde α,
    ← confluentVandermondeInv_ones_reindex_eq_usualVandermondeInv α,
    reindex_mul_reindex, confluentVandermondeInv_mul hα (fun _ ↦ Nat.one_pos),
    reindex_one_eq_one]

/-- Explicit Taylor-derivative matrix inversion formula
$(\mathrm{usualVandermonde}\,\alpha)^{-1} = \mathrm{usualVandermondeInv}\,\alpha$ over a field of
characteristic zero with distinct nodes $\alpha$. -/
theorem usualVandermonde_inv {F : Type*} [Field F] [CharZero F] {k : ℕ}
    {α : Fin k → F} (hα : Function.Injective α) :
    (usualVandermonde α)⁻¹ = usualVandermondeInv α := by
  rw [← confluentVandermonde_ones_reindex_eq_usualVandermonde α,
    confluentVandermonde_reindex_inv hα (fun _ ↦ Nat.one_pos) (by simp),
    confluentVandermondeInv_ones_reindex_eq_usualVandermondeInv α]

end TaylorDerivativeInverse

/-! ### 4. Companion matrix eigenvectors and Vandermonde diagonalization -/

section CompanionDiagonalization

/-- Over any commutative ring, the characteristic polynomial of the companion matrix of
$\prod_{j=0}^{k-1} (X - \alpha_j)$ equals $\prod_{j=0}^{k-1} (X - \alpha_j)$. -/
theorem charpoly_monicCompanion_prod_X_sub_C {F : Type*} [CommRing F] {k : ℕ}
    (α : Fin k → F) :
    (monicCompanion k (∏ j : Fin k, (X - C (α j)))).charpoly =
      ∏ j : Fin k, (X - C (α j)) := by
  rcases subsingleton_or_nontrivial F with hsub | _
  · ext n
    exact hsub.elim _ _
  · refine charpoly_monicCompanion
      (Polynomial.monic_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C (α j)) ?_
    rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C (α j)]
    simp

/-- Bottom-row entry formula for `monicCompanion k (∏ j : Fin k, (X - C (α j)))` in terms of
`elemSymmNodes`. -/
theorem monicCompanion_prod_X_sub_C_apply_last {F : Type*} [CommRing F] {m : ℕ}
    (α : Fin (m + 1) → F) (j : Fin (m + 1)) :
    monicCompanion (m + 1) (∏ i : Fin (m + 1), (X - C (α i))) (Fin.last m) j =
      (-1 : F) ^ (m + 2 - j.val) * elemSymmNodes α (m + 1 - j.val) := by
  rw [monicCompanion_apply_last, coeff_prod_X_sub_C_eq_elemSymmNodes α j.isLt.le,
    show m + 2 - j.val = (m + 1 - j.val) + 1 by have := j.isLt; omega, pow_succ]
  ring

/-- Over any commutative ring, each Vandermonde column vector
$v_i = (1, \alpha_i, \alpha_i^2, \ldots, \alpha_i^{k-1})^T$ satisfies the eigenvalue relation
$C_P \, v_i = \alpha_i \, v_i$ for $P(X) = \prod_{j=0}^{k-1} (X - \alpha_j)$. -/
theorem monicCompanion_prod_mulVec_vandermondeCol {F : Type*} [CommRing F] {k : ℕ}
    (α : Fin k → F) (i : Fin k) :
    monicCompanion k (∏ j : Fin k, (X - C (α j))) *ᵥ (fun r : Fin k ↦ (α i) ^ r.val) =
      α i • (fun r : Fin k ↦ (α i) ^ r.val) := by
  rcases subsingleton_or_nontrivial F with hsub | _
  · funext r
    exact hsub.elim _ _
  let P : F[X] := ∏ j : Fin k, (X - C (α j))
  have hP_monic : P.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C (α j)
  have hP_deg : P.natDegree = k := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C (α j)]
    simp
  have hP_eval : P.eval (α i) = 0 := by
    dsimp only [P]
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  funext m
  rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  by_cases hm : m.val + 1 < k
  · let mSucc : Fin k := ⟨m.val + 1, hm⟩
    rw [Finset.sum_eq_single mSucc]
    · rw [monicCompanion_apply_of_val_succ_eq P (rfl : m.val + 1 = mSucc.val), one_mul]
      change (α i) ^ (m.val + 1) = α i * (α i) ^ m.val
      rw [pow_succ']
    · intro r _ hr
      have hrne : m.val + 1 ≠ r.val := fun h ↦ hr (Fin.ext h.symm)
      rw [monicCompanion_apply_of_val_succ_lt P hm hrne, zero_mul]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · have hm_last : m.val + 1 = k := by have := m.isLt; omega
    have hrow : ∀ r : Fin k, monicCompanion k P m r = -P.coeff r.val := fun r ↦ by
      rw [monicCompanion_apply]
      have hne : m.val + 1 ≠ r.val := by have := r.isLt; omega
      split_ifs with h1
      · exact absurd h1 hne
      · rfl
    have hsum :
        (∑ r : Fin k, monicCompanion k P m r * (α i) ^ r.val) =
          -(∑ r : Fin k, P.coeff r.val * (α i) ^ r.val) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [hrow r, neg_mul]
    have heval_sum : P.eval (α i) = (∑ r : Fin k, P.coeff r.val * (α i) ^ r.val) + (α i) ^ k := by
      rw [Polynomial.eval_eq_sum_range, hP_deg, Finset.sum_range_succ,
        ← Fin.sum_univ_eq_sum_range]
      have hck : P.coeff k = 1 := by
        rw [← hP_deg, ← Polynomial.leadingCoeff]
        exact hP_monic.leadingCoeff
      rw [hck, one_mul]
    rw [hP_eval] at heval_sum
    have hneg : -(∑ r : Fin k, P.coeff r.val * (α i) ^ r.val) = (α i) ^ k :=
      neg_eq_iff_add_eq_zero.mpr heval_sum.symm
    have hpow : (α i) ^ k = α i * (α i) ^ m.val := by
      rw [← congrArg ((α i) ^ ·) hm_last, pow_succ']
    change (∑ r : Fin k, monicCompanion k P m r * (α i) ^ r.val) = α i * (α i) ^ m.val
    rw [hsum, hneg, hpow]

/-- Matrix intertwining identity $C_P \, V = V \, \mathrm{diag}(\alpha_0, \ldots, \alpha_{k-1})$
over any commutative ring. -/
theorem monicCompanion_prod_mul_usualVandermonde {F : Type*} [CommRing F] {k : ℕ}
    (α : Fin k → F) :
    monicCompanion k (∏ j : Fin k, (X - C (α j))) * usualVandermonde α =
      usualVandermonde α * Matrix.diagonal α := by
  ext m i
  have hcol := congrFun (monicCompanion_prod_mulVec_vandermondeCol α i) m
  rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hcol
  rw [Matrix.mul_apply, Matrix.mul_diagonal]
  simp only [usualVandermonde_apply]
  rw [hcol, mul_comm]

/-- Diagonalization formula $C_P = V \, \mathrm{diag}(\alpha_0, \ldots, \alpha_{k-1}) \, V^{-1}$
for the companion matrix of $\prod_{j=0}^{k-1} (X - \alpha_j)$ over any field when $\alpha$ is
injective. -/
theorem monicCompanion_prod_eq_conj_diagonal {F : Type*} [Field F] {k : ℕ}
    {α : Fin k → F} (hα : Function.Injective α) :
    monicCompanion k (∏ j : Fin k, (X - C (α j))) =
      usualVandermonde α * Matrix.diagonal α * (usualVandermonde α)⁻¹ := by
  have hdet : IsUnit (usualVandermonde α).det :=
    (det_usualVandermonde_ne_zero_iff.mpr hα).isUnit
  rw [← monicCompanion_prod_mul_usualVandermonde α, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]

/-- Specializing `confluentJordanForm α (fun _ ↦ 1)` to unit multiplicities and reindexing along
$\sum_{i=0}^{k-1} 1 = k$ recovers the diagonal matrix `Matrix.diagonal α`. -/
theorem confluentJordanForm_ones_reindex_eq_diagonal {F : Type*} [CommRing F] {k : ℕ}
    (α : Fin k → F) :
    Matrix.reindex (finCongr (by simp : ∑ _ : Fin k, 1 = k))
      (finCongr (by simp : ∑ _ : Fin k, 1 = k))
      (confluentJordanForm α (fun _ : Fin k ↦ 1)) = Matrix.diagonal α := by
  ext i j
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, finCongr_symm_eq_finSigmaFinEquiv_ones i,
    finCongr_symm_eq_finSigmaFinEquiv_ones j]
  by_cases hij : i = j
  · subst hij
    rw [confluentJordanForm_apply_finSigmaFinEquiv_same, Matrix.upperBidiag_apply_self,
      Matrix.diagonal_apply_eq]
  · rw [confluentJordanForm_apply_finSigmaFinEquiv_of_ne _ _ hij, Matrix.diagonal_apply_ne _ hij]

end CompanionDiagonalization

/-! ### 5. Nonsingular linear Vandermonde systems -/

section UsualVandermondeSystems

/-- Matrix-vector representation of the Taylor-derivative solution formula for the nonsingular
linear Vandermonde system in terms of `usualVandermondeInv α`. -/
theorem usualVandermonde_system_eq_mulVec {F : Type*} [Field F] {k : ℕ}
    (α : Fin k → F) (u : Fin k → F) (i : Fin k) :
    (∑ j : Fin k,
        (u j / (j.val.factorial : F)) *
          (Polynomial.derivative^[j.val] (Lagrange.basis Finset.univ α i)).eval 0) =
      (usualVandermondeInv α *ᵥ u) i := by
  rw [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [usualVandermondeInv_apply, div_eq_mul_inv]
  ring

/-- Over any field with distinct nodes $\alpha$, the linear Vandermonde system
$\sum_{i=0}^{k-1} \alpha_i^n x_i = u_n$ ($0 \le n < k$) is equivalent to
$x = (\mathrm{usualVandermonde}\,\alpha)^{-1} u$. -/
theorem usualVandermonde_system_iff_mulVec_inv {F : Type*} [Field F] {k : ℕ}
    {α : Fin k → F} (hα : Function.Injective α) (u x : Fin k → F) :
    (∀ n : Fin k, ∑ i : Fin k, (α i) ^ n.val * x i = u n) ↔
      x = (usualVandermonde α)⁻¹ *ᵥ u := by
  have hdet : IsUnit (usualVandermonde α).det :=
    (det_usualVandermonde_ne_zero_iff.mpr hα).isUnit
  have hsys :
      (∀ n : Fin k, ∑ i : Fin k, (α i) ^ n.val * x i = u n) ↔
        usualVandermonde α *ᵥ x = u := by
    simp only [funext_iff, Matrix.mulVec, dotProduct, usualVandermonde_apply]
  rw [hsys]
  constructor
  · intro h
    have hmul := congrArg ((usualVandermonde α)⁻¹ *ᵥ ·) h
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec] at hmul
  · intro h
    have hmul := congrArg (usualVandermonde α *ᵥ ·) h
    rwa [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec] at hmul

/-- Explicit Taylor-derivative solution equivalence for the nonsingular linear Vandermonde system
$\sum_{i=0}^{k-1} \alpha_i^n x_i = u_n$ over a field of characteristic zero with distinct nodes
$\alpha$. -/
theorem usualVandermonde_system_iff {F : Type*} [Field F] [CharZero F] {k : ℕ}
    {α : Fin k → F} (hα : Function.Injective α) (u x : Fin k → F) :
    (∀ n : Fin k, ∑ i : Fin k, (α i) ^ n.val * x i = u n) ↔
      ∀ i : Fin k,
        x i = ∑ j : Fin k,
          (u j / (j.val.factorial : F)) *
            (Polynomial.derivative^[j.val] (Lagrange.basis Finset.univ α i)).eval 0 := by
  rw [usualVandermonde_system_iff_mulVec_inv hα, usualVandermonde_inv hα, funext_iff]
  refine forall_congr' fun i ↦ ?_
  rw [usualVandermonde_system_eq_mulVec]

end UsualVandermondeSystems

/-! ### 6. Symbolic $4 \times 4$ Vandermonde example and $s_4$ display-typo witness -/

section FourByFourExample

/-- The explicit $4 \times 4$ usual Vandermonde matrix associated with four nodes
$\alpha_1, \alpha_2, \alpha_3, \alpha_4 \in F$. -/
def exampleUsualMatrix {F : Type*} [CommRing F] (α₁ α₂ α₃ α₄ : F) :
    Matrix (Fin 4) (Fin 4) F :=
  Matrix.of ![![1, 1, 1, 1],
    ![α₁, α₂, α₃, α₄],
    ![α₁ ^ 2, α₂ ^ 2, α₃ ^ 2, α₄ ^ 2],
    ![α₁ ^ 3, α₂ ^ 3, α₃ ^ 3, α₄ ^ 3]]

/-- Definitional unfolding of `exampleUsualMatrix`. -/
theorem exampleUsualMatrix_def {F : Type*} [CommRing F] (α₁ α₂ α₃ α₄ : F) :
    exampleUsualMatrix α₁ α₂ α₃ α₄ =
      Matrix.of ![![1, 1, 1, 1],
        ![α₁, α₂, α₃, α₄],
        ![α₁ ^ 2, α₂ ^ 2, α₃ ^ 2, α₄ ^ 2],
        ![α₁ ^ 3, α₂ ^ 3, α₃ ^ 3, α₄ ^ 3]] := by rfl

/-- `exampleUsualMatrix α₁ α₂ α₃ α₄` coincides with `usualVandermonde ![α₁, α₂, α₃, α₄]`. -/
theorem exampleUsualMatrix_eq_usualVandermonde {F : Type*} [CommRing F] (α₁ α₂ α₃ α₄ : F) :
    exampleUsualMatrix α₁ α₂ α₃ α₄ = usualVandermonde ![α₁, α₂, α₃, α₄] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [exampleUsualMatrix_def, usualVandermonde_apply]

private theorem cubic_lagrange_expand {F : Type*} [Field F] (d β₁ β₂ β₃ : F) :
    C d⁻¹ * ((X - C β₁) * ((X - C β₂) * (X - C β₃))) =
      C (-(β₁ * β₂ * β₃) / d) +
        C ((β₁ * β₂ + β₁ * β₃ + β₂ * β₃) / d) * X +
        C (-(β₁ + β₂ + β₃) / d) * X ^ 2 +
        C (1 / d) * X ^ 3 := by
  simp only [div_eq_mul_inv, map_mul, map_add, map_neg, map_one]
  ring

private theorem coeff_cubic_canonical {F : Type*} [CommRing F] (c₀ c₁ c₂ c₃ : F) :
    (C c₀ + C c₁ * X + C c₂ * X ^ 2 + C c₃ * X ^ 3).coeff 0 = c₀ ∧
      (C c₀ + C c₁ * X + C c₂ * X ^ 2 + C c₃ * X ^ 3).coeff 1 = c₁ ∧
      (C c₀ + C c₁ * X + C c₂ * X ^ 2 + C c₃ * X ^ 3).coeff 2 = c₂ ∧
      (C c₀ + C c₁ * X + C c₂ * X ^ 2 + C c₃ * X ^ 3).coeff 3 = c₃ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [Polynomial.coeff_C, Polynomial.coeff_X, Polynomial.coeff_X_pow]

private theorem lagrangeBasis_fin4_factored {F : Type*} [Field F] (α : Fin 4 → F)
    (i j₁ j₂ j₃ : Fin 4) (hs : Finset.univ.erase i = {j₁, j₂, j₃})
    (h12 : j₁ ∉ ({j₂, j₃} : Finset (Fin 4))) (h23 : j₂ ∉ ({j₃} : Finset (Fin 4))) :
    Lagrange.basis Finset.univ α i =
      C (((α i - α j₁) * (α i - α j₂) * (α i - α j₃))⁻¹) *
        ((X - C (α j₁)) * (X - C (α j₂)) * (X - C (α j₃))) := by
  rw [lagrangeBasis_univ_eq_C_inv_prod_mul_prod, hs,
    Finset.prod_insert h12, Finset.prod_insert h23, Finset.prod_singleton,
    Finset.prod_insert h12, Finset.prod_insert h23, Finset.prod_singleton,
    ← mul_assoc (α i - α j₁), ← mul_assoc (X - C (α j₁))]

/-- Factored form of the first Lagrange basis polynomial $s_1(X)$ on four nodes. -/
theorem exampleUsual_lagrangeBasis_zero_factored {F : Type*} [Field F] (α₁ α₂ α₃ α₄ : F) :
    Lagrange.basis Finset.univ (![α₁, α₂, α₃, α₄] : Fin 4 → F) 0 =
      C (((α₁ - α₂) * (α₁ - α₃) * (α₁ - α₄))⁻¹) *
        ((X - C α₂) * (X - C α₃) * (X - C α₄)) :=
  lagrangeBasis_fin4_factored ![α₁, α₂, α₃, α₄] 0 1 2 3 (by decide) (by decide) (by decide)

/-- Factored form of the second Lagrange basis polynomial $s_2(X)$ on four nodes. -/
theorem exampleUsual_lagrangeBasis_one_factored {F : Type*} [Field F] (α₁ α₂ α₃ α₄ : F) :
    Lagrange.basis Finset.univ (![α₁, α₂, α₃, α₄] : Fin 4 → F) 1 =
      C (((α₂ - α₁) * (α₂ - α₃) * (α₂ - α₄))⁻¹) *
        ((X - C α₁) * (X - C α₃) * (X - C α₄)) :=
  lagrangeBasis_fin4_factored ![α₁, α₂, α₃, α₄] 1 0 2 3 (by decide) (by decide) (by decide)

/-- Factored form of the third Lagrange basis polynomial $s_3(X)$ on four nodes. -/
theorem exampleUsual_lagrangeBasis_two_factored {F : Type*} [Field F] (α₁ α₂ α₃ α₄ : F) :
    Lagrange.basis Finset.univ (![α₁, α₂, α₃, α₄] : Fin 4 → F) 2 =
      C (((α₃ - α₁) * (α₃ - α₂) * (α₃ - α₄))⁻¹) *
        ((X - C α₁) * (X - C α₂) * (X - C α₄)) :=
  lagrangeBasis_fin4_factored ![α₁, α₂, α₃, α₄] 2 0 1 3 (by decide) (by decide) (by decide)

/-- Factored form of the fourth Lagrange basis polynomial $s_4(X)$ on four nodes. -/
theorem exampleUsual_lagrangeBasis_three_factored {F : Type*} [Field F] (α₁ α₂ α₃ α₄ : F) :
    Lagrange.basis Finset.univ (![α₁, α₂, α₃, α₄] : Fin 4 → F) 3 =
      C (((α₄ - α₁) * (α₄ - α₂) * (α₄ - α₃))⁻¹) *
        ((X - C α₁) * (X - C α₂) * (X - C α₃)) :=
  lagrangeBasis_fin4_factored ![α₁, α₂, α₃, α₄] 3 0 1 2 (by decide) (by decide) (by decide)

/-- Canonical-basis expansion of $s_1(X)$ on four nodes $\alpha_1, \alpha_2, \alpha_3, \alpha_4$. -/
theorem exampleUsual_lagrangeBasis_zero {F : Type*} [Field F] (α₁ α₂ α₃ α₄ : F) :
    Lagrange.basis Finset.univ (![α₁, α₂, α₃, α₄] : Fin 4 → F) 0 =
      C (-(α₂ * α₃ * α₄) / ((α₁ - α₂) * (α₁ - α₃) * (α₁ - α₄))) +
        C ((α₂ * α₃ + α₂ * α₄ + α₃ * α₄) / ((α₁ - α₂) * (α₁ - α₃) * (α₁ - α₄))) * X +
        C (-(α₂ + α₃ + α₄) / ((α₁ - α₂) * (α₁ - α₃) * (α₁ - α₄))) * X ^ 2 +
        C (1 / ((α₁ - α₂) * (α₁ - α₃) * (α₁ - α₄))) * X ^ 3 := by
  rw [exampleUsual_lagrangeBasis_zero_factored, mul_assoc (X - C α₂), cubic_lagrange_expand]

/-- Canonical-basis expansion of $s_2(X)$ on four nodes $\alpha_1, \alpha_2, \alpha_3, \alpha_4$. -/
theorem exampleUsual_lagrangeBasis_one {F : Type*} [Field F] (α₁ α₂ α₃ α₄ : F) :
    Lagrange.basis Finset.univ (![α₁, α₂, α₃, α₄] : Fin 4 → F) 1 =
      C (-(α₁ * α₃ * α₄) / ((α₂ - α₁) * (α₂ - α₃) * (α₂ - α₄))) +
        C ((α₁ * α₃ + α₁ * α₄ + α₃ * α₄) / ((α₂ - α₁) * (α₂ - α₃) * (α₂ - α₄))) * X +
        C (-(α₁ + α₃ + α₄) / ((α₂ - α₁) * (α₂ - α₃) * (α₂ - α₄))) * X ^ 2 +
        C (1 / ((α₂ - α₁) * (α₂ - α₃) * (α₂ - α₄))) * X ^ 3 := by
  rw [exampleUsual_lagrangeBasis_one_factored, mul_assoc (X - C α₁), cubic_lagrange_expand]

/-- Canonical-basis expansion of $s_3(X)$ on four nodes $\alpha_1, \alpha_2, \alpha_3, \alpha_4$. -/
theorem exampleUsual_lagrangeBasis_two {F : Type*} [Field F] (α₁ α₂ α₃ α₄ : F) :
    Lagrange.basis Finset.univ (![α₁, α₂, α₃, α₄] : Fin 4 → F) 2 =
      C (-(α₁ * α₂ * α₄) / ((α₃ - α₁) * (α₃ - α₂) * (α₃ - α₄))) +
        C ((α₁ * α₂ + α₁ * α₄ + α₂ * α₄) / ((α₃ - α₁) * (α₃ - α₂) * (α₃ - α₄))) * X +
        C (-(α₁ + α₂ + α₄) / ((α₃ - α₁) * (α₃ - α₂) * (α₃ - α₄))) * X ^ 2 +
        C (1 / ((α₃ - α₁) * (α₃ - α₂) * (α₃ - α₄))) * X ^ 3 := by
  rw [exampleUsual_lagrangeBasis_two_factored, mul_assoc (X - C α₁), cubic_lagrange_expand]

/-- Canonical-basis expansion of $s_4(X)$ on four nodes $\alpha_1, \alpha_2, \alpha_3, \alpha_4$,
with quadratic coefficient $-(\alpha_1 + \alpha_2 + \alpha_3) / ((\alpha_4 - \alpha_1)
(\alpha_4 - \alpha_2)(\alpha_4 - \alpha_3))$. -/
theorem exampleUsual_lagrangeBasis_three {F : Type*} [Field F] (α₁ α₂ α₃ α₄ : F) :
    Lagrange.basis Finset.univ (![α₁, α₂, α₃, α₄] : Fin 4 → F) 3 =
      C (-(α₁ * α₂ * α₃) / ((α₄ - α₁) * (α₄ - α₂) * (α₄ - α₃))) +
        C ((α₁ * α₂ + α₁ * α₃ + α₂ * α₃) / ((α₄ - α₁) * (α₄ - α₂) * (α₄ - α₃))) * X +
        C (-(α₁ + α₂ + α₃) / ((α₄ - α₁) * (α₄ - α₂) * (α₄ - α₃))) * X ^ 2 +
        C (1 / ((α₄ - α₁) * (α₄ - α₂) * (α₄ - α₃))) * X ^ 3 := by
  rw [exampleUsual_lagrangeBasis_three_factored, mul_assoc (X - C α₁), cubic_lagrange_expand]

/-- Concrete witness over $\mathbb{Q}$ at distinct nodes $\alpha = (1, 2, 3, 4)$ confirming that
the quadratic coefficient of $s_4(X)$ equals $-(\alpha_0 + \alpha_1 + \alpha_2) /
((\alpha_3 - \alpha_0)(\alpha_3 - \alpha_1)(\alpha_3 - \alpha_2)) = -1$ rather than
$-(\alpha_0 + \alpha_1 + \alpha_3) /
((\alpha_3 - \alpha_0)(\alpha_3 - \alpha_1)(\alpha_3 - \alpha_2)) = -7/6$. -/
theorem exampleUsual_s4_display_typo_counterexample :
    let α : Fin 4 → ℚ := ![1, 2, 3, 4]
    Function.Injective α ∧
      (Lagrange.basis Finset.univ α 3).coeff 2 =
        -(α 0 + α 1 + α 2) / ((α 3 - α 0) * (α 3 - α 1) * (α 3 - α 2)) ∧
      (Lagrange.basis Finset.univ α 3).coeff 2 ≠
        -(α 0 + α 1 + α 3) / ((α 3 - α 0) * (α 3 - α 1) * (α 3 - α 2)) := by
  intro α
  have hα : Function.Injective α := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp_all [α]
  have hc2 : (Lagrange.basis Finset.univ α 3).coeff 2 =
      -(α 0 + α 1 + α 2) / ((α 3 - α 0) * (α 3 - α 1) * (α 3 - α 2)) := by
    dsimp only [α]
    rw [exampleUsual_lagrangeBasis_three, (coeff_cubic_canonical _ _ _ _).2.2.1]
    norm_num
  refine ⟨hα, hc2, ?_⟩
  rw [hc2]
  dsimp only [α]
  norm_num

/-- The explicit $4 \times 4$ inverse matrix of `exampleUsualMatrix α₁ α₂ α₃ α₄`. -/
noncomputable def exampleUsualInvMatrix {F : Type*} [Field F] (α₁ α₂ α₃ α₄ : F) :
    Matrix (Fin 4) (Fin 4) F :=
  Matrix.of
    ![![-(α₂ * α₃ * α₄) / ((α₁ - α₂) * (α₁ - α₃) * (α₁ - α₄)),
        (α₂ * α₃ + α₂ * α₄ + α₃ * α₄) / ((α₁ - α₂) * (α₁ - α₃) * (α₁ - α₄)),
        -(α₂ + α₃ + α₄) / ((α₁ - α₂) * (α₁ - α₃) * (α₁ - α₄)),
        1 / ((α₁ - α₂) * (α₁ - α₃) * (α₁ - α₄))],
      ![-(α₁ * α₃ * α₄) / ((α₂ - α₁) * (α₂ - α₃) * (α₂ - α₄)),
        (α₁ * α₃ + α₁ * α₄ + α₃ * α₄) / ((α₂ - α₁) * (α₂ - α₃) * (α₂ - α₄)),
        -(α₁ + α₃ + α₄) / ((α₂ - α₁) * (α₂ - α₃) * (α₂ - α₄)),
        1 / ((α₂ - α₁) * (α₂ - α₃) * (α₂ - α₄))],
      ![-(α₁ * α₂ * α₄) / ((α₃ - α₁) * (α₃ - α₂) * (α₃ - α₄)),
        (α₁ * α₂ + α₁ * α₄ + α₂ * α₄) / ((α₃ - α₁) * (α₃ - α₂) * (α₃ - α₄)),
        -(α₁ + α₂ + α₄) / ((α₃ - α₁) * (α₃ - α₂) * (α₃ - α₄)),
        1 / ((α₃ - α₁) * (α₃ - α₂) * (α₃ - α₄))],
      ![-(α₁ * α₂ * α₃) / ((α₄ - α₁) * (α₄ - α₂) * (α₄ - α₃)),
        (α₁ * α₂ + α₁ * α₃ + α₂ * α₃) / ((α₄ - α₁) * (α₄ - α₂) * (α₄ - α₃)),
        -(α₁ + α₂ + α₃) / ((α₄ - α₁) * (α₄ - α₂) * (α₄ - α₃)),
        1 / ((α₄ - α₁) * (α₄ - α₂) * (α₄ - α₃))]]

/-- Definitional unfolding of `exampleUsualInvMatrix`. -/
theorem exampleUsualInvMatrix_def {F : Type*} [Field F] (α₁ α₂ α₃ α₄ : F) :
    exampleUsualInvMatrix α₁ α₂ α₃ α₄ =
      Matrix.of
        ![![-(α₂ * α₃ * α₄) / ((α₁ - α₂) * (α₁ - α₃) * (α₁ - α₄)),
            (α₂ * α₃ + α₂ * α₄ + α₃ * α₄) / ((α₁ - α₂) * (α₁ - α₃) * (α₁ - α₄)),
            -(α₂ + α₃ + α₄) / ((α₁ - α₂) * (α₁ - α₃) * (α₁ - α₄)),
            1 / ((α₁ - α₂) * (α₁ - α₃) * (α₁ - α₄))],
          ![-(α₁ * α₃ * α₄) / ((α₂ - α₁) * (α₂ - α₃) * (α₂ - α₄)),
            (α₁ * α₃ + α₁ * α₄ + α₃ * α₄) / ((α₂ - α₁) * (α₂ - α₃) * (α₂ - α₄)),
            -(α₁ + α₃ + α₄) / ((α₂ - α₁) * (α₂ - α₃) * (α₂ - α₄)),
            1 / ((α₂ - α₁) * (α₂ - α₃) * (α₂ - α₄))],
          ![-(α₁ * α₂ * α₄) / ((α₃ - α₁) * (α₃ - α₂) * (α₃ - α₄)),
            (α₁ * α₂ + α₁ * α₄ + α₂ * α₄) / ((α₃ - α₁) * (α₃ - α₂) * (α₃ - α₄)),
            -(α₁ + α₂ + α₄) / ((α₃ - α₁) * (α₃ - α₂) * (α₃ - α₄)),
            1 / ((α₃ - α₁) * (α₃ - α₂) * (α₃ - α₄))],
          ![-(α₁ * α₂ * α₃) / ((α₄ - α₁) * (α₄ - α₂) * (α₄ - α₃)),
            (α₁ * α₂ + α₁ * α₃ + α₂ * α₃) / ((α₄ - α₁) * (α₄ - α₂) * (α₄ - α₃)),
            -(α₁ + α₂ + α₃) / ((α₄ - α₁) * (α₄ - α₂) * (α₄ - α₃)),
            1 / ((α₄ - α₁) * (α₄ - α₂) * (α₄ - α₃))]] := by rfl

private theorem coeff_cubic_canonical_vec {F : Type*} [CommRing F] (c₀ c₁ c₂ c₃ : F)
    (j : Fin 4) :
    ![c₀, c₁, c₂, c₃] j =
      (C c₀ + C c₁ * X + C c₂ * X ^ 2 + C c₃ * X ^ 3).coeff j.val := by
  have h := coeff_cubic_canonical c₀ c₁ c₂ c₃
  fin_cases j
  · exact h.1.symm
  · exact h.2.1.symm
  · exact h.2.2.1.symm
  · exact h.2.2.2.symm

/-- Entrywise identification of `exampleUsualInvMatrix α₁ α₂ α₃ α₄` with the canonical-basis
coefficients of `Lagrange.basis Finset.univ ![α₁, α₂, α₃, α₄]`. -/
theorem exampleUsualInvMatrix_apply_eq_coeff {F : Type*} [Field F] (α₁ α₂ α₃ α₄ : F)
    (i j : Fin 4) :
    exampleUsualInvMatrix α₁ α₂ α₃ α₄ i j =
      (Lagrange.basis Finset.univ (![α₁, α₂, α₃, α₄] : Fin 4 → F) i).coeff j.val := by
  rw [exampleUsualInvMatrix_def, Matrix.of_apply]
  fin_cases i
  · change _ = (Lagrange.basis Finset.univ (![α₁, α₂, α₃, α₄] : Fin 4 → F) 0).coeff j.val
    rw [exampleUsual_lagrangeBasis_zero]
    exact coeff_cubic_canonical_vec _ _ _ _ j
  · change _ = (Lagrange.basis Finset.univ (![α₁, α₂, α₃, α₄] : Fin 4 → F) 1).coeff j.val
    rw [exampleUsual_lagrangeBasis_one]
    exact coeff_cubic_canonical_vec _ _ _ _ j
  · change _ = (Lagrange.basis Finset.univ (![α₁, α₂, α₃, α₄] : Fin 4 → F) 2).coeff j.val
    rw [exampleUsual_lagrangeBasis_two]
    exact coeff_cubic_canonical_vec _ _ _ _ j
  · change _ = (Lagrange.basis Finset.univ (![α₁, α₂, α₃, α₄] : Fin 4 → F) 3).coeff j.val
    rw [exampleUsual_lagrangeBasis_three]
    exact coeff_cubic_canonical_vec _ _ _ _ j

/-- Over a field of characteristic zero, `exampleUsualInvMatrix α₁ α₂ α₃ α₄` coincides with
`usualVandermondeInv ![α₁, α₂, α₃, α₄]`. -/
theorem exampleUsualInvMatrix_eq_usualVandermondeInv {F : Type*} [Field F] [CharZero F]
    (α₁ α₂ α₃ α₄ : F) :
    exampleUsualInvMatrix α₁ α₂ α₃ α₄ = usualVandermondeInv ![α₁, α₂, α₃, α₄] := by
  ext i j
  rw [exampleUsualInvMatrix_apply_eq_coeff, usualVandermondeInv_apply_eq_coeff]

/-- Left-inverse identity `exampleUsualInvMatrix α₁ α₂ α₃ α₄ * exampleUsualMatrix α₁ α₂ α₃ α₄ = 1`
over any field when the four nodes are pairwise distinct. -/
theorem exampleUsualInvMatrix_mul {F : Type*} [Field F] {α₁ α₂ α₃ α₄ : F}
    (hα : Function.Injective (![α₁, α₂, α₃, α₄] : Fin 4 → F)) :
    exampleUsualInvMatrix α₁ α₂ α₃ α₄ * exampleUsualMatrix α₁ α₂ α₃ α₄ = 1 := by
  have heq : exampleUsualInvMatrix α₁ α₂ α₃ α₄ =
      Matrix.of fun i j : Fin 4 ↦
        (Lagrange.basis Finset.univ (![α₁, α₂, α₃, α₄] : Fin 4 → F) i).coeff j.val := by
    ext i j
    exact exampleUsualInvMatrix_apply_eq_coeff α₁ α₂ α₃ α₄ i j
  rw [heq, exampleUsualMatrix_eq_usualVandermonde]
  exact matrix_coeff_lagrangeBasis_mul_usualVandermonde hα

/-- Right-inverse identity
`exampleUsualMatrix α₁ α₂ α₃ α₄ * exampleUsualInvMatrix α₁ α₂ α₃ α₄ = 1` over any field when the
four nodes are pairwise distinct. -/
theorem exampleUsualMatrix_mul_inv {F : Type*} [Field F] {α₁ α₂ α₃ α₄ : F}
    (hα : Function.Injective (![α₁, α₂, α₃, α₄] : Fin 4 → F)) :
    exampleUsualMatrix α₁ α₂ α₃ α₄ * exampleUsualInvMatrix α₁ α₂ α₃ α₄ = 1 :=
  mul_eq_one_comm.mp (exampleUsualInvMatrix_mul hα)

/-- Explicit matrix inversion identity
`(exampleUsualMatrix α₁ α₂ α₃ α₄)⁻¹ = exampleUsualInvMatrix α₁ α₂ α₃ α₄` over any field when the
four nodes are pairwise distinct. -/
theorem exampleUsualMatrix_inv {F : Type*} [Field F] {α₁ α₂ α₃ α₄ : F}
    (hα : Function.Injective (![α₁, α₂, α₃, α₄] : Fin 4 → F)) :
    (exampleUsualMatrix α₁ α₂ α₃ α₄)⁻¹ = exampleUsualInvMatrix α₁ α₂ α₃ α₄ :=
  Matrix.inv_eq_right_inv (exampleUsualMatrix_mul_inv hα)

end FourByFourExample

end Papers.arxiv_2010_03862
