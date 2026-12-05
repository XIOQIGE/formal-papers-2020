module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nazar Emirov, Cheng Cheng, Qiyu Sun, Zhihua
   Qu, "Distributed algorithms to determine eigenvectors of matrices on spatially distributed
   networks", arXiv:2011.11223 (v1), https://arxiv.org/abs/2011.11223v1. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_11223.GeodesicWidth
public import Mathlib.Data.Finset.Pi

import Mathlib.Tactic.FinCases

/-!
# Polynomial Graph Filters, 1-Hop Preconditioners, and Distributed Realizations

This module formalizes Section 4 of Nazar Emirov, Cheng Cheng, Qiyu Sun, and Zhihua Qu,
*"Distributed algorithms to determine eigenvectors of matrices on spatially distributed networks"*
(`arXiv:2011.11223v1`), covering multivariate polynomial graph filters of commuting graph shifts,
entrywise norm majorants, 1-hop distributed preconditioners, 1-hop iterative realizations, and
the compiled-source unbound-index erratum in Eq. `\eqref{Rpreconditionsym.def}`.

## Main declarations

- `Papers.arxiv_2011_11223.IsGraphShift`, `Papers.arxiv_2011_11223.multiShiftProd`,
  `Papers.arxiv_2011_11223.polyGraphFilter`: elementary graph shifts (`HasGeodesicWidthLe G S 1`),
  ordered matrix monomial products $\mathbf{S}_1^{l_1} \cdots \mathbf{S}_d^{l_d}$, and multivariate
  polynomial graph filters $h(\mathbf{S}_1, \ldots, \mathbf{S}_d)$ with geodesic-width bound
  $\omega(\mathbf{A}) \le \sum_{k=1}^d L_k$.
- `Papers.arxiv_2011_11223.conjTranspose_polyGraphFilter`: adjoint filter identity
  $\mathbf{A}^* = \sum \overline{h_{l_1,\dots,l_d}} (\mathbf{S}_1^*)^{l_1} \cdots
  (\mathbf{S}_d^*)^{l_d}$ for commuting shifts.
- `Papers.arxiv_2011_11223.absMatrix`, `Papers.arxiv_2011_11223.majorantPolyFilter`,
  `Papers.arxiv_2011_11223.norm_polyGraphFilter_apply_le`: entrywise norm majorant matrix
  $\widehat{\mathbf{A}}$ satisfying $|A(i, j)| \le \widehat{A}(i, j)$.
- `Papers.arxiv_2011_11223.oneHopPrecondDiag`, `Papers.arxiv_2011_11223.oneHopPrecondMatrix`,
  `Papers.arxiv_2011_11223.oneHopPrecondMatrixC`,
  `Papers.arxiv_2011_11223.oneHopSymPrecondDiag`: 1-hop diagonal preconditioners
  $\widehat{\mathbf{Q}}_c$ and repaired $\widehat{\mathbf{Q}}_c^{\mathrm{sym}}$, together with
  $\widehat{\mathbf{Q}}_c - \mathbf{P}_{\mathbf{A}} \succeq 0$,
  $\widehat{\mathbf{Q}}_c^2 - \mathbf{A}^*\mathbf{A} \succeq 0$, nonsingularity for $c > 0$,
  and row-sum domination for $\widehat{\mathbf{Q}}_c^{\mathrm{sym}}$.
- `Papers.arxiv_2011_11223.oneHopPolyIter`, `Papers.arxiv_2011_11223.oneHopMaxStep`,
  `Papers.arxiv_2011_11223.oneHopMaxIter`,
  `Papers.arxiv_2011_11223.oneHopMaxIter_eq_oneHopPrecondDiag`: 1-hop distributed realizations
  of the PGDA/SPGDA iterations and 1-hop maximum-propagation construction of
  $\widehat{\mathbf{Q}}_c$ and $\widehat{\mathbf{Q}}_c^{\mathrm{sym}}$.
- `Papers.arxiv_2011_11223.literalUnboundSymPrecondDiag`,
  `Papers.arxiv_2011_11223.erratum_Rpreconditionsym_counterexample`: explicit 3-vertex path graph
  counterexample showing that the unbound index $j$ in Eq. `\eqref{Rpreconditionsym.def}` violates
  row-sum domination and positive semidefiniteness of $\mathbf{Q}^{\mathrm{sym}} - \mathbf{A}$.

## Source correspondence

- Section 4 (`EigenvaluesArXiv3.tex`, line 450): graph shift predicate (`IsGraphShift`).
- Section 4 (`EigenvaluesArXiv3.tex`, , lines 452–469): polynomial
  graph filter `polyGraphFilter` and geodesic-width bound `geodesicWidth_polyGraphFilter_le`.
- Section 4 (`EigenvaluesArXiv3.tex`, , lines 479–482):
  adjoint polynomial filter (`conjTranspose_polyGraphFilter_rev`, `conjTranspose_polyGraphFilter`).
- Section 4 (`EigenvaluesArXiv3.tex`, lines 543–552): entrywise majorant $\widehat{\mathbf{A}}$
  (`absMatrix`, `majorantPolyFilter`, `norm_polyGraphFilter_apply_le`).
- Section 4 (`EigenvaluesArXiv3.tex`, , ,
  lines 535–562): 1-hop preconditioners (`oneHopPrecondDiag`, `oneHopSymPrecondDiag`).
- Section 4 (`EigenvaluesArXiv3.tex`, ,
  , lines 489–608): 1-hop distributed realizations
  (`oneHopPolyIter`, `oneHopMaxStep`, `oneHopMaxIter`, `oneHopMaxIter_eq_oneHopPrecondDiag`).

## Formalization Notes

- In `EigenvaluesArXiv3.tex` (`arXiv:2011.11223v1`), Section 4, Eq. `\eqref{Rpreconditionsym.def}`
  (line 541) defines
  $$\widehat Q_c^{\mathrm{sym}}(i,i) = \max\Big\{\sum_{k \in V} \widehat A(j,k), c\Big\},
    \quad i \in V,$$
  with an unbound row index `j` instead of `i` (compare Algorithm 4.2, line 606, where
  $\widehat Q_c^{\mathrm{sym}}(i,i) = \max(a_1(i), c)$ with $a_1(i) = (\widehat{\mathbf{A}}
  \mathbf{1})(i)$). Formalized in `literalUnboundSymPrecondDiag` and refuted in
  `erratum_Rpreconditionsym_counterexample` on the 3-vertex path graph $P_3$ with
  $\mathbf{A} = \mathbf{I} + \frac{1}{2}\mathbf{S} \succeq 0$, $c = \frac{1}{2}$, center
  $i = 1$, and leaf $j = 0$, where $3/2 < 2$ and $\frac{3}{2}\mathbf{I} - \mathbf{A} \not\succeq 0$.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder

namespace Papers.arxiv_2011_11223

/-! ### 1. Graph Shifts and Multivariate Polynomial Graph Filters -/

section GraphShiftsAndFilters

variable {V α : Type*}

/-- An elementary graph shift on a graph `G` is a matrix of geodesic-width at most `1`. -/
def IsGraphShift [Zero α] (G : SimpleGraph V) (S : Matrix V V α) : Prop :=
  HasGeodesicWidthLe G S 1

/-- Definitional expansion of `IsGraphShift`. -/
theorem isGraphShift_def [Zero α] (G : SimpleGraph V) (S : Matrix V V α) :
    IsGraphShift G S ↔ HasGeodesicWidthLe G S 1 :=
  Iff.rfl

/-- Simplification equivalence for `IsGraphShift`. -/
@[simp, grind =]
theorem isGraphShift_iff [Zero α] {G : SimpleGraph V} {S : Matrix V V α} :
    IsGraphShift G S ↔ HasGeodesicWidthLe G S 1 :=
  Iff.rfl

/-- The conjugate transpose of a graph shift is again a graph shift. -/
theorem IsGraphShift.conjTranspose [NonUnitalNonAssocSemiring α] [StarRing α]
    {G : SimpleGraph V} {S : Matrix V V α} (hS : IsGraphShift G S) :
    IsGraphShift G Sᴴ :=
  HasGeodesicWidthLe.conjTranspose hS

/-- Off-1-hop-neighborhood entries of a graph shift vanish. -/
theorem IsGraphShift.eq_zero_of_not_mem_hopBall [Fintype V] [Zero α] {G : SimpleGraph V}
    {S : Matrix V V α} (hS : IsGraphShift G S) {i j : V} (hj : j ∉ hopBall G i 1) :
    S i j = 0 :=
  Papers.arxiv_2011_11223.eq_zero_of_not_mem_hopBall hS hj

/-- Ordered matrix monomial product $\mathbf{S}_0^{l_0} \cdots \mathbf{S}_{d-1}^{l_{d-1}}$ for
a family of matrices `S : Fin d → Matrix V V α` and multi-index `l : Fin d → ℕ`. -/
def multiShiftProd [Fintype V] [DecidableEq V] [Semiring α] :
    {d : ℕ} → (S : Fin d → Matrix V V α) → (l : Fin d → ℕ) → Matrix V V α
  | 0, _, _ => 1
  | _ + 1, S, l => S 0 ^ l 0 * multiShiftProd (fun k ↦ S k.succ) (fun k ↦ l k.succ)

/-- Base case (`d = 0`) of `multiShiftProd`. -/
@[simp]
theorem multiShiftProd_zero [Fintype V] [DecidableEq V] [Semiring α]
    (S : Fin 0 → Matrix V V α) (l : Fin 0 → ℕ) :
    multiShiftProd S l = 1 :=
  rfl

/-- Inductive step (`d + 1`) of `multiShiftProd`. -/
@[simp]
theorem multiShiftProd_succ [Fintype V] [DecidableEq V] [Semiring α] {d : ℕ}
    (S : Fin (d + 1) → Matrix V V α) (l : Fin (d + 1) → ℕ) :
    multiShiftProd S l = S 0 ^ l 0 * multiShiftProd (fun k ↦ S k.succ) (fun k ↦ l k.succ) :=
  rfl

/-- An ordered monomial product of graph shifts has geodesic-width at most the total degree
`∑ k, l k`. -/
theorem hasGeodesicWidthLe_multiShiftProd [Fintype V] [DecidableEq V] [Semiring α]
    {G : SimpleGraph V} {d : ℕ} {S : Fin d → Matrix V V α}
    (hS : ∀ k, IsGraphShift G (S k)) (l : Fin d → ℕ) :
    HasGeodesicWidthLe G (multiShiftProd S l) (∑ k, l k) := by
  induction d with
  | zero =>
    simpa using (hasGeodesicWidthLe_one G : HasGeodesicWidthLe G (1 : Matrix V V α) 0)
  | succ d ih =>
    rw [multiShiftProd_succ, Fin.sum_univ_succ]
    have h0 : HasGeodesicWidthLe G (S 0 ^ l 0) (l 0) := by
      simpa using (hS 0).pow (l 0)
    exact h0.mul (ih (fun k ↦ hS k.succ) (fun k ↦ l k.succ))

/-- Multivariate polynomial graph filter
$$h(\mathbf{S}_1, \ldots, \mathbf{S}_d) =
  \sum_{l_1=0}^{L_1} \cdots \sum_{l_d=0}^{L_d} h_{l_1, \dots, l_d}
  \mathbf{S}_1^{l_1} \cdots \mathbf{S}_d^{l_d}.$$ -/
def polyGraphFilter [Fintype V] [DecidableEq V] [Semiring α] {d : ℕ}
    (S : Fin d → Matrix V V α) (L : Fin d → ℕ) (h : (Fin d → ℕ) → α) : Matrix V V α :=
  ∑ l ∈ Finset.univ.pi (fun k ↦ Finset.range (L k + 1)),
    h (fun k ↦ l k (Finset.mem_univ k)) • multiShiftProd S (fun k ↦ l k (Finset.mem_univ k))

/-- Definitional expansion of `polyGraphFilter`. -/
theorem polyGraphFilter_def [Fintype V] [DecidableEq V] [Semiring α] {d : ℕ}
    (S : Fin d → Matrix V V α) (L : Fin d → ℕ) (h : (Fin d → ℕ) → α) :
    polyGraphFilter S L h =
      ∑ l ∈ Finset.univ.pi (fun k ↦ Finset.range (L k + 1)),
        h (fun k ↦ l k (Finset.mem_univ k)) •
          multiShiftProd S (fun k ↦ l k (Finset.mem_univ k)) :=
  rfl

/-- Expansion of `polyGraphFilter` over the non-dependent box `Fintype.piFinset`. -/
theorem polyGraphFilter_eq_piFinset [Fintype V] [DecidableEq V] [Semiring α] {d : ℕ}
    (S : Fin d → Matrix V V α) (L : Fin d → ℕ) (h : (Fin d → ℕ) → α) :
    polyGraphFilter S L h =
      ∑ l ∈ Fintype.piFinset (fun k ↦ Finset.range (L k + 1)), h l • multiShiftProd S l := by
  rw [polyGraphFilter_def]
  refine Finset.sum_bij'
    (fun l _ k ↦ l k (Finset.mem_univ k))
    (fun l _ k _ ↦ l k)
    (fun l hl ↦ Fintype.mem_piFinset.mpr fun k ↦ Finset.mem_pi.mp hl k (Finset.mem_univ k))
    (fun l hl ↦ Finset.mem_pi.mpr fun k _ ↦ Fintype.mem_piFinset.mp hl k)
    (fun l _ ↦ rfl) (fun l _ ↦ rfl) (fun l _ ↦ rfl)

private lemma hasGeodesicWidthLe_finset_sum [AddCommMonoid α] {G : SimpleGraph V} {ι : Type*}
    (s : Finset ι) (f : ι → Matrix V V α) (w : ℕ)
    (hf : ∀ x ∈ s, HasGeodesicWidthLe G (f x) w) :
    HasGeodesicWidthLe G (∑ x ∈ s, f x) w := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))

/-- A multivariate polynomial graph filter of degree bounds `L` has geodesic-width at most
`∑ k, L k`. -/
theorem hasGeodesicWidthLe_polyGraphFilter [Fintype V] [DecidableEq V] [Semiring α]
    {G : SimpleGraph V} {d : ℕ} {S : Fin d → Matrix V V α}
    (hS : ∀ k, IsGraphShift G (S k)) (L : Fin d → ℕ) (h : (Fin d → ℕ) → α) :
    HasGeodesicWidthLe G (polyGraphFilter S L h) (∑ k, L k) := by
  rw [polyGraphFilter_eq_piFinset]
  refine hasGeodesicWidthLe_finset_sum _ _ _ fun l hl ↦ ?_
  have hdeg : ∑ k, l k ≤ ∑ k, L k := by
    refine Finset.sum_le_sum fun k _ ↦ ?_
    exact Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hl k))
  exact HasGeodesicWidthLe.smul (h l) ((hasGeodesicWidthLe_multiShiftProd hS l).mono hdeg)

/-- On a connected graph, the geodesic-width of a polynomial graph filter is at most the total
polynomial degree `∑ k, L k`. -/
theorem geodesicWidth_polyGraphFilter_le [Fintype V] [DecidableEq V] [Semiring α]
    {G : SimpleGraph V} (hG : G.Connected) {d : ℕ} {S : Fin d → Matrix V V α}
    (hS : ∀ k, IsGraphShift G (S k)) (L : Fin d → ℕ) (h : (Fin d → ℕ) → α) :
    geodesicWidth hG (polyGraphFilter S L h) ≤ ∑ k, L k :=
  geodesicWidth_le hG (hasGeodesicWidthLe_polyGraphFilter hS L h)

end GraphShiftsAndFilters

/-! ### 2. Adjoint Polynomial Graph Filter -/

section AdjointFilter

variable {V α : Type*}

private lemma commute_multiShiftProd [Fintype V] [DecidableEq V] [Semiring α] {d : ℕ}
    (M : Matrix V V α) (S : Fin d → Matrix V V α) (l : Fin d → ℕ)
    (hM : ∀ k, Commute M (S k)) :
    Commute M (multiShiftProd S l) := by
  induction d with
  | zero =>
    simp
  | succ d ih =>
    rw [multiShiftProd_succ]
    exact (hM 0).pow_right (l 0) |>.mul_right (ih (fun k ↦ S k.succ) (fun k ↦ l k.succ)
      fun k ↦ hM k.succ)

private lemma multiShiftProd_snoc [Fintype V] [DecidableEq V] [Semiring α] {d : ℕ}
    (S : Fin (d + 1) → Matrix V V α) (l : Fin (d + 1) → ℕ) :
    multiShiftProd S l =
      multiShiftProd (fun k : Fin d ↦ S k.castSucc) (fun k ↦ l k.castSucc) *
        S (Fin.last d) ^ l (Fin.last d) := by
  induction d with
  | zero =>
    simp
  | succ d ih =>
    rw [multiShiftProd_succ, ih (fun k ↦ S k.succ) (fun k ↦ l k.succ)]
    conv_rhs => rw [multiShiftProd_succ]
    simp only [Fin.castSucc_zero, Fin.succ_castSucc, Fin.succ_last, mul_assoc]

/-- Conjugate transpose of an ordered monomial product reverses the shift order. -/
theorem conjTranspose_multiShiftProd_rev [Fintype V] [DecidableEq V] [Semiring α] [StarRing α]
    {d : ℕ} (S : Fin d → Matrix V V α) (l : Fin d → ℕ) :
    (multiShiftProd S l)ᴴ =
      multiShiftProd (fun k ↦ (S (Fin.rev k))ᴴ) (fun k ↦ l (Fin.rev k)) := by
  induction d with
  | zero =>
    simp
  | succ d ih =>
    rw [multiShiftProd_succ, Matrix.conjTranspose_mul, Matrix.conjTranspose_pow,
      ih (fun k ↦ S k.succ) (fun k ↦ l k.succ)]
    symm
    rw [multiShiftProd_snoc]
    simp only [Fin.rev_castSucc, Fin.rev_last]

/-- When the graph shifts commute pairwise, the conjugate transpose of an ordered monomial product
preserves the shift order. -/
theorem conjTranspose_multiShiftProd [Fintype V] [DecidableEq V] [Semiring α] [StarRing α]
    {d : ℕ} {S : Fin d → Matrix V V α}
    (hcomm : ∀ k₁ k₂ : Fin d, Commute (S k₁) (S k₂)) (l : Fin d → ℕ) :
    (multiShiftProd S l)ᴴ = multiShiftProd (fun k ↦ (S k)ᴴ) l := by
  induction d with
  | zero =>
    simp
  | succ d ih =>
    rw [multiShiftProd_succ, multiShiftProd_succ]
    have hcomm0 : Commute (S 0 ^ l 0)
        (multiShiftProd (fun k ↦ S k.succ) (fun k ↦ l k.succ)) :=
      commute_multiShiftProd (S 0 ^ l 0) (fun k ↦ S k.succ) (fun k ↦ l k.succ)
        fun k ↦ (hcomm 0 k.succ).pow_left (l 0)
    rw [hcomm0.eq, Matrix.conjTranspose_mul, Matrix.conjTranspose_pow,
      ih (fun k₁ k₂ ↦ hcomm k₁.succ k₂.succ)]

/-- Conjugate transpose of a polynomial graph filter with reversed shift ordering (valid even for
non-commuting shifts). -/
theorem conjTranspose_polyGraphFilter_rev [Fintype V] [DecidableEq V] [CommSemiring α] [StarRing α]
    {d : ℕ} (S : Fin d → Matrix V V α) (L : Fin d → ℕ) (h : (Fin d → ℕ) → α) :
    (polyGraphFilter S L h)ᴴ =
      polyGraphFilter (fun k ↦ (S (Fin.rev k))ᴴ) (fun k ↦ L (Fin.rev k))
        (fun l ↦ star (h (fun k ↦ l (Fin.rev k)))) := by
  rw [polyGraphFilter_eq_piFinset, polyGraphFilter_eq_piFinset]
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [star_sum]
  refine Finset.sum_bij' (fun l _ k ↦ l (Fin.rev k)) (fun l _ k ↦ l (Fin.rev k))
    (fun l hl ↦ Fintype.mem_piFinset.mpr fun k ↦ Fintype.mem_piFinset.mp hl (Fin.rev k))
    (fun l hl ↦ Fintype.mem_piFinset.mpr fun k ↦ by
      simpa using Fintype.mem_piFinset.mp hl (Fin.rev k))
    (fun l _ ↦ by ext k; simp) (fun l _ ↦ by ext k; simp) (fun l _ ↦ ?_)
  have hl_rev : (fun k ↦ (fun m ↦ l (Fin.rev m)) (Fin.rev k)) = l := by
    ext k
    simp
  rw [star_mul, mul_comm, ← Matrix.conjTranspose_apply, conjTranspose_multiShiftProd_rev, hl_rev]

/-- When the graph shifts commute pairwise, the conjugate transpose of `polyGraphFilter S L h` is
`polyGraphFilter (fun k ↦ (S k)ᴴ) L (fun l ↦ star (h l))`. -/
theorem conjTranspose_polyGraphFilter [Fintype V] [DecidableEq V] [CommSemiring α] [StarRing α]
    {d : ℕ} {S : Fin d → Matrix V V α}
    (hcomm : ∀ k₁ k₂ : Fin d, Commute (S k₁) (S k₂)) (L : Fin d → ℕ) (h : (Fin d → ℕ) → α) :
    (polyGraphFilter S L h)ᴴ =
      polyGraphFilter (fun k ↦ (S k)ᴴ) L (fun l ↦ star (h l)) := by
  rw [polyGraphFilter_eq_piFinset, polyGraphFilter_eq_piFinset]
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [star_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [star_mul, mul_comm, ← Matrix.conjTranspose_apply, conjTranspose_multiShiftProd hcomm l]

end AdjointFilter

/-! ### 3. Entrywise Norm Majorant Matrix $\widehat{\mathbf{A}}$ -/

section MajorantFilter

variable {V 𝕜 : Type*} [RCLike 𝕜]

/-- Entrywise norm matrix $|M| = (\|M_{i,j}\|)_{i,j \in V}$. -/
noncomputable def absMatrix (M : Matrix V V 𝕜) : Matrix V V ℝ :=
  Matrix.of fun i j ↦ ‖M i j‖

/-- Definitional expansion of `absMatrix`. -/
theorem absMatrix_def (M : Matrix V V 𝕜) :
    absMatrix M = Matrix.of fun i j ↦ ‖M i j‖ :=
  rfl

/-- Entrywise evaluation of `absMatrix`. -/
@[simp, grind =]
theorem absMatrix_apply (M : Matrix V V 𝕜) (i j : V) :
    absMatrix M i j = ‖M i j‖ :=
  rfl

/-- Every entry of `absMatrix M` is nonnegative. -/
theorem absMatrix_nonneg (M : Matrix V V 𝕜) (i j : V) :
    0 ≤ absMatrix M i j :=
  norm_nonneg (M i j)

/-- `absMatrix Mᴴ` equals `(absMatrix M)ᵀ`. -/
theorem absMatrix_conjTranspose (M : Matrix V V 𝕜) :
    absMatrix Mᴴ = (absMatrix M)ᵀ := by
  ext i j
  simp [absMatrix_apply]

private lemma absMatrix_absMatrix (M : Matrix V V 𝕜) :
    absMatrix (absMatrix M) = absMatrix M := by
  ext i j
  simp

/-- Taking entrywise norms preserves the `IsGraphShift` property. -/
theorem isGraphShift_absMatrix {G : SimpleGraph V} {S : Matrix V V 𝕜} (hS : IsGraphShift G S) :
    IsGraphShift G (absMatrix S) := by
  intro i j hij
  simp [hS i j hij]

/-- Entrywise norm majorant polynomial filter
$$\widehat{\mathbf{A}} = \sum_{l_1=0}^{L_1} \cdots \sum_{l_d=0}^{L_d}
  |h_{l_1, \dots, l_d}| |\mathbf{S}_1|^{l_1} \cdots |\mathbf{S}_d|^{l_d}.$$ -/
noncomputable def majorantPolyFilter [Fintype V] [DecidableEq V] {d : ℕ}
    (S : Fin d → Matrix V V 𝕜) (L : Fin d → ℕ) (h : (Fin d → ℕ) → 𝕜) : Matrix V V ℝ :=
  polyGraphFilter (fun k ↦ absMatrix (S k)) L (fun l ↦ ‖h l‖)

/-- Definitional expansion of `majorantPolyFilter`. -/
theorem majorantPolyFilter_def [Fintype V] [DecidableEq V] {d : ℕ}
    (S : Fin d → Matrix V V 𝕜) (L : Fin d → ℕ) (h : (Fin d → ℕ) → 𝕜) :
    majorantPolyFilter S L h =
      polyGraphFilter (fun k ↦ absMatrix (S k)) L (fun l ↦ ‖h l‖) :=
  rfl

private lemma matrix_mul_nonneg [Fintype V] {A B : Matrix V V ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j) (i j : V) :
    0 ≤ (A * B) i j := by
  rw [Matrix.mul_apply]
  exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hA i k) (hB k j)

private lemma matrix_pow_nonneg [Fintype V] [DecidableEq V] {A : Matrix V V ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (m : ℕ) (i j : V) :
    0 ≤ (A ^ m) i j := by
  induction m generalizing i j with
  | zero =>
    by_cases hij : i = j <;> simp [hij]
  | succ m ihm =>
    rw [pow_succ]
    exact matrix_mul_nonneg ihm hA i j

private lemma multiShiftProd_absMatrix_nonneg [Fintype V] [DecidableEq V] {d : ℕ}
    (S : Fin d → Matrix V V 𝕜) (l : Fin d → ℕ) (i j : V) :
    0 ≤ multiShiftProd (fun k ↦ absMatrix (S k)) l i j := by
  induction d generalizing i j with
  | zero =>
    by_cases hij : i = j <;> simp [hij]
  | succ d ih =>
    rw [multiShiftProd_succ]
    exact matrix_mul_nonneg (matrix_pow_nonneg (absMatrix_nonneg (S 0)) (l 0))
      (ih (fun k ↦ S k.succ) (fun k ↦ l k.succ)) i j

/-- Every entry of `majorantPolyFilter S L h` is nonnegative. -/
theorem majorantPolyFilter_nonneg [Fintype V] [DecidableEq V] {d : ℕ}
    (S : Fin d → Matrix V V 𝕜) (L : Fin d → ℕ) (h : (Fin d → ℕ) → 𝕜) (i j : V) :
    0 ≤ majorantPolyFilter S L h i j := by
  rw [majorantPolyFilter_def, polyGraphFilter_eq_piFinset]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact Finset.sum_nonneg fun l _ ↦
    mul_nonneg (norm_nonneg _) (multiShiftProd_absMatrix_nonneg S l i j)

/-- The majorant filter `majorantPolyFilter S L h` has geodesic-width at most `∑ k, L k`. -/
theorem hasGeodesicWidthLe_majorantPolyFilter [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {d : ℕ} {S : Fin d → Matrix V V 𝕜} (hS : ∀ k, IsGraphShift G (S k))
    (L : Fin d → ℕ) (h : (Fin d → ℕ) → 𝕜) :
    HasGeodesicWidthLe G (majorantPolyFilter S L h) (∑ k, L k) :=
  hasGeodesicWidthLe_polyGraphFilter (fun k ↦ isGraphShift_absMatrix (hS k)) L (fun l ↦ ‖h l‖)

private lemma norm_matrix_mul_le [Fintype V] {A B : Matrix V V 𝕜} {A' B' : Matrix V V ℝ}
    (hA : ∀ i j, ‖A i j‖ ≤ A' i j) (hB : ∀ i j, ‖B i j‖ ≤ B' i j) (i j : V) :
    ‖(A * B) i j‖ ≤ (A' * B') i j := by
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [norm_mul]
  exact mul_le_mul (hA i k) (hB k j) (norm_nonneg _) ((norm_nonneg _).trans (hA i k))

private lemma norm_matrix_pow_le [Fintype V] [DecidableEq V] (M : Matrix V V 𝕜) (m : ℕ)
    (i j : V) :
    ‖(M ^ m) i j‖ ≤ (absMatrix M ^ m) i j := by
  induction m generalizing i j with
  | zero =>
    by_cases hij : i = j <;> simp [hij]
  | succ m ihm =>
    rw [pow_succ, pow_succ]
    exact norm_matrix_mul_le ihm (fun u v ↦ le_rfl) i j

private lemma norm_multiShiftProd_le [Fintype V] [DecidableEq V] {d : ℕ}
    (S : Fin d → Matrix V V 𝕜) (l : Fin d → ℕ) (i j : V) :
    ‖multiShiftProd S l i j‖ ≤ multiShiftProd (fun k ↦ absMatrix (S k)) l i j := by
  induction d generalizing i j with
  | zero =>
    by_cases hij : i = j <;> simp [hij]
  | succ d ih =>
    rw [multiShiftProd_succ, multiShiftProd_succ]
    exact norm_matrix_mul_le (norm_matrix_pow_le (S 0) (l 0))
      (ih (fun k ↦ S k.succ) (fun k ↦ l k.succ)) i j

/-- Key entrywise domination bound: `‖polyGraphFilter S L h i j‖ ≤ majorantPolyFilter S L h i j`
for all `i, j : V`. -/
theorem norm_polyGraphFilter_apply_le [Fintype V] [DecidableEq V] {d : ℕ}
    (S : Fin d → Matrix V V 𝕜) (L : Fin d → ℕ) (h : (Fin d → ℕ) → 𝕜) (i j : V) :
    ‖polyGraphFilter S L h i j‖ ≤ majorantPolyFilter S L h i j := by
  rw [polyGraphFilter_eq_piFinset, majorantPolyFilter_def, polyGraphFilter_eq_piFinset]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_multiShiftProd_le S l i j) (norm_nonneg _)

/-- Transpose of `majorantPolyFilter` expressed as the majorant filter of the reversed adjoint
shifts. -/
theorem transpose_majorantPolyFilter [Fintype V] [DecidableEq V] {d : ℕ}
    (S : Fin d → Matrix V V 𝕜) (L : Fin d → ℕ) (h : (Fin d → ℕ) → 𝕜) :
    (majorantPolyFilter S L h)ᵀ =
      polyGraphFilter (fun k ↦ absMatrix (S (Fin.rev k))ᴴ) (fun k ↦ L (Fin.rev k))
        (fun l ↦ ‖h (fun k ↦ l (Fin.rev k))‖) := by
  rw [majorantPolyFilter_def, ← Matrix.conjTranspose_eq_transpose_of_trivial,
    conjTranspose_polyGraphFilter_rev]
  have hS_eq : (fun k ↦ (absMatrix (S (Fin.rev k)))ᴴ) =
      fun k ↦ absMatrix (S (Fin.rev k))ᴴ := by
    ext k i j
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, ← absMatrix_conjTranspose]
  have hh_eq : (fun l : Fin d → ℕ ↦ star ‖h (fun k ↦ l (Fin.rev k))‖) =
      fun l ↦ ‖h (fun k ↦ l (Fin.rev k))‖ := by
    ext l
    simp
  rw [hS_eq, hh_eq]

/-- When the entrywise majorant shifts `absMatrix (S k)` commute pairwise, the transpose of
`majorantPolyFilter S L h` preserves the shift order. -/
theorem transpose_majorantPolyFilter_of_commute [Fintype V] [DecidableEq V] {d : ℕ}
    {S : Fin d → Matrix V V 𝕜}
    (hcomm : ∀ k₁ k₂ : Fin d, Commute (absMatrix (S k₁)) (absMatrix (S k₂)))
    (L : Fin d → ℕ) (h : (Fin d → ℕ) → 𝕜) :
    (majorantPolyFilter S L h)ᵀ =
      majorantPolyFilter (fun k ↦ absMatrix (S k)ᴴ) L (fun l ↦ ‖h l‖) := by
  rw [majorantPolyFilter_def, majorantPolyFilter_def,
    ← Matrix.conjTranspose_eq_transpose_of_trivial, conjTranspose_polyGraphFilter hcomm]
  have hS_eq : (fun k ↦ (absMatrix (S k))ᴴ) = fun k ↦ absMatrix (absMatrix (S k)ᴴ) := by
    ext k i j
    rw [absMatrix_absMatrix, Matrix.conjTranspose_eq_transpose_of_trivial,
      ← absMatrix_conjTranspose]
  have hh_eq : (fun l : Fin d → ℕ ↦ star ‖h l‖) = fun l ↦ ‖‖h l‖‖ := by
    ext l
    simp
  rw [hS_eq, hh_eq]

end MajorantFilter

/-! ### 4. One-Hop Preconditioners $\widehat{\mathbf{Q}}_c$ and
$\widehat{\mathbf{Q}}_c^{\mathrm{sym}}$ -/

section OneHopPreconditioners

variable {V 𝕜 : Type*} [Fintype V] [DecidableEq V] [RCLike 𝕜]

/-- Diagonal entries of the 1-hop preconditioning matrix $\widehat{\mathbf{Q}}_c$:
$$\widehat{Q}_c(i, i) = \max_{j \in B(i, \sum_k L_k)}
  \max\Big(\sum_{k \in V} \widehat{A}(j, k), \sum_{k \in V} \widehat{A}(k, j), c\Big).$$ -/
noncomputable def oneHopPrecondDiag (G : SimpleGraph V) {d : ℕ} (S : Fin d → Matrix V V 𝕜)
    (L : Fin d → ℕ) (h : (Fin d → ℕ) → 𝕜) (c : ℝ) (i : V) : ℝ :=
  (hopBall G i (∑ k, L k)).sup' (hopBall_nonempty G i _) fun j ↦
    max (max (∑ k : V, majorantPolyFilter S L h j k) (∑ k : V, majorantPolyFilter S L h k j)) c

/-- Definitional expansion of `oneHopPrecondDiag`. -/
theorem oneHopPrecondDiag_def (G : SimpleGraph V) {d : ℕ} (S : Fin d → Matrix V V 𝕜)
    (L : Fin d → ℕ) (h : (Fin d → ℕ) → 𝕜) (c : ℝ) (i : V) :
    oneHopPrecondDiag G S L h c i =
      (hopBall G i (∑ k, L k)).sup' (hopBall_nonempty G i _) fun j ↦
        max (max (∑ k : V, majorantPolyFilter S L h j k)
          (∑ k : V, majorantPolyFilter S L h k j)) c :=
  rfl

/-- Lower bound `c ≤ oneHopPrecondDiag G S L h c i`. -/
theorem le_oneHopPrecondDiag (G : SimpleGraph V) {d : ℕ} (S : Fin d → Matrix V V 𝕜)
    (L : Fin d → ℕ) (h : (Fin d → ℕ) → 𝕜) (c : ℝ) (i : V) :
    c ≤ oneHopPrecondDiag G S L h c i := by
  rw [oneHopPrecondDiag_def]
  refine le_trans (le_max_right _ c) (Finset.le_sup' (f := fun j ↦
    max (max (∑ k : V, majorantPolyFilter S L h j k) (∑ k : V, majorantPolyFilter S L h k j)) c)
    (self_mem_hopBall G i _))

/-- Every entry `oneHopPrecondDiag G S L h c i` is nonnegative. -/
theorem oneHopPrecondDiag_nonneg (G : SimpleGraph V) {d : ℕ} (S : Fin d → Matrix V V 𝕜)
    (L : Fin d → ℕ) (h : (Fin d → ℕ) → 𝕜) (c : ℝ) (i : V) :
    0 ≤ oneHopPrecondDiag G S L h c i := by
  rw [oneHopPrecondDiag_def]
  refine le_trans ?_ (Finset.le_sup' (f := fun j ↦
    max (max (∑ k : V, majorantPolyFilter S L h j k) (∑ k : V, majorantPolyFilter S L h k j)) c)
    (self_mem_hopBall G i _))
  exact le_max_of_le_left (le_max_of_le_left (Finset.sum_nonneg fun _ _ ↦
    majorantPolyFilter_nonneg S L h _ _))

/-- On a connected graph, `oneHopPrecondDiag` dominates `precondDiag` for any polynomial graph
filter `polyGraphFilter S L h` of graph shifts `S`. -/
theorem precondDiag_le_oneHopPrecondDiag {G : SimpleGraph V} (hG : G.Connected) {d : ℕ}
    {S : Fin d → Matrix V V 𝕜} (hS : ∀ k, IsGraphShift G (S k)) (L : Fin d → ℕ)
    (h : (Fin d → ℕ) → 𝕜) (c : ℝ) (i : V) :
    precondDiag G (polyGraphFilter S L h) (geodesicWidth hG (polyGraphFilter S L h)) i ≤
      oneHopPrecondDiag G S L h c i := by
  rw [precondDiag_def, oneHopPrecondDiag_def]
  refine Finset.sup'_le _ _ fun j hj ↦ ?_
  have hj_mem : j ∈ hopBall G i (∑ k, L k) :=
    hopBall_mono G (geodesicWidth_polyGraphFilter_le hG hS L h) hj
  refine le_trans ?_ (Finset.le_sup' (f := fun m ↦
    max (max (∑ k : V, majorantPolyFilter S L h m k) (∑ k : V, majorantPolyFilter S L h k m)) c)
    hj_mem)
  refine le_max_of_le_left (max_le (le_max_of_le_right ?_) (le_max_of_le_left ?_))
  · refine (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ norm_nonneg _).trans ?_
    exact Finset.sum_le_sum fun k _ ↦ norm_polyGraphFilter_apply_le S L h k j
  · refine (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ norm_nonneg _).trans ?_
    exact Finset.sum_le_sum fun k _ ↦ norm_polyGraphFilter_apply_le S L h j k

/-- Real-valued diagonal 1-hop preconditioning matrix $\widehat{\mathbf{Q}}_c$. -/
noncomputable def oneHopPrecondMatrix (G : SimpleGraph V) {d : ℕ} (S : Fin d → Matrix V V 𝕜)
    (L : Fin d → ℕ) (h : (Fin d → ℕ) → 𝕜) (c : ℝ) : Matrix V V ℝ :=
  Matrix.diagonal (oneHopPrecondDiag G S L h c)

/-- Definitional expansion of `oneHopPrecondMatrix`. -/
theorem oneHopPrecondMatrix_def (G : SimpleGraph V) {d : ℕ} (S : Fin d → Matrix V V 𝕜)
    (L : Fin d → ℕ) (h : (Fin d → ℕ) → 𝕜) (c : ℝ) :
    oneHopPrecondMatrix G S L h c = Matrix.diagonal (oneHopPrecondDiag G S L h c) :=
  rfl

/-- Scalar-field (`RCLike 𝕜`) diagonal 1-hop preconditioning matrix $\widehat{\mathbf{Q}}_c$. -/
noncomputable def oneHopPrecondMatrixC (G : SimpleGraph V) {d : ℕ} (S : Fin d → Matrix V V 𝕜)
    (L : Fin d → ℕ) (h : (Fin d → ℕ) → 𝕜) (c : ℝ) : Matrix V V 𝕜 :=
  Matrix.diagonal (RCLike.ofReal ∘ oneHopPrecondDiag G S L h c)

/-- Definitional expansion of `oneHopPrecondMatrixC`. -/
theorem oneHopPrecondMatrixC_def (G : SimpleGraph V) {d : ℕ} (S : Fin d → Matrix V V 𝕜)
    (L : Fin d → ℕ) (h : (Fin d → ℕ) → 𝕜) (c : ℝ) :
    oneHopPrecondMatrixC G S L h c =
      Matrix.diagonal (RCLike.ofReal ∘ oneHopPrecondDiag G S L h c) :=
  rfl

/-- Diagonal entry of `oneHopPrecondMatrixC`. -/
@[simp, grind =]
theorem oneHopPrecondMatrixC_apply_self (G : SimpleGraph V) {d : ℕ} (S : Fin d → Matrix V V 𝕜)
    (L : Fin d → ℕ) (h : (Fin d → ℕ) → 𝕜) (c : ℝ) (i : V) :
    oneHopPrecondMatrixC G S L h c i i = RCLike.ofReal (oneHopPrecondDiag G S L h c i) := by
  simp [oneHopPrecondMatrixC_def]

/-- For `0 < c`, `oneHopPrecondMatrixC G S L h c` is a unit (nonsingular diagonal matrix). -/
theorem isUnit_oneHopPrecondMatrixC (G : SimpleGraph V) {d : ℕ} (S : Fin d → Matrix V V 𝕜)
    (L : Fin d → ℕ) (h : (Fin d → ℕ) → 𝕜) {c : ℝ} (hc : 0 < c) :
    IsUnit (oneHopPrecondMatrixC G S L h c) := by
  rw [oneHopPrecondMatrixC_def, Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal,
    isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
  intro i _
  have hpos : 0 < oneHopPrecondDiag G S L h c i := hc.trans_le (le_oneHopPrecondDiag G S L h c i)
  exact fun h0 ↦ hpos.ne' (RCLike.ofReal_eq_zero.mp h0)

/-- Positive semidefiniteness of $\widehat{\mathbf{Q}}_c - \mathbf{P}_{\mathbf{A}}$ for any
polynomial filter $\mathbf{A}$ of graph shifts. -/
theorem posSemidef_oneHopPrecondMatrixC_sub {G : SimpleGraph V} (hG : G.Connected) {d : ℕ}
    {S : Fin d → Matrix V V 𝕜} (hS : ∀ k, IsGraphShift G (S k)) (L : Fin d → ℕ)
    (h : (Fin d → ℕ) → 𝕜) (c : ℝ) :
    (oneHopPrecondMatrixC G S L h c - precondMatrixC hG (polyGraphFilter S L h)).PosSemidef := by
  have hdiff : oneHopPrecondMatrixC G S L h c - precondMatrixC hG (polyGraphFilter S L h) =
      Matrix.diagonal (fun i ↦ RCLike.ofReal (oneHopPrecondDiag G S L h c i -
        precondDiag G (polyGraphFilter S L h) (geodesicWidth hG (polyGraphFilter S L h)) i)) := by
    ext i j
    by_cases hij : i = j <;> simp [hij, oneHopPrecondMatrixC_def, precondMatrixC_def]
  rw [hdiff, Matrix.posSemidef_diagonal_iff]
  intro i
  have hsub : 0 ≤ oneHopPrecondDiag G S L h c i -
      precondDiag G (polyGraphFilter S L h) (geodesicWidth hG (polyGraphFilter S L h)) i :=
    sub_nonneg.mpr (precondDiag_le_oneHopPrecondDiag hG hS L h c i)
  exact RCLike.nonneg_iff.mpr ⟨by simp [hsub], by simp⟩

/-- Positive semidefiniteness of $\widehat{\mathbf{Q}}_c^2 - \mathbf{A}^* \mathbf{A}$ over `ℂ`
for any polynomial filter $\mathbf{A}$ of graph shifts. -/
theorem posSemidef_oneHopPrecondMatrixC_sq_sub {G : SimpleGraph V} (hG : G.Connected) {d : ℕ}
    {S : Fin d → Matrix V V ℂ} (hS : ∀ k, IsGraphShift G (S k)) (L : Fin d → ℕ)
    (h : (Fin d → ℕ) → ℂ) (c : ℝ) :
    ((oneHopPrecondMatrixC G S L h c) ^ 2 -
      (polyGraphFilter S L h)ᴴ * polyGraphFilter S L h).PosSemidef :=
  posSemidef_sq_sub_conjTranspose_mul_self hG
    (by rw [oneHopPrecondMatrixC_def]; exact isDiag_diagonal _)
    (posSemidef_oneHopPrecondMatrixC_sub hG hS L h c)

/-- Repaired diagonal entries of the symmetric 1-hop preconditioning matrix
$\widehat{\mathbf{Q}}_c^{\mathrm{sym}}$:
$$\widehat{Q}_c^{\mathrm{sym}}(i, i) = \max\Big(\sum_{k \in V} \widehat{A}(i, k), c\Big), \quad
  i \in V.$$ -/
noncomputable def oneHopSymPrecondDiag {d : ℕ} (S : Fin d → Matrix V V 𝕜)
    (L : Fin d → ℕ) (h : (Fin d → ℕ) → 𝕜) (c : ℝ) (i : V) : ℝ :=
  max (∑ k : V, majorantPolyFilter S L h i k) c

/-- Definitional expansion of `oneHopSymPrecondDiag`. -/
theorem oneHopSymPrecondDiag_def {d : ℕ} (S : Fin d → Matrix V V 𝕜)
    (L : Fin d → ℕ) (h : (Fin d → ℕ) → 𝕜) (c : ℝ) (i : V) :
    oneHopSymPrecondDiag S L h c i = max (∑ k : V, majorantPolyFilter S L h i k) c :=
  rfl

/-- Lower bound `c ≤ oneHopSymPrecondDiag S L h c i`. -/
theorem le_oneHopSymPrecondDiag {d : ℕ} (S : Fin d → Matrix V V 𝕜)
    (L : Fin d → ℕ) (h : (Fin d → ℕ) → 𝕜) (c : ℝ) (i : V) :
    c ≤ oneHopSymPrecondDiag S L h c i :=
  le_max_right _ _

/-- Every entry `oneHopSymPrecondDiag S L h c i` is nonnegative. -/
theorem oneHopSymPrecondDiag_nonneg {d : ℕ} (S : Fin d → Matrix V V 𝕜)
    (L : Fin d → ℕ) (h : (Fin d → ℕ) → 𝕜) (c : ℝ) (i : V) :
    0 ≤ oneHopSymPrecondDiag S L h c i :=
  le_max_of_le_left (Finset.sum_nonneg fun _ _ ↦ majorantPolyFilter_nonneg S L h _ _)

/-- The repaired symmetric 1-hop preconditioner `oneHopSymPrecondDiag` dominates the
$\omega(\mathbf{A})$-hop row `ℓ¹` sum of `A = polyGraphFilter S L h`. -/
theorem sum_hopBall_norm_le_oneHopSymPrecondDiag {G : SimpleGraph V} (hG : G.Connected)
    {d : ℕ} (S : Fin d → Matrix V V 𝕜) (L : Fin d → ℕ) (h : (Fin d → ℕ) → 𝕜) (c : ℝ) (i : V) :
    ∑ k ∈ hopBall G i (geodesicWidth hG (polyGraphFilter S L h)),
      ‖polyGraphFilter S L h i k‖ ≤ oneHopSymPrecondDiag S L h c i := by
  rw [oneHopSymPrecondDiag_def]
  refine le_max_of_le_left ((Finset.sum_le_univ_sum_of_nonneg fun _ ↦ norm_nonneg _).trans ?_)
  exact Finset.sum_le_sum fun k _ ↦ norm_polyGraphFilter_apply_le S L h i k

/-- Scalar-field (`RCLike 𝕜`) repaired symmetric 1-hop preconditioning matrix
$\widehat{\mathbf{Q}}_c^{\mathrm{sym}}$. -/
noncomputable def oneHopSymPrecondMatrixC {d : ℕ} (S : Fin d → Matrix V V 𝕜)
    (L : Fin d → ℕ) (h : (Fin d → ℕ) → 𝕜) (c : ℝ) : Matrix V V 𝕜 :=
  Matrix.diagonal (RCLike.ofReal ∘ oneHopSymPrecondDiag S L h c)

/-- Definitional expansion of `oneHopSymPrecondMatrixC`. -/
theorem oneHopSymPrecondMatrixC_def {d : ℕ} (S : Fin d → Matrix V V 𝕜)
    (L : Fin d → ℕ) (h : (Fin d → ℕ) → 𝕜) (c : ℝ) :
    oneHopSymPrecondMatrixC S L h c =
      Matrix.diagonal (RCLike.ofReal ∘ oneHopSymPrecondDiag S L h c) :=
  rfl

/-- For `0 < c`, `oneHopSymPrecondMatrixC S L h c` is a unit. -/
theorem isUnit_oneHopSymPrecondMatrixC {d : ℕ} (S : Fin d → Matrix V V 𝕜)
    (L : Fin d → ℕ) (h : (Fin d → ℕ) → 𝕜) {c : ℝ} (hc : 0 < c) :
    IsUnit (oneHopSymPrecondMatrixC S L h c) := by
  rw [oneHopSymPrecondMatrixC_def, Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal,
    isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
  intro i _
  have hpos : 0 < oneHopSymPrecondDiag S L h c i := hc.trans_le (le_oneHopSymPrecondDiag S L h c i)
  exact fun h0 ↦ hpos.ne' (RCLike.ofReal_eq_zero.mp h0)

/-- When `A = polyGraphFilter S L h` is Hermitian, `oneHopSymPrecondMatrixC S L h c - A` is
positive semidefinite. -/
theorem posSemidef_oneHopSymPrecondMatrixC_sub {d : ℕ} (S : Fin d → Matrix V V 𝕜)
    (L : Fin d → ℕ) (h : (Fin d → ℕ) → 𝕜) (hHerm : (polyGraphFilter S L h).IsHermitian)
    (c : ℝ) :
    (oneHopSymPrecondMatrixC S L h c - polyGraphFilter S L h).PosSemidef := by
  set A := polyGraphFilter S L h
  set Q := oneHopSymPrecondMatrixC S L h c
  have hQ_herm : Q.IsHermitian := by
    dsimp only [Q]
    rw [Matrix.IsHermitian, oneHopSymPrecondMatrixC_def, Matrix.diagonal_conjTranspose]
    congr 1
    ext i
    simp
  have hdiff_herm : (Q - A).IsHermitian := hQ_herm.sub hHerm
  have hq_ge_row : ∀ i : V, ‖A i i‖ + A.offDiagRowSum i ≤ oneHopSymPrecondDiag S L h c i := by
    intro i
    rw [Matrix.offDiagRowSum_def, Finset.add_sum_erase Finset.univ (fun k ↦ ‖A i k‖)
      (Finset.mem_univ i), oneHopSymPrecondDiag_def]
    exact le_max_of_le_left (Finset.sum_le_sum fun k _ ↦ norm_polyGraphFilter_apply_le S L h i k)
  have hdiag_nonneg : ∀ i : V, 0 ≤ RCLike.re ((Q - A) i i) := by
    intro i
    have hre_le : RCLike.re (A i i) ≤ ‖A i i‖ := RCLike.re_le_norm (A i i)
    have hoff_nonneg : 0 ≤ A.offDiagRowSum i :=
      Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    simp only [Q, oneHopSymPrecondMatrixC_def, Matrix.sub_apply, Matrix.diagonal_apply_eq,
      Function.comp_apply, map_sub, RCLike.ofReal_re]
    linarith [hq_ge_row i]
  have hdom : (Q - A).IsRowDiagDominant := by
    intro i
    have hoff_eq : (Q - A).offDiagRowSum i = A.offDiagRowSum i := by
      simp only [Matrix.offDiagRowSum_def]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hji : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      simp [Q, oneHopSymPrecondMatrixC_def, Matrix.sub_apply, Matrix.diagonal_apply_ne _ hji]
    rw [hoff_eq]
    have hre_eq : RCLike.re ((Q - A) i i) = oneHopSymPrecondDiag S L h c i - RCLike.re (A i i) := by
      simp [Q, oneHopSymPrecondMatrixC_def]
    have hre_le : RCLike.re ((Q - A) i i) ≤ ‖(Q - A) i i‖ := RCLike.re_le_norm _
    have hA_re : RCLike.re (A i i) ≤ ‖A i i‖ := RCLike.re_le_norm _
    linarith [hq_ge_row i]
  exact hdiff_herm.posSemidef_of_isRowDiagDominant hdiag_nonneg hdom

end OneHopPreconditioners

/-! ### 5. One-Hop Distributed Algorithms 4.1 and 4.2 Realizations -/

section OneHopAlgorithms

variable {V α 𝕜 : Type*}

/-- One-hop neighbor-exchange step for a matrix `M` and vector `v`: at vertex `i`, only entries
`v j` for `j ∈ hopBall G i 1` (`{i} ∪ G.neighborFinset i`) are accessed. -/
noncomputable def oneHopShiftVec [Fintype V] [Semiring α] (G : SimpleGraph V)
    (M : Matrix V V α) (v : V → α) (i : V) : α :=
  ∑ j ∈ hopBall G i 1, M i j * v j

/-- Definitional expansion of `oneHopShiftVec`. -/
theorem oneHopShiftVec_def [Fintype V] [Semiring α] (G : SimpleGraph V)
    (M : Matrix V V α) (v : V → α) (i : V) :
    oneHopShiftVec G M v i = ∑ j ∈ hopBall G i 1, M i j * v j :=
  rfl

/-- For any graph shift `M`, `oneHopShiftVec G M v` coincides with `M *ᵥ v`. -/
theorem oneHopShiftVec_eq_mulVec [Fintype V] [Semiring α] {G : SimpleGraph V}
    {M : Matrix V V α} (hM : IsGraphShift G M) (v : V → α) :
    oneHopShiftVec G M v = M *ᵥ v := by
  ext i
  rw [oneHopShiftVec_def, Matrix.mulVec_apply]
  refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
  rw [hM.eq_zero_of_not_mem_hopBall hj, zero_mul]

/-- Horner-scheme 1-hop iteration evaluating $\sum_{j=0}^{m} \mathrm{step}^j(w_j)$. -/
def hornerPolyVec [AddCommMonoid α] (step : (V → α) → (V → α))
    (w : ℕ → V → α) : ℕ → V → α
  | 0 => w 0
  | m + 1 => fun i ↦ w 0 i + step (hornerPolyVec step (fun r ↦ w (r + 1)) m) i

/-- Base case (`m = 0`) of `hornerPolyVec`. -/
@[simp]
theorem hornerPolyVec_zero [AddCommMonoid α] (step : (V → α) → (V → α))
    (w : ℕ → V → α) :
    hornerPolyVec step w 0 = w 0 :=
  rfl

/-- Inductive step (`m + 1`) of `hornerPolyVec`. -/
@[simp]
theorem hornerPolyVec_succ [AddCommMonoid α] (step : (V → α) → (V → α))
    (w : ℕ → V → α) (m : ℕ) :
    hornerPolyVec step w (m + 1) =
      fun i ↦ w 0 i + step (hornerPolyVec step (fun r ↦ w (r + 1)) m) i :=
  rfl

private lemma hornerPolyVec_mulVec [Fintype V] [DecidableEq V] [Semiring α]
    (M : Matrix V V α) (w : ℕ → V → α) (m : ℕ) :
    hornerPolyVec (fun v ↦ M *ᵥ v) w m = ∑ j ∈ Finset.range (m + 1), (M ^ j) *ᵥ (w j) := by
  induction m generalizing w with
  | zero =>
    simp
  | succ m ih =>
    rw [hornerPolyVec_succ]
    change w 0 + M *ᵥ hornerPolyVec (fun v ↦ M *ᵥ v) (fun r ↦ w (r + 1)) m = _
    rw [ih (fun r ↦ w (r + 1)), Matrix.mulVec_sum]
    simp_rw [Matrix.mulVec_mulVec, ← pow_succ']
    rw [← Matrix.one_mulVec (w 0), ← pow_zero M, add_comm,
      ← Finset.sum_range_succ' (fun j ↦ (M ^ j) *ᵥ (w j)) (m + 1)]

/-- Nested 1-hop Horner evaluation of a multivariate polynomial graph filter `polyGraphFilter S L h`
applied to a vector `x`. -/
noncomputable def oneHopPolyEval [Fintype V] [Semiring α] (G : SimpleGraph V) :
    {d : ℕ} → (S : Fin d → Matrix V V α) → (L : Fin d → ℕ) → ((Fin d → ℕ) → α) →
      (V → α) → (V → α)
  | 0, _, _, h, x => fun i ↦ h 0 * x i
  | _ + 1, S, L, h, x =>
    hornerPolyVec (oneHopShiftVec G (S 0))
      (fun m ↦ oneHopPolyEval G (fun k ↦ S k.succ) (fun k ↦ L k.succ)
        (fun l' ↦ h (Fin.cons m l')) x)
      (L 0)

/-- Base case (`d = 0`) of `oneHopPolyEval`. -/
@[simp]
theorem oneHopPolyEval_zero [Fintype V] [Semiring α] (G : SimpleGraph V)
    (S : Fin 0 → Matrix V V α) (L : Fin 0 → ℕ) (h : (Fin 0 → ℕ) → α) (x : V → α) :
    oneHopPolyEval G S L h x = fun i ↦ h 0 * x i :=
  rfl

/-- Inductive step (`d + 1`) of `oneHopPolyEval`. -/
@[simp]
theorem oneHopPolyEval_succ [Fintype V] [Semiring α] (G : SimpleGraph V) {d : ℕ}
    (S : Fin (d + 1) → Matrix V V α) (L : Fin (d + 1) → ℕ) (h : (Fin (d + 1) → ℕ) → α)
    (x : V → α) :
    oneHopPolyEval G S L h x =
      hornerPolyVec (oneHopShiftVec G (S 0))
        (fun m ↦ oneHopPolyEval G (fun k ↦ S k.succ) (fun k ↦ L k.succ)
          (fun l' ↦ h (Fin.cons m l')) x)
        (L 0) :=
  rfl

/-- The 1-hop nested Horner evaluation `oneHopPolyEval G S L h x` equals
`polyGraphFilter S L h *ᵥ x` whenever all `S k` are graph shifts. -/
theorem oneHopPolyEval_eq_mulVec [Fintype V] [DecidableEq V] [CommSemiring α] {G : SimpleGraph V}
    {d : ℕ} {S : Fin d → Matrix V V α} (hS : ∀ k, IsGraphShift G (S k))
    (L : Fin d → ℕ) (h : (Fin d → ℕ) → α) (x : V → α) :
    oneHopPolyEval G S L h x = polyGraphFilter S L h *ᵥ x := by
  induction d with
  | zero =>
    ext i
    rw [oneHopPolyEval, polyGraphFilter_eq_piFinset]
    have hpi : (Fintype.piFinset fun k : Fin 0 ↦ Finset.range (L k + 1)) = {0} := by
      ext l
      simp only [Fintype.mem_piFinset, Finset.mem_singleton]
      exact ⟨fun _ ↦ Subsingleton.elim l 0, fun _ k ↦ Fin.elim0 k⟩
    rw [hpi, Finset.sum_singleton, Subsingleton.elim (0 : Fin 0 → ℕ) ![],
      multiShiftProd_zero, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]
  | succ d ih =>
    rw [oneHopPolyEval]
    have hstep_eq : oneHopShiftVec G (S 0) = fun v ↦ S 0 *ᵥ v :=
      funext (oneHopShiftVec_eq_mulVec (hS 0))
    rw [hstep_eq, hornerPolyVec_mulVec]
    have hterm : ∀ m, (S 0 ^ m) *ᵥ oneHopPolyEval G (fun k ↦ S k.succ) (fun k ↦ L k.succ)
        (fun l' ↦ h (Fin.cons m l')) x =
        ∑ l' ∈ Fintype.piFinset (fun k ↦ Finset.range (L k.succ + 1)),
          (h (Fin.cons m l') • (S 0 ^ m * multiShiftProd (fun k ↦ S k.succ) l')) *ᵥ x := by
      intro m
      rw [ih (fun k ↦ hS k.succ) (fun k ↦ L k.succ) (fun l' ↦ h (Fin.cons m l')),
        polyGraphFilter_eq_piFinset, Matrix.sum_mulVec, Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun l' _ ↦ ?_
      rw [Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.smul_mulVec, Matrix.mulVec_mulVec]
    rw [Finset.sum_congr rfl fun m _ ↦ hterm m]
    rw [polyGraphFilter_eq_piFinset, Matrix.sum_mulVec]
    rw [← Finset.sum_product']
    refine Finset.sum_bij'
      (fun p _ ↦ Fin.cons p.1 p.2)
      (fun l _ ↦ (l 0, fun k ↦ l k.succ))
      (fun p hp ↦ ?_) (fun l hl ↦ ?_) (fun p _ ↦ ?_) (fun l _ ↦ ?_) (fun p _ ↦ rfl)
    · rw [Finset.mem_product] at hp
      refine Fintype.mem_piFinset.mpr fun k ↦ ?_
      cases k using Fin.cases with
      | zero => exact hp.1
      | succ k => exact Fintype.mem_piFinset.mp hp.2 k
    · rw [Finset.mem_product]
      exact ⟨Fintype.mem_piFinset.mp hl 0,
        Fintype.mem_piFinset.mpr fun k ↦ Fintype.mem_piFinset.mp hl k.succ⟩
    · refine Prod.ext rfl (funext fun k ↦ Fin.cons_succ (α := fun _ ↦ ℕ) p.1 p.2 k)
    · exact Fin.cons_self_tail l

/-- One iteration of the 1-hop distributed PGDA for a polynomial graph filter:
$$\mathbf{x}_{n+1}(i) = \mathbf{x}_n(i) -
  Q(i, i)^{-2} (\mathbf{A}^* (\mathbf{A} \mathbf{x}_n))(i),$$
evaluated using only 1-hop neighbor exchanges. -/
noncomputable def oneHopPolyIter [Fintype V] [RCLike 𝕜] (G : SimpleGraph V) {d : ℕ}
    (S : Fin d → Matrix V V 𝕜) (L : Fin d → ℕ) (h : (Fin d → ℕ) → 𝕜) (q : V → 𝕜)
    (x : V → 𝕜) : V → 𝕜 :=
  let xHat := oneHopPolyEval G S L h x
  let xCheck := oneHopPolyEval G (fun k ↦ (S (Fin.rev k))ᴴ) (fun k ↦ L (Fin.rev k))
    (fun l ↦ star (h (fun k ↦ l (Fin.rev k)))) xHat
  fun i ↦ x i - (q i)⁻¹ ^ 2 * xCheck i

/-- Definitional expansion of `oneHopPolyIter`. -/
theorem oneHopPolyIter_def [Fintype V] [RCLike 𝕜] (G : SimpleGraph V) {d : ℕ}
    (S : Fin d → Matrix V V 𝕜) (L : Fin d → ℕ) (h : (Fin d → ℕ) → 𝕜) (q : V → 𝕜)
    (x : V → 𝕜) :
    oneHopPolyIter G S L h q x =
      fun i ↦ x i - (q i)⁻¹ ^ 2 *
        oneHopPolyEval G (fun k ↦ (S (Fin.rev k))ᴴ) (fun k ↦ L (Fin.rev k))
          (fun l ↦ star (h (fun k ↦ l (Fin.rev k)))) (oneHopPolyEval G S L h x) i :=
  rfl

/-- One iteration of the 1-hop distributed SPGDA for a polynomial graph filter:
$$\tilde{\mathbf{x}}_{n+1}(i) = \mathbf{x}_n(i) - Q(i, i)^{-1} (\mathbf{A} \mathbf{x}_n)(i),$$
evaluated using only 1-hop neighbor exchanges. -/
noncomputable def oneHopSymPolyIter [Fintype V] [RCLike 𝕜] (G : SimpleGraph V) {d : ℕ}
    (S : Fin d → Matrix V V 𝕜) (L : Fin d → ℕ) (h : (Fin d → ℕ) → 𝕜) (q : V → 𝕜)
    (x : V → 𝕜) : V → 𝕜 :=
  let xHat := oneHopPolyEval G S L h x
  fun i ↦ x i - (q i)⁻¹ * xHat i

/-- Definitional expansion of `oneHopSymPolyIter`. -/
theorem oneHopSymPolyIter_def [Fintype V] [RCLike 𝕜] (G : SimpleGraph V) {d : ℕ}
    (S : Fin d → Matrix V V 𝕜) (L : Fin d → ℕ) (h : (Fin d → ℕ) → 𝕜) (q : V → 𝕜)
    (x : V → 𝕜) :
    oneHopSymPolyIter G S L h q x =
      fun i ↦ x i - (q i)⁻¹ * oneHopPolyEval G S L h x i :=
  rfl

private lemma inv_diagonal_of_ne_zero [Fintype V] [DecidableEq V] [Field 𝕜]
    {q : V → 𝕜} (hq : ∀ i, q i ≠ 0) :
    (Matrix.diagonal q)⁻¹ = Matrix.diagonal (fun i ↦ (q i)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  rcases eq_or_ne i j with rfl | hij
  · simp [hq]
  · simp [hij]

private lemma diagonal_mul_mulVec [Fintype V] [DecidableEq V] [Semiring α]
    (d : V → α) (M : Matrix V V α) (x : V → α) (i : V) :
    ((Matrix.diagonal d * M) *ᵥ x) i = d i * (M *ᵥ x) i := by
  rw [← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]

/-- Exact matrix-vector equivalence for the 1-hop PGDA step:
`oneHopPolyIter G S L h q x = (1 - Q⁻¹ ^ 2 * Aᴴ * A) *ᵥ x` where `A = polyGraphFilter S L h` and
`Q = Matrix.diagonal q`. -/
theorem oneHopPolyIter_eq [Fintype V] [DecidableEq V] [RCLike 𝕜] {G : SimpleGraph V}
    {d : ℕ} {S : Fin d → Matrix V V 𝕜} (hS : ∀ k, IsGraphShift G (S k))
    (L : Fin d → ℕ) (h : (Fin d → ℕ) → 𝕜) {q : V → 𝕜} (hq : ∀ i, q i ≠ 0) (x : V → 𝕜) :
    oneHopPolyIter G S L h q x =
      (1 - (Matrix.diagonal q)⁻¹ ^ 2 * (polyGraphFilter S L h)ᴴ * polyGraphFilter S L h) *ᵥ x := by
  have hQinv : (Matrix.diagonal q)⁻¹ = Matrix.diagonal (fun i ↦ (q i)⁻¹) :=
    inv_diagonal_of_ne_zero hq
  have hQinv2 : (Matrix.diagonal q)⁻¹ ^ 2 = Matrix.diagonal (fun i ↦ (q i)⁻¹ ^ 2) := by
    rw [hQinv, sq, Matrix.diagonal_mul_diagonal]
    congr 1
    ext i
    rw [sq]
  have hS_rev : ∀ k, IsGraphShift G (S (Fin.rev k))ᴴ := fun k ↦ (hS (Fin.rev k)).conjTranspose
  have hxHat : oneHopPolyEval G S L h x = polyGraphFilter S L h *ᵥ x :=
    oneHopPolyEval_eq_mulVec hS L h x
  have hxCheck : oneHopPolyEval G (fun k ↦ (S (Fin.rev k))ᴴ) (fun k ↦ L (Fin.rev k))
      (fun l ↦ star (h (fun k ↦ l (Fin.rev k)))) (polyGraphFilter S L h *ᵥ x) =
      (polyGraphFilter S L h)ᴴ *ᵥ (polyGraphFilter S L h *ᵥ x) := by
    rw [oneHopPolyEval_eq_mulVec hS_rev, ← conjTranspose_polyGraphFilter_rev S L h]
  ext i
  simp only [oneHopPolyIter_def, hxHat, hxCheck, Matrix.sub_mulVec, Matrix.one_mulVec,
    Pi.sub_apply, mul_assoc, hQinv2, diagonal_mul_mulVec, Matrix.mulVec_mulVec]

/-- Exact matrix-vector equivalence for the 1-hop SPGDA step:
`oneHopSymPolyIter G S L h q x = (1 - Q⁻¹ * A) *ᵥ x` where `A = polyGraphFilter S L h` and
`Q = Matrix.diagonal q`. -/
theorem oneHopSymPolyIter_eq [Fintype V] [DecidableEq V] [RCLike 𝕜] {G : SimpleGraph V}
    {d : ℕ} {S : Fin d → Matrix V V 𝕜} (hS : ∀ k, IsGraphShift G (S k))
    (L : Fin d → ℕ) (h : (Fin d → ℕ) → 𝕜) {q : V → 𝕜} (hq : ∀ i, q i ≠ 0) (x : V → 𝕜) :
    oneHopSymPolyIter G S L h q x =
      (1 - (Matrix.diagonal q)⁻¹ * polyGraphFilter S L h) *ᵥ x := by
  have hQinv : (Matrix.diagonal q)⁻¹ = Matrix.diagonal (fun i ↦ (q i)⁻¹) :=
    inv_diagonal_of_ne_zero hq
  ext i
  simp only [oneHopSymPolyIter_def, oneHopPolyEval_eq_mulVec hS L h x, Matrix.sub_mulVec,
    Matrix.one_mulVec, Pi.sub_apply, hQinv, diagonal_mul_mulVec]

/-- Single 1-hop maximum-propagation step $q_{l+1}(i) = \max_{k \in B(i, 1)} q_l(k)$. -/
noncomputable def oneHopMaxStep [Fintype V] (G : SimpleGraph V) (q : V → ℝ) (i : V) : ℝ :=
  (hopBall G i 1).sup' (hopBall_nonempty G i 1) q

/-- Definitional expansion of `oneHopMaxStep`. -/
theorem oneHopMaxStep_def [Fintype V] (G : SimpleGraph V) (q : V → ℝ) (i : V) :
    oneHopMaxStep G q i = (hopBall G i 1).sup' (hopBall_nonempty G i 1) q :=
  rfl

/-- Iterated 1-hop maximum propagation $q_l(i)$ starting from $q_0$. -/
noncomputable def oneHopMaxIter [Fintype V] (G : SimpleGraph V) (q₀ : V → ℝ) : ℕ → V → ℝ
  | 0 => q₀
  | l + 1 => oneHopMaxStep G (oneHopMaxIter G q₀ l)

/-- Base case (`l = 0`) of `oneHopMaxIter`. -/
@[simp]
theorem oneHopMaxIter_zero [Fintype V] (G : SimpleGraph V) (q₀ : V → ℝ) :
    oneHopMaxIter G q₀ 0 = q₀ :=
  rfl

/-- Inductive step (`l + 1`) of `oneHopMaxIter`. -/
@[simp]
theorem oneHopMaxIter_succ [Fintype V] (G : SimpleGraph V) (q₀ : V → ℝ) (l : ℕ) :
    oneHopMaxIter G q₀ (l + 1) = oneHopMaxStep G (oneHopMaxIter G q₀ l) :=
  rfl

/-- After `l` rounds of 1-hop maximum propagation, `oneHopMaxIter G q₀ l i` equals the supremum
of `q₀` over the closed `l`-hop ball `hopBall G i l`. -/
theorem oneHopMaxIter_eq_sup' [Fintype V] (G : SimpleGraph V) (q₀ : V → ℝ) (l : ℕ) (i : V) :
    oneHopMaxIter G q₀ l i = (hopBall G i l).sup' (hopBall_nonempty G i l) q₀ := by
  induction l generalizing i with
  | zero =>
    simp [hopBall_zero]
  | succ l ih =>
    rw [oneHopMaxIter_succ, oneHopMaxStep_def]
    simp_rw [ih]
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun k hk ↦ Finset.sup'_le _ _ fun j hj ↦ ?_
      exact Finset.le_sup' q₀ ((mem_hopBall_succ_iff G).mpr ⟨k, hk, hj⟩)
    · refine Finset.sup'_le _ _ fun j hj ↦ ?_
      obtain ⟨k, hik, hkj⟩ := (mem_hopBall_succ_iff G).mp hj
      exact (Finset.le_sup' q₀ hkj).trans (Finset.le_sup'
        (fun m ↦ (hopBall G m l).sup' (hopBall_nonempty G m l) q₀) hik)

/-- Exact equivalence of the 1-hop preconditioner construction with `oneHopPrecondDiag` and
`oneHopSymPrecondDiag`: starting from
$q_0(j) = \max((\widehat{\mathbf{A}}\mathbf{1})(j), (\widehat{\mathbf{A}}^*\mathbf{1})(j), c)$,
running $\sum_k L_k$ rounds of 1-hop maximum propagation yields $\widehat{Q}_c(i, i)$, while
$\max((\widehat{\mathbf{A}}\mathbf{1})(i), c) = \widehat{Q}_c^{\mathrm{sym}}(i, i)$. -/
theorem oneHopMaxIter_eq_oneHopPrecondDiag [Fintype V] [DecidableEq V] [RCLike 𝕜]
    (G : SimpleGraph V) {d : ℕ} (S : Fin d → Matrix V V 𝕜) (L : Fin d → ℕ)
    (h : (Fin d → ℕ) → 𝕜) (c : ℝ) (i : V) :
    let a₁ : V → ℝ := majorantPolyFilter S L h *ᵥ 1
    let a₂ : V → ℝ := (majorantPolyFilter S L h)ᴴ *ᵥ 1
    let q₀ : V → ℝ := fun j ↦ max (max (a₁ j) (a₂ j)) c
    oneHopMaxIter G q₀ (∑ k, L k) i = oneHopPrecondDiag G S L h c i ∧
      max (a₁ i) c = oneHopSymPrecondDiag S L h c i := by
  intro a₁ a₂ q₀
  have ha₁ : ∀ j : V, a₁ j = ∑ k : V, majorantPolyFilter S L h j k := by
    intro j
    simp [a₁, Matrix.mulVec_apply, dotProduct]
  have ha₂ : ∀ j : V, a₂ j = ∑ k : V, majorantPolyFilter S L h k j := by
    intro j
    simp [a₂, Matrix.mulVec_apply, dotProduct]
  refine ⟨?_, ?_⟩
  · rw [oneHopMaxIter_eq_sup', oneHopPrecondDiag_def]
    refine le_antisymm ?_ ?_ <;> refine Finset.sup'_le _ _ fun j hj ↦ ?_
    · dsimp only [q₀]
      rw [ha₁ j, ha₂ j]
      exact Finset.le_sup' (fun m ↦ max (max (∑ k : V, majorantPolyFilter S L h m k)
        (∑ k : V, majorantPolyFilter S L h k m)) c) hj
    · rw [← ha₁ j, ← ha₂ j]
      exact Finset.le_sup' q₀ hj
  · rw [ha₁ i, oneHopSymPrecondDiag_def]

/-- Full 1-hop distributed realization of the preconditioner construction: when `a₁` and `a₂` are
evaluated via 1-hop nested Horner iterations on the all-ones vector `1`, `∑ k, L k` rounds of
`oneHopMaxStep` produce `oneHopPrecondDiag G S L h c i` and `max (a₁ i) c` equals
`oneHopSymPrecondDiag S L h c i`. -/
theorem oneHopPrecondAlg_eq [Fintype V] [DecidableEq V] [RCLike 𝕜] {G : SimpleGraph V}
    {d : ℕ} {S : Fin d → Matrix V V 𝕜} (hS : ∀ k, IsGraphShift G (S k))
    (L : Fin d → ℕ) (h : (Fin d → ℕ) → 𝕜) (c : ℝ) (i : V) :
    let a₁ : V → ℝ := oneHopPolyEval G (fun k ↦ absMatrix (S k)) L (fun l ↦ ‖h l‖) 1
    let a₂ : V → ℝ := oneHopPolyEval G (fun k ↦ absMatrix (S (Fin.rev k))ᴴ)
      (fun k ↦ L (Fin.rev k)) (fun l ↦ ‖h (fun k ↦ l (Fin.rev k))‖) 1
    let q₀ : V → ℝ := fun j ↦ max (max (a₁ j) (a₂ j)) c
    oneHopMaxIter G q₀ (∑ k, L k) i = oneHopPrecondDiag G S L h c i ∧
      max (a₁ i) c = oneHopSymPrecondDiag S L h c i := by
  intro a₁ a₂ q₀
  have ha₁ : a₁ = majorantPolyFilter S L h *ᵥ 1 :=
    oneHopPolyEval_eq_mulVec (fun k ↦ isGraphShift_absMatrix (hS k)) L (fun l ↦ ‖h l‖) 1
  have ha₂ : a₂ = (majorantPolyFilter S L h)ᴴ *ᵥ 1 := by
    have hS_rev : ∀ k, IsGraphShift G (absMatrix (S (Fin.rev k))ᴴ) := fun k ↦
      isGraphShift_absMatrix (hS (Fin.rev k)).conjTranspose
    change oneHopPolyEval G (fun k ↦ absMatrix (S (Fin.rev k))ᴴ)
      (fun k ↦ L (Fin.rev k)) (fun l ↦ ‖h (fun k ↦ l (Fin.rev k))‖) 1 = _
    rw [oneHopPolyEval_eq_mulVec hS_rev, ← transpose_majorantPolyFilter S L h,
      Matrix.conjTranspose_eq_transpose_of_trivial]
  have hmain := oneHopMaxIter_eq_oneHopPrecondDiag G S L h c i
  dsimp only at hmain
  rwa [← ha₁, ← ha₂] at hmain

end OneHopAlgorithms

/-! ### 6. Compiled-Source Erratum Counterexample for `\eqref{Rpreconditionsym.def}` -/

section ErratumCounterexample

/-- Literal unbound-index symmetric preconditioner formula that evaluates the row sum of
`majorantPolyFilter S L h` at an unbound index `j` rather than `i`. -/
noncomputable def literalUnboundSymPrecondDiag {V 𝕜 : Type*} [Fintype V] [DecidableEq V]
    [RCLike 𝕜] {d : ℕ} (S : Fin d → Matrix V V 𝕜) (L : Fin d → ℕ) (h : (Fin d → ℕ) → 𝕜)
    (c : ℝ) (j : V) : ℝ :=
  max (∑ k : V, majorantPolyFilter S L h j k) c

/-- Definitional expansion of `literalUnboundSymPrecondDiag`. -/
theorem literalUnboundSymPrecondDiag_def {V 𝕜 : Type*} [Fintype V] [DecidableEq V] [RCLike 𝕜]
    {d : ℕ} (S : Fin d → Matrix V V 𝕜) (L : Fin d → ℕ) (h : (Fin d → ℕ) → 𝕜)
    (c : ℝ) (j : V) :
    literalUnboundSymPrecondDiag S L h c j = max (∑ k : V, majorantPolyFilter S L h j k) c :=
  rfl

/-- The 3-vertex path graph $P_3$ on `Fin 3` with edges `{0, 1}` and `{1, 2}`. -/
def pathThreeGraph : SimpleGraph (Fin 3) where
  Adj u v := (u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 0) ∨
    (u.val = 1 ∧ v.val = 2) ∨ (u.val = 2 ∧ v.val = 1)
  symm := ⟨fun _ _ huv ↦ by omega⟩
  loopless := ⟨fun _ hu ↦ by omega⟩

/-- Adjacency characterization for `pathThreeGraph`. -/
@[simp, grind =]
theorem pathThreeGraph_adj (u v : Fin 3) :
    pathThreeGraph.Adj u v ↔
      (u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 0) ∨
        (u.val = 1 ∧ v.val = 2) ∨ (u.val = 2 ∧ v.val = 1) :=
  Iff.rfl

private lemma pathThreeGraph_adj_01 : pathThreeGraph.Adj 0 1 := by
  simp

private lemma pathThreeGraph_adj_12 : pathThreeGraph.Adj 1 2 := by
  simp

/-- The 3-vertex path graph `pathThreeGraph` is connected. -/
theorem pathThreeGraph_connected : pathThreeGraph.Connected := by
  refine SimpleGraph.Connected.mk fun u v ↦ ?_
  have r01 : pathThreeGraph.Reachable 0 1 := pathThreeGraph_adj_01.reachable
  have r12 : pathThreeGraph.Reachable 1 2 := pathThreeGraph_adj_12.reachable
  fin_cases u <;> fin_cases v
  · exact SimpleGraph.Reachable.refl 0
  · exact r01
  · exact r01.trans r12
  · exact r01.symm
  · exact SimpleGraph.Reachable.refl 1
  · exact r12
  · exact (r01.trans r12).symm
  · exact r12.symm
  · exact SimpleGraph.Reachable.refl 2

/-- Adjacency matrix of `pathThreeGraph`, serving as a single symmetric graph shift ($d = 1$). -/
def pathThreeShift : Fin 1 → Matrix (Fin 3) (Fin 3) ℂ :=
  fun _ ↦ Matrix.of ![![0, 1, 0], ![1, 0, 1], ![0, 1, 0]]

/-- Definitional expansion of `pathThreeShift`. -/
theorem pathThreeShift_def (k : Fin 1) :
    pathThreeShift k = Matrix.of ![![0, 1, 0], ![1, 0, 1], ![0, 1, 0]] :=
  rfl

private lemma not_one_lt_edist_of_adj {u v : Fin 3} (h : pathThreeGraph.Adj u v) :
    ¬ ((1 : ℕ∞) < pathThreeGraph.edist u v) := by
  rw [SimpleGraph.edist_eq_one_iff_adj.mpr h]
  decide

/-- `pathThreeShift 0` is a graph shift on `pathThreeGraph`. -/
theorem isGraphShift_pathThreeShift :
    ∀ k : Fin 1, IsGraphShift pathThreeGraph (pathThreeShift k) := by
  intro k u v huv
  fin_cases k
  fin_cases u <;> fin_cases v
  · simp at huv
  · exact absurd huv (not_one_lt_edist_of_adj pathThreeGraph_adj_01)
  · rfl
  · exact absurd huv (not_one_lt_edist_of_adj pathThreeGraph_adj_01.symm)
  · simp at huv
  · exact absurd huv (not_one_lt_edist_of_adj pathThreeGraph_adj_12)
  · rfl
  · exact absurd huv (not_one_lt_edist_of_adj pathThreeGraph_adj_12.symm)
  · simp at huv

private lemma piFinset_finOne_rangeTwo :
    (Fintype.piFinset fun _ : Fin 1 ↦ Finset.range 2) =
      {fun _ ↦ 0, fun _ ↦ 1} := by
  ext l
  simp only [Fintype.mem_piFinset, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hl
    have h0 := hl 0
    rcases Nat.lt_succ_iff_lt_or_eq.mp h0 with hlt | heq
    · left; ext k; fin_cases k; exact Nat.lt_one_iff.mp hlt
    · right; ext k; fin_cases k; exact heq
  · rintro (rfl | rfl) k <;> simp

private lemma pathThree_filter_matrix_eq :
    polyGraphFilter pathThreeShift (fun _ ↦ (1 : ℕ))
      (fun l ↦ if l 0 = 0 then (1 : ℂ) else 1 / 2) =
      Matrix.of ![![1, 1 / 2, 0], ![1 / 2, 1, 1 / 2], ![0, 1 / 2, 1]] := by
  ext i j
  rw [polyGraphFilter_eq_piFinset, piFinset_finOne_rangeTwo,
    Finset.sum_pair (fun h ↦ by simpa using congr_fun h 0)]
  fin_cases i <;> fin_cases j <;> simp [pathThreeShift]

private lemma pathThree_majorant_matrix_eq :
    majorantPolyFilter pathThreeShift (fun _ ↦ (1 : ℕ))
      (fun l ↦ if l 0 = 0 then (1 : ℂ) else 1 / 2) =
      Matrix.of ![![1, 1 / 2, 0], ![1 / 2, 1, 1 / 2], ![0, 1 / 2, 1]] := by
  ext i j
  rw [majorantPolyFilter_def, polyGraphFilter_eq_piFinset, piFinset_finOne_rangeTwo,
    Finset.sum_pair (fun h ↦ by simpa using congr_fun h 0)]
  fin_cases i <;> fin_cases j <;> simp [pathThreeShift]

/-- Explicit counterexample to the literal unbound-index symmetric preconditioner formula:
on the connected 3-vertex path graph `pathThreeGraph` with `A = I + (1/2) S`
(`S = pathThreeShift 0`), `c = 1/2`, center vertex `i = 1`, and unbound index `j = 0`:
1. `A` is positive semidefinite (`A.PosSemidef`),
2. `literalUnboundSymPrecondDiag pathThreeShift (fun _ ↦ 1) h (1 / 2) 0 = 3 / 2`,
3. `∑ k ∈ hopBall pathThreeGraph 1 (geodesicWidth pathThreeGraph_connected A), ‖A 1 k‖ = 2`,
4. `literalUnboundSymPrecondDiag ... (1 / 2) 0 < ∑ k ∈ hopBall ..., ‖A 1 k‖`, and
5. `¬ (Matrix.diagonal (fun _ : Fin 3 ↦ (q0 : ℂ)) - A).PosSemidef` where
   `q0 = literalUnboundSymPrecondDiag pathThreeShift (fun _ ↦ 1) h (1 / 2) 0`. -/
theorem erratum_Rpreconditionsym_counterexample :
    let L : Fin 1 → ℕ := fun _ ↦ 1
    let h : (Fin 1 → ℕ) → ℂ := fun l ↦ if l 0 = 0 then 1 else 1 / 2
    let A := polyGraphFilter pathThreeShift L h
    let q0 := literalUnboundSymPrecondDiag pathThreeShift L h (1 / 2) 0
    A.PosSemidef ∧
      q0 = 3 / 2 ∧
      (∑ k ∈ hopBall pathThreeGraph 1 (geodesicWidth pathThreeGraph_connected A), ‖A 1 k‖) = 2 ∧
      q0 < (∑ k ∈ hopBall pathThreeGraph 1 (geodesicWidth pathThreeGraph_connected A), ‖A 1 k‖) ∧
      ¬ (Matrix.diagonal (fun _ : Fin 3 ↦ (q0 : ℂ)) - A).PosSemidef := by
  intro L h A q0
  have hA_eq : A = Matrix.of ![![1, 1 / 2, 0], ![1 / 2, 1, 1 / 2], ![0, 1 / 2, 1]] :=
    pathThree_filter_matrix_eq
  have hM_eq : majorantPolyFilter pathThreeShift L h =
      Matrix.of ![![1, 1 / 2, 0], ![1 / 2, 1, 1 / 2], ![0, 1 / 2, 1]] :=
    pathThree_majorant_matrix_eq
  have hA_herm : A.IsHermitian := by
    rw [Matrix.IsHermitian]
    ext i j
    change star (A j i) = A i j
    rw [hA_eq]
    fin_cases i <;> fin_cases j <;> simp
  have hA_diag : ∀ i : Fin 3, 0 ≤ RCLike.re (A i i) := by
    intro i
    change 0 ≤ (A i i).re
    rw [hA_eq]
    fin_cases i <;> norm_num
  have hA_dom : A.IsRowDiagDominant := by
    rw [Matrix.isRowDiagDominant_iff]
    intro r
    have huniv : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := rfl
    rw [Matrix.offDiagRowSum_def, huniv, hA_eq]
    fin_cases r <;> simp <;> norm_num
  have hA_psd : A.PosSemidef :=
    hA_herm.posSemidef_of_isRowDiagDominant hA_diag hA_dom
  have hq0 : q0 = 3 / 2 := by
    simp only [q0, literalUnboundSymPrecondDiag_def, Fin.sum_univ_three, hM_eq]
    norm_num
  have hwidth : geodesicWidth pathThreeGraph_connected A = 1 := by
    refine le_antisymm ?_ ?_
    · have hle := geodesicWidth_polyGraphFilter_le pathThreeGraph_connected
        isGraphShift_pathThreeShift L h
      simpa [L] using hle
    · refine Nat.one_le_iff_ne_zero.mpr fun hw0 ↦ ?_
      have h0 := hasGeodesicWidthLe_geodesicWidth pathThreeGraph_connected A
      rw [hw0] at h0
      have h01_ed : ((0 : ℕ) : ℕ∞) < pathThreeGraph.edist 0 1 := by
        rw [SimpleGraph.edist_eq_one_iff_adj.mpr pathThreeGraph_adj_01]
        decide
      have hA01 : A 0 1 = 0 := h0 0 1 h01_ed
      have hA01' : A 0 1 = (1 / 2 : ℂ) := by
        rw [hA_eq]
        norm_num
      norm_num [hA01'] at hA01
  have hball : hopBall pathThreeGraph 1 1 = Finset.univ := by
    ext k
    simp only [mem_hopBall_iff, Finset.mem_univ, iff_true]
    fin_cases k
    · exact (SimpleGraph.edist_eq_one_iff_adj.mpr pathThreeGraph_adj_01.symm).le
    · simp
    · exact (SimpleGraph.edist_eq_one_iff_adj.mpr pathThreeGraph_adj_12).le
  have hrow1 :
      (∑ k ∈ hopBall pathThreeGraph 1 (geodesicWidth pathThreeGraph_connected A), ‖A 1 k‖) = 2 := by
    rw [hwidth, hball, Fin.sum_univ_three, hA_eq]
    norm_num
  have hnot_psd : ¬ (Matrix.diagonal (fun _ : Fin 3 ↦ (q0 : ℂ)) - A).PosSemidef := by
    intro hpsd
    let v : Fin 3 → ℂ := fun _ ↦ 1
    have hnonneg := hpsd.dotProduct_mulVec_nonneg v
    have hval : star v ⬝ᵥ ((Matrix.diagonal (fun _ : Fin 3 ↦ (q0 : ℂ)) - A) *ᵥ v) =
        (-1 / 2 : ℂ) := by
      simp only [dotProduct, Matrix.mulVec_apply, Pi.star_apply, v, star_one, one_mul,
        Fin.sum_univ_three, hq0, hA_eq]
      norm_num
    rw [hval, Complex.nonneg_iff] at hnonneg
    norm_num at hnonneg
  exact ⟨hA_psd, hq0, hrow1, by linarith, hnot_psd⟩

end ErratumCounterexample

end Papers.arxiv_2011_11223
