module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cory Glover and Mark Kempton,
   "Spectral properties of the non-backtracking matrix of a graph", arXiv:2011.09385 (v1),
   https://arxiv.org/abs/2011.09385. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2011_09385.BlockDecomposition
public import Papers.arxiv_2011_09385.Defs
public import Papers.arxiv_2011_09385.RegularIrreducible

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.LinearCombination

/-!
# Lubetzky–Peres Block Matrix, Incidence Lifts, and Adjacency Eigenbasis Helpers

Foundational block-matrix API, regular-graph cardinality identities, unitary conjugation bridge,
head/tail dart lifts, and adjacency eigenvector bounds supporting the Lubetzky–Peres unitary block
decomposition (`draft.tex`, Section 4, Remark 2 / Theorem 4.1) for Cory Glover and Mark Kempton,
*Spectral properties of the non-backtracking matrix of a graph* (`arXiv:2011.09385v1`), strictly
inside `namespace Papers.arxiv_2011_09385` under standard Lean axioms.

## Main declarations

- **Block matrix**: `Papers.arxiv_2011_09385.lubetzkyPeresBlockMatrix`,
  `Papers.arxiv_2011_09385.lubetzkyPeresBlockMatrix_def`, `lubetzkyPeresBlockMatrix_apply_*`.
- **Cardinality and conjugation helpers**:
  `Papers.arxiv_2011_09385.twice_card_edgeFinset_eq_mul_of_isRegularOfDegree`,
  `Papers.arxiv_2011_09385.card_dart_eq_mul_of_isRegularOfDegree`,
  `Papers.arxiv_2011_09385.card_lubetzkyPeresIndex_eq_card_dart`,
  `Papers.arxiv_2011_09385.unitary_basis_conj_reindex`.
- **Incidence lifts and adjacency eigenbasis**:
  `Papers.arxiv_2011_09385.headVec`, `Papers.arxiv_2011_09385.tailVec`,
  `Papers.arxiv_2011_09385.adjEigenVec`,
  `Papers.arxiv_2011_09385.adjEigenvalues_zero_eq_of_connected_isRegularOfDegree`,
  `Papers.arxiv_2011_09385.adjEigenvalues_succ_lt_deg`,
  `Papers.arxiv_2011_09385.adjEigenvalues_succ_eq_neg_deg_iff`,
  `Papers.arxiv_2011_09385.norm_nonBacktrackingMatrix_mulVec_le`.

## Source correspondence

`arXiv:2011.09385v1` — `draft.tex:471-483` (Section 4, Remark 2 / Theorem 4.1, Lubetzky–Peres
theorem setup): `lubetzkyPeresBlockMatrix`,
`twice_card_edgeFinset_eq_mul_of_isRegularOfDegree`, `card_dart_eq_mul_of_isRegularOfDegree`,
`headVec`, `tailVec`, `adjEigenVec`, `adjEigenvalues_zero_eq_of_connected_isRegularOfDegree`,
`norm_nonBacktrackingMatrix_mulVec_le`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2011_09385

open Finset Matrix SimpleGraph WithLp
open scoped ComplexConjugate InnerProductSpace Polynomial

/-! ### 1. Block Matrix API, Cardinality Identities, and Unitary Similarity Bridge -/

section BlockMatrix

/-- The Lubetzky–Peres block-diagonal matrix on `Unit ⊕ (ι₂ × Fin 2) ⊕ ιpos ⊕ ιneg`
with a `1 × 1` block `d - 1`, `2 × 2` upper-triangular blocks `!![θ i, α i; 0, θ' i]`,
`1` on `ιpos`, and `-1` on `ιneg`. -/
def lubetzkyPeresBlockMatrix {ι₂ ιpos ιneg : Type*}
    [DecidableEq ι₂] [DecidableEq ιpos] [DecidableEq ιneg]
    (d : ℕ) (θ θ' α : ι₂ → ℂ) :
    Matrix (Unit ⊕ (ι₂ × Fin 2) ⊕ ιpos ⊕ ιneg)
      (Unit ⊕ (ι₂ × Fin 2) ⊕ ιpos ⊕ ιneg) ℂ :=
  Matrix.fromBlocks
    (Matrix.of fun _ _ : Unit ↦ (d : ℂ) - 1) 0 0
    (Matrix.fromBlocks
      (Matrix.of fun p q : ι₂ × Fin 2 ↦
        if p.1 = q.1 then !![θ p.1, α p.1; 0, θ' p.1] p.2 q.2 else 0) 0 0
      (Matrix.fromBlocks (1 : Matrix ιpos ιpos ℂ) 0 0 (-1 : Matrix ιneg ιneg ℂ)))

theorem lubetzkyPeresBlockMatrix_def {ι₂ ιpos ιneg : Type*}
    [DecidableEq ι₂] [DecidableEq ιpos] [DecidableEq ιneg]
    (d : ℕ) (θ θ' α : ι₂ → ℂ) :
    lubetzkyPeresBlockMatrix (ιpos := ιpos) (ιneg := ιneg) d θ θ' α =
      Matrix.fromBlocks
        (Matrix.of fun _ _ : Unit ↦ (d : ℂ) - 1) 0 0
        (Matrix.fromBlocks
          (Matrix.of fun p q : ι₂ × Fin 2 ↦
            if p.1 = q.1 then !![θ p.1, α p.1; 0, θ' p.1] p.2 q.2 else 0) 0 0
          (Matrix.fromBlocks (1 : Matrix ιpos ιpos ℂ) 0 0 (-1 : Matrix ιneg ιneg ℂ))) := by
  rfl

section Simps
variable {ι₂ ιpos ιneg : Type*} [DecidableEq ι₂] [DecidableEq ιpos] [DecidableEq ιneg]
  (d : ℕ) (θ θ' α : ι₂ → ℂ)

@[simp, grind =]
theorem lubetzkyPeresBlockMatrix_apply_inl_inl (u₁ u₂ : Unit) :
    lubetzkyPeresBlockMatrix (ιpos := ιpos) (ιneg := ιneg) d θ θ' α
      (Sum.inl u₁) (Sum.inl u₂) = (d : ℂ) - 1 := by rfl

@[simp, grind =]
theorem lubetzkyPeresBlockMatrix_apply_inl_inr (u : Unit) (y : (ι₂ × Fin 2) ⊕ ιpos ⊕ ιneg) :
    lubetzkyPeresBlockMatrix (ιpos := ιpos) (ιneg := ιneg) d θ θ' α
      (Sum.inl u) (Sum.inr y) = 0 := by rfl

@[simp, grind =]
theorem lubetzkyPeresBlockMatrix_apply_inr_inl (x : (ι₂ × Fin 2) ⊕ ιpos ⊕ ιneg) (u : Unit) :
    lubetzkyPeresBlockMatrix (ιpos := ιpos) (ιneg := ιneg) d θ θ' α
      (Sum.inr x) (Sum.inl u) = 0 := by rfl

@[simp, grind =]
theorem lubetzkyPeresBlockMatrix_apply_inr_inl_inr_inl (p q : ι₂ × Fin 2) :
    lubetzkyPeresBlockMatrix (ιpos := ιpos) (ιneg := ιneg) d θ θ' α
      (Sum.inr (Sum.inl p)) (Sum.inr (Sum.inl q)) =
      if p.1 = q.1 then !![θ p.1, α p.1; 0, θ' p.1] p.2 q.2 else 0 := by rfl

@[simp, grind =]
theorem lubetzkyPeresBlockMatrix_apply_inr_inl_inr_inr (p : ι₂ × Fin 2) (y : ιpos ⊕ ιneg) :
    lubetzkyPeresBlockMatrix (ιpos := ιpos) (ιneg := ιneg) d θ θ' α
      (Sum.inr (Sum.inl p)) (Sum.inr (Sum.inr y)) = 0 := by rfl

@[simp, grind =]
theorem lubetzkyPeresBlockMatrix_apply_inr_inr_inl (x : ιpos ⊕ ιneg) (q : ι₂ × Fin 2) :
    lubetzkyPeresBlockMatrix (ιpos := ιpos) (ιneg := ιneg) d θ θ' α
      (Sum.inr (Sum.inr x)) (Sum.inr (Sum.inl q)) = 0 := by rfl

@[simp, grind =]
theorem lubetzkyPeresBlockMatrix_apply_inr_inr_inr_inl_inl (a b : ιpos) :
    lubetzkyPeresBlockMatrix (ιpos := ιpos) (ιneg := ιneg) d θ θ' α
      (Sum.inr (Sum.inr (Sum.inl a))) (Sum.inr (Sum.inr (Sum.inl b))) =
      if a = b then 1 else 0 := by
  simp [lubetzkyPeresBlockMatrix, Matrix.one_apply]

@[simp, grind =]
theorem lubetzkyPeresBlockMatrix_apply_inr_inr_inr_inl_inr (a : ιpos) (b : ιneg) :
    lubetzkyPeresBlockMatrix (ιpos := ιpos) (ιneg := ιneg) d θ θ' α
      (Sum.inr (Sum.inr (Sum.inl a))) (Sum.inr (Sum.inr (Sum.inr b))) = 0 := by rfl

@[simp, grind =]
theorem lubetzkyPeresBlockMatrix_apply_inr_inr_inr_inr_inl (a : ιneg) (b : ιpos) :
    lubetzkyPeresBlockMatrix (ιpos := ιpos) (ιneg := ιneg) d θ θ' α
      (Sum.inr (Sum.inr (Sum.inr a))) (Sum.inr (Sum.inr (Sum.inl b))) = 0 := by rfl

@[simp, grind =]
theorem lubetzkyPeresBlockMatrix_apply_inr_inr_inr_inr_inr (a b : ιneg) :
    lubetzkyPeresBlockMatrix (ιpos := ιpos) (ιneg := ιneg) d θ θ' α
      (Sum.inr (Sum.inr (Sum.inr a))) (Sum.inr (Sum.inr (Sum.inr b))) =
      -(if a = b then 1 else 0) := by
  simp [lubetzkyPeresBlockMatrix, Matrix.one_apply]

end Simps

end BlockMatrix

section Cardinalities

/-- For a `d`-regular finite graph `G`, `2 * #G.edgeFinset = d * Fintype.card V`. -/
theorem twice_card_edgeFinset_eq_mul_of_isRegularOfDegree {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d) :
    2 * #G.edgeFinset = d * Fintype.card V := by
  have hsum := G.sum_degrees_eq_twice_card_edges
  have hregsum : ∑ v : V, G.degree v = Fintype.card V * d := by simp [hreg.degree_eq]
  rw [hregsum, mul_comm] at hsum
  exact hsum.symm

/-- For a `d`-regular finite graph `G`, `Fintype.card G.Dart = d * Fintype.card V`. -/
theorem card_dart_eq_mul_of_isRegularOfDegree {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d) :
    Fintype.card G.Dart = d * Fintype.card V := by
  rw [G.dart_card_eq_twice_card_edges, twice_card_edgeFinset_eq_mul_of_isRegularOfDegree G hreg]

/-- Cardinality match between the Lubetzky–Peres index sum and `G.Dart` for `d ≥ 2`. -/
lemma card_lubetzkyPeresIndex_eq_card_dart {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (hd : 2 ≤ d) :
    Fintype.card (Unit ⊕ (Fin (Fintype.card V - 1) × Fin 2) ⊕
      Fin (#G.edgeFinset - Fintype.card V + 1) ⊕
      Fin (#G.edgeFinset - Fintype.card V)) = Fintype.card G.Dart := by
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos
  have hle : Fintype.card V ≤ #G.edgeFinset :=
    card_le_card_edgeFinset_of_isRegularOfDegree G hreg hd
  rw [G.dart_card_eq_twice_card_edges]
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, Fintype.card_fin]
  omega

/-- Unitary matrix conjugation formula expressing `Uᴴ * M * U` in an orthonormal basis `b`. -/
lemma unitary_basis_conj_reindex {α ι : Type*} [Fintype α] [Fintype ι]
    [DecidableEq α] (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ α))
    (e : α ≃ ι) (M : Matrix α α ℂ) :
    let b' : OrthonormalBasis α ℂ (EuclideanSpace ℂ α) := b.reindex e.symm
    let U : Matrix α α ℂ := (EuclideanSpace.basisFun α ℂ).toBasis.toMatrix b'.toBasis
    U ∈ Matrix.unitaryGroup α ℂ ∧
      (Uᴴ * M * U).reindex e e =
        Matrix.of fun k₁ k₂ ↦ ⟪b k₁, toLp 2 (M *ᵥ (b k₂).ofLp)⟫_ℂ := by
  intro b' U
  refine ⟨(EuclideanSpace.basisFun α ℂ).toMatrix_orthonormalBasis_mem_unitary b', ?_⟩
  ext k₁ k₂
  have hU_apply : ∀ a j : α, U a j = b' j a := fun a j ↦ by
    simp [U, Module.Basis.toMatrix_apply]
  have hb'_eq : ∀ k : ι, b' (e.symm k) = b k := fun k ↦ by
    simp [b', OrthonormalBasis.reindex_apply]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.of_apply, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, Pi.star_apply, Matrix.mulVec]
  simp_rw [hU_apply, hb'_eq, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d₁ _ ↦ Finset.sum_congr rfl fun d₂ _ ↦ ?_
  ring

end Cardinalities

/-! ### 2. Adjacency Eigenbasis on `(ℝ ∙ 1)ᗮ`, Lift Maps `S` and `Tᵀ`, and Bipartiteness -/

section AdjacencyAndLift

private noncomputable def oneVec (V : Type*) : EuclideanSpace ℝ V :=
  toLp 2 (1 : V → ℝ)

private lemma oneVec_apply {V : Type*} (v : V) : oneVec V v = 1 := rfl

private lemma oneVec_ne_zero {V : Type*} [Nonempty V] : oneVec V ≠ 0 := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  intro h0
  have := congrArg (fun x : EuclideanSpace ℝ V ↦ x v₀) h0
  simp [oneVec_apply] at this

private lemma adjMatrix_mulVec_oneVec {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d) :
    G.adjMatrix ℝ *ᵥ (oneVec V).ofLp = (d : ℝ) • (oneVec V).ofLp := by
  ext v
  have hdeg : (∑ j : V, if G.Adj v j then (1 : ℝ) else 0) = (d : ℝ) := by
    rw [← G.degree_eq_sum_if_adj, hreg.degree_eq]
  simpa [Matrix.mulVec, dotProduct, adjMatrix_apply, oneVec] using hdeg

private lemma adjMatrix_complex_mulVec_ofReal {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {x : EuclideanSpace ℝ V} {lam : ℝ}
    (hx : G.adjMatrix ℝ *ᵥ x.ofLp = lam • x.ofLp) :
    G.adjMatrix ℂ *ᵥ (fun v ↦ (x v : ℂ)) = (lam : ℂ) • (fun v ↦ (x v : ℂ)) := by
  ext v
  have hv := congrArg (fun r : ℝ ↦ (r : ℂ)) (congrFun hx v)
  simp only [Matrix.mulVec, dotProduct, adjMatrix_apply, ite_mul, one_mul, zero_mul,
    Pi.smul_apply, smul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul] at hv ⊢
  rw [← hv]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  split_ifs <;> simp

/-- Head lift `S *ᵥ x` of a real vertex vector `x` into `EuclideanSpace ℂ G.Dart`. -/
noncomputable def headVec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (x : EuclideanSpace ℝ V) : EuclideanSpace ℂ G.Dart :=
  toLp 2 (dartHeadMatrix G ℂ *ᵥ fun v ↦ (x v : ℂ))

theorem headVec_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (x : EuclideanSpace ℝ V) :
    headVec G x = toLp 2 (dartHeadMatrix G ℂ *ᵥ fun v ↦ (x v : ℂ)) := by rfl

/-- Tail lift `Tᵀ *ᵥ x` of a real vertex vector `x` into `EuclideanSpace ℂ G.Dart`. -/
noncomputable def tailVec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (x : EuclideanSpace ℝ V) : EuclideanSpace ℂ G.Dart :=
  toLp 2 ((dartTailMatrix G ℂ)ᵀ *ᵥ fun v ↦ (x v : ℂ))

theorem tailVec_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (x : EuclideanSpace ℝ V) :
    tailVec G x = toLp 2 ((dartTailMatrix G ℂ)ᵀ *ᵥ fun v ↦ (x v : ℂ)) := by rfl

@[simp, grind =]
lemma headVec_apply {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (x : EuclideanSpace ℝ V) (e : G.Dart) :
    headVec G x e = (x e.snd : ℂ) := by
  simp [headVec, dartHeadMatrix_mulVec_apply]

@[simp, grind =]
lemma tailVec_apply {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (x : EuclideanSpace ℝ V) (e : G.Dart) :
    tailVec G x e = (x e.fst : ℂ) := by
  simp [tailVec, transpose_dartTailMatrix_mulVec_apply]

private lemma inner_real_coe_eq_dotProduct {V : Type*} [Fintype V]
    (x y : EuclideanSpace ℝ V) :
    (⟪x, y⟫_ℝ : ℂ) = (fun v ↦ (y v : ℂ)) ⬝ᵥ (fun v ↦ (x v : ℂ)) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, star_trivial, Complex.ofReal_sum, Complex.ofReal_mul]

/-- Inner product `⟪headVec G x, headVec G y⟫_ℂ = d * ⟪x, y⟫_ℝ` for `d`-regular `G`. -/
lemma inner_headVec_headVec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (x y : EuclideanSpace ℝ V) :
    ⟪headVec G x, headVec G y⟫_ℂ = (d : ℂ) * (⟪x, y⟫_ℝ : ℂ) := by
  let xC : V → ℂ := fun v ↦ (x v : ℂ)
  let yC : V → ℂ := fun v ↦ (y v : ℂ)
  have hstar : star (dartHeadMatrix G ℂ *ᵥ xC) = dartHeadMatrix G ℂ *ᵥ xC := by
    ext e; simp [dartHeadMatrix_mulVec_apply, xC]
  rw [headVec, headVec, EuclideanSpace.inner_toLp_toLp, hstar]
  have h1 : (dartHeadMatrix G ℂ *ᵥ yC) ⬝ᵥ (dartHeadMatrix G ℂ *ᵥ xC) =
      (G.degMatrix ℂ *ᵥ yC) ⬝ᵥ xC := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
      transpose_dartHeadMatrix_mul_dartHeadMatrix]
  rw [h1, hreg.degMatrix_eq ℂ, inner_real_coe_eq_dotProduct]
  simp [dotProduct, Finset.mul_sum, yC, xC, mul_assoc]

/-- Inner product `⟪tailVec G x, tailVec G y⟫_ℂ = d * ⟪x, y⟫_ℝ` for `d`-regular `G`. -/
lemma inner_tailVec_tailVec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (x y : EuclideanSpace ℝ V) :
    ⟪tailVec G x, tailVec G y⟫_ℂ = (d : ℂ) * (⟪x, y⟫_ℝ : ℂ) := by
  let xC : V → ℂ := fun v ↦ (x v : ℂ)
  let yC : V → ℂ := fun v ↦ (y v : ℂ)
  have hstar : star ((dartTailMatrix G ℂ)ᵀ *ᵥ xC) = (dartTailMatrix G ℂ)ᵀ *ᵥ xC := by
    ext e; simp [transpose_dartTailMatrix_mulVec_apply, xC]
  rw [tailVec, tailVec, EuclideanSpace.inner_toLp_toLp, hstar]
  have h1 : ((dartTailMatrix G ℂ)ᵀ *ᵥ yC) ⬝ᵥ ((dartTailMatrix G ℂ)ᵀ *ᵥ xC) =
      (G.degMatrix ℂ *ᵥ yC) ⬝ᵥ xC := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
      Matrix.mulVec_mulVec, dartTailMatrix_mul_transpose_dartTailMatrix]
  rw [h1, hreg.degMatrix_eq ℂ, inner_real_coe_eq_dotProduct]
  simp [dotProduct, Finset.mul_sum, yC, xC, mul_assoc]

/-- Cross inner product `⟪tailVec G x, headVec G y⟫_ℂ = lam * ⟪x, y⟫_ℝ` when `A *ᵥ y = lam • y`. -/
lemma inner_tailVec_headVec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {x y : EuclideanSpace ℝ V} {lam : ℝ}
    (hy : G.adjMatrix ℝ *ᵥ y.ofLp = lam • y.ofLp) :
    ⟪tailVec G x, headVec G y⟫_ℂ = (lam : ℂ) * (⟪x, y⟫_ℝ : ℂ) := by
  let xC : V → ℂ := fun v ↦ (x v : ℂ)
  let yC : V → ℂ := fun v ↦ (y v : ℂ)
  have hstar : star ((dartTailMatrix G ℂ)ᵀ *ᵥ xC) = (dartTailMatrix G ℂ)ᵀ *ᵥ xC := by
    ext e; simp [transpose_dartTailMatrix_mulVec_apply, xC]
  rw [tailVec, headVec, EuclideanSpace.inner_toLp_toLp, hstar]
  have h1 : (dartHeadMatrix G ℂ *ᵥ yC) ⬝ᵥ ((dartTailMatrix G ℂ)ᵀ *ᵥ xC) =
      (G.adjMatrix ℂ *ᵥ yC) ⬝ᵥ xC := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
      Matrix.mulVec_mulVec, dartTailMatrix_mul_dartHeadMatrix]
  rw [h1, adjMatrix_complex_mulVec_ofReal G hy, inner_real_coe_eq_dotProduct]
  simp [dotProduct, Finset.mul_sum, mul_assoc, xC]

/-- Cross inner product `⟪headVec G x, tailVec G y⟫_ℂ = lam * ⟪x, y⟫_ℝ` when `A *ᵥ x = lam • x`. -/
lemma inner_headVec_tailVec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {x y : EuclideanSpace ℝ V} {lam : ℝ}
    (hx : G.adjMatrix ℝ *ᵥ x.ofLp = lam • x.ofLp) :
    ⟪headVec G x, tailVec G y⟫_ℂ = (lam : ℂ) * (⟪x, y⟫_ℝ : ℂ) := by
  rw [← inner_conj_symm, inner_tailVec_headVec G hx]
  simp [real_inner_comm]

/-- Action of `nonBacktrackingMatrix G ℂ` on `headVec G x` for an `A`-eigenvector `x`. -/
lemma nonBacktrackingMatrix_mulVec_headVec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {x : EuclideanSpace ℝ V} {lam : ℝ}
    (hx : G.adjMatrix ℝ *ᵥ x.ofLp = lam • x.ofLp) :
    nonBacktrackingMatrix G ℂ *ᵥ (headVec G x).ofLp =
      (lam : ℂ) • (headVec G x).ofLp - (tailVec G x).ofLp := by
  let xC : V → ℂ := fun v ↦ (x v : ℂ)
  have hid := congrArg (· *ᵥ Sum.elim xC 0)
    (nonBacktrackingMatrix_mul_fromCols_dartHead_transpose_dartTail G ℂ)
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.fromCols_mulVec_sumElim,
    Matrix.mulVec_zero, add_zero, iharaMatrix_mulVec_sumElim, Matrix.mulVec_zero, add_zero,
    Matrix.fromCols_mulVec_sumElim, adjMatrix_complex_mulVec_ofReal G hx, Matrix.mulVec_neg,
    Matrix.mulVec_smul] at hid
  simpa [headVec, tailVec, xC, sub_eq_add_neg] using hid

/-- Action of `nonBacktrackingMatrix G ℂ` on `tailVec G x` for a `d`-regular graph `G`. -/
lemma nonBacktrackingMatrix_mulVec_tailVec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (x : EuclideanSpace ℝ V) :
    nonBacktrackingMatrix G ℂ *ᵥ (tailVec G x).ofLp =
      ((d : ℂ) - 1) • (headVec G x).ofLp := by
  let xC : V → ℂ := fun v ↦ (x v : ℂ)
  have hid := congrArg (· *ᵥ Sum.elim 0 xC)
    (nonBacktrackingMatrix_mul_fromCols_dartHead_transpose_dartTail G ℂ)
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.fromCols_mulVec_sumElim,
    Matrix.mulVec_zero, zero_add, iharaMatrix_mulVec_sumElim, Matrix.mulVec_zero, zero_add,
    neg_zero, Matrix.fromCols_mulVec_sumElim, Matrix.mulVec_zero, add_zero,
    degMatrix_sub_one_of_isRegularOfDegree G ℂ hreg, Matrix.smul_mulVec,
    Matrix.one_mulVec, Matrix.mulVec_smul] at hid
  simpa [headVec, tailVec, xC] using hid

/-- Orthogonality of `tailVec G x` to `headTailNull G ℂ`. -/
lemma inner_tailVec_of_headTailNull {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : EuclideanSpace ℝ V)
    {w : EuclideanSpace ℂ G.Dart} (hw : w.ofLp ∈ headTailNull G ℂ) :
    ⟪tailVec G x, w⟫_ℂ = 0 := by
  let xC : V → ℂ := fun v ↦ (x v : ℂ)
  have hstar : star ((dartTailMatrix G ℂ)ᵀ *ᵥ xC) = (dartTailMatrix G ℂ)ᵀ *ᵥ xC := by
    ext e; simp [transpose_dartTailMatrix_mulVec_apply, xC]
  have hTw : dartTailMatrix G ℂ *ᵥ w.ofLp = 0 := (mem_headTailNull_iff_dartTailMatrix G _).mp hw
  rw [tailVec, EuclideanSpace.inner_eq_star_dotProduct, ofLp_toLp, hstar,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose, hTw]
  simp

/-- Orthogonality of `headVec G x` to `(ℰ_{-1} ⊓ Null(ST)) ∪ (ℰ_1 ⊓ Null(ST))`. -/
lemma inner_headVec_of_tauNeg_or_tauPos_inf_headTailNull {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (x : EuclideanSpace ℝ V)
    {w : EuclideanSpace ℂ G.Dart}
    (hw : w.ofLp ∈ tauNegEigenspace G ℂ ⊓ headTailNull G ℂ ∨
      w.ofLp ∈ tauPosEigenspace G ℂ ⊓ headTailNull G ℂ) :
    ⟪headVec G x, w⟫_ℂ = 0 := by
  let xC : V → ℂ := fun v ↦ (x v : ℂ)
  have hstar : star (dartHeadMatrix G ℂ *ᵥ xC) = dartHeadMatrix G ℂ *ᵥ xC := by
    ext e; simp [dartHeadMatrix_mulVec_apply, xC]
  have hSw : (dartHeadMatrix G ℂ)ᵀ *ᵥ w.ofLp = 0 := by
    rw [← dartTailMatrix_mul_dartRevMatrix G ℂ, ← Matrix.mulVec_mulVec]
    rcases hw with ⟨hneg, hnull⟩ | ⟨hpos, hnull⟩
    · have hTw : dartTailMatrix G ℂ *ᵥ w.ofLp = 0 :=
        (mem_headTailNull_iff_dartTailMatrix G _).mp hnull
      rw [(mem_tauNegEigenspace_iff_mulVec G _).mp hneg, Matrix.mulVec_neg, hTw, neg_zero]
    · have hTw : dartTailMatrix G ℂ *ᵥ w.ofLp = 0 :=
        (mem_headTailNull_iff_dartTailMatrix G _).mp hnull
      rw [(mem_tauPosEigenspace_iff_mulVec G _).mp hpos, hTw]
  rw [headVec, EuclideanSpace.inner_eq_star_dotProduct, ofLp_toLp, hstar,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hSw]
  simp

/-- Eigenvalue and sign-rigidity bounds for unit adjacency eigenvectors of connected `d`-regular
graphs. -/
lemma adjMatrix_eigenvector_bounds {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) {d : ℕ}
    (hreg : G.IsRegularOfDegree d) {x : EuclideanSpace ℝ V} {lam : ℝ}
    (hxnorm : ‖x‖ = 1) (hx : G.adjMatrix ℝ *ᵥ x.ofLp = lam • x.ofLp) :
    -(d : ℝ) ≤ lam ∧ lam ≤ (d : ℝ) ∧
      (lam = (d : ℝ) → ∀ u v : V, x u = x v) ∧
      (lam = -(d : ℝ) → tailVec G x = -headVec G x ∧ ∀ u v : V, G.Adj u v → x u = -x v) := by
  have hxx : ⟪x, x⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hxnorm, one_pow]
  have hnorm_sub : ‖tailVec G x - headVec G x‖ ^ 2 = 2 * ((d : ℝ) - lam) := by
    have hre : ((‖tailVec G x - headVec G x‖ ^ 2 : ℝ) : ℂ) =
        ⟪tailVec G x - headVec G x, tailVec G x - headVec G x⟫_ℂ := by
      simp [inner_self_eq_norm_sq_to_K]
    have hinner : ⟪tailVec G x - headVec G x, tailVec G x - headVec G x⟫_ℂ =
        ((2 * ((d : ℝ) - lam) : ℝ) : ℂ) := by
      simp only [inner_sub_left, inner_sub_right, inner_tailVec_tailVec G hreg,
        inner_headVec_headVec G hreg, inner_tailVec_headVec G hx, inner_headVec_tailVec G hx, hxx]
      push_cast; ring
    exact Complex.ofReal_injective (hre.trans hinner)
  have hnorm_add : ‖tailVec G x + headVec G x‖ ^ 2 = 2 * ((d : ℝ) + lam) := by
    have hre : ((‖tailVec G x + headVec G x‖ ^ 2 : ℝ) : ℂ) =
        ⟪tailVec G x + headVec G x, tailVec G x + headVec G x⟫_ℂ := by
      simp [inner_self_eq_norm_sq_to_K]
    have hinner : ⟪tailVec G x + headVec G x, tailVec G x + headVec G x⟫_ℂ =
        ((2 * ((d : ℝ) + lam) : ℝ) : ℂ) := by
      simp only [inner_add_left, inner_add_right, inner_tailVec_tailVec G hreg,
        inner_headVec_headVec G hreg, inner_tailVec_headVec G hx, inner_headVec_tailVec G hx, hxx]
      push_cast; ring
    exact Complex.ofReal_injective (hre.trans hinner)
  have hle : lam ≤ (d : ℝ) := by have := sq_nonneg ‖tailVec G x - headVec G x‖; linarith
  have hge : -(d : ℝ) ≤ lam := by have := sq_nonneg ‖tailVec G x + headVec G x‖; linarith
  refine ⟨hge, hle, fun hlam ↦ ?_, fun hlam ↦ ?_⟩
  · have h0 : tailVec G x = headVec G x :=
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by rw [hlam] at hnorm_sub; linarith)))
    have hadj : ∀ u v : V, G.Adj u v → x u = x v := fun u v huv ↦ by
      have he := congrArg (fun z : EuclideanSpace ℂ G.Dart ↦ z ⟨(u, v), huv⟩) h0
      simpa [tailVec_apply, headVec_apply] using he
    have hwalk : ∀ {u v : V} (p : G.Walk u v), x u = x v := fun p ↦ by
      induction p with
      | nil => rfl
      | cons h _ ih => exact (hadj _ _ h).trans ih
    intro u v; obtain ⟨p⟩ := hconn u v; exact hwalk p
  · have h0 : tailVec G x = -headVec G x := eq_neg_of_add_eq_zero_left
      (norm_eq_zero.mp (sq_eq_zero_iff.mp (by rw [hlam] at hnorm_add; linarith)))
    refine ⟨h0, fun u v huv ↦ ?_⟩
    have he := congrArg (fun z : EuclideanSpace ℂ G.Dart ↦ z ⟨(u, v), huv⟩) h0
    simpa [tailVec_apply, headVec_apply, ← Complex.ofReal_neg] using he

private lemma walk_neg_sign_of_adj_real {V : Type*} {G : SimpleGraph V} {x : V → ℝ}
    (hadj : ∀ u v : V, G.Adj u v → x u = -x v) {u v : V} (p : G.Walk u v) :
    x v = (-1 : ℝ) ^ p.length * x u := by
  induction p with
  | nil => simp
  | cons h _ ih => simp only [Walk.length_cons, pow_succ, mul_assoc]; rw [ih, hadj _ _ h]; ring

private lemma bipartite_neg_deg_eigenvector {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [Nonempty V] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (hd : 1 ≤ d) (hbip : G.IsBipartite) :
    ∃ y : EuclideanSpace ℝ V, y ≠ 0 ∧ ⟪oneVec V, y⟫_ℝ = 0 ∧
      G.adjMatrix ℝ *ᵥ y.ofLp = (-(d : ℝ)) • y.ofLp := by
  classical
  obtain ⟨s, t, hbst⟩ := G.isBipartite_iff_exists_isBipartiteWith.mp hbip
  let sFin : Finset V := Finset.univ.filter (· ∈ s)
  let tFin : Finset V := Finset.univ.filter (· ∈ t)
  have hs_set : (sFin : Set V) = s := by ext v; simp [sFin]
  have ht_set : (tFin : Set V) = t := by ext v; simp [tFin]
  have hbst_fin : G.IsBipartiteWith sFin tFin := by rwa [hs_set, ht_set]
  have hcover : ∀ v : V, v ∈ s ∨ v ∈ t := fun v ↦ by
    have hpos : 0 < G.degree v := by rw [hreg.degree_eq]; omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by rwa [G.card_neighborFinset_eq_degree])
    rcases hbst.mem_of_adj ((G.mem_neighborFinset v w).mp hw) with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact Or.inl h1
    · exact Or.inr h1
  have hcard_eq : #sFin = #tFin := by
    have hsum := SimpleGraph.isBipartiteWith_sum_degrees_eq hbst_fin
    simp only [hreg.degree_eq, Finset.sum_const, smul_eq_mul] at hsum
    exact Nat.eq_of_mul_eq_mul_right hd hsum
  have huniv : sFin ∪ tFin = Finset.univ := by
    ext v
    simp only [Finset.mem_union, sFin, tFin, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    exact hcover v
  have hdisj_fin : Disjoint sFin tFin := by
    rw [← Finset.disjoint_coe, hs_set, ht_set]; exact hbst.disjoint
  let y : EuclideanSpace ℝ V := toLp 2 (fun v ↦ if v ∈ s then (1 : ℝ) else -1)
  have hy_ne : y ≠ 0 := by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    intro h0
    have hv := congrArg (fun z : EuclideanSpace ℝ V ↦ z v₀) h0
    dsimp only [y] at hv
    simp only [PiLp.zero_apply] at hv
    split_ifs at hv <;> norm_num at hv
  have hy_orth : ⟪oneVec V, y⟫_ℝ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, ← huniv,
      Finset.sum_union hdisj_fin]
    have hs_sum : ∑ v ∈ sFin, y.ofLp v * star (oneVec V).ofLp v = (#sFin : ℝ) := by
      have hterm : ∀ v ∈ sFin, y.ofLp v * star (oneVec V).ofLp v = 1 := fun v hv ↦ by
        have hvs : v ∈ s := (Finset.mem_filter.mp hv).2
        simp [y, oneVec, hvs]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
    have ht_sum : ∑ v ∈ tFin, y.ofLp v * star (oneVec V).ofLp v = -(#tFin : ℝ) := by
      have hterm : ∀ v ∈ tFin, y.ofLp v * star (oneVec V).ofLp v = -1 := fun v hv ↦ by
        have hvt : v ∈ t := (Finset.mem_filter.mp hv).2
        have hvns : v ∉ s := hbst.disjoint.notMem_of_mem_right hvt
        simp [y, oneVec, hvns]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_neg_one]
    rw [hs_sum, ht_sum, hcard_eq, add_neg_cancel]
  have hy_eig : G.adjMatrix ℝ *ᵥ y.ofLp = (-(d : ℝ)) • y.ofLp := by
    ext v
    have hmul : (G.adjMatrix ℝ *ᵥ y.ofLp) v = ∑ w ∈ G.neighborFinset v, y w := by
      rw [Matrix.mulVec, dotProduct]
      simp only [adjMatrix_apply, ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
      congr 1; ext w; simp [G.mem_neighborFinset]
    rw [hmul, Pi.smul_apply, smul_eq_mul]
    by_cases hvs : v ∈ s
    · have hterm : ∀ w ∈ G.neighborFinset v, y w = -1 := fun w hw ↦ by
        have hadj : G.Adj v w := (G.mem_neighborFinset v w).mp hw
        rcases hbst.mem_of_adj hadj with ⟨_, hwt⟩ | ⟨hvt, _⟩
        · have hwns : w ∉ s := hbst.disjoint.notMem_of_mem_right hwt
          simp [y, hwns]
        · exact absurd hvs (hbst.disjoint.notMem_of_mem_right hvt)
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, G.card_neighborFinset_eq_degree,
        hreg.degree_eq, nsmul_eq_mul]
      simp [y, hvs]
    · have hvt : v ∈ t := (hcover v).resolve_left hvs
      have hterm : ∀ w ∈ G.neighborFinset v, y w = 1 := fun w hw ↦ by
        have hadj : G.Adj v w := (G.mem_neighborFinset v w).mp hw
        rcases hbst.mem_of_adj hadj with ⟨hws, _⟩ | ⟨_, hws⟩
        · exact absurd hvt (hbst.disjoint.notMem_of_mem_left hws)
        · simp [y, hws]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, G.card_neighborFinset_eq_degree,
        hreg.degree_eq, nsmul_eq_mul]
      simp [y, hvs]
  exact ⟨y, hy_ne, hy_orth, hy_eig⟩

/-- Orthonormal eigenvectors of `G.adjMatrix ℝ` ordered consistently with `G.adjEigenvalues`. -/
noncomputable def adjEigenVec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : Fin (Fintype.card V)) :
    EuclideanSpace ℝ V :=
  (Matrix.isSymmetric_toEuclideanLin_iff.mpr G.isHermitian_adjMatrix_real).eigenvectorBasis
    finrank_euclideanSpace k

theorem adjEigenVec_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : Fin (Fintype.card V)) :
    adjEigenVec G k =
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr G.isHermitian_adjMatrix_real).eigenvectorBasis
        finrank_euclideanSpace k := by rfl

/-- The family `adjEigenVec G` is orthonormal in `EuclideanSpace ℝ V`. -/
lemma orthonormal_adjEigenVec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Orthonormal ℝ (adjEigenVec G) :=
  OrthonormalBasis.orthonormal _

/-- `adjEigenVec G k` is a `G.adjEigenvalues k`-eigenvector of `G.adjMatrix ℝ`. -/
lemma adjMatrix_mulVec_adjEigenVec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : Fin (Fintype.card V)) :
    G.adjMatrix ℝ *ᵥ (adjEigenVec G k).ofLp = G.adjEigenvalues k • (adjEigenVec G k).ofLp := by
  let hSym := Matrix.isSymmetric_toEuclideanLin_iff.mpr G.isHermitian_adjMatrix_real
  have hlam : G.adjEigenvalues k = hSym.eigenvalues finrank_euclideanSpace k := by
    rw [SimpleGraph.adjEigenvalues_def]; rfl
  have hmul := congrArg WithLp.ofLp (hSym.apply_eigenvectorBasis finrank_euclideanSpace k)
  change (Matrix.toLpLin 2 2 (G.adjMatrix ℝ) (adjEigenVec G k)).ofLp =
    ((hSym.eigenvalues finrank_euclideanSpace k : ℝ) • adjEigenVec G k).ofLp at hmul
  simpa only [Matrix.toLpLin_apply, hlam, ofLp_toLp, ofLp_smul] using hmul

private lemma exists_adjEigenvalues_eq_of_eigenvector {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {y : EuclideanSpace ℝ V} {r : ℝ}
    (hy : y ≠ 0) (heig : G.adjMatrix ℝ *ᵥ y.ofLp = r • y.ofLp) :
    ∃ i : Fin (Fintype.card V), G.adjEigenvalues i = r := by
  let hSym := Matrix.isSymmetric_toEuclideanLin_iff.mpr G.isHermitian_adjMatrix_real
  let bA := hSym.eigenvectorBasis finrank_euclideanSpace
  have hne : ∃ i : Fin (Fintype.card V), ⟪bA i, y⟫_ℝ ≠ 0 := by
    by_contra h0
    push Not at h0
    apply hy
    rw [← bA.sum_repr' y]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [h0 i, zero_smul]
  obtain ⟨i, hi⟩ := hne
  refine ⟨i, ?_⟩
  have hlam : G.adjEigenvalues i = hSym.eigenvalues finrank_euclideanSpace i := by
    rw [SimpleGraph.adjEigenvalues_def]; rfl
  have hmul : (Matrix.toEuclideanLin (G.adjMatrix ℝ)) (bA i) = (G.adjEigenvalues i) • bA i := by
    rw [hlam]
    exact hSym.apply_eigenvectorBasis finrank_euclideanSpace i
  have hmul_y : (Matrix.toEuclideanLin (G.adjMatrix ℝ)) y = r • y := by
    change Matrix.toLpLin 2 2 (G.adjMatrix ℝ) y = r • y
    rw [Matrix.toLpLin_apply]
    ext v
    exact congrFun heig v
  have hcalc : G.adjEigenvalues i * ⟪bA i, y⟫_ℝ = r * ⟪bA i, y⟫_ℝ := by
    calc G.adjEigenvalues i * ⟪bA i, y⟫_ℝ
        = ⟪G.adjEigenvalues i • bA i, y⟫_ℝ := by
            rw [inner_smul_left, starRingEnd_apply, star_trivial]
      _ = ⟪(Matrix.toEuclideanLin (G.adjMatrix ℝ)) (bA i), y⟫_ℝ := by rw [hmul]
      _ = ⟪bA i, (Matrix.toEuclideanLin (G.adjMatrix ℝ)) y⟫_ℝ := hSym _ _
      _ = ⟪bA i, r • y⟫_ℝ := by rw [hmul_y]
      _ = r * ⟪bA i, y⟫_ℝ := inner_smul_right _ _ _
  exact mul_right_cancel₀ hi hcalc

/-- For a connected `d`-regular finite graph `G`, the leading adjacency eigenvalue
`G.adjEigenvalues ⟨0, ...⟩` equals `d`. -/
theorem adjEigenvalues_zero_eq_of_connected_isRegularOfDegree {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected)
    {d : ℕ} (hreg : G.IsRegularOfDegree d) :
    G.adjEigenvalues ⟨0, Fintype.card_pos_iff.mpr hconn.nonempty⟩ = (d : ℝ) := by
  have : Nonempty V := hconn.nonempty
  let idx0 : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
  have hle : G.adjEigenvalues idx0 ≤ (d : ℝ) :=
    (adjMatrix_eigenvector_bounds G hconn hreg ((orthonormal_adjEigenVec G).norm_eq_one idx0)
      (adjMatrix_mulVec_adjEigenVec G idx0)).2.1
  obtain ⟨i, hi⟩ := exists_adjEigenvalues_eq_of_eigenvector G
    (oneVec_ne_zero (V := V)) (adjMatrix_mulVec_oneVec G hreg)
  have hge : (d : ℝ) ≤ G.adjEigenvalues idx0 := by
    rw [← hi]
    exact G.adjEigenvalues_antitone (Fin.zero_le i)
  exact le_antisymm hle hge

private lemma deg_add_one_le_card_of_isRegularOfDegree {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d) :
    d + 1 ≤ Fintype.card V := by
  classical
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hsub : insert v₀ (G.neighborFinset v₀) ⊆ Finset.univ := Finset.subset_univ _
  have hnot : v₀ ∉ G.neighborFinset v₀ := fun h ↦
    G.loopless.irrefl v₀ ((G.mem_neighborFinset v₀ v₀).mp h)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hnot, G.card_neighborFinset_eq_degree, hreg.degree_eq,
    Finset.card_univ] at hcard
  omega

/-- Every non-leading adjacency eigenvalue of a connected `d`-regular graph is strictly less than
`d`. -/
lemma adjEigenvalues_succ_lt_deg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (i : Fin (Fintype.card V - 1)) :
    G.adjEigenvalues ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ < (d : ℝ) := by
  have : Nonempty V := hconn.nonempty
  let k₀ : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
  let k : Fin (Fintype.card V) := ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩
  have hk0 := adjMatrix_eigenvector_bounds G hconn hreg ((orthonormal_adjEigenVec G).norm_eq_one k₀)
    (adjMatrix_mulVec_adjEigenVec G k₀)
  have hk := adjMatrix_eigenvector_bounds G hconn hreg ((orthonormal_adjEigenVec G).norm_eq_one k)
    (adjMatrix_mulVec_adjEigenVec G k)
  refine hk.2.1.lt_of_ne fun heq ↦ ?_
  have hconst0 : ∀ u v : V, adjEigenVec G k₀ u = adjEigenVec G k₀ v :=
    hk0.2.2.1 (adjEigenvalues_zero_eq_of_connected_isRegularOfDegree G hconn hreg)
  have hconst : ∀ u v : V, adjEigenVec G k u = adjEigenVec G k v := hk.2.2.1 heq
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hv0 : adjEigenVec G k₀ v₀ ≠ 0 := by
    intro h0
    have hzero : adjEigenVec G k₀ = 0 := by
      ext v; simp [hconst0 v v₀, h0]
    have hn := (orthonormal_adjEigenVec G).norm_eq_one k₀
    rw [hzero, norm_zero] at hn
    norm_num at hn
  have hv : adjEigenVec G k v₀ ≠ 0 := by
    intro h0
    have hzero : adjEigenVec G k = 0 := by
      ext v; simp [hconst v v₀, h0]
    have hn := (orthonormal_adjEigenVec G).norm_eq_one k
    rw [hzero, norm_zero] at hn
    norm_num at hn
  have hne : k₀ ≠ k := Fin.ne_of_val_ne (by simp [k₀, k])
  have horth : ⟪adjEigenVec G k₀, adjEigenVec G k⟫_ℝ = 0 :=
    (orthonormal_adjEigenVec G).inner_eq_zero hne
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at horth
  have hsum : ∑ v : V, (adjEigenVec G k).ofLp v * star (adjEigenVec G k₀).ofLp v =
      (Fintype.card V : ℝ) * (adjEigenVec G k v₀ * adjEigenVec G k₀ v₀) := by
    have hterm : ∀ v : V, (adjEigenVec G k).ofLp v * star (adjEigenVec G k₀).ofLp v =
        adjEigenVec G k v₀ * adjEigenVec G k₀ v₀ := fun v ↦ by
      simp [hconst v v₀, hconst0 v v₀]
    rw [Finset.sum_congr rfl fun v _ ↦ hterm v, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hsum] at horth
  have hcard0 : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rcases mul_eq_zero.mp horth with hc | hprod
  · exact hcard0 hc
  · rcases mul_eq_zero.mp hprod with h1 | h2
    · exact hv h1
    · exact hv0 h2

private lemma isBipartite_and_unique_of_adjEigenvalues_eq_neg_deg {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) {d : ℕ}
    (hreg : G.IsRegularOfDegree d) {k : Fin (Fintype.card V)}
    (hk : G.adjEigenvalues k = -(d : ℝ)) :
    G.IsBipartite ∧ ∀ j : Fin (Fintype.card V), G.adjEigenvalues j = -(d : ℝ) → j = k := by
  have : Nonempty V := hconn.nonempty
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hbk := adjMatrix_eigenvector_bounds G hconn hreg ((orthonormal_adjEigenVec G).norm_eq_one k)
    (adjMatrix_mulVec_adjEigenVec G k)
  have hadj_k : ∀ u v : V, G.Adj u v → adjEigenVec G k u = -adjEigenVec G k v := (hbk.2.2.2 hk).2
  have hkv0 : adjEigenVec G k v₀ ≠ 0 := by
    intro h0
    have hzero : adjEigenVec G k = 0 := by
      ext u
      obtain ⟨p⟩ := hconn v₀ u
      have hu := walk_neg_sign_of_adj_real hadj_k p
      simp [hu, h0]
    have hn := (orthonormal_adjEigenVec G).norm_eq_one k
    rw [hzero, norm_zero] at hn
    norm_num at hn
  have hk_ne : ∀ u : V, adjEigenVec G k u ≠ 0 := fun u ↦ by
    obtain ⟨p⟩ := hconn v₀ u
    rw [walk_neg_sign_of_adj_real hadj_k p]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hkv0
  have hbip : G.IsBipartite := by
    refine ⟨SimpleGraph.Coloring.mk (fun u ↦ if 0 < adjEigenVec G k u then (0 : Fin 2) else 1) ?_⟩
    intro u v huv
    have heq := hadj_k u v huv
    have hu0 := hk_ne u
    have hv0 := hk_ne v
    rcases lt_or_gt_of_ne hu0 with hu_neg | hu_pos
    · have hv_pos : 0 < adjEigenVec G k v := by linarith
      simp [not_lt.mpr hu_neg.le, hv_pos]
    · have hv_neg : adjEigenVec G k v < 0 := by linarith
      simp [hu_pos, not_lt.mpr hv_neg.le]
  refine ⟨hbip, fun j hj ↦ ?_⟩
  by_contra hne
  have hbj := adjMatrix_eigenvector_bounds G hconn hreg ((orthonormal_adjEigenVec G).norm_eq_one j)
    (adjMatrix_mulVec_adjEigenVec G j)
  have hadj_j : ∀ u v : V, G.Adj u v → adjEigenVec G j u = -adjEigenVec G j v := (hbj.2.2.2 hj).2
  have hjv0 : adjEigenVec G j v₀ ≠ 0 := by
    intro h0
    have hzero : adjEigenVec G j = 0 := by
      ext u
      obtain ⟨p⟩ := hconn v₀ u
      have hu := walk_neg_sign_of_adj_real hadj_j p
      simp [hu, h0]
    have hn := (orthonormal_adjEigenVec G).norm_eq_one j
    rw [hzero, norm_zero] at hn
    norm_num at hn
  have hprop : adjEigenVec G j = (adjEigenVec G j v₀ / adjEigenVec G k v₀) • adjEigenVec G k := by
    ext u
    obtain ⟨p⟩ := hconn v₀ u
    have hpk := walk_neg_sign_of_adj_real hadj_k p
    have hpj := walk_neg_sign_of_adj_real hadj_j p
    simp only [PiLp.smul_apply, smul_eq_mul, hpj, hpk]
    field_simp [hkv0]
  have horth : ⟪adjEigenVec G k, adjEigenVec G j⟫_ℝ = 0 :=
    (orthonormal_adjEigenVec G).inner_eq_zero (Ne.symm hne)
  have hkk : ⟪adjEigenVec G k, adjEigenVec G k⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, (orthonormal_adjEigenVec G).norm_eq_one k, one_pow]
  rw [hprop, inner_smul_right, hkk, mul_one] at horth
  exact hjv0 (div_eq_zero_iff.mp horth |>.resolve_right hkv0)

/-- Characterization of when `G.adjEigenvalues ⟨i + 1, _⟩ = -d` in terms of bipartiteness. -/
lemma adjEigenvalues_succ_eq_neg_deg_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (hd : 3 ≤ d) (i : Fin (Fintype.card V - 1)) :
    G.adjEigenvalues ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ = -(d : ℝ) ↔
      G.IsBipartite ∧ i.val + 1 = Fintype.card V - 1 := by
  have : Nonempty V := hconn.nonempty
  have hcard : d + 1 ≤ Fintype.card V := deg_add_one_le_card_of_isRegularOfDegree G hreg
  let ilast : Fin (Fintype.card V) := ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hlast_of_bip : G.IsBipartite → G.adjEigenvalues ilast = -(d : ℝ) := fun hbip ↦ by
    obtain ⟨y, hy0, _, hy_eig⟩ := bipartite_neg_deg_eigenvector G hreg (by omega) hbip
    obtain ⟨j, hj⟩ := exists_adjEigenvalues_eq_of_eigenvector G hy0 hy_eig
    have hle : G.adjEigenvalues ilast ≤ -(d : ℝ) := by
      rw [← hj]
      exact G.adjEigenvalues_antitone (Nat.le_sub_one_of_lt j.isLt)
    have hge : -(d : ℝ) ≤ G.adjEigenvalues ilast :=
      (adjMatrix_eigenvector_bounds G hconn hreg ((orthonormal_adjEigenVec G).norm_eq_one ilast)
        (adjMatrix_mulVec_adjEigenVec G ilast)).1
    exact le_antisymm hle hge
  constructor
  · intro heq
    obtain ⟨hbip, huniq⟩ := isBipartite_and_unique_of_adjEigenvalues_eq_neg_deg G hconn hreg heq
    have hlast := hlast_of_bip hbip
    have hfin := huniq ilast hlast
    exact ⟨hbip, (congrArg Fin.val hfin).symm⟩
  · rintro ⟨hbip, hi⟩
    have heq_fin : (⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ : Fin (Fintype.card V)) = ilast :=
      Fin.ext hi
    rw [heq_fin]
    exact hlast_of_bip hbip

private lemma sum_dart_eq_sum_vertex_fiber {V R : Type*} [Fintype V] [DecidableEq V]
    [AddCommMonoid R] (G : SimpleGraph V) [DecidableRel G.Adj] (f : G.Dart → R) :
    ∑ e : G.Dart, f e = ∑ v : V, ∑ e : G.Dart with v = e.fst, f e := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ (fun e : G.Dart ↦ e.fst) f]
  refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext e
  simp [eq_comm]

private lemma norm_nonBacktrackingMatrix_mulVec_sq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (w : EuclideanSpace ℂ G.Dart) :
    ‖toLp 2 (nonBacktrackingMatrix G ℂ *ᵥ w.ofLp)‖ ^ 2 =
      ((d : ℝ) - 2) * ‖toLp 2 (dartTailMatrix G ℂ *ᵥ w.ofLp)‖ ^ 2 + ‖w‖ ^ 2 := by
  let u : EuclideanSpace ℂ V := toLp 2 (dartTailMatrix G ℂ *ᵥ w.ofLp)
  let s : EuclideanSpace ℂ G.Dart := toLp 2 (dartHeadMatrix G ℂ *ᵥ u.ofLp)
  let r : EuclideanSpace ℂ G.Dart := toLp 2 (dartRevMatrix G ℂ *ᵥ w.ofLp)
  have hB : toLp 2 (nonBacktrackingMatrix G ℂ *ᵥ w.ofLp) = s - r := by
    ext e
    have hST := congrFun (congrArg (· *ᵥ w.ofLp)
      (dartHeadMatrix_mul_dartTailMatrix_sub_dartRevMatrix G ℂ)) e
    rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec] at hST
    simpa [s, u, r] using hST.symm
  let hrev : G.Dart ≃ G.Dart := ⟨Dart.symm, Dart.symm, Dart.symm_symm, Dart.symm_symm⟩
  have hss : ⟪s, s⟫_ℂ = (d : ℂ) * ((‖u‖ ^ 2 : ℝ) : ℂ) := by
    have huu : ((‖u‖ ^ 2 : ℝ) : ℂ) = ⟪u, u⟫_ℂ := by simp [inner_self_eq_norm_sq_to_K]
    rw [huu, EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, dotProduct]
    have h1 : ∑ e : G.Dart, s.ofLp e * star s.ofLp e =
        ∑ e : G.Dart, u.ofLp e.fst * star u.ofLp e.fst := by
      refine Fintype.sum_equiv hrev _ _ fun e ↦ ?_
      simp [s, hrev]
    rw [h1, sum_dart_eq_sum_vertex_fiber G (fun e : G.Dart ↦ u.ofLp e.fst * star u.ofLp e.fst),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hconst : ∑ e : G.Dart with v = e.fst, u.ofLp e.fst * star u.ofLp e.fst =
        ∑ _e : G.Dart with v = _e.fst, u.ofLp v * star u.ofLp v :=
      Finset.sum_congr rfl fun e he ↦ by
        rw [(Finset.mem_filter.mp he).2.symm]
    have hcard : #{e : G.Dart | v = e.fst} = d := by
      have hf := G.dart_fst_fiber_card_eq_degree v
      rw [hreg.degree_eq] at hf
      convert hf using 2
      ext e
      simp [eq_comm]
    rw [hconst, Finset.sum_const, hcard, nsmul_eq_mul]
  have hsr : ⟪s, r⟫_ℂ = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
    have huu : ((‖u‖ ^ 2 : ℝ) : ℂ) = ⟪u, u⟫_ℂ := by simp [inner_self_eq_norm_sq_to_K]
    rw [huu, EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, dotProduct]
    have h1 : ∑ e : G.Dart, r.ofLp e * star s.ofLp e =
        ∑ e : G.Dart, w.ofLp e * star u.ofLp e.fst := by
      refine Fintype.sum_equiv hrev _ _ fun e ↦ ?_
      simp [r, s, hrev]
    rw [h1, sum_dart_eq_sum_vertex_fiber G (fun e : G.Dart ↦ w.ofLp e * star u.ofLp e.fst)]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have h2 : ∑ e : G.Dart with v = e.fst, w.ofLp e * star u.ofLp e.fst =
        (∑ e : G.Dart with v = e.fst, w.ofLp e) * star u.ofLp v := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      rw [(Finset.mem_filter.mp he).2.symm]
    rw [h2]
    congr 1
    simpa [u] using (dartTailMatrix_mulVec_apply G w.ofLp v).symm
  have hrs : ⟪r, s⟫_ℂ = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
    rw [← inner_conj_symm, hsr, Complex.conj_ofReal]
  have hrr : ⟪r, r⟫_ℂ = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
    have hww : ((‖w‖ ^ 2 : ℝ) : ℂ) = ⟪w, w⟫_ℂ := by simp [inner_self_eq_norm_sq_to_K]
    rw [hww, EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, dotProduct]
    refine Fintype.sum_equiv hrev _ _ fun e ↦ ?_
    simp [r, hrev]
  have hnorm : ((‖s - r‖ ^ 2 : ℝ) : ℂ) = ⟪s - r, s - r⟫_ℂ := by
    simp [inner_self_eq_norm_sq_to_K]
  rw [hB]
  apply Complex.ofReal_injective
  rw [hnorm, inner_sub_left, inner_sub_right, inner_sub_right, hss, hsr, hrs, hrr]
  push_cast
  ring

/-- Operator-norm bound `‖B *ᵥ w‖ ≤ (d - 1) * ‖w‖` for `d`-regular `G` with `2 ≤ d`. -/
lemma norm_nonBacktrackingMatrix_mulVec_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (hd : 2 ≤ d) (w : EuclideanSpace ℂ G.Dart) :
    ‖toLp 2 (nonBacktrackingMatrix G ℂ *ᵥ w.ofLp)‖ ≤ ((d : ℝ) - 1) * ‖w‖ := by
  let u : EuclideanSpace ℂ V := toLp 2 (dartTailMatrix G ℂ *ᵥ w.ofLp)
  have hu_le : ‖u‖ ^ 2 ≤ (d : ℝ) * ‖w‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hterm : ∀ v : V, ‖u v‖ ^ 2 ≤
        (d : ℝ) * ∑ e : G.Dart with v = e.fst, ‖w e‖ ^ 2 := fun v ↦ by
      have hu_eq : u v = ∑ e : G.Dart with v = e.fst, w e := by
        simpa [u] using dartTailMatrix_mulVec_apply G w.ofLp v
      have htri : ‖u v‖ ≤ ∑ e : G.Dart with v = e.fst, ‖w e‖ := by
        rw [hu_eq]; exact norm_sum_le _ _
      have hsq : ‖u v‖ ^ 2 ≤ (∑ e : G.Dart with v = e.fst, ‖w e‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ.filter fun e : G.Dart ↦ v = e.fst)
        (fun _ ↦ (1 : ℝ)) (fun e ↦ ‖w e‖)
      have hcard : #{e : G.Dart | v = e.fst} = d := by
        have hf := G.dart_fst_fiber_card_eq_degree v
        rw [hreg.degree_eq] at hf
        convert hf using 2
        ext e
        simp [eq_comm]
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, hcard] at hcs
      exact hsq.trans hcs
    calc ∑ v : V, ‖u v‖ ^ 2
        ≤ ∑ v : V, (d : ℝ) * ∑ e : G.Dart with v = e.fst, ‖w e‖ ^ 2 :=
            Finset.sum_le_sum fun v _ ↦ hterm v
      _ = (d : ℝ) * ∑ v : V, ∑ e : G.Dart with v = e.fst, ‖w e‖ ^ 2 := by
            rw [Finset.mul_sum]
      _ = (d : ℝ) * ∑ e : G.Dart, ‖w e‖ ^ 2 := by
            rw [← sum_dart_eq_sum_vertex_fiber G (fun e : G.Dart ↦ ‖w e‖ ^ 2)]
  have hd2 : (0 : ℝ) ≤ (d : ℝ) - 2 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hd1 : (0 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
    linarith
  have hsq_le : ‖toLp 2 (nonBacktrackingMatrix G ℂ *ᵥ w.ofLp)‖ ^ 2 ≤
      (((d : ℝ) - 1) * ‖w‖) ^ 2 := by
    rw [norm_nonBacktrackingMatrix_mulVec_sq G hreg w]
    have hmul := mul_le_mul_of_nonneg_left hu_le hd2
    nlinarith
  nlinarith [norm_nonneg (toLp 2 (nonBacktrackingMatrix G ℂ *ᵥ w.ofLp)),
    mul_nonneg hd1 (norm_nonneg w)]

end AdjacencyAndLift

end Papers.arxiv_2011_09385
