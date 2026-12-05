module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Chris Florez, Jonathan Higgins, Kyle Huang,
Thomas Michael Keller, and Dawei Shen, "The Adjacency Spectra of Some Families of Minimally
Connected Prime Graphs", arXiv:2011.08938, https://arxiv.org/abs/2011.08938.
Original paper copyright (c) 2020 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical definitions, statements, and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2011_08938.Graphs
public import Papers.arxiv_2011_08938.BridgeEigenvalues

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Multiplicity of `-1` and Clique-Blowup Representation of Reseminant Graphs (`arxiv-2011.08938`)

Formalization of the opening results of Section 4 of Chris Florez, Jonathan Higgins, Kyle Huang,
Thomas Michael Keller, and Dawei Shen, *The Adjacency Spectra of Some Families of Minimally
Connected Prime Graphs* (`arXiv:2011.08938`, https://arxiv.org/abs/2011.08938):

1. **Multiplicity of `-1` for reseminant graphs**: `cycleGraph 5` does not have `-1` as an
   adjacency eigenvalue, while vertex duplication preserves `rank (I + A(G)) = 5`, so every
   reseminant graph `G` has `-1` as an eigenvalue of multiplicity `|V(G)| - 5`.
2. **Blowup representation**: every reseminant graph is isomorphic to a `5`-cycle clique blowup
   `c5Blowup b` with `1 ≤ b i`, and `G ∈ \tilde{\mathcal{R}}` iff `G` is isomorphic to
   `c5Blowup (Function.update (fun _ ↦ 1) i₀ (n + 1))`.

## Main declarations

- **Eigenvalue `-1` for `\mathcal{R}`**: `charpoly_adjMatrix_cycleGraph_five`,
  `notMem_spectrumMultiset_cycleGraph_five_neg_one`,
  `eigenvalueMultiplicity_cycleGraph_five_neg_one`, `rank_one_add_adjMatrix_duplicateVertex`,
  `rank_one_add_adjMatrix_of_isReseminant`, `eigenvalueMultiplicity_neg_one_of_isReseminant`,
  `neg_one_mem_spectrumMultiset_of_isReseminant`.
- **Clique-blowup representation**: `c5BlowupCongr`, `c5BlowupCongr_apply`,
  `isoDuplicateVertexC5Blowup`, `exists_c5Blowup_iso_of_isReseminant`,
  `isSameVertexReseminant_iff_exists_c5Blowup`.

## Source correspondence

- Section 4:
  `notMem_spectrumMultiset_cycleGraph_five_neg_one`,
  `eigenvalueMultiplicity_cycleGraph_five_neg_one`, `rank_one_add_adjMatrix_duplicateVertex`,
  `rank_one_add_adjMatrix_of_isReseminant`, `eigenvalueMultiplicity_neg_one_of_isReseminant`,
  `neg_one_mem_spectrumMultiset_of_isReseminant`.
- Section 4 (`\mathcal{R}` and `\tilde{\mathcal{R}}` as `5`-cycle clique blowups):
  `isoDuplicateVertexC5Blowup`, `exists_c5Blowup_iso_of_isReseminant`,
  `isSameVertexReseminant_iff_exists_c5Blowup`.

## Formalization Notes

None.
-/

public section

open SimpleGraph Matrix
open scoped Matrix Polynomial

namespace Papers.arxiv_2011_08938

/-! ### 1. Multiplicity of Eigenvalue `-1` for Reseminant Graphs -/

section ReseminantNegOne

/-- Over any commutative ring `R`, the monic adjacency characteristic polynomial of `cycleGraph 5`
is `(X - 2) * (X ^ 2 + X - 1) ^ 2`. -/
theorem charpoly_adjMatrix_cycleGraph_five (R : Type*) [CommRing R] :
    ((cycleGraph 5).adjMatrix R).charpoly =
      (Polynomial.X - 2) * (Polynomial.X ^ 2 + Polynomial.X - 1) ^ 2 := by
  let X : R[X] := Polynomial.X
  let A : Matrix (Fin 5) (Fin 5) R :=
    ![![0, 1, 0, 0, 1], ![1, 0, 1, 0, 0], ![0, 1, 0, 1, 0],
      ![0, 0, 1, 0, 1], ![1, 0, 0, 1, 0]]
  have hA : (cycleGraph 5).adjMatrix R = A := by
    refine Matrix.ext fun i j ↦ ?_
    rw [adjMatrix_apply]
    fin_cases i <;> fin_cases j <;> split_ifs with hc <;>
      first | rfl | exact absurd hc (by decide)
  let M : Matrix (Fin 5) (Fin 5) R[X] :=
    ![![X, -1, 0, 0, -1], ![-1, X, -1, 0, 0], ![0, -1, X, -1, 0],
      ![0, 0, -1, X, -1], ![-1, 0, 0, -1, X]]
  have hM : ((cycleGraph 5).adjMatrix R).charmatrix = M := by
    rw [hA]
    refine Matrix.ext fun i j ↦ ?_
    rw [Matrix.charmatrix_apply]
    fin_cases i <;> fin_cases j <;> simp [A, M, X]
  have hd0 : (M.submatrix (0 : Fin 5).succAbove Fin.succ).det = X ^ 4 - 3 * X ^ 2 + 1 := by
    rw [Matrix.det_succ_column_zero, Fin.sum_univ_four]
    simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.isValue, Fin.succAbove,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    simp [M]
    ring
  have hd1 : (M.submatrix (1 : Fin 5).succAbove Fin.succ).det = -X ^ 3 + 2 * X - 1 := by
    rw [Matrix.det_succ_column_zero, Fin.sum_univ_four]
    simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.isValue, Fin.succAbove,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    simp [M]
    ring
  have hd4 : (M.submatrix (4 : Fin 5).succAbove Fin.succ).det = X ^ 3 - 2 * X + 1 := by
    rw [Matrix.det_succ_column_zero, Fin.sum_univ_four]
    simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.isValue, Fin.succAbove,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    simp [M]
    ring
  have hm0 : M 0 0 = X := rfl
  have hm1 : M 1 0 = -1 := rfl
  have hm2 : M 2 0 = 0 := rfl
  have hm3 : M 3 0 = 0 := rfl
  have hm4 : M 4 0 = -1 := rfl
  have hval3 : ((3 : Fin 5) : ℕ) = 3 := rfl
  have hval4 : ((4 : Fin 5) : ℕ) = 4 := rfl
  rw [Matrix.charpoly, hM, Matrix.det_succ_column_zero, Fin.sum_univ_five,
    hm0, hm1, hm2, hm3, hm4, hd0, hd1, hd4]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, hval3, hval4, pow_zero, pow_one,
    one_mul, zero_mul, mul_zero, add_zero]
  ring

/-- `-1` is not an adjacency eigenvalue of `cycleGraph 5`. -/
theorem notMem_spectrumMultiset_cycleGraph_five_neg_one :
    (-1 : ℝ) ∉ (cycleGraph 5).spectrumMultiset := by
  rw [mem_spectrumMultiset_iff_eval_charpoly_eq_zero, charpoly_adjMatrix_cycleGraph_five ℝ]
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one]
  norm_num

/-- The adjacency eigenvalue multiplicity of `-1` in `cycleGraph 5` is `0`. -/
theorem eigenvalueMultiplicity_cycleGraph_five_neg_one :
    (cycleGraph 5).eigenvalueMultiplicity (-1) = 0 := by
  rw [eigenvalueMultiplicity_def]
  exact Multiset.count_eq_zero.mpr notMem_spectrumMultiset_cycleGraph_five_neg_one

/-- Vertex duplication leaves `rank (I + A(G))` over `ℝ` invariant, because the new row/column is
identical to that of the duplicated vertex `v₀`. -/
theorem rank_one_add_adjMatrix_duplicateVertex {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v₀ : V) :
    ((1 : Matrix (Option V) (Option V) ℝ) + (duplicateVertex G v₀).adjMatrix ℝ).rank =
      ((1 : Matrix V V ℝ) + G.adjMatrix ℝ).rank := by
  classical
  let M : Matrix V V ℝ := (1 : Matrix V V ℝ) + G.adjMatrix ℝ
  let M' : Matrix (Option V) (Option V) ℝ :=
    (1 : Matrix (Option V) (Option V) ℝ) + (duplicateVertex G v₀).adjMatrix ℝ
  have hcol_none : M'.col .none = M'.col (.some v₀) := by
    ext x
    rcases x with _ | w
    · simp [M', adjMatrix_apply]
    · by_cases hw : w = v₀
      · subst hw
        simp [M', adjMatrix_apply]
      · simp [M', adjMatrix_apply, hw, adj_comm]
  have hrange : Set.range M'.col = Set.range (fun v : V ↦ M'.col (.some v)) := by
    ext y
    simp only [Set.mem_range]
    refine ⟨?_, fun ⟨v, hv⟩ ↦ ⟨.some v, hv⟩⟩
    rintro ⟨_ | v, rfl⟩
    · exact ⟨v₀, hcol_none.symm⟩
    · exact ⟨v, rfl⟩
  let L : (V → ℝ) →ₗ[ℝ] (Option V → ℝ) :=
    { toFun := fun u x ↦ Option.elim x (u v₀) u
      map_add' := fun u₁ u₂ ↦ by ext (_ | w) <;> rfl
      map_smul' := fun c u ↦ by ext (_ | w) <;> rfl }
  have hL_inj : Function.Injective L := by
    intro u₁ u₂ h
    ext w
    exact congrFun h (.some w)
  have hL_col (v : V) : L (M.col v) = M'.col (.some v) := by
    ext x
    rcases x with _ | w
    · by_cases hv : v = v₀
      · subst hv
        simp [L, M, M', adjMatrix_apply]
      · simp [L, M, M', adjMatrix_apply, hv, Ne.symm hv]
    · simp [L, M, M', Matrix.one_apply, adjMatrix_apply]
  have hM_symm : Mᵀ = M := by
    ext i j
    simp [M, Matrix.one_apply, eq_comm, adj_comm]
  have hM'_symm : M'ᵀ = M' := by
    ext i j
    simp [M', Matrix.one_apply, eq_comm, adj_comm]
  have hspan :
      Submodule.span ℝ (Set.range M'.col) = (Submodule.span ℝ (Set.range M.col)).map L := by
    rw [hrange, Submodule.map_span, ← Set.range_comp]
    congr 1
    ext y
    simp [Function.comp_apply, hL_col]
  rw [← Matrix.rank_transpose M', hM'_symm, Matrix.rank_eq_finrank_span_cols, hspan,
    (Submodule.equivMapOfInjective L hL_inj (Submodule.span ℝ (Set.range M.col))).symm.finrank_eq,
    ← Matrix.rank_eq_finrank_span_cols, ← hM_symm, Matrix.rank_transpose M]

private theorem rank_one_add_adjMatrix_reseminantSeq :
    ∀ {k : ℕ} (s : ReseminantSeq k),
      ((1 : Matrix (Fin (k + 5)) (Fin (k + 5)) ℝ) + s.graph.adjMatrix ℝ).rank = 5
  | 0, .base => by
      have h0 : (ReseminantSeq.base.graph).eigenvalueMultiplicity (-1) = 0 := by
        have hiso : ReseminantSeq.base.graph ≃g cycleGraph 5 :=
          { toEquiv := Equiv.refl (Fin 5)
            map_rel_iff' := Iff.rfl }
        rw [Iso.eigenvalueMultiplicity_eq hiso (-1), eigenvalueMultiplicity_cycleGraph_five_neg_one]
      have hmult := eigenvalueMultiplicity_eq_card_sub_rank ReseminantSeq.base.graph (-1)
      rw [h0, Fintype.card_fin] at hmult
      have hneg :
          ((-1 : ℝ) • (1 : Matrix (Fin (0 + 5)) (Fin (0 + 5)) ℝ) -
              ReseminantSeq.base.graph.adjMatrix ℝ).rank =
            ((1 : Matrix (Fin (0 + 5)) (Fin (0 + 5)) ℝ) +
              ReseminantSeq.base.graph.adjMatrix ℝ).rank := by
        rw [show (-1 : ℝ) • (1 : Matrix (Fin (0 + 5)) (Fin (0 + 5)) ℝ) -
            ReseminantSeq.base.graph.adjMatrix ℝ =
            -((1 : Matrix (Fin (0 + 5)) (Fin (0 + 5)) ℝ) +
              ReseminantSeq.base.graph.adjMatrix ℝ) by
          ext i j; simp; ring]
        exact Matrix.rank_neg _
      have hle :
          ((1 : Matrix (Fin (0 + 5)) (Fin (0 + 5)) ℝ) +
            ReseminantSeq.base.graph.adjMatrix ℝ).rank ≤ 5 := by
        simpa using
          ((1 : Matrix (Fin (0 + 5)) (Fin (0 + 5)) ℝ) +
            ReseminantSeq.base.graph.adjMatrix ℝ).rank_le_card_width
      rw [hneg] at hmult
      omega
  | k + 1, .dup s v => by
      let e := duplicateVertexFinIso s.graph v
      have hsub :
          ((1 : Matrix (Fin (k + 1 + 5)) (Fin (k + 1 + 5)) ℝ) +
              (duplicateVertexFin s.graph v).adjMatrix ℝ).submatrix e.symm.toEquiv e.symm.toEquiv =
            (1 : Matrix (Option (Fin (k + 5))) (Option (Fin (k + 5))) ℝ) +
              (duplicateVertex s.graph v).adjMatrix ℝ := by
        ext x y
        simp [Matrix.one_apply, adjMatrix_apply, e.symm.map_adj_iff]
      change ((1 : Matrix (Fin (k + 1 + 5)) (Fin (k + 1 + 5)) ℝ) +
        (duplicateVertexFin s.graph v).adjMatrix ℝ).rank = 5
      rw [← Matrix.rank_submatrix _ e.symm.toEquiv e.symm.toEquiv, hsub,
        rank_one_add_adjMatrix_duplicateVertex, rank_one_add_adjMatrix_reseminantSeq s]

/-- Every finite reseminant graph `G` satisfies `rank (I + A(G)) = 5` over `ℝ`. -/
theorem rank_one_add_adjMatrix_of_isReseminant {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsReseminant G) :
    ((1 : Matrix V V ℝ) + G.adjMatrix ℝ).rank = 5 := by
  obtain ⟨k, s, ⟨e⟩⟩ := hG
  have hsub :
      ((1 : Matrix V V ℝ) + G.adjMatrix ℝ).submatrix e.symm.toEquiv e.symm.toEquiv =
        (1 : Matrix (Fin (k + 5)) (Fin (k + 5)) ℝ) + s.graph.adjMatrix ℝ := by
    ext x y
    simp [Matrix.one_apply, adjMatrix_apply, e.symm.map_adj_iff]
  rw [← Matrix.rank_submatrix _ e.symm.toEquiv e.symm.toEquiv, hsub,
    rank_one_add_adjMatrix_reseminantSeq s]

/-- Every finite reseminant graph `G` has `-1` as an adjacency eigenvalue of multiplicity
`Fintype.card V - 5`. -/
theorem eigenvalueMultiplicity_neg_one_of_isReseminant {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsReseminant G) :
    G.eigenvalueMultiplicity (-1) = Fintype.card V - 5 := by
  rw [eigenvalueMultiplicity_eq_card_sub_rank G (-1)]
  have hneg :
      ((-1 : ℝ) • (1 : Matrix V V ℝ) - G.adjMatrix ℝ).rank =
        ((1 : Matrix V V ℝ) + G.adjMatrix ℝ).rank := by
    rw [show (-1 : ℝ) • (1 : Matrix V V ℝ) - G.adjMatrix ℝ =
      -((1 : Matrix V V ℝ) + G.adjMatrix ℝ) by
      ext i j; simp; ring]
    exact Matrix.rank_neg _
  rw [hneg, rank_one_add_adjMatrix_of_isReseminant hG]

/-- Every finite reseminant graph `G` with strictly more than `5` vertices has `-1` in its
adjacency spectrum multiset. -/
theorem neg_one_mem_spectrumMultiset_of_isReseminant {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsReseminant G) (hcard : 5 < Fintype.card V) :
    (-1 : ℝ) ∈ G.spectrumMultiset := by
  rw [← Multiset.count_pos, ← eigenvalueMultiplicity_def,
    eigenvalueMultiplicity_neg_one_of_isReseminant hG]
  omega

end ReseminantNegOne

/-! ### 2. `5`-Cycle Clique Blowup Representation -/

section BlowupRepresentation

/-- Graph isomorphism between `c5Blowup b₁` and `c5Blowup b₂` induced by pointwise equal fiber
sizes `∀ i, b₁ i = b₂ i`. -/
@[expose] def c5BlowupCongr {b₁ b₂ : Fin 5 → ℕ} (h : ∀ i, b₁ i = b₂ i) :
    c5Blowup b₁ ≃g c5Blowup b₂ where
  toEquiv :=
    { toFun := fun ⟨i, j⟩ ↦ ⟨i, j.cast (h i)⟩
      invFun := fun ⟨i, j⟩ ↦ ⟨i, j.cast (h i).symm⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  map_rel_iff' {x y} := by
    rcases x with ⟨i₁, j₁⟩
    rcases y with ⟨i₂, j₂⟩
    simp only [Equiv.coe_fn_mk, c5Blowup_adj, ne_eq, Sigma.mk.injEq]
    constructor
    · rintro ⟨hne, h1 | h2⟩
      · refine ⟨fun heq ↦ hne ?_, Or.inl h1⟩
        rcases heq with ⟨rfl, hj⟩
        have hjeq : j₁ = j₂ := eq_of_heq hj
        subst hjeq
        exact ⟨rfl, HEq.rfl⟩
      · refine ⟨fun heq ↦ hne ?_, Or.inr h2⟩
        rcases heq with ⟨rfl, hj⟩
        have hjeq : j₁ = j₂ := eq_of_heq hj
        subst hjeq
        exact ⟨rfl, HEq.rfl⟩
    · rintro ⟨hne, h1 | h2⟩
      · refine ⟨fun heq ↦ hne ?_, Or.inl h1⟩
        rcases heq with ⟨rfl, hj⟩
        have hjeq : j₁ = j₂ := Fin.ext (by simpa using congrArg Fin.val (eq_of_heq hj))
        subst hjeq
        exact ⟨rfl, HEq.rfl⟩
      · refine ⟨fun heq ↦ hne ?_, Or.inr h2⟩
        rcases heq with ⟨rfl, hj⟩
        have hjeq : j₁ = j₂ := Fin.ext (by simpa using congrArg Fin.val (eq_of_heq hj))
        subst hjeq
        exact ⟨rfl, HEq.rfl⟩

/-- Action of `c5BlowupCongr` on vertices. -/
theorem c5BlowupCongr_apply {b₁ b₂ : Fin 5 → ℕ} (h : ∀ i, b₁ i = b₂ i)
    (x : Σ i : Fin 5, Fin (b₁ i)) :
    c5BlowupCongr h x = ⟨x.1, x.2.cast (h x.1)⟩ :=
  rfl

private def dupBlowupEquiv (b : Fin 5 → ℕ) (u : Σ i : Fin 5, Fin (b i)) :
    Option (Σ i : Fin 5, Fin (b i)) ≃ Σ i : Fin 5, Fin (Function.update b u.1 (b u.1 + 1) i) where
  toFun
    | .none => ⟨u.1, ⟨b u.1, by rw [Function.update_self]; exact Nat.lt_succ_self _⟩⟩
    | .some ⟨i, j⟩ =>
        if h : i = u.1 then
          ⟨u.1, ⟨j.1, by subst h; rw [Function.update_self]; exact Nat.lt_succ_of_lt j.isLt⟩⟩
        else ⟨i, ⟨j.1, by rw [Function.update_of_ne h]; exact j.isLt⟩⟩
  invFun := fun ⟨i, j⟩ ↦
    if h : i = u.1 then
      if hj : j.1 < b u.1 then .some ⟨u.1, ⟨j.1, hj⟩⟩ else .none
    else .some ⟨i, ⟨j.1, by simpa [h] using j.isLt⟩⟩
  left_inv x := by
    rcases x with _ | ⟨i, j⟩
    · simp
    · by_cases h : i = u.1
      · subst h
        dsimp only
        rw [dite_eq_left rfl, dite_eq_left rfl, dite_eq_left j.isLt]
      · dsimp only
        rw [dite_eq_right h, dite_eq_right h]
  right_inv x := by
    rcases x with ⟨i, j⟩
    by_cases h : i = u.1
    · subst h
      have hjle : j.1 ≤ b u.1 := by have hj := j.isLt; simp at hj; omega
      by_cases hj : j.1 < b u.1
      · dsimp only
        rw [dite_eq_left rfl, dite_eq_left hj]
        dsimp only
        rw [dite_eq_left rfl]
      · have hjeq : j.1 = b u.1 := by omega
        dsimp only
        rw [dite_eq_left rfl, dite_eq_right hj]
        exact Sigma.ext rfl (heq_of_eq (Fin.ext hjeq.symm))
    · dsimp only
      rw [dite_eq_right h]
      dsimp only
      rw [dite_eq_right h]

private lemma dupBlowupEquiv_none_fst (b : Fin 5 → ℕ) (u : Σ i : Fin 5, Fin (b i)) :
    (dupBlowupEquiv b u .none).1 = u.1 :=
  rfl

private lemma dupBlowupEquiv_some_fst (b : Fin 5 → ℕ) (u x : Σ i : Fin 5, Fin (b i)) :
    (dupBlowupEquiv b u (.some x)).1 = x.1 := by
  rcases x with ⟨i, j⟩
  by_cases h : i = u.1
  · subst h
    dsimp [dupBlowupEquiv]
    rw [dite_eq_left rfl]
  · dsimp [dupBlowupEquiv]
    rw [dite_eq_right h]

private lemma dupBlowupEquiv_some_snd (b : Fin 5 → ℕ) (u x : Σ i : Fin 5, Fin (b i)) :
    (dupBlowupEquiv b u (.some x)).2.1 = x.2.1 := by
  rcases x with ⟨i, j⟩
  by_cases h : i = u.1
  · subst h
    dsimp [dupBlowupEquiv]
    rw [dite_eq_left rfl]
  · dsimp [dupBlowupEquiv]
    rw [dite_eq_right h]

/-- Duplicating a vertex `u` in fiber `u.1` of `c5Blowup b` produces a graph canonically isomorphic
to `c5Blowup (Function.update b u.1 (b u.1 + 1))`. -/
def isoDuplicateVertexC5Blowup (b : Fin 5 → ℕ) (u : Σ i : Fin 5, Fin (b i)) :
    duplicateVertex (c5Blowup b) u ≃g c5Blowup (Function.update b u.1 (b u.1 + 1)) where
  toEquiv := dupBlowupEquiv b u
  map_rel_iff' {x y} := by
    have hnone_some (z : Σ i : Fin 5, Fin (b i)) :
        (c5Blowup (Function.update b u.1 (b u.1 + 1))).Adj
            (dupBlowupEquiv b u .none) (dupBlowupEquiv b u (.some z)) ↔
          (duplicateVertex (c5Blowup b) u).Adj .none (.some z) := by
      rw [c5Blowup_adj, dupBlowupEquiv_none_fst, dupBlowupEquiv_some_fst,
        (dupBlowupEquiv b u).injective.ne_iff]
      simp only [ne_eq, duplicateVertex_adj_none_some]
      by_cases hzu : z = u
      · subst hzu
        simp
      · simp [hzu, Ne.symm hzu]
    rcases x with _ | x <;> rcases y with _ | y
    · simp
    · exact hnone_some y
    · rw [(c5Blowup _).adj_comm, (duplicateVertex _ _).adj_comm]
      exact hnone_some x
    · rw [c5Blowup_adj, dupBlowupEquiv_some_fst, dupBlowupEquiv_some_fst,
        (dupBlowupEquiv b u).injective.ne_iff]
      simp [duplicateVertex_adj_some_some]

private lemma isoDuplicateVertexC5Blowup_apply_some (b : Fin 5 → ℕ)
    (u x : Σ i : Fin 5, Fin (b i)) :
    isoDuplicateVertexC5Blowup b u (.some x) = dupBlowupEquiv b u (.some x) :=
  rfl

private theorem exists_c5Blowup_iso_reseminantSeq :
    ∀ {k : ℕ} (s : ReseminantSeq k),
      ∃ b : Fin 5 → ℕ, (∀ i, 1 ≤ b i) ∧ Nonempty (s.graph ≃g c5Blowup b)
  | 0, .base => ⟨fun _ ↦ 1, fun _ ↦ le_rfl, ⟨c5BlowupOnesIsoCycleGraphFive.symm⟩⟩
  | _ + 1, .dup s v => by
      obtain ⟨b, hb, ⟨e⟩⟩ := exists_c5Blowup_iso_reseminantSeq s
      refine ⟨Function.update b (e v).1 (b (e v).1 + 1), fun i ↦ ?_, ?_⟩
      · by_cases hi : i = (e v).1
        · subst hi; simp
        · simp [hi, hb i]
      · exact ⟨(duplicateVertexFinIso s.graph v).trans
          ((isoDuplicateVertex e v).trans (isoDuplicateVertexC5Blowup b (e v)))⟩

/-- Every reseminant graph is isomorphic to `c5Blowup b` for some positive fiber-size vector
`b : Fin 5 → ℕ` (`1 ≤ b i`). -/
theorem exists_c5Blowup_iso_of_isReseminant {V : Type*} {G : SimpleGraph V} (hG : IsReseminant G) :
    ∃ b : Fin 5 → ℕ, (∀ i, 1 ≤ b i) ∧ Nonempty (G ≃g c5Blowup b) := by
  obtain ⟨_, s, ⟨e₁⟩⟩ := hG
  obtain ⟨b, hb, ⟨e₂⟩⟩ := exists_c5Blowup_iso_reseminantSeq s
  exact ⟨b, hb, ⟨e₁.trans e₂⟩⟩

private def sameVertexBaseIso (v₀ : Fin 5) :
    (sameVertexSeq v₀ 0).graph ≃g cycleGraph 5 where
  toEquiv := Equiv.refl (Fin 5)
  map_rel_iff' := Iff.rfl

private def sameVertexSuccIso (v₀ : Fin 5) (n : ℕ) :
    (sameVertexSeq v₀ (n + 1)).graph ≃g
      duplicateVertexFin (sameVertexSeq v₀ n).graph ⟨v₀.1, by omega⟩ where
  toEquiv := Equiv.refl (Fin (n + 1 + 5))
  map_rel_iff' := Iff.rfl

private def sameVertexSeqBlowupIso (v₀ : Fin 5) :
    ∀ (n : ℕ),
      { e : (sameVertexSeq v₀ n).graph ≃g
          c5Blowup (Function.update (fun _ ↦ 1) v₀ (n + 1)) //
        e ⟨v₀.1, by omega⟩ = ⟨v₀, ⟨0, by simp⟩⟩ }
  | 0 => by
      have hupd : ∀ i : Fin 5, (1 : ℕ) = Function.update (fun _ ↦ 1) v₀ (0 + 1) i := by
        intro i; by_cases hi : i = v₀ <;> simp [hi]
      refine ⟨(sameVertexBaseIso v₀).trans
        (c5BlowupOnesIsoCycleGraphFive.symm.trans (c5BlowupCongr hupd)), ?_⟩
      exact Sigma.ext (Fin.ext rfl) (heq_of_eq (Fin.ext rfl))
  | n + 1 => by
      obtain ⟨e, he₀⟩ := sameVertexSeqBlowupIso v₀ n
      let b : Fin 5 → ℕ := Function.update (fun _ ↦ 1) v₀ (n + 1)
      have he_fst : (e ⟨v₀.1, by omega⟩).1 = v₀ := congrArg Sigma.fst he₀
      have hupd : ∀ i : Fin 5,
          Function.update b (e ⟨v₀.1, by omega⟩).1 (b (e ⟨v₀.1, by omega⟩).1 + 1) i =
            Function.update (fun _ ↦ 1) v₀ (n + 2) i := by
        rw [he_fst]
        intro i
        by_cases hi : i = v₀
        · subst hi; simp [b]
        · simp [b, hi]
      have hlt : v₀.1 < n + 5 := by omega
      let step := (sameVertexSuccIso v₀ n).trans
        ((duplicateVertexFinIso (sameVertexSeq v₀ n).graph ⟨v₀.1, hlt⟩).trans
          ((isoDuplicateVertex e ⟨v₀.1, hlt⟩).trans
            (isoDuplicateVertexC5Blowup b (e ⟨v₀.1, hlt⟩))))
      let e' := step.trans (c5BlowupCongr hupd)
      refine ⟨e', ?_⟩
      have hfin : (⟨v₀.1, by omega⟩ : Fin (n + 1 + 5)) = (⟨v₀.1, hlt⟩ : Fin (n + 5)).castSucc :=
        Fin.ext rfl
      have hdup :
          (isoDuplicateVertex e ⟨v₀.1, hlt⟩)
              ((duplicateVertexFinIso (sameVertexSeq v₀ n).graph ⟨v₀.1, hlt⟩)
                (⟨v₀.1, hlt⟩ : Fin (n + 5)).castSucc) =
            .some (e ⟨v₀.1, hlt⟩) := by
        rw [duplicateVertexFinIso_apply, finSuccEquivLast_castSucc, isoDuplicateVertex_apply_some]
      have hstep :
          step (⟨v₀.1, hlt⟩ : Fin (n + 5)).castSucc =
            ⟨(e ⟨v₀.1, hlt⟩).1, ⟨0, by rw [he_fst]; simp [b]⟩⟩ := by
        dsimp only [step]
        change (isoDuplicateVertexC5Blowup b (e ⟨v₀.1, hlt⟩))
            ((isoDuplicateVertex e ⟨v₀.1, hlt⟩)
              ((duplicateVertexFinIso (sameVertexSeq v₀ n).graph ⟨v₀.1, hlt⟩)
                (⟨v₀.1, hlt⟩ : Fin (n + 5)).castSucc)) = _
        rw [hdup, isoDuplicateVertexC5Blowup_apply_some]
        apply Sigma.ext
        · exact dupBlowupEquiv_some_fst b (e ⟨v₀.1, hlt⟩) (e ⟨v₀.1, hlt⟩)
        · refine (Fin.heq_ext_iff (by rw [dupBlowupEquiv_some_fst])).mpr ?_
          rw [dupBlowupEquiv_some_snd]
          exact congrArg (fun z : Σ i : Fin 5, Fin (b i) ↦ z.2.1) he₀
      rw [hfin]
      dsimp only [e']
      rw [RelIso.trans_apply, hstep, c5BlowupCongr_apply]
      apply Sigma.ext he_fst
      exact (Fin.heq_ext_iff (congrArg (Function.update (fun _ ↦ 1) v₀ (n + 2)) he_fst)).mpr rfl

/-- A graph `G` belongs to `\tilde{\mathcal{R}}` if and only if it is isomorphic to
`c5Blowup (Function.update (fun _ ↦ 1) i₀ (n + 1))` for some `n : ℕ` and `i₀ : Fin 5`. -/
theorem isSameVertexReseminant_iff_exists_c5Blowup {V : Type*} {G : SimpleGraph V} :
    IsSameVertexReseminant G ↔
      ∃ (n : ℕ) (i₀ : Fin 5),
        Nonempty (G ≃g c5Blowup (Function.update (fun _ ↦ 1) i₀ (n + 1))) := by
  constructor
  · rintro ⟨n, v₀, ⟨e⟩⟩
    exact ⟨n, v₀, ⟨e.trans (sameVertexSeqBlowupIso v₀ n).1⟩⟩
  · rintro ⟨n, i₀, ⟨e⟩⟩
    exact ⟨n, i₀, ⟨e.trans (sameVertexSeqBlowupIso i₀ n).1.symm⟩⟩

end BlowupRepresentation

end Papers.arxiv_2011_08938
