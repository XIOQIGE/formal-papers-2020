module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Jia, B. M. Shali, H. J. van Waarde, M.
   K. Camlibel, H. L. Trentelman, "Scalable controllability analysis of structured networks",
   arXiv:2012.09087 (v1), https://arxiv.org/abs/2012.09087v1. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_09087.PatternMatrix

/-!
# Color-Change Closure, Derived Sets, and Graph-Theoretic Pattern Tests

This module formalizes the color-change procedure and derived sets for pattern matrices,
including both a computable polymorphic row-forcing closure (`rowColorStep`, `rowDerivedSetFrom`,
`rowDerivedSet`) and the directed graph $G(\mathcal{M}) = (V, E_\ast, E_?)$ on
$\{1, \ldots, \max(p, q)\}$ (`starEdges`, `qmarkEdges`, `patternEdges`, `colorStep`,
`derivedSetFrom`, `derivedSet`) for "Scalable controllability analysis of structured networks"
(J. Jia, B. M. Shali, H. J. van Waarde, M. K. Camlibel, and H. L. Trentelman,
`arXiv:2012.09087v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2012_09087.ColumnForces`, `Papers.arxiv_2012_09087.rowColorStep`,
  `Papers.arxiv_2012_09087.rowDerivedSetFrom`, `Papers.arxiv_2012_09087.rowDerivedSet`:
  computable polymorphic row-forcing closure and derived-set operators with lattice,
  equivariance (`rowDerivedSet_submatrix`), and row-deletion (`mem_rowDerivedSetFrom_singleton_iff`)
  properties.
* `Papers.arxiv_2012_09087.vecMul_eq_zero_at_of_columnForces`,
  `Papers.arxiv_2012_09087.exists_mem_patternClass_vecMul_indicator_eq_zero`: general-field left
  kernel invariance and real stalled-set realization.
* `Papers.arxiv_2012_09087.hasFullRowRank_iff_rowDerivedSet_eq_univ`,
  `Papers.arxiv_2012_09087.hasFullRowRank_iff_complex`,
  `Papers.arxiv_2012_09087.isPatternIndependent_iff_mem_rowDerivedSet`: polymorphic
  characterizations of full row rank (over $\mathbb{R}$ and $\mathbb{C}$) and pattern vector
  independence.
* `Papers.arxiv_2012_09087.starEdges`, `Papers.arxiv_2012_09087.qmarkEdges`,
  `Papers.arxiv_2012_09087.patternEdges`,
  `Papers.arxiv_2012_09087.HasUniqueWhiteOutNeighbor`,
  `Papers.arxiv_2012_09087.colorStep`, `Papers.arxiv_2012_09087.derivedSetFrom`,
  `Papers.arxiv_2012_09087.derivedSet`: computable graph $G(\mathcal{M})$ and color-change
  procedure on `Fin (max p q)`.
* `Papers.arxiv_2012_09087.blackDiagMatrix`,
  `Papers.arxiv_2012_09087.vecMul_fromCols_blackDiagMatrix_iff`: black-vertex diagonal forcing
  invariance.
* `Papers.arxiv_2012_09087.hasFullRowRank_iff_derivedSet`,
  `Papers.arxiv_2012_09087.stackFinRows`,
  `Papers.arxiv_2012_09087.isPatternIndependent_iff_mem_derivedSet`: graph-theoretic criteria
  for full row rank and pattern vector independence.

## Source correspondence

* Section VI (, lines 1069–1087): `starEdges`, `qmarkEdges`,
  `patternEdges`, `HasUniqueWhiteOutNeighbor`, `colorStep`, `derivedSetFrom`, `derivedSet`,
  `hasFullRowRank_iff_derivedSet` (citing `[Jia2020, Theorem 10]`), and
  `isPatternIndependent_iff_mem_derivedSet` (Lemma 21, ).
* Section VI, Remark 23 (, lines 1100–1119):
  `rowDerivedSetFrom_union_rowDerivedSet`, `derivedSetFrom_union_derivedSet`,
  `mem_rowDerivedSetFrom_singleton_iff`.
* Appendix C (Lemma 25, , and Proof of Lemma 21, `proofs.tex` lines 192–249):
  `blackDiagMatrix`, `vecMul_fromCols_blackDiagMatrix_iff`,
  `exists_mem_patternClass_vecMul_indicator_eq_zero`, and `isPatternIndependent_iff_mem_derivedSet`.

## Formalization Notes

None in the scope of this module.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2012_09087

/-! ### 1. Computable polymorphic row color-change closure -/

/-- Column `i` forces row `j` relative to the black row set `S` when `𝓜 j i = .star`, `j ∉ S`,
and every other nonzero entry in column `i` lies in `S`. -/
def ColumnForces {p q : Type*} (𝓜 : PatternMatrix p q) (S : Finset p) (i : q) (j : p) :
    Prop :=
  𝓜 j i = .star ∧ j ∉ S ∧ ∀ j' : p, 𝓜 j' i ≠ 0 → j' ∉ S → j' = j

/-- Definitional unfolding of `ColumnForces`. -/
lemma columnForces_def {p q : Type*} (𝓜 : PatternMatrix p q) (S : Finset p) (i : q) (j : p) :
    ColumnForces 𝓜 S i j =
      (𝓜 j i = .star ∧ j ∉ S ∧ ∀ j' : p, 𝓜 j' i ≠ 0 → j' ∉ S → j' = j) := rfl

/-- Computable decidability of `ColumnForces` for finite row index types. -/
instance instDecidableColumnForces {p q : Type*} [Fintype p] [DecidableEq p]
    (𝓜 : PatternMatrix p q) (S : Finset p) (i : q) (j : p) :
    Decidable (ColumnForces 𝓜 S i j) :=
  inferInstanceAs
    (Decidable (𝓜 j i = .star ∧ j ∉ S ∧ ∀ j' : p, 𝓜 j' i ≠ 0 → j' ∉ S → j' = j))

/-- One step of the polymorphic row color-change rule on `𝓜`: adjoin to `S` every row forced by
some column of `𝓜`. -/
def rowColorStep {p q : Type*} [Fintype p] [DecidableEq p] [Fintype q]
    (𝓜 : PatternMatrix p q) (S : Finset p) : Finset p :=
  S ∪ Finset.univ.filter (fun j ↦ ∃ i : q, ColumnForces 𝓜 S i j)

/-- Definitional unfolding of `rowColorStep`. -/
lemma rowColorStep_def {p q : Type*} [Fintype p] [DecidableEq p] [Fintype q]
    (𝓜 : PatternMatrix p q) (S : Finset p) :
    rowColorStep 𝓜 S = S ∪ Finset.univ.filter (fun j ↦ ∃ i : q, ColumnForces 𝓜 S i j) := rfl

/-- Membership characterization for one step of `rowColorStep`. -/
lemma mem_rowColorStep_iff {p q : Type*} [Fintype p] [DecidableEq p] [Fintype q]
    (𝓜 : PatternMatrix p q) (S : Finset p) (j : p) :
    j ∈ rowColorStep 𝓜 S ↔ j ∈ S ∨ ∃ i : q, ColumnForces 𝓜 S i j := by
  simp [rowColorStep]

/-- The row-derived set of `𝓜` starting from initial black row set `S₀`, computed by iterating
`rowColorStep 𝓜` `Fintype.card p` times. -/
def rowDerivedSetFrom {p q : Type*} [Fintype p] [DecidableEq p] [Fintype q]
    (𝓜 : PatternMatrix p q) (S₀ : Finset p) : Finset p :=
  (rowColorStep 𝓜)^[Fintype.card p] S₀

/-- Definitional unfolding of `rowDerivedSetFrom`. -/
lemma rowDerivedSetFrom_def {p q : Type*} [Fintype p] [DecidableEq p] [Fintype q]
    (𝓜 : PatternMatrix p q) (S₀ : Finset p) :
    rowDerivedSetFrom 𝓜 S₀ = (rowColorStep 𝓜)^[Fintype.card p] S₀ := rfl

/-- The row-derived set of `𝓜` starting from the empty black row set. -/
def rowDerivedSet {p q : Type*} [Fintype p] [DecidableEq p] [Fintype q]
    (𝓜 : PatternMatrix p q) : Finset p :=
  rowDerivedSetFrom 𝓜 ∅

/-- Definitional unfolding of `rowDerivedSet`. -/
lemma rowDerivedSet_def {p q : Type*} [Fintype p] [DecidableEq p] [Fintype q]
    (𝓜 : PatternMatrix p q) :
    rowDerivedSet 𝓜 = rowDerivedSetFrom 𝓜 ∅ := rfl

/-- Any black row set `S` is contained in `rowColorStep 𝓜 S`. -/
lemma subset_rowColorStep {p q : Type*} [Fintype p] [DecidableEq p] [Fintype q]
    (𝓜 : PatternMatrix p q) (S : Finset p) :
    S ⊆ rowColorStep 𝓜 S :=
  Finset.subset_union_left

/-- `rowColorStep 𝓜` is monotone with respect to subset inclusion. -/
lemma rowColorStep_mono {p q : Type*} [Fintype p] [DecidableEq p] [Fintype q]
    (𝓜 : PatternMatrix p q) :
    Monotone (rowColorStep 𝓜) := by
  intro S T hST j hj
  rw [mem_rowColorStep_iff] at hj ⊢
  rcases hj with hjS | ⟨i, hstar, _, huniq⟩
  · exact Or.inl (hST hjS)
  · by_cases hjT : j ∈ T
    · exact Or.inl hjT
    · exact Or.inr ⟨i, hstar, hjT, fun j' hj'0 hj'T ↦ huniq j' hj'0 (fun hj'S ↦ hj'T (hST hj'S))⟩

/-- Any inflationary endomap on `Finset α` stabilizes within `Fintype.card α` iterations. -/
private lemma iterate_card_fixed_of_subset {α : Type*} [Fintype α]
    {f : Finset α → Finset α} (hf : ∀ s, s ⊆ f s) (s₀ : Finset α) :
    f (f^[Fintype.card α] s₀) = f^[Fintype.card α] s₀ := by
  by_contra hne
  have hstep : ∀ k ≤ Fintype.card α, f (f^[k] s₀) ≠ f^[k] s₀ := by
    intro k hk hfix
    have hadd : Fintype.card α = (Fintype.card α - k) + k := (Nat.sub_add_cancel hk).symm
    have heq : f^[Fintype.card α] s₀ = f^[k] s₀ := by
      rw [hadd, Function.iterate_add_apply, Function.iterate_fixed hfix]
    exact hne (by rw [heq, hfix])
  have hcard : ∀ k ≤ Fintype.card α + 1, k ≤ (f^[k] s₀).card := by
    intro k hk
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have hk_le : k ≤ Fintype.card α := Nat.le_of_succ_le_succ hk
      have hss : f^[k] s₀ ⊂ f^[k + 1] s₀ := by
        rw [Function.iterate_succ_apply']
        exact ssubset_iff_subset_ne.mpr ⟨hf (f^[k] s₀), (hstep k hk_le).symm⟩
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (Nat.le_trans hk_le (Nat.le_succ _)))
        (Finset.card_lt_card hss))
  have hbound := hcard (Fintype.card α + 1) le_rfl
  have huniv := (f^[Fintype.card α + 1] s₀).card_le_univ
  omega

/-- The initial black set `S₀` is contained in `rowDerivedSetFrom 𝓜 S₀`. -/
lemma subset_rowDerivedSetFrom {p q : Type*} [Fintype p] [DecidableEq p] [Fintype q]
    (𝓜 : PatternMatrix p q) (S₀ : Finset p) :
    S₀ ⊆ rowDerivedSetFrom 𝓜 S₀ := by
  have hmono : ∀ k, S₀ ⊆ (rowColorStep 𝓜)^[k] S₀ := by
    intro k
    induction k with
    | zero => exact Finset.Subset.refl _
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact Finset.Subset.trans ih (subset_rowColorStep 𝓜 _)
  exact hmono (Fintype.card p)

/-- `rowDerivedSetFrom 𝓜 S₀` is a fixed point of `rowColorStep 𝓜`. -/
@[simp] theorem rowColorStep_rowDerivedSetFrom {p q : Type*} [Fintype p] [DecidableEq p]
    [Fintype q] (𝓜 : PatternMatrix p q) (S₀ : Finset p) :
    rowColorStep 𝓜 (rowDerivedSetFrom 𝓜 S₀) = rowDerivedSetFrom 𝓜 S₀ :=
  iterate_card_fixed_of_subset (subset_rowColorStep 𝓜) S₀

/-- Any iterate `(rowColorStep 𝓜)^[k] S₀` with `k ≥ Fintype.card p` equals
`rowDerivedSetFrom 𝓜 S₀`. -/
lemma rowColorStep_iterate_eq_rowDerivedSetFrom {p q : Type*} [Fintype p] [DecidableEq p]
    [Fintype q] (𝓜 : PatternMatrix p q) (S₀ : Finset p) {k : ℕ} (hk : Fintype.card p ≤ k) :
    (rowColorStep 𝓜)^[k] S₀ = rowDerivedSetFrom 𝓜 S₀ := by
  have hadd : k = (k - Fintype.card p) + Fintype.card p := (Nat.sub_add_cancel hk).symm
  rw [hadd, Function.iterate_add_apply, ← rowDerivedSetFrom_def,
    Function.iterate_fixed (rowColorStep_rowDerivedSetFrom 𝓜 S₀)]

/-- `rowDerivedSetFrom 𝓜 S₀` is contained in any fixed point of `rowColorStep 𝓜` containing
`S₀`. -/
theorem rowDerivedSetFrom_le_of_fixedPt {p q : Type*} [Fintype p] [DecidableEq p] [Fintype q]
    (𝓜 : PatternMatrix p q) {S₀ T : Finset p} (hS : S₀ ⊆ T)
    (hT : rowColorStep 𝓜 T = T) :
    rowDerivedSetFrom 𝓜 S₀ ⊆ T := by
  have hiter : ∀ k, (rowColorStep 𝓜)^[k] S₀ ⊆ T := by
    intro k
    induction k with
    | zero => exact hS
    | succ k ih =>
      rw [Function.iterate_succ_apply', ← hT]
      exact rowColorStep_mono 𝓜 ih
  exact hiter (Fintype.card p)

/-- `rowDerivedSetFrom 𝓜` is monotone in the initial black row set. -/
lemma rowDerivedSetFrom_mono {p q : Type*} [Fintype p] [DecidableEq p] [Fintype q]
    (𝓜 : PatternMatrix p q) :
    Monotone (rowDerivedSetFrom 𝓜) :=
  (rowColorStep_mono 𝓜).iterate (Fintype.card p)

/-- Applying `rowDerivedSetFrom 𝓜` a second time leaves the derived set unchanged. -/
@[simp] theorem rowDerivedSetFrom_idem {p q : Type*} [Fintype p] [DecidableEq p] [Fintype q]
    (𝓜 : PatternMatrix p q) (S₀ : Finset p) :
    rowDerivedSetFrom 𝓜 (rowDerivedSetFrom 𝓜 S₀) = rowDerivedSetFrom 𝓜 S₀ :=
  Function.iterate_fixed (rowColorStep_rowDerivedSetFrom 𝓜 S₀) (Fintype.card p)

/-- Pre-coloring with the derived set `rowDerivedSet 𝓜` does not change `rowDerivedSetFrom 𝓜`
from any initial set `A`. -/
theorem rowDerivedSetFrom_union_rowDerivedSet {p q : Type*} [Fintype p] [DecidableEq p]
    [Fintype q] (𝓜 : PatternMatrix p q) (A : Finset p) :
    rowDerivedSetFrom 𝓜 (rowDerivedSet 𝓜 ∪ A) = rowDerivedSetFrom 𝓜 A := by
  refine Finset.Subset.antisymm ?_ (rowDerivedSetFrom_mono 𝓜 Finset.subset_union_right)
  have hsub : rowDerivedSet 𝓜 ∪ A ⊆ rowDerivedSetFrom 𝓜 A :=
    Finset.union_subset (rowDerivedSetFrom_mono 𝓜 (Finset.empty_subset A))
      (subset_rowDerivedSetFrom 𝓜 A)
  simpa [rowDerivedSetFrom_idem] using rowDerivedSetFrom_mono 𝓜 hsub

/-- Equivariance of `rowColorStep` under row and column equivalences. -/
private lemma rowColorStep_submatrix {p q p' q' : Type*} [Fintype p] [DecidableEq p] [Fintype q]
    [Fintype p'] [DecidableEq p'] [Fintype q'] (e₁ : p' ≃ p) (e₂ : q' ≃ q)
    (𝓜 : PatternMatrix p q) (S' : Finset p') :
    (rowColorStep (𝓜.submatrix e₁ e₂) S').map e₁.toEmbedding =
      rowColorStep 𝓜 (S'.map e₁.toEmbedding) := by
  ext x
  rw [Finset.mem_map_equiv, mem_rowColorStep_iff, mem_rowColorStep_iff, Finset.mem_map_equiv]
  refine or_congr Iff.rfl ⟨fun ⟨i', hstar, hnotin, huniq⟩ ↦ ?_, fun ⟨i, hstar, hnotin, huniq⟩ ↦ ?_⟩
  · refine ⟨e₂ i', by simpa using hstar, fun hmem ↦ hnotin (Finset.mem_map_equiv.mp hmem),
      fun u hu0 hunotin ↦ ?_⟩
    have heq : e₁.symm u = e₁.symm x :=
      huniq (e₁.symm u) (by simpa using hu0) (fun hmem ↦ hunotin (by simpa using hmem))
    exact e₁.symm.injective heq
  · refine ⟨e₂.symm i, by simpa using hstar, fun hmem ↦ hnotin (by simpa using hmem),
      fun u' hu0 hunotin ↦ ?_⟩
    have heq : e₁ u' = x := huniq (e₁ u') (by simpa using hu0)
      (fun hmem ↦ hunotin (by simpa [Finset.mem_map_equiv] using hmem))
    exact e₁.injective (by simpa using heq)

/-- Equivariance of `rowDerivedSetFrom` under row and column equivalences. -/
theorem rowDerivedSetFrom_submatrix {p q p' q' : Type*} [Fintype p] [DecidableEq p] [Fintype q]
    [Fintype p'] [DecidableEq p'] [Fintype q'] (e₁ : p' ≃ p) (e₂ : q' ≃ q)
    (𝓜 : PatternMatrix p q) (S' : Finset p') :
    (rowDerivedSetFrom (𝓜.submatrix e₁ e₂) S').map e₁.toEmbedding =
      rowDerivedSetFrom 𝓜 (S'.map e₁.toEmbedding) := by
  have hiter : ∀ k, ((rowColorStep (𝓜.submatrix e₁ e₂))^[k] S').map e₁.toEmbedding =
      (rowColorStep 𝓜)^[k] (S'.map e₁.toEmbedding) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        rowColorStep_submatrix, ih]
  rw [rowDerivedSetFrom_def, hiter (Fintype.card p'), Fintype.card_congr e₁]; rfl

/-- Membership characterization of `rowDerivedSetFrom (𝓜.submatrix e₁ e₂)`. -/
lemma mem_rowDerivedSetFrom_submatrix_iff {p q p' q' : Type*} [Fintype p] [DecidableEq p]
    [Fintype q] [Fintype p'] [DecidableEq p'] [Fintype q'] (e₁ : p' ≃ p) (e₂ : q' ≃ q)
    (𝓜 : PatternMatrix p q) (S' : Finset p') (j' : p') :
    j' ∈ rowDerivedSetFrom (𝓜.submatrix e₁ e₂) S' ↔
      e₁ j' ∈ rowDerivedSetFrom 𝓜 (S'.map e₁.toEmbedding) := by
  rw [← rowDerivedSetFrom_submatrix e₁ e₂ 𝓜 S', Finset.mem_map_equiv]; simp

/-- Equivariance of `rowDerivedSet` under row and column equivalences. -/
theorem rowDerivedSet_submatrix {p q p' q' : Type*} [Fintype p] [DecidableEq p] [Fintype q]
    [Fintype p'] [DecidableEq p'] [Fintype q'] (e₁ : p' ≃ p) (e₂ : q' ≃ q)
    (𝓜 : PatternMatrix p q) :
    rowDerivedSet (𝓜.submatrix e₁ e₂) = (rowDerivedSet 𝓜).map e₁.symm.toEmbedding := by
  ext j'
  have h := rowDerivedSetFrom_submatrix e₁ e₂ 𝓜 ∅
  rw [Finset.map_empty, ← rowDerivedSet_def, ← rowDerivedSet_def] at h
  rw [Finset.mem_map_equiv, Equiv.symm_symm, ← h, Finset.mem_map_equiv]; simp

/-- Membership characterization of `rowDerivedSet (𝓜.submatrix e₁ e₂)`. -/
lemma mem_rowDerivedSet_submatrix_iff {p q p' q' : Type*} [Fintype p] [DecidableEq p]
    [Fintype q] [Fintype p'] [DecidableEq p'] [Fintype q'] (e₁ : p' ≃ p) (e₂ : q' ≃ q)
    (𝓜 : PatternMatrix p q) (j' : p') :
    j' ∈ rowDerivedSet (𝓜.submatrix e₁ e₂) ↔ e₁ j' ∈ rowDerivedSet 𝓜 := by
  rw [rowDerivedSet_submatrix, Finset.mem_map_equiv, Equiv.symm_symm]

/-- Pre-coloring a single row `r₀` in `𝓜` computes the exact same row-derived set on the
remaining rows as deleting row `r₀` from `𝓜`. -/
theorem mem_rowDerivedSetFrom_singleton_iff {p q : Type*} [Fintype p] [DecidableEq p]
    [Fintype q] (𝓜 : PatternMatrix p q) {r₀ r : p} (hr : r ≠ r₀) :
    r ∈ rowDerivedSetFrom 𝓜 {r₀} ↔
      ⟨r, hr⟩ ∈ rowDerivedSet (Matrix.of fun (u : {x : p // x ≠ r₀}) c ↦ 𝓜 u.1 c) := by
  let 𝓜_del : PatternMatrix {x : p // x ≠ r₀} q := Matrix.of fun u c ↦ 𝓜 u.1 c
  let lift : Finset {x : p // x ≠ r₀} → Finset p :=
    fun T ↦ insert r₀ (T.map ⟨Subtype.val, Subtype.val_injective⟩)
  have hstep : ∀ T, rowColorStep 𝓜 (lift T) = lift (rowColorStep 𝓜_del T) := by
    intro T
    ext x
    obtain rfl | hx := eq_or_ne x r₀
    · simp [lift, mem_rowColorStep_iff]
    · have hmem_lift : ∀ S : Finset {x : p // x ≠ r₀},
          x ∈ lift S ↔ ⟨x, hx⟩ ∈ S := fun S ↦ by
        simp [lift, hx]
      rw [mem_rowColorStep_iff, hmem_lift, hmem_lift, mem_rowColorStep_iff]
      refine or_congr Iff.rfl (exists_congr fun i ↦ ?_)
      constructor
      · rintro ⟨hstar, hnotin, huniq⟩
        refine ⟨hstar, fun hmem ↦ hnotin ((hmem_lift T).mpr hmem), fun u' hu'0 hu'T ↦ ?_⟩
        have hne : u'.1 ∉ lift T := by simp [lift, u'.2, hu'T]
        exact Subtype.ext (huniq u'.1 hu'0 hne)
      · rintro ⟨hstar, hnotin, huniq⟩
        refine ⟨hstar, fun hmem ↦ hnotin ((hmem_lift T).mp hmem), fun y hy0 hynotin ↦ ?_⟩
        have hyne : y ≠ r₀ := fun hyr ↦ hynotin (by simp [lift, hyr])
        have hyT : ⟨y, hyne⟩ ∉ T := fun hymem ↦ hynotin (by simp [lift, hyne, hymem])
        exact congrArg Subtype.val (huniq ⟨y, hyne⟩ hy0 hyT)
  have hiter : ∀ k, (rowColorStep 𝓜)^[k] {r₀} = lift ((rowColorStep 𝓜_del)^[k] ∅) := by
    intro k
    induction k with
    | zero => simp [lift]
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hstep]
  have hle : Fintype.card {x : p // x ≠ r₀} ≤ Fintype.card p := Fintype.card_subtype_le _
  have hfix : (rowColorStep 𝓜_del)^[Fintype.card p] ∅ = rowDerivedSet 𝓜_del :=
    rowColorStep_iterate_eq_rowDerivedSetFrom 𝓜_del ∅ hle
  have hEq : rowDerivedSetFrom 𝓜 {r₀} = lift (rowDerivedSet 𝓜_del) := by
    rw [rowDerivedSetFrom_def, hiter (Fintype.card p), hfix]
  rw [hEq]
  change r ∈ lift (rowDerivedSet 𝓜_del) ↔ ⟨r, hr⟩ ∈ rowDerivedSet 𝓜_del
  simp [lift, hr]

/-! ### 2. Left-kernel invariance over general fields and stalled-set realizations -/

/-- If column `i` forces row `j` relative to `S`, then for any field `K`, any matrix
`M ∈ patternClassOver K 𝓜`, and any left-kernel vector `z` vanishing on `S`, we have `z j = 0`. -/
theorem vecMul_eq_zero_at_of_columnForces {K p q : Type*} [Field K] [Fintype p]
    {𝓜 : PatternMatrix p q} {S : Finset p} {i : q} {j : p}
    (hforce : ColumnForces 𝓜 S i j) {M : Matrix p q K} (hM : M ∈ patternClassOver K 𝓜)
    {z : p → K} (hz : z ᵥ* M = 0) (hzS : ∀ l ∈ S, z l = 0) :
    z j = 0 := by
  have hcol : (z ᵥ* M) i = 0 := by rw [hz, Pi.zero_apply]
  rw [Matrix.vecMul, dotProduct] at hcol
  have hsum : (∑ l : p, z l * M l i) = z j * M j i := by
    refine Finset.sum_eq_single j (fun l _ hlj ↦ ?_) (fun hjmem ↦ absurd (Finset.mem_univ j) hjmem)
    by_cases hlS : l ∈ S
    · rw [hzS l hlS, zero_mul]
    · have hzero : 𝓜 l i = 0 := by
        by_contra hl0
        exact hlj (hforce.2.2 l hl0 hlS)
      have hMl : M l i = 0 := by
        have hm := (mem_patternClassOver_iff.mp hM) l i
        rwa [hzero, PatternEntry.matches_zero] at hm
      rw [hMl, mul_zero]
  rw [hsum] at hcol
  have hMji : M j i ≠ 0 := by
    have hm := (mem_patternClassOver_iff.mp hM) j i
    rwa [hforce.1, PatternEntry.matches_star] at hm
  exact (mul_eq_zero.mp hcol).resolve_right hMji

/-- Over any field `K`, vanishing of a left-kernel vector on `S` is equivalent to vanishing on
`rowColorStep 𝓜 S`. -/
theorem vecMul_eq_zero_forall_rowColorStep_iff {K p q : Type*} [Field K] [Fintype p]
    [DecidableEq p] [Fintype q] {𝓜 : PatternMatrix p q} {S : Finset p}
    {M : Matrix p q K} (hM : M ∈ patternClassOver K 𝓜) (z : p → K) :
    (z ᵥ* M = 0 ∧ ∀ l ∈ S, z l = 0) ↔ (z ᵥ* M = 0 ∧ ∀ l ∈ rowColorStep 𝓜 S, z l = 0) := by
  refine ⟨fun ⟨hz, hzS⟩ ↦ ⟨hz, fun l hl ↦ ?_⟩,
    fun ⟨hz, hzStep⟩ ↦ ⟨hz, fun l hl ↦ hzStep l (subset_rowColorStep 𝓜 S hl)⟩⟩
  rw [mem_rowColorStep_iff] at hl
  rcases hl with hlS | ⟨i, hforce⟩
  · exact hzS l hlS
  · exact vecMul_eq_zero_at_of_columnForces hforce hM hz hzS

/-- Over any field `K`, vanishing of a left-kernel vector on `S₀` is equivalent to vanishing on
`rowDerivedSetFrom 𝓜 S₀`. -/
theorem vecMul_eq_zero_forall_rowDerivedSetFrom_iff {K p q : Type*} [Field K] [Fintype p]
    [DecidableEq p] [Fintype q] {𝓜 : PatternMatrix p q} {S₀ : Finset p}
    {M : Matrix p q K} (hM : M ∈ patternClassOver K 𝓜) (z : p → K) :
    (z ᵥ* M = 0 ∧ ∀ l ∈ S₀, z l = 0) ↔
      (z ᵥ* M = 0 ∧ ∀ l ∈ rowDerivedSetFrom 𝓜 S₀, z l = 0) := by
  have hiter : ∀ k, (z ᵥ* M = 0 ∧ ∀ l ∈ S₀, z l = 0) ↔
      (z ᵥ* M = 0 ∧ ∀ l ∈ (rowColorStep 𝓜)^[k] S₀, z l = 0) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (vecMul_eq_zero_forall_rowColorStep_iff hM z)
  exact hiter (Fintype.card p)

/-- If `j ∈ rowDerivedSet 𝓜`, then every left-kernel vector of every realization
`M ∈ patternClassOver K 𝓜` over any field `K` vanishes at coordinate `j`. -/
theorem eq_zero_of_vecMul_eq_zero_of_mem_rowDerivedSet {K p q : Type*} [Field K] [Fintype p]
    [DecidableEq p] [Fintype q] {𝓜 : PatternMatrix p q} {j : p} (hj : j ∈ rowDerivedSet 𝓜)
    {M : Matrix p q K} (hM : M ∈ patternClassOver K 𝓜) {z : p → K} (hz : z ᵥ* M = 0) :
    z j = 0 :=
  ((vecMul_eq_zero_forall_rowDerivedSetFrom_iff hM z).mp ⟨hz, by simp⟩).2 j hj

/-- Stalled-set sum condition: if no column forces any row outside `T`, then for every column `i`
the symbolic sum over rows outside `T` matches `0 : ℝ`. -/
private lemma matches_zero_sum_of_no_forcing {p q : Type*} [Fintype p] [DecidableEq p]
    {𝓜 : PatternMatrix p q} {T : Finset p} (hstall : ∀ (i : q) (j : p), ¬ ColumnForces 𝓜 T i j)
    (i : q) :
    (∑ j ∈ Finset.univ.filter (· ∉ T), 𝓜 j i).Matches (0 : ℝ) := by
  rw [PatternEntry.matches_zero_right]
  intro hstar
  obtain ⟨j, hjmem, hjstar, hjother⟩ := PatternEntry.sum_eq_star_iff.mp hstar
  rw [Finset.mem_filter] at hjmem
  refine hstall i j ⟨hjstar, hjmem.2, fun j' hj'0 hj'T ↦ ?_⟩
  by_contra hne
  exact hj'0 (hjother j' (Finset.mem_filter.mpr ⟨Finset.mem_univ j', hj'T⟩) hne)

/-- Stalled-set realization over `ℝ`: if no column forces any row outside `T`, there exists
`M ∈ patternClass 𝓜` whose left kernel contains the indicator of `Tᶜ`. -/
private lemma exists_mem_patternClass_vecMul_indicator_eq_zero_of_no_forcing {p q : Type*}
    [Fintype p] [DecidableEq p] {𝓜 : PatternMatrix p q} {T : Finset p}
    (hstall : ∀ (i : q) (j : p), ¬ ColumnForces 𝓜 T i j) :
    ∃ M ∈ patternClass 𝓜, (fun j : p ↦ if j ∈ T then (0 : ℝ) else 1) ᵥ* M = 0 := by
  have hcol : ∀ i : q, ∃ g : p → ℝ,
      (∀ j ∈ Finset.univ.filter (· ∉ T), (𝓜 j i).Matches (g j)) ∧
        ∑ j ∈ Finset.univ.filter (· ∉ T), g j = 0 := fun i ↦
    (PatternEntry.matches_sum_iff (Finset.univ.filter (· ∉ T)) (fun j ↦ 𝓜 j i) 0).mpr
      (matches_zero_sum_of_no_forcing hstall i)
  let g : q → p → ℝ := fun i ↦ Classical.choose (hcol i)
  have hg_match : ∀ i j, j ∈ Finset.univ.filter (· ∉ T) → (𝓜 j i).Matches (g i j) :=
    fun i ↦ (Classical.choose_spec (hcol i)).1
  have hg_sum : ∀ i, ∑ j ∈ Finset.univ.filter (· ∉ T), g i j = 0 :=
    fun i ↦ (Classical.choose_spec (hcol i)).2
  let M : Matrix p q ℝ := Matrix.of fun j i ↦
    if j ∈ T then canonicalMatrix ℝ 𝓜 j i else g i j
  refine ⟨M, fun j i ↦ ?_, ?_⟩
  · dsimp only [M, Matrix.of_apply]
    split_ifs with hjT
    · exact canonicalMatrix_mem_patternClass 𝓜 j i
    · exact hg_match i j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjT⟩)
  · ext i
    simp only [Matrix.vecMul, dotProduct, Pi.zero_apply, M, Matrix.of_apply]
    have hsum : (∑ j : p, (if j ∈ T then (0 : ℝ) else 1) *
        if j ∈ T then canonicalMatrix ℝ 𝓜 j i else g i j) =
        ∑ j ∈ Finset.univ.filter (· ∉ T), g i j := by
      rw [Finset.sum_filter (p := fun j ↦ j ∉ T)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hjT : j ∈ T <;> simp [hjT]
    rw [hsum, hg_sum i]

/-- If `T` is a fixed point of `rowColorStep 𝓜`, then for every column `i` the symbolic sum of
entries of `𝓜` outside `T` matches `0 : ℝ`. -/
lemma matches_zero_sum_of_rowColorStep_eq {p q : Type*} [Fintype p] [DecidableEq p] [Fintype q]
    {𝓜 : PatternMatrix p q} {T : Finset p} (hT : rowColorStep 𝓜 T = T) (i : q) :
    (∑ j ∈ Finset.univ.filter (· ∉ T), 𝓜 j i).Matches (0 : ℝ) := by
  refine matches_zero_sum_of_no_forcing (fun i' j hforce ↦ ?_) i
  have hj : j ∈ rowColorStep 𝓜 T := (mem_rowColorStep_iff 𝓜 T j).mpr (Or.inr ⟨i', hforce⟩)
  rw [hT] at hj
  exact hforce.2.1 hj

/-- Stalled-set realization theorem over `ℝ`: if `rowColorStep 𝓜 T = T`, then there exists
`M ∈ patternClass 𝓜` such that the indicator vector of `Tᶜ` lies in the left kernel of `M`. -/
theorem exists_mem_patternClass_vecMul_indicator_eq_zero {p q : Type*} [Fintype p] [DecidableEq p]
    [Fintype q] {𝓜 : PatternMatrix p q} {T : Finset p} (hT : rowColorStep 𝓜 T = T) :
    ∃ M ∈ patternClass 𝓜, (fun j : p ↦ if j ∈ T then (0 : ℝ) else 1) ᵥ* M = 0 := by
  refine exists_mem_patternClass_vecMul_indicator_eq_zero_of_no_forcing (fun i j hforce ↦ ?_)
  have hj : j ∈ rowColorStep 𝓜 T := (mem_rowColorStep_iff 𝓜 T j).mpr (Or.inr ⟨i, hforce⟩)
  rw [hT] at hj
  exact hforce.2.1 hj

/-- A pattern matrix `𝓜` has full row rank if and only if `rowDerivedSet 𝓜 = Finset.univ`. -/
theorem hasFullRowRank_iff_rowDerivedSet_eq_univ {p q : Type*} [Fintype p] [DecidableEq p]
    [Fintype q] (𝓜 : PatternMatrix p q) :
    HasFullRowRank 𝓜 ↔ rowDerivedSet 𝓜 = Finset.univ := by
  rw [hasFullRowRank_iff_forall_vecMul_eq_zero]
  constructor
  · intro h
    rw [Finset.eq_univ_iff_forall]
    intro j
    by_contra hj
    obtain ⟨M, hM, hz⟩ := exists_mem_patternClass_vecMul_indicator_eq_zero
      (rowColorStep_rowDerivedSetFrom 𝓜 ∅)
    have hzero := congr_fun (h M hM _ hz) j
    split_ifs at hzero with hj'
    · exact hj hj'
    · exact one_ne_zero hzero
  · intro h M hM z hz
    ext j
    have hj : j ∈ rowDerivedSet 𝓜 := h ▸ Finset.mem_univ j
    exact eq_zero_of_vecMul_eq_zero_of_mem_rowDerivedSet hj hM hz

/-- Full row rank of `𝓜` implies left-kernel injectivity over every field `K` (without requiring
`q` to be finite). -/
theorem vecMul_injective_of_hasFullRowRank {K p q : Type*} [Field K] [Fintype p]
    {𝓜 : PatternMatrix p q} (h𝓜 : HasFullRowRank 𝓜) {M : Matrix p q K}
    (hM : M ∈ patternClassOver K 𝓜) :
    Function.Injective M.vecMul := by
  classical
  rw [← Matrix.coe_vecMulLinear, ← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro z hz
  rw [LinearMap.mem_ker, Matrix.coe_vecMulLinear] at hz
  by_contra hz0
  let T : Finset p := Finset.univ.filter fun l ↦ z l = 0
  have hstall : ∀ (i : q) (j : p), ¬ ColumnForces 𝓜 T i j := by
    intro i j hforce
    have hzj : z j = 0 := vecMul_eq_zero_at_of_columnForces hforce hM hz
      (fun l hl ↦ (Finset.mem_filter.mp hl).2)
    exact hforce.2.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hzj⟩)
  obtain ⟨Mℝ, hMℝ, hzℝ⟩ := exists_mem_patternClass_vecMul_indicator_eq_zero_of_no_forcing hstall
  have hind := (hasFullRowRank_iff_forall_vecMul_eq_zero 𝓜).mp h𝓜 Mℝ hMℝ _ hzℝ
  obtain ⟨j, hzj⟩ : ∃ j : p, z j ≠ 0 := Function.ne_iff.mp hz0
  have hjT : j ∉ T := fun hj ↦ hzj (Finset.mem_filter.mp hj).2
  have h0 := congr_fun hind j
  simp [hjT] at h0

/-- A pattern matrix `𝓜` has full row rank (over `ℝ`) if and only if every complex realization
`M ∈ patternClassOver ℂ 𝓜` has injective `vecMul`. -/
theorem hasFullRowRank_iff_complex {p q : Type*} [Fintype p] (𝓜 : PatternMatrix p q) :
    HasFullRowRank 𝓜 ↔ ∀ M ∈ patternClassOver ℂ 𝓜, Function.Injective M.vecMul := by
  refine ⟨fun h M hM ↦ vecMul_injective_of_hasFullRowRank h hM, fun h ↦ ?_⟩
  rw [hasFullRowRank_iff_forall_vecMul_eq_zero]
  intro M hM z hz
  have hMℂ : M.map (algebraMap ℝ ℂ) ∈ patternClassOver ℂ 𝓜 :=
    map_complex_mem_patternClassOver hM
  let zℂ : p → ℂ := fun i ↦ algebraMap ℝ ℂ (z i)
  have hzℂ : zℂ ᵥ* M.map (algebraMap ℝ ℂ) = 0 := by
    ext j
    have hj : (z ᵥ* M) j = 0 := by rw [hz, Pi.zero_apply]
    simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, Pi.zero_apply, zℂ] at hj ⊢
    calc ∑ i : p, algebraMap ℝ ℂ (z i) * algebraMap ℝ ℂ (M i j)
        = algebraMap ℝ ℂ (∑ i : p, z i * M i j) := by simp [map_sum, map_mul]
      _ = algebraMap ℝ ℂ 0 := by rw [hj]
      _ = 0 := map_zero _
  have hzero : zℂ = 0 := (h _ hMℂ) (by dsimp only; rw [hzℂ, Matrix.zero_vecMul])
  ext i
  exact Complex.ofReal_eq_zero.mp (congr_fun hzero i)

/-- Polymorphic color-change characterization of pattern vector independence: `𝓜` is
pattern-independent of `𝓝` iff row `Sum.inl 0` lies in `rowDerivedSet (Matrix.fromRows 𝓜 𝓝)`. -/
theorem isPatternIndependent_iff_mem_rowDerivedSet {q r : Type*} [Fintype q] [Fintype r]
    [DecidableEq r] (𝓜 : PatternMatrix (Fin 1) q) (𝓝 : PatternMatrix r q) :
    IsPatternIndependent 𝓜 𝓝 ↔ Sum.inl 0 ∈ rowDerivedSet (Matrix.fromRows 𝓜 𝓝) := by
  rw [isPatternIndependent_iff_fromRows]
  constructor
  · intro h
    by_contra hnotin
    obtain ⟨T, hT, hz⟩ := exists_mem_patternClass_vecMul_indicator_eq_zero
      (rowColorStep_rowDerivedSetFrom (Matrix.fromRows 𝓜 𝓝) ∅)
    have h0 := h T hT _ hz
    split_ifs at h0 with hmem
    · exact hnotin hmem
    · exact one_ne_zero h0
  · intro hmem T hT z hz
    exact eq_zero_of_vecMul_eq_zero_of_mem_rowDerivedSet hmem hT hz

/-! ### 3. Directed graph $G(\mathcal{M}) = (V, E_\ast, E_?)$ on `Fin (max p q)` -/

/-- The set $E_\ast$ of directed star edges `(i, j)` in $G(\mathcal{M})$ on `Fin (max p q)`,
corresponding to entries $\mathcal{M}_{ji} = \ast$. -/
def starEdges {p q : ℕ} (𝓜 : PatternMatrix (Fin p) (Fin q)) :
    Finset (Fin (max p q) × Fin (max p q)) :=
  Finset.univ.filter fun e ↦
    if hi : e.1.1 < q then
      if hj : e.2.1 < p then 𝓜 ⟨e.2.1, hj⟩ ⟨e.1.1, hi⟩ = .star else False
    else False

/-- Membership characterization for `starEdges 𝓜`. -/
@[simp, grind =] lemma mem_starEdges_iff {p q : ℕ} (𝓜 : PatternMatrix (Fin p) (Fin q))
    (i j : Fin (max p q)) :
    (i, j) ∈ starEdges 𝓜 ↔
      ∃ (hi : i.1 < q) (hj : j.1 < p), 𝓜 ⟨j.1, hj⟩ ⟨i.1, hi⟩ = .star := by
  simp only [starEdges, Finset.mem_filter, Finset.mem_univ, true_and]
  split_ifs with hi hj
  · exact ⟨fun h ↦ ⟨hi, hj, h⟩, fun ⟨_, _, h⟩ ↦ h⟩
  · exact ⟨False.elim, fun ⟨_, hj', _⟩ ↦ hj hj'⟩
  · exact ⟨False.elim, fun ⟨hi', _, _⟩ ↦ hi hi'⟩

/-- The set $E_?$ of directed question-mark edges `(i, j)` in $G(\mathcal{M})$ on `Fin (max p q)`,
corresponding to entries $\mathcal{M}_{ji} = ?$. -/
def qmarkEdges {p q : ℕ} (𝓜 : PatternMatrix (Fin p) (Fin q)) :
    Finset (Fin (max p q) × Fin (max p q)) :=
  Finset.univ.filter fun e ↦
    if hi : e.1.1 < q then
      if hj : e.2.1 < p then 𝓜 ⟨e.2.1, hj⟩ ⟨e.1.1, hi⟩ = .qmark else False
    else False

/-- Membership characterization for `qmarkEdges 𝓜`. -/
@[simp, grind =] lemma mem_qmarkEdges_iff {p q : ℕ} (𝓜 : PatternMatrix (Fin p) (Fin q))
    (i j : Fin (max p q)) :
    (i, j) ∈ qmarkEdges 𝓜 ↔
      ∃ (hi : i.1 < q) (hj : j.1 < p), 𝓜 ⟨j.1, hj⟩ ⟨i.1, hi⟩ = .qmark := by
  simp only [qmarkEdges, Finset.mem_filter, Finset.mem_univ, true_and]
  split_ifs with hi hj
  · exact ⟨fun h ↦ ⟨hi, hj, h⟩, fun ⟨_, _, h⟩ ↦ h⟩
  · exact ⟨False.elim, fun ⟨_, hj', _⟩ ↦ hj hj'⟩
  · exact ⟨False.elim, fun ⟨hi', _, _⟩ ↦ hi hi'⟩

/-- The full edge set $E = E_\ast \cup E_?$ of $G(\mathcal{M})$ on `Fin (max p q)`. -/
def patternEdges {p q : ℕ} (𝓜 : PatternMatrix (Fin p) (Fin q)) :
    Finset (Fin (max p q) × Fin (max p q)) :=
  starEdges 𝓜 ∪ qmarkEdges 𝓜

/-- Definitional unfolding of `patternEdges`. -/
lemma patternEdges_def {p q : ℕ} (𝓜 : PatternMatrix (Fin p) (Fin q)) :
    patternEdges 𝓜 = starEdges 𝓜 ∪ qmarkEdges 𝓜 := rfl

/-- The star edge set $E_\ast$ and question-mark edge set $E_?$ of $G(\mathcal{M})$ are
disjoint. -/
theorem disjoint_starEdges_qmarkEdges {p q : ℕ} (𝓜 : PatternMatrix (Fin p) (Fin q)) :
    Disjoint (starEdges 𝓜) (qmarkEdges 𝓜) := by
  rw [Finset.disjoint_left]
  rintro ⟨i, j⟩ hstar hqmark
  rw [mem_starEdges_iff] at hstar
  rw [mem_qmarkEdges_iff] at hqmark
  obtain ⟨hi, hj, hs⟩ := hstar
  obtain ⟨_, _, hq⟩ := hqmark
  rw [hs] at hq
  exact PatternEntry.star_ne_qmark hq

/-- Membership characterization for `patternEdges 𝓜` in terms of nonzero pattern entries. -/
@[simp, grind =] lemma mem_patternEdges_iff {p q : ℕ} (𝓜 : PatternMatrix (Fin p) (Fin q))
    (i j : Fin (max p q)) :
    (i, j) ∈ patternEdges 𝓜 ↔
      ∃ (hi : i.1 < q) (hj : j.1 < p), 𝓜 ⟨j.1, hj⟩ ⟨i.1, hi⟩ ≠ 0 := by
  rw [patternEdges_def, Finset.mem_union, mem_starEdges_iff, mem_qmarkEdges_iff]
  constructor
  · rintro (⟨hi, hj, h⟩ | ⟨hi, hj, h⟩) <;> exact ⟨hi, hj, by rw [h]; decide⟩
  · rintro ⟨hi, hj, hne⟩
    cases h : 𝓜 ⟨j.1, hj⟩ ⟨i.1, hi⟩
    · exact absurd h hne
    · exact Or.inl ⟨hi, hj, h⟩
    · exact Or.inr ⟨hi, hj, h⟩

/-- Vertex `j` is the unique white out-neighbor of vertex `i` in $G(\mathcal{M})$ relative to the
black vertex set `B`. -/
def HasUniqueWhiteOutNeighbor {p q : ℕ} (𝓜 : PatternMatrix (Fin p) (Fin q))
    (B : Finset (Fin (max p q))) (i j : Fin (max p q)) : Prop :=
  j ∉ B ∧ (i, j) ∈ patternEdges 𝓜 ∧ ∀ j', j' ∉ B → (i, j') ∈ patternEdges 𝓜 → j' = j

/-- Definitional unfolding of `HasUniqueWhiteOutNeighbor`. -/
lemma hasUniqueWhiteOutNeighbor_def {p q : ℕ} (𝓜 : PatternMatrix (Fin p) (Fin q))
    (B : Finset (Fin (max p q))) (i j : Fin (max p q)) :
    HasUniqueWhiteOutNeighbor 𝓜 B i j =
      (j ∉ B ∧ (i, j) ∈ patternEdges 𝓜 ∧ ∀ j', j' ∉ B → (i, j') ∈ patternEdges 𝓜 → j' = j) := rfl

/-- Computable decidability of `HasUniqueWhiteOutNeighbor`. -/
instance instDecidableHasUniqueWhiteOutNeighbor {p q : ℕ} (𝓜 : PatternMatrix (Fin p) (Fin q))
    (B : Finset (Fin (max p q))) (i j : Fin (max p q)) :
    Decidable (HasUniqueWhiteOutNeighbor 𝓜 B i j) :=
  inferInstanceAs (Decidable
    (j ∉ B ∧ (i, j) ∈ patternEdges 𝓜 ∧ ∀ j', j' ∉ B → (i, j') ∈ patternEdges 𝓜 → j' = j))

/-- One step of the graph color-change rule on $G(\mathcal{M})$: color black every vertex `j` that
is the unique white out-neighbor of some `i` along a star edge `(i, j) ∈ starEdges 𝓜`. -/
def colorStep {p q : ℕ} (𝓜 : PatternMatrix (Fin p) (Fin q))
    (B : Finset (Fin (max p q))) : Finset (Fin (max p q)) :=
  B ∪ Finset.univ.filter (fun j ↦ ∃ i, HasUniqueWhiteOutNeighbor 𝓜 B i j ∧ (i, j) ∈ starEdges 𝓜)

/-- Definitional unfolding of `colorStep`. -/
lemma colorStep_def {p q : ℕ} (𝓜 : PatternMatrix (Fin p) (Fin q))
    (B : Finset (Fin (max p q))) :
    colorStep 𝓜 B =
      B ∪ Finset.univ.filter
        (fun j ↦ ∃ i, HasUniqueWhiteOutNeighbor 𝓜 B i j ∧ (i, j) ∈ starEdges 𝓜) := rfl

/-- Membership characterization for one step of `colorStep`. -/
lemma mem_colorStep_iff {p q : ℕ} (𝓜 : PatternMatrix (Fin p) (Fin q))
    (B : Finset (Fin (max p q))) (j : Fin (max p q)) :
    j ∈ colorStep 𝓜 B ↔
      j ∈ B ∨ ∃ i, HasUniqueWhiteOutNeighbor 𝓜 B i j ∧ (i, j) ∈ starEdges 𝓜 := by
  simp [colorStep]

/-- The derived set of $G(\mathcal{M})$ starting from initial black vertex set `B₀`, computed by
iterating `colorStep 𝓜` `max p q` times. -/
def derivedSetFrom {p q : ℕ} (𝓜 : PatternMatrix (Fin p) (Fin q))
    (B₀ : Finset (Fin (max p q))) : Finset (Fin (max p q)) :=
  (colorStep 𝓜)^[max p q] B₀

/-- Definitional unfolding of `derivedSetFrom`. -/
lemma derivedSetFrom_def {p q : ℕ} (𝓜 : PatternMatrix (Fin p) (Fin q))
    (B₀ : Finset (Fin (max p q))) :
    derivedSetFrom 𝓜 B₀ = (colorStep 𝓜)^[max p q] B₀ := rfl

/-- The derived set $S(\mathcal{M})$ of $G(\mathcal{M})$ starting with all vertices white. -/
def derivedSet {p q : ℕ} (𝓜 : PatternMatrix (Fin p) (Fin q)) : Finset (Fin (max p q)) :=
  derivedSetFrom 𝓜 ∅

/-- Definitional unfolding of `derivedSet`. -/
lemma derivedSet_def {p q : ℕ} (𝓜 : PatternMatrix (Fin p) (Fin q)) :
    derivedSet 𝓜 = derivedSetFrom 𝓜 ∅ := rfl

/-- Any black vertex set `B` is contained in `colorStep 𝓜 B`. -/
lemma subset_colorStep {p q : ℕ} (𝓜 : PatternMatrix (Fin p) (Fin q))
    (B : Finset (Fin (max p q))) :
    B ⊆ colorStep 𝓜 B :=
  Finset.subset_union_left

/-- `colorStep 𝓜` is monotone with respect to subset inclusion. -/
lemma colorStep_mono {p q : ℕ} (𝓜 : PatternMatrix (Fin p) (Fin q)) :
    Monotone (colorStep 𝓜) := by
  intro B C hBC j hj
  rw [mem_colorStep_iff] at hj ⊢
  rcases hj with hjB | ⟨i, ⟨_, _, huniq⟩, hstar⟩
  · exact Or.inl (hBC hjB)
  · by_cases hjC : j ∈ C
    · exact Or.inl hjC
    · refine Or.inr ⟨i, ⟨hjC, Or.inl hstar |> fun h ↦ by
        rwa [patternEdges_def, Finset.mem_union], fun j' hj'C hj'edge ↦
          huniq j' (fun hj'B ↦ hj'C (hBC hj'B)) hj'edge⟩, hstar⟩

/-- The initial black vertex set `B₀` is contained in `derivedSetFrom 𝓜 B₀`. -/
lemma subset_derivedSetFrom {p q : ℕ} (𝓜 : PatternMatrix (Fin p) (Fin q))
    (B₀ : Finset (Fin (max p q))) :
    B₀ ⊆ derivedSetFrom 𝓜 B₀ := by
  have hmono : ∀ k, B₀ ⊆ (colorStep 𝓜)^[k] B₀ := by
    intro k
    induction k with
    | zero => exact Finset.Subset.refl _
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact Finset.Subset.trans ih (subset_colorStep 𝓜 _)
  exact hmono (max p q)

/-- `derivedSetFrom 𝓜 B₀` is a fixed point of `colorStep 𝓜`. -/
@[simp] theorem colorStep_derivedSetFrom {p q : ℕ} (𝓜 : PatternMatrix (Fin p) (Fin q))
    (B₀ : Finset (Fin (max p q))) :
    colorStep 𝓜 (derivedSetFrom 𝓜 B₀) = derivedSetFrom 𝓜 B₀ := by
  have hfix := iterate_card_fixed_of_subset (subset_colorStep 𝓜) B₀
  rw [derivedSetFrom_def]
  simpa [Fintype.card_fin] using hfix

/-- `derivedSetFrom 𝓜` is monotone in the initial black vertex set. -/
lemma derivedSetFrom_mono {p q : ℕ} (𝓜 : PatternMatrix (Fin p) (Fin q)) :
    Monotone (derivedSetFrom 𝓜) :=
  (colorStep_mono 𝓜).iterate (max p q)

/-- Applying `derivedSetFrom 𝓜` a second time leaves the derived set unchanged. -/
@[simp] theorem derivedSetFrom_idem {p q : ℕ} (𝓜 : PatternMatrix (Fin p) (Fin q))
    (B₀ : Finset (Fin (max p q))) :
    derivedSetFrom 𝓜 (derivedSetFrom 𝓜 B₀) = derivedSetFrom 𝓜 B₀ :=
  Function.iterate_fixed (colorStep_derivedSetFrom 𝓜 B₀) (max p q)

/-- Pre-coloring with the derived set `derivedSet 𝓜` does not change `derivedSetFrom 𝓜` from
any initial vertex set `A`. -/
theorem derivedSetFrom_union_derivedSet {p q : ℕ} (𝓜 : PatternMatrix (Fin p) (Fin q))
    (A : Finset (Fin (max p q))) :
    derivedSetFrom 𝓜 (derivedSet 𝓜 ∪ A) = derivedSetFrom 𝓜 A := by
  refine Finset.Subset.antisymm ?_ (derivedSetFrom_mono 𝓜 Finset.subset_union_right)
  have hsub : derivedSet 𝓜 ∪ A ⊆ derivedSetFrom 𝓜 A :=
    Finset.union_subset (derivedSetFrom_mono 𝓜 (Finset.empty_subset A))
      (subset_derivedSetFrom 𝓜 A)
  simpa [derivedSetFrom_idem] using derivedSetFrom_mono 𝓜 hsub

/-- Row-projection helper sending a vertex set on `Fin (max p q)` to its row indices in `Fin p`. -/
private def projectRows {p q : ℕ} (B : Finset (Fin (max p q))) : Finset (Fin p) :=
  Finset.univ.filter fun r : Fin p ↦ ⟨r.1, lt_of_lt_of_le r.2 (Nat.le_max_left p q)⟩ ∈ B

/-- Exact equivalence between graph forcing on `Fin (max p q)` and `ColumnForces` on `Fin p`. -/
private lemma uniqueWhiteOutNeighbor_and_star_iff_columnForces {p q : ℕ}
    (𝓜 : PatternMatrix (Fin p) (Fin q)) (B : Finset (Fin (max p q)))
    (i v : Fin (max p q)) :
    (HasUniqueWhiteOutNeighbor 𝓜 B i v ∧ (i, v) ∈ starEdges 𝓜) ↔
      ∃ (hi : i.1 < q) (hv : v.1 < p),
        ColumnForces 𝓜 (projectRows B) ⟨i.1, hi⟩ ⟨v.1, hv⟩ := by
  constructor
  · rintro ⟨⟨hvB, _, huniq⟩, hstar⟩
    obtain ⟨hi, hv, h𝓜⟩ := (mem_starEdges_iff 𝓜 i v).mp hstar
    refine ⟨hi, hv, h𝓜, fun hmem ↦ hvB ?_, fun j' hj'0 hj'proj ↦ ?_⟩
    · simpa [projectRows] using hmem
    · let v' : Fin (max p q) := ⟨j'.1, lt_of_lt_of_le j'.2 (Nat.le_max_left p q)⟩
      have hv'B : v' ∉ B := fun hmem ↦
        hj'proj (Finset.mem_filter.mpr ⟨Finset.mem_univ j', hmem⟩)
      have hv'edge : (i, v') ∈ patternEdges 𝓜 :=
        (mem_patternEdges_iff 𝓜 i v').mpr ⟨hi, j'.2, hj'0⟩
      have hval : v'.1 = v.1 := congrArg Fin.val (huniq v' hv'B hv'edge)
      exact Fin.ext hval
  · rintro ⟨hi, hv, hstar, hnotin, huniq⟩
    have hvB : v ∉ B := fun hmem ↦
      hnotin (Finset.mem_filter.mpr ⟨Finset.mem_univ (⟨v.1, hv⟩ : Fin p), by simpa using hmem⟩)
    have hstaredge : (i, v) ∈ starEdges 𝓜 := (mem_starEdges_iff 𝓜 i v).mpr ⟨hi, hv, hstar⟩
    refine ⟨⟨hvB, Finset.mem_union_left _ hstaredge, fun v' hv'B hv'edge ↦ ?_⟩, hstaredge⟩
    obtain ⟨hi', hv', h𝓜'⟩ := (mem_patternEdges_iff 𝓜 i v').mp hv'edge
    have hv'proj : (⟨v'.1, hv'⟩ : Fin p) ∉ projectRows B := fun hmem ↦
      hv'B (by simpa [projectRows] using hmem)
    have hval : (⟨v'.1, hv'⟩ : Fin p).1 = (⟨v.1, hv⟩ : Fin p).1 :=
      congrArg Fin.val (huniq ⟨v'.1, hv'⟩ h𝓜' hv'proj)
    exact Fin.ext hval

/-- One step of `colorStep` commutes with `projectRows`. -/
private lemma projectRows_colorStep {p q : ℕ} (𝓜 : PatternMatrix (Fin p) (Fin q))
    (B : Finset (Fin (max p q))) :
    projectRows (colorStep 𝓜 B) = rowColorStep 𝓜 (projectRows B) := by
  ext r
  simp only [projectRows, Finset.mem_filter, Finset.mem_univ, true_and, mem_colorStep_iff,
    mem_rowColorStep_iff]
  refine or_congr Iff.rfl ?_
  constructor
  · rintro ⟨i, h⟩
    obtain ⟨hi, _, hcol⟩ := (uniqueWhiteOutNeighbor_and_star_iff_columnForces 𝓜 B i _).mp h
    exact ⟨⟨i.1, hi⟩, hcol⟩
  · rintro ⟨i, hcol⟩
    refine ⟨⟨i.1, lt_of_lt_of_le i.2 (Nat.le_max_right p q)⟩,
      (uniqueWhiteOutNeighbor_and_star_iff_columnForces 𝓜 B _ _).mpr ⟨i.2, r.2, hcol⟩⟩

/-- Iterated `colorStep` commutes with `projectRows`. -/
private lemma projectRows_colorStep_iterate {p q : ℕ} (𝓜 : PatternMatrix (Fin p) (Fin q))
    (B₀ : Finset (Fin (max p q))) (k : ℕ) :
    projectRows ((colorStep 𝓜)^[k] B₀) = (rowColorStep 𝓜)^[k] (projectRows B₀) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', projectRows_colorStep, ih]

/-- Correspondence between iterated `colorStep` on `Fin (max p q)` and iterated `rowColorStep`
on `Fin p`. -/
private lemma mem_colorStep_iterate_iff {p q : ℕ} (𝓜 : PatternMatrix (Fin p) (Fin q))
    (B₀ : Finset (Fin (max p q))) (k : ℕ) (v : Fin (max p q)) :
    v ∈ (colorStep 𝓜)^[k] B₀ ↔
      v ∈ B₀ ∨ ∃ hv : v.1 < p, ⟨v.1, hv⟩ ∈ (rowColorStep 𝓜)^[k] (projectRows B₀) := by
  induction k generalizing v with
  | zero =>
    simp only [Function.iterate_zero, id_eq, projectRows, Finset.mem_filter, Finset.mem_univ,
      true_and]
    exact ⟨fun hv ↦ Or.inl hv, fun h ↦ by rcases h with hv | ⟨_, hv⟩ <;> simpa using hv⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', mem_colorStep_iff, ih v]
    simp_rw [mem_rowColorStep_iff]
    constructor
    · rintro ((hv | ⟨hv, hrow⟩) | ⟨i, h⟩)
      · exact Or.inl hv
      · exact Or.inr ⟨hv, Or.inl hrow⟩
      · obtain ⟨hi, hv, hcol⟩ :=
          (uniqueWhiteOutNeighbor_and_star_iff_columnForces 𝓜 ((colorStep 𝓜)^[k] B₀) i v).mp h
        rw [projectRows_colorStep_iterate] at hcol
        exact Or.inr ⟨hv, Or.inr ⟨⟨i.1, hi⟩, hcol⟩⟩
    · rintro (hv | ⟨hv, hrow | ⟨i, hcol⟩⟩)
      · exact Or.inl (Or.inl hv)
      · exact Or.inl (Or.inr ⟨hv, hrow⟩)
      · rw [← projectRows_colorStep_iterate] at hcol
        exact Or.inr ⟨⟨i.1, lt_of_lt_of_le i.2 (Nat.le_max_right p q)⟩,
          (uniqueWhiteOutNeighbor_and_star_iff_columnForces 𝓜 ((colorStep 𝓜)^[k] B₀) _ v).mpr
            ⟨i.2, hv, hcol⟩⟩

/-- Correspondence between `derivedSetFrom` on `Fin (max p q)` and `rowDerivedSetFrom` on `Fin p`
for an arbitrary initial black vertex set `B₀`. -/
theorem mem_derivedSetFrom_iff {p q : ℕ} (𝓜 : PatternMatrix (Fin p) (Fin q))
    (B₀ : Finset (Fin (max p q))) (v : Fin (max p q)) :
    v ∈ derivedSetFrom 𝓜 B₀ ↔
      v ∈ B₀ ∨ ∃ hv : v.1 < p, ⟨v.1, hv⟩ ∈ rowDerivedSetFrom 𝓜
        (Finset.univ.filter fun r : Fin p ↦
          ⟨r.1, lt_of_lt_of_le r.2 (Nat.le_max_left p q)⟩ ∈ B₀) := by
  rw [derivedSetFrom_def, mem_colorStep_iterate_iff,
    rowColorStep_iterate_eq_rowDerivedSetFrom 𝓜 (projectRows B₀)
      (by rw [Fintype.card_fin]; exact Nat.le_max_left p q)]
  rfl

/-- Exact correspondence between the graph derived set `derivedSet 𝓜` on `Fin (max p q)` and
the polymorphic row derived set `rowDerivedSet 𝓜` on `Fin p`. -/
theorem mem_derivedSet_iff {p q : ℕ} (𝓜 : PatternMatrix (Fin p) (Fin q)) (v : Fin (max p q)) :
    v ∈ derivedSet 𝓜 ↔ ∃ hv : v.1 < p, ⟨v.1, hv⟩ ∈ rowDerivedSet 𝓜 := by
  have h := mem_derivedSetFrom_iff 𝓜 ∅ v
  simpa [derivedSet, rowDerivedSet] using h

/-- Diagonal matrix `D ∈ ℝ^{p × p}` placing `1` at every black row index in `B` and `0`
elsewhere. -/
def blackDiagMatrix {p q : ℕ} (B : Finset (Fin (max p q))) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.diagonal (fun l : Fin p ↦
    if ⟨l.1, lt_of_lt_of_le l.2 (Nat.le_max_left p q)⟩ ∈ B then 1 else 0)

/-- Definitional unfolding of `blackDiagMatrix`. -/
lemma blackDiagMatrix_def {p q : ℕ} (B : Finset (Fin (max p q))) :
    blackDiagMatrix B =
      Matrix.diagonal (fun l : Fin p ↦
        if ⟨l.1, lt_of_lt_of_le l.2 (Nat.le_max_left p q)⟩ ∈ B then 1 else 0) := rfl

/-- Entrywise evaluation of `blackDiagMatrix`. -/
@[simp, grind =] lemma blackDiagMatrix_apply {p q : ℕ} (B : Finset (Fin (max p q)))
    (l₁ l₂ : Fin p) :
    blackDiagMatrix B l₁ l₂ =
      if l₁ = l₂ then (if ⟨l₁.1, lt_of_lt_of_le l₁.2 (Nat.le_max_left p q)⟩ ∈ B then 1 else 0)
      else 0 := by
  obtain rfl | hne := eq_or_ne l₁ l₂
  · simp [blackDiagMatrix]
  · simp [blackDiagMatrix, hne]

/-- Left multiplication against `[M  D]` vanishes iff left multiplication against `M` and `D`
both vanish. -/
private lemma vecMul_fromCols_eq_zero_iff {p q r : Type*} [Fintype p]
    (M : Matrix p q ℝ) (D : Matrix p r ℝ) (z : p → ℝ) :
    z ᵥ* Matrix.fromCols M D = 0 ↔ z ᵥ* M = 0 ∧ z ᵥ* D = 0 := by
  rw [Matrix.vecMul_fromCols]
  constructor
  · intro h
    exact ⟨funext fun c ↦ by simpa using congr_fun h (Sum.inl c),
      funext fun c ↦ by simpa using congr_fun h (Sum.inr c)⟩
  · rintro ⟨h1, h2⟩
    ext (c | c) <;> simp [h1, h2]

/-- Left multiplication against `blackDiagMatrix B` vanishes iff `z` vanishes on `projectRows B`. -/
private lemma vecMul_blackDiagMatrix_eq_zero_iff {p q : ℕ} (B : Finset (Fin (max p q)))
    (z : Fin p → ℝ) :
    z ᵥ* blackDiagMatrix B = 0 ↔ ∀ l ∈ projectRows B, z l = 0 := by
  rw [blackDiagMatrix_def, funext_iff]
  simp_rw [Matrix.vecMul_diagonal, Pi.zero_apply, projectRows, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · intro h l hl; simpa [hl] using h l
  · intro h l; split_ifs with hl
    · rw [h l hl, zero_mul]
    · exact mul_zero _

/-- Black-vertex diagonal forcing invariance: if `j` is the unique white out-neighbor of `i` in
$G(\mathcal{M})$ along a star edge `(i, j) ∈ starEdges 𝓜`, then adjoining `e_j e_jᵀ` to
`blackDiagMatrix B` leaves the left kernel of `[M  D]` unchanged for every realization
`M ∈ patternClass 𝓜`. -/
theorem vecMul_fromCols_blackDiagMatrix_iff {p q : ℕ} {𝓜 : PatternMatrix (Fin p) (Fin q)}
    {B : Finset (Fin (max p q))} {i : Fin (max p q)} {j : Fin p}
    (huniq : HasUniqueWhiteOutNeighbor 𝓜 B i ⟨j.1, lt_of_lt_of_le j.2 (Nat.le_max_left p q)⟩)
    (hstar : (i, ⟨j.1, lt_of_lt_of_le j.2 (Nat.le_max_left p q)⟩) ∈ starEdges 𝓜)
    {M : Matrix (Fin p) (Fin q) ℝ} (hM : M ∈ patternClass 𝓜) (z : Fin p → ℝ) :
    z ᵥ* Matrix.fromCols M (blackDiagMatrix B) = 0 ↔
      z ᵥ* Matrix.fromCols M
        (blackDiagMatrix B + Matrix.vecMulVec (Pi.single j 1) (Pi.single j 1)) = 0 := by
  have hsingle_vecMul : z ᵥ* Matrix.vecMulVec (Pi.single j (1 : ℝ)) (Pi.single j 1) =
      z j • Pi.single j 1 := by
    ext k
    simp [Matrix.vecMul, dotProduct, Matrix.vecMulVec_apply, Pi.single_apply, Finset.sum_ite_eq']
  rw [vecMul_fromCols_eq_zero_iff, vecMul_fromCols_eq_zero_iff]
  constructor
  · rintro ⟨hzM, hzD⟩
    refine ⟨hzM, ?_⟩
    obtain ⟨_, _, hcol⟩ := (uniqueWhiteOutNeighbor_and_star_iff_columnForces 𝓜 B i _).mp
      ⟨huniq, hstar⟩
    have hzj : z j = 0 := vecMul_eq_zero_at_of_columnForces hcol hM hzM
      ((vecMul_blackDiagMatrix_eq_zero_iff B z).mp hzD)
    rw [Matrix.vecMul_add, hzD, hsingle_vecMul, hzj, zero_smul, add_zero]
  · rintro ⟨hzM, hzsum⟩
    refine ⟨hzM, (vecMul_blackDiagMatrix_eq_zero_iff B z).mpr fun l hl ↦ ?_⟩
    have hle := congr_fun hzsum l
    rw [Matrix.vecMul_add, Pi.add_apply, hsingle_vecMul, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply, blackDiagMatrix_def, Matrix.vecMul_diagonal] at hle
    have hlj : l ≠ j := by
      intro hEq
      subst hEq
      exact huniq.1 (Finset.mem_filter.mp hl).2
    have hlB : ⟨l.1, lt_of_lt_of_le l.2 (Nat.le_max_left p q)⟩ ∈ B :=
      (Finset.mem_filter.mp hl).2
    simpa [hlB, hlj] using hle

/-- Iterated black-vertex diagonal invariance: adjoining all black rows in `derivedSetFrom 𝓜 B₀`
to `blackDiagMatrix B₀` leaves the left kernel of `[M  D]` unchanged. -/
theorem vecMul_fromCols_blackDiagMatrix_derivedSetFrom_iff {p q : ℕ}
    {𝓜 : PatternMatrix (Fin p) (Fin q)} (B₀ : Finset (Fin (max p q)))
    {M : Matrix (Fin p) (Fin q) ℝ} (hM : M ∈ patternClass 𝓜) (z : Fin p → ℝ) :
    z ᵥ* Matrix.fromCols M (blackDiagMatrix B₀) = 0 ↔
      z ᵥ* Matrix.fromCols M (blackDiagMatrix (derivedSetFrom 𝓜 B₀)) = 0 := by
  rw [vecMul_fromCols_eq_zero_iff, vecMul_fromCols_eq_zero_iff,
    vecMul_blackDiagMatrix_eq_zero_iff, vecMul_blackDiagMatrix_eq_zero_iff, derivedSetFrom_def,
    projectRows_colorStep_iterate,
    rowColorStep_iterate_eq_rowDerivedSetFrom 𝓜 (projectRows B₀)
      (by rw [Fintype.card_fin]; exact Nat.le_max_left p q)]
  exact vecMul_eq_zero_forall_rowDerivedSetFrom_iff hM z

/-- Graph-theoretic full row rank criterion: `𝓜` has full row rank if and only if
`derivedSet 𝓜` equals the set of all row vertices `{v : Fin (max p q) | v.1 < p}`. -/
theorem hasFullRowRank_iff_derivedSet {p q : ℕ} (𝓜 : PatternMatrix (Fin p) (Fin q)) :
    HasFullRowRank 𝓜 ↔ derivedSet 𝓜 = Finset.univ.filter (fun v : Fin (max p q) ↦ v.1 < p) := by
  rw [hasFullRowRank_iff_rowDerivedSet_eq_univ, Finset.eq_univ_iff_forall, Finset.ext_iff]
  constructor
  · intro h v
    simp only [mem_derivedSet_iff, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨hv, _⟩ ↦ hv, fun hv ↦ ⟨hv, h ⟨v.1, hv⟩⟩⟩
  · intro h r
    have hr := (h ⟨r.1, lt_of_lt_of_le r.2 (Nat.le_max_left p q)⟩).mpr
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.2⟩)
    obtain ⟨_, hmem⟩ := (mem_derivedSet_iff 𝓜 _).mp hr
    exact hmem

/-- Vertical stacking of two `Fin`-indexed pattern matrices `𝓜` and `𝓝` with the same column
dimension into a `Fin (p₁ + p₂) × Fin q` pattern matrix. -/
def stackFinRows {p₁ p₂ q : ℕ} (𝓜 : PatternMatrix (Fin p₁) (Fin q))
    (𝓝 : PatternMatrix (Fin p₂) (Fin q)) : PatternMatrix (Fin (p₁ + p₂)) (Fin q) :=
  (Matrix.fromRows 𝓜 𝓝).submatrix finSumFinEquiv.symm id

/-- Definitional unfolding of `stackFinRows`. -/
lemma stackFinRows_def {p₁ p₂ q : ℕ} (𝓜 : PatternMatrix (Fin p₁) (Fin q))
    (𝓝 : PatternMatrix (Fin p₂) (Fin q)) :
    stackFinRows 𝓜 𝓝 = (Matrix.fromRows 𝓜 𝓝).submatrix finSumFinEquiv.symm id := rfl

/-- Evaluation of `stackFinRows` on the top block rows. -/
lemma stackFinRows_apply_castAdd {p₁ p₂ q : ℕ} (𝓜 : PatternMatrix (Fin p₁) (Fin q))
    (𝓝 : PatternMatrix (Fin p₂) (Fin q)) (i : Fin p₁) (j : Fin q) :
    stackFinRows 𝓜 𝓝 (Fin.castAdd p₂ i) j = 𝓜 i j := by
  simp [stackFinRows]

/-- Evaluation of `stackFinRows` on the bottom block rows. -/
lemma stackFinRows_apply_natAdd {p₁ p₂ q : ℕ} (𝓜 : PatternMatrix (Fin p₁) (Fin q))
    (𝓝 : PatternMatrix (Fin p₂) (Fin q)) (i : Fin p₂) (j : Fin q) :
    stackFinRows 𝓜 𝓝 (Fin.natAdd p₁ i) j = 𝓝 i j := by
  simp [stackFinRows]

/-- Graph-theoretic characterization of pattern vector independence: a single-row pattern vector
`𝓜` is independent of `𝓝` if and only if the first vertex `0` lies in the derived set
`derivedSet (stackFinRows 𝓜 𝓝)`. -/
theorem isPatternIndependent_iff_mem_derivedSet {q r : ℕ}
    (𝓜 : PatternMatrix (Fin 1) (Fin q)) (𝓝 : PatternMatrix (Fin r) (Fin q)) :
    IsPatternIndependent 𝓜 𝓝 ↔ ⟨0, by omega⟩ ∈ derivedSet (stackFinRows 𝓜 𝓝) := by
  rw [isPatternIndependent_iff_mem_rowDerivedSet, mem_derivedSet_iff]
  have hsub : (⟨0, by omega⟩ : Fin (1 + r)) ∈ rowDerivedSet (stackFinRows 𝓜 𝓝) ↔
      Sum.inl 0 ∈ rowDerivedSet (Matrix.fromRows 𝓜 𝓝) := by
    have h0 : finSumFinEquiv.symm (⟨0, by omega⟩ : Fin (1 + r)) = Sum.inl 0 := by
      rw [Equiv.symm_apply_eq]; rfl
    rw [stackFinRows_def, ← h0]
    exact mem_rowDerivedSet_submatrix_iff finSumFinEquiv.symm (Equiv.refl (Fin q))
      (Matrix.fromRows 𝓜 𝓝) ⟨0, by omega⟩
  rw [← hsub]
  dsimp
  exact ⟨fun h ↦ ⟨by omega, h⟩, fun ⟨_, h⟩ ↦ h⟩

/-! ### 4. Computability check on the $5 \times 4$ running example -/

/-- Sanity check confirming kernel `decide` evaluation of `derivedSet` on a $5 \times 4$ pattern
matrix. -/
private theorem derivedSet_running_example_decide :
    let 𝓜 : PatternMatrix (Fin 5) (Fin 4) := Matrix.of ![
      ![0, .star, 0, 0],
      ![.star, .star, .star, 0],
      ![0, 0, 0, .star],
      ![.star, 0, 0, 0],
      ![.star, 0, 0, 0]
    ]
    derivedSet 𝓜 = {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩} := by
  decide

end Papers.arxiv_2012_09087
