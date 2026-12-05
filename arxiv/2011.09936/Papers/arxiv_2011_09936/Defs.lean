module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amir Dahari, Nati Linial, "Hyperpaths", arXiv:2011.09936 (arXiv:2011.09936v1),
https://arxiv.org/abs/2011.09936. Original paper copyright (c) 2020 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.AlgebraicTopology.SimplicialComplex.Hypertree
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic

/-!
# Algebraic Simplicial Complexes `X_{d, n, c}` and Boundary Operators for Hyperpaths

Core definitions and foundational properties for the algebraically defined `d`-dimensional
simplicial complexes `X_{d, n, c}` over `𝔽_n = ZMod n` introduced by Dahari and Linial in
*Hyperpaths* (`arXiv:2011.09936v1`).

## Main declarations

- `Papers.arxiv_2011_09936.instLinearOrderZMod`,
  `Papers.arxiv_2011_09936.zmod_lt_iff_val_lt`,
  `Papers.arxiv_2011_09936.zmod_le_iff_val_le`,
  `Papers.arxiv_2011_09936.rank_boundaryMatrix_congr_linearOrder`,
  `Papers.arxiv_2011_09936.isHypertree_congr_linearOrder`,
  `Papers.arxiv_2011_09936.isHyperpath_congr_linearOrder`.
- `Papers.arxiv_2011_09936.IsLinearHyperpathFace`,
  `Papers.arxiv_2011_09936.isLinearHyperpathFace_iff`,
  `Papers.arxiv_2011_09936.isLinearHyperpathFace_iff_exists_order`,
  `Papers.arxiv_2011_09936.isLinearHyperpathFace_three_iff`,
  `Papers.arxiv_2011_09936.unique_special_vertex_of_ne_one`,
  `Papers.arxiv_2011_09936.specialVertex`.
- `Papers.arxiv_2011_09936.hyperpathComplex`,
  `Papers.arxiv_2011_09936.mem_hyperpathComplex_iff`,
  `Papers.arxiv_2011_09936.mem_hyperpathComplex_iff_of_pos`,
  `Papers.arxiv_2011_09936.isAtMostDim_hyperpathComplex`,
  `Papers.arxiv_2011_09936.hasFullSkeleton_hyperpathComplex`,
  `Papers.arxiv_2011_09936.decidableMemHyperpathComplex`.
- `Papers.arxiv_2011_09936.hyperpathComplex_smul_mem`,
  `Papers.arxiv_2011_09936.hyperpathComplexUnitsEquiv`.
- `Papers.arxiv_2011_09936.boundaryOperatorMatrix`,
  `Papers.arxiv_2011_09936.boundaryOperatorMatrixTwo`,
  `Papers.arxiv_2011_09936.boundaryOperatorMatrix_two`.

## Source correspondence

- `arXiv:2011.09936v1`, Section 1:
  - Definition 1.2 (`X_{d, n, c}`, lines 80–82): `IsLinearHyperpathFace`,
    `isLinearHyperpathFace_iff_exists_order`, `hyperpathComplex`,
    `mem_hyperpathComplex_iff_of_pos`, `isAtMostDim_hyperpathComplex`,
    `hasFullSkeleton_hyperpathComplex`.
  - Uniqueness of the `c`-weighted coordinate when `c ≠ 1` (line 91):
    `unique_special_vertex_of_ne_one`, `specialVertex`, `specialVertex_mem`,
    `specialVertex_spec`, `specialVertex_eq`.
  - Boundary operator matrix `A_{n, c}` for `X_{2, n, c}` (lines 123, 171, 182):
    `instLinearOrderZMod`, `boundaryOperatorMatrix`, `boundaryOperatorMatrixTwo`,
    `boundaryOperatorMatrix_two`.
- `arXiv:2011.09936v1`, Section 3.2 (lines 489–493):
  - Multiplicative group action of `𝔽_n^*` on faces of `X_{d, n, c}`:
    `isLinearHyperpathFace_image_units_smul`, `hyperpathComplex_smul_mem`,
    `hyperpathComplexUnitsEquiv`.

## Formalization Notes

None in this module (see `SimplicialPrelims` for the `c = 1` divisibility condition in Claim 1.3).
-/

@[expose] public section

namespace Papers.arxiv_2011_09936

open AbstractSimplicialComplex

/-- Scoped canonical linear order `0 < 1 < ⋯ < n - 1` on `ZMod n` for `[NeZero n]`, induced from
`ZMod.val : ZMod n → ℕ`. Matches the vertex ordering `V = {0, …, n - 1} = 𝔽_n` of the paper. -/
scoped instance instLinearOrderZMod (n : ℕ) [NeZero n] : LinearOrder (ZMod n) :=
  LinearOrder.lift' ZMod.val (ZMod.val_injective n)

/-- Under `open scoped Papers.arxiv_2011_09936`, strict inequality on `ZMod n` compares canonical
representatives in `{0, …, n - 1}`. -/
@[scoped simp, scoped grind =]
theorem zmod_lt_iff_val_lt {n : ℕ} [NeZero n] {u v : ZMod n} :
    u < v ↔ u.val < v.val :=
  Iff.rfl

/-- Under `open scoped Papers.arxiv_2011_09936`, non-strict inequality on `ZMod n` compares
canonical representatives in `{0, …, n - 1}`. -/
@[scoped simp, scoped grind =]
theorem zmod_le_iff_val_le {n : ℕ} [NeZero n] {u v : ZMod n} :
    u ≤ v ↔ u.val ≤ v.val :=
  Iff.rfl

/-! ### 1. Linear-order invariance of hypertrees and hyperpaths -/

section OrderInvariance

/-- Reorienting vertices by changing the `LinearOrder` on a finite vertex set `ι` multiplies rows
and columns of the rational boundary matrix by `±1` signs (`Equiv.Perm.sign`), preserving its rank
and hence top Betti vanishing. -/
theorem rank_boundaryMatrix_congr_linearOrder {ι : Type*} [Finite ι]
    (l₁ l₂ : LinearOrder ι) (K : AbstractSimplicialComplex ι) (d : ℕ)
    [Fintype (K.RealizationCell (d + 1))] :
    (@boundaryMatrix ι l₁ K ℚ _ d).rank = (@boundaryMatrix ι l₂ K ℚ _ d).rank := by
  classical
  let _ : Fintype (K.RealizationCell d) := Fintype.ofFinite _
  have hexists_perm : ∀ {m : ℕ} (c : K.RealizationCell m),
      ∃ π : Equiv.Perm (Fin (m + 1)),
        (@RealizationCell.vertexEmbedding ι l₁ K m c : Fin (m + 1) → ι) =
          (@RealizationCell.vertexEmbedding ι l₂ K m c : Fin (m + 1) → ι) ∘ π := by
    intro m c
    let e₁ := @RealizationCell.vertexEmbedding ι l₁ K m c
    let e₂ := @RealizationCell.vertexEmbedding ι l₂ K m c
    have hmem₁ : ∀ x ∈ c.1.1, ∃ i : Fin (m + 1), e₁ i = x := fun x hx ↦ by
      have h := @RealizationCell.image_vertexEmbedding ι l₁ K m c
      have hx' : x ∈ @Finset.image _ _ l₁.toDecidableEq e₁ Finset.univ := h.symm ▸ hx
      obtain ⟨i, -, rfl⟩ := @Finset.mem_image _ _ l₁.toDecidableEq _ _ _ |>.mp hx'
      exact ⟨i, rfl⟩
    have hmem₂ : ∀ x ∈ c.1.1, ∃ i : Fin (m + 1), e₂ i = x := fun x hx ↦ by
      have h := @RealizationCell.image_vertexEmbedding ι l₂ K m c
      have hx' : x ∈ @Finset.image _ _ l₂.toDecidableEq e₂ Finset.univ := h.symm ▸ hx
      obtain ⟨i, -, rfl⟩ := @Finset.mem_image _ _ l₂.toDecidableEq _ _ _ |>.mp hx'
      exact ⟨i, rfl⟩
    let f₁ : Fin (m + 1) ≃ c.1.1 :=
      Equiv.ofBijective (fun i ↦ ⟨e₁ i, @RealizationCell.vertexEmbedding_mem ι l₁ K m c i⟩)
        ⟨fun i j hij ↦ e₁.injective (congrArg Subtype.val hij),
          fun ⟨x, hx⟩ ↦ let ⟨i, hi⟩ := hmem₁ x hx; ⟨i, Subtype.ext hi⟩⟩
    let f₂ : Fin (m + 1) ≃ c.1.1 :=
      Equiv.ofBijective (fun i ↦ ⟨e₂ i, @RealizationCell.vertexEmbedding_mem ι l₂ K m c i⟩)
        ⟨fun i j hij ↦ e₂.injective (congrArg Subtype.val hij),
          fun ⟨x, hx⟩ ↦ let ⟨i, hi⟩ := hmem₂ x hx; ⟨i, Subtype.ext hi⟩⟩
    refine ⟨f₁.trans f₂.symm, ?_⟩
    ext i
    change e₁ i = e₂ (f₂.symm (f₁ i))
    exact (congrArg Subtype.val (f₂.apply_symm_apply (f₁ i))).symm
  let permD (τ : K.RealizationCell d) : Equiv.Perm (Fin (d + 1)) := (hexists_perm τ).choose
  have hpermD (τ : K.RealizationCell d) :
      (@RealizationCell.vertexEmbedding ι l₁ K d τ : Fin (d + 1) → ι) =
        (@RealizationCell.vertexEmbedding ι l₂ K d τ : Fin (d + 1) → ι) ∘ permD τ :=
    (hexists_perm τ).choose_spec
  let permD1 (σ : K.RealizationCell (d + 1)) : Equiv.Perm (Fin (d + 2)) := (hexists_perm σ).choose
  have hpermD1 (σ : K.RealizationCell (d + 1)) :
      (@RealizationCell.vertexEmbedding ι l₁ K (d + 1) σ : Fin (d + 2) → ι) =
        (@RealizationCell.vertexEmbedding ι l₂ K (d + 1) σ : Fin (d + 2) → ι) ∘ permD1 σ :=
    (hexists_perm σ).choose_spec
  let rSign : K.RealizationCell d → ℚ := fun τ ↦ ((Equiv.Perm.sign (permD τ) : ℤ) : ℚ)
  let cSign : K.RealizationCell (d + 1) → ℚ := fun σ ↦ ((Equiv.Perm.sign (permD1 σ) : ℤ) : ℚ)
  have hrUnit : ∀ τ, IsUnit (rSign τ) := fun τ ↦ by
    rcases Int.units_eq_one_or (Equiv.Perm.sign (permD τ)) with h | h <;>
      simp [rSign, h]
  have hcUnit : ∀ σ, IsUnit (cSign σ) := fun σ ↦ by
    rcases Int.units_eq_one_or (Equiv.Perm.sign (permD1 σ)) with h | h <;>
      simp [cSign, h]
  have hmat : @boundaryMatrix ι l₁ K ℚ _ d =
      Matrix.diagonal rSign * (@boundaryMatrix ι l₂ K ℚ _ d) * Matrix.diagonal cSign := by
    ext τ σ
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, @boundaryMatrix_apply ι l₁ K ℚ _ d,
      @boundaryMatrix_apply ι l₂ K ℚ _ d]
    by_cases hsub : τ.1.1 ⊆ σ.1.1
    · obtain ⟨j₁, hj₁⟩ := (@RealizationCell.exists_face_eq_iff_subset ι l₁ K d σ τ).mpr hsub
      subst hj₁
      let j₂ : Fin (d + 2) := permD1 σ j₁
      have hface_eq : @RealizationCell.face ι l₁ K d σ j₁ =
          @RealizationCell.face ι l₂ K d σ j₂ := by
        apply RealizationCell.ext
        ext x
        rw [@RealizationCell.face_val ι l₁ K d σ j₁, @RealizationCell.face_val ι l₂ K d σ j₂,
          @Finset.mem_erase _ l₁.toDecidableEq, @Finset.mem_erase _ l₂.toDecidableEq,
          congrFun (hpermD1 σ) j₁]
        rfl
      rw [@TauCeti.OrderedSimplicialChain.boundaryCell_apply_face ι l₁ K ℚ _ d σ j₁]
      have hrhs : (@TauCeti.OrderedSimplicialChain.boundaryCell ι l₂ K ℚ _ d σ)
            (@RealizationCell.face ι l₁ K d σ j₁) = (-1 : ℚ) ^ (j₂ : ℕ) := by
        rw [hface_eq]
        exact @TauCeti.OrderedSimplicialChain.boundaryCell_apply_face ι l₂ K ℚ _ d σ j₂
      rw [hrhs]
      let τ₁ := @RealizationCell.face ι l₁ K d σ j₁
      have hemb : (@RealizationCell.vertexEmbedding ι l₂ K (d + 1) σ : Fin (d + 2) → ι) ∘
          (j₂.succAbove ∘ permD τ₁) =
          (@RealizationCell.vertexEmbedding ι l₂ K (d + 1) σ : Fin (d + 2) → ι) ∘
            (permD1 σ ∘ j₁.succAbove) := by
        have h1 : (@RealizationCell.vertexEmbedding ι l₁ K d τ₁ : Fin (d + 1) → ι) =
            (@RealizationCell.vertexEmbedding ι l₁ K (d + 1) σ : Fin (d + 2) → ι) ∘
              j₁.succAbove :=
          @RealizationCell.vertexEmbedding_face ι l₁ K d σ j₁
        have h2 : (@RealizationCell.vertexEmbedding ι l₂ K d (@RealizationCell.face ι l₂ K d σ j₂) :
              Fin (d + 1) → ι) =
            (@RealizationCell.vertexEmbedding ι l₂ K (d + 1) σ : Fin (d + 2) → ι) ∘
              j₂.succAbove :=
          @RealizationCell.vertexEmbedding_face ι l₂ K d σ j₂
        have h2' : (@RealizationCell.vertexEmbedding ι l₂ K d τ₁ : Fin (d + 1) → ι) =
            (@RealizationCell.vertexEmbedding ι l₂ K (d + 1) σ : Fin (d + 2) → ι) ∘
              j₂.succAbove := by
          dsimp only [τ₁]
          rw [hface_eq]
          exact h2
        calc (@RealizationCell.vertexEmbedding ι l₂ K (d + 1) σ : Fin (d + 2) → ι) ∘
              (j₂.succAbove ∘ permD τ₁)
            = ((@RealizationCell.vertexEmbedding ι l₂ K (d + 1) σ : Fin (d + 2) → ι) ∘
                j₂.succAbove) ∘ permD τ₁ := rfl
          _ = (@RealizationCell.vertexEmbedding ι l₂ K d τ₁ : Fin (d + 1) → ι) ∘ permD τ₁ := by
                rw [← h2']
          _ = (@RealizationCell.vertexEmbedding ι l₁ K d τ₁ : Fin (d + 1) → ι) := (hpermD τ₁).symm
          _ = (@RealizationCell.vertexEmbedding ι l₁ K (d + 1) σ : Fin (d + 2) → ι) ∘
                j₁.succAbove := h1
          _ = (@RealizationCell.vertexEmbedding ι l₂ K (d + 1) σ : Fin (d + 2) → ι) ∘
                (permD1 σ ∘ j₁.succAbove) := by
                rw [hpermD1 σ]; rfl
      have hfun_eq : j₂.succAbove ∘ permD τ₁ = permD1 σ ∘ j₁.succAbove := by
        ext i
        exact congrArg Fin.val
          ((@RealizationCell.vertexEmbedding ι l₂ K (d + 1) σ).injective (congrFun hemb i))
      let q : Equiv.Perm (Fin (d + 2)) := j₂.cycleRange * permD1 σ * j₁.cycleRange.symm
      have hq0 : q 0 = 0 := by
        change j₂.cycleRange (permD1 σ (j₁.cycleRange.symm 0)) = 0
        rw [Fin.cycleRange_symm_zero]
        exact Fin.cycleRange_self j₂
      have hq_succ : ∀ i : Fin (d + 1), q i.succ = (permD τ₁ i).succ := by
        intro i
        change j₂.cycleRange (permD1 σ (j₁.cycleRange.symm i.succ)) = (permD τ₁ i).succ
        have hc1 : j₁.cycleRange.symm i.succ = j₁.succAbove i :=
          j₁.cycleRange.injective (by simp)
        rw [hc1, ← Function.comp_apply (f := permD1 σ) (g := j₁.succAbove),
          ← hfun_eq, Function.comp_apply, Fin.cycleRange_succAbove]
      have hq_eq : q = Equiv.Perm.decomposeFin.symm (0, permD τ₁) := by
        ext k
        refine Fin.cases ?_ ?_ k
        · simp [hq0]
        · intro i
          simp [hq_succ i]
      have hsign_q : Equiv.Perm.sign q = Equiv.Perm.sign (permD τ₁) := by
        rw [hq_eq, Equiv.Perm.decomposeFin.symm_sign]
        simp
      have hsign_j₁_symm : Equiv.Perm.sign j₁.cycleRange.symm = (-1 : ℤˣ) ^ (j₁ : ℕ) := by
        have hmul : Equiv.Perm.sign (j₁.cycleRange.symm * j₁.cycleRange) = 1 := by simp
        rw [map_mul, Fin.sign_cycleRange] at hmul
        have hneg_sq : (-1 : ℤˣ) ^ 2 = 1 := by decide
        have hself : ((-1 : ℤˣ) ^ (j₁ : ℕ)) * ((-1 : ℤˣ) ^ (j₁ : ℕ)) = 1 := by
          rw [← pow_add, ← two_mul, pow_mul, hneg_sq, one_pow]
        exact mul_right_cancel (hmul.trans hself.symm)
      have hsign_rel : Equiv.Perm.sign (permD τ₁) =
          (-1 : ℤˣ) ^ (j₂ : ℕ) * Equiv.Perm.sign (permD1 σ) * (-1 : ℤˣ) ^ (j₁ : ℕ) := by
        rw [← hsign_q]
        simp only [q, map_mul, Fin.sign_cycleRange, hsign_j₁_symm]
      have hsign_rat : rSign τ₁ * (-1 : ℚ) ^ (j₂ : ℕ) * cSign σ = (-1 : ℚ) ^ (j₁ : ℕ) := by
        have hcast : ((Equiv.Perm.sign (permD τ₁) : ℤ) : ℚ) =
            ((-1 : ℚ) ^ (j₂ : ℕ)) * ((Equiv.Perm.sign (permD1 σ) : ℤ) : ℚ) *
              ((-1 : ℚ) ^ (j₁ : ℕ)) := by
          have hz := congrArg (fun u : ℤˣ ↦ ((u : ℤ) : ℚ)) hsign_rel
          simpa [Units.val_mul, Units.val_pow_eq_pow_val] using hz
        dsimp only [rSign, cSign]
        rw [hcast]
        have hsq : (-1 : ℚ) ^ (j₂ : ℕ) * (-1 : ℚ) ^ (j₂ : ℕ) = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
        calc (-1 : ℚ) ^ (j₂ : ℕ) * ((Equiv.Perm.sign (permD1 σ) : ℤ) : ℚ) * (-1 : ℚ) ^ (j₁ : ℕ) *
              (-1 : ℚ) ^ (j₂ : ℕ) * ((Equiv.Perm.sign (permD1 σ) : ℤ) : ℚ)
            = ((-1 : ℚ) ^ (j₂ : ℕ) * (-1 : ℚ) ^ (j₂ : ℕ)) *
                (((Equiv.Perm.sign (permD1 σ) : ℤ) : ℚ) *
                  ((Equiv.Perm.sign (permD1 σ) : ℤ) : ℚ)) *
                (-1 : ℚ) ^ (j₁ : ℕ) := by ring
          _ = 1 * 1 * (-1 : ℚ) ^ (j₁ : ℕ) := by
                rw [hsq]
                rcases Int.units_eq_one_or (Equiv.Perm.sign (permD1 σ)) with h | h <;> simp [h]
          _ = (-1 : ℚ) ^ (j₁ : ℕ) := by ring
      exact hsign_rat.symm
    · rw [@TauCeti.OrderedSimplicialChain.boundaryCell_apply_eq_zero_of_not_subset ι l₁ K ℚ _ d
          σ τ hsub,
        @TauCeti.OrderedSimplicialChain.boundaryCell_apply_eq_zero_of_not_subset ι l₂ K ℚ _ d
          σ τ hsub]
      ring
  rw [hmat]
  exact rank_diagonal_mul_mul_diagonal_of_isUnit _ rSign cSign hrUnit hcUnit

/-- Being a `d`-dimensional hypertree is independent of the choice of `LinearOrder` on the finite
vertex set `ι`. -/
theorem isHypertree_congr_linearOrder {ι : Type*} [Fintype ι]
    (l₁ l₂ : LinearOrder ι) (K : AbstractSimplicialComplex ι) (d : ℕ) :
    @IsHypertree ι l₁ _ K d ↔ @IsHypertree ι l₂ _ K d := by
  classical
  let _ : Fintype (K.RealizationCell (d - 1)) := Fintype.ofFinite _
  let _ : Fintype (K.RealizationCell (d - 1 + 1)) := Fintype.ofFinite _
  by_cases hbase : 1 ≤ d ∧ K.IsAtMostDim d ∧ K.HasFullSkeleton (d - 1) ∧
      Nat.card (K.RealizationCell d) = (Fintype.card ι - 1).choose d
  · rcases hbase with ⟨hd, hdim, hskel, hcard⟩
    rw [@isHypertree_iff_rank_boundaryMatrix ι l₁ _ K d hd hdim hskel hcard,
      @isHypertree_iff_rank_boundaryMatrix ι l₂ _ K d hd hdim hskel hcard,
      rank_boundaryMatrix_congr_linearOrder l₁ l₂ K (d - 1)]
  · constructor <;> intro h
    · rw [@isHypertree_def ι l₁] at h
      exact False.elim (hbase ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩)
    · rw [@isHypertree_def ι l₂] at h
      exact False.elim (hbase ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩)

/-- Being a `d`-dimensional hyperpath is independent of the choice of `LinearOrder` on the finite
vertex set `ι`. -/
theorem isHyperpath_congr_linearOrder {ι : Type*} [Fintype ι]
    (l₁ l₂ : LinearOrder ι) (K : AbstractSimplicialComplex ι) (d : ℕ) :
    @IsHyperpath ι l₁ _ K d ↔ @IsHyperpath ι l₂ _ K d := by
  rw [@isHyperpath_def ι l₁, @isHyperpath_def ι l₂,
    isHypertree_congr_linearOrder l₁ l₂ K d]

end OrderInvariance

/-! ### 2. Linear hyperpath face predicate and uniqueness of the `c`-weighted vertex -/

section HyperpathFaces

/-- A finite subset `σ ⊆ ZMod n` satisfies the linear `c`-weighted zero-sum equation
`c x_d + ∑_{j < d} x_j = 0` for some ordering of `σ` if and only if there exists a vertex `y ∈ σ`
such that `(c - 1) * y + ∑ x ∈ σ, x = 0`. -/
def IsLinearHyperpathFace {n : ℕ} (c : ZMod n) (σ : Finset (ZMod n)) : Prop :=
  ∃ y ∈ σ, (c - 1) * y + ∑ x ∈ σ, x = 0

/-- Definitional characterization of `AbstractSimplicialComplex.IsLinearHyperpathFace`. -/
theorem isLinearHyperpathFace_def {n : ℕ} (c : ZMod n) (σ : Finset (ZMod n)) :
    IsLinearHyperpathFace c σ ↔ ∃ y ∈ σ, (c - 1) * y + ∑ x ∈ σ, x = 0 :=
  Iff.rfl

/-- Characterization of `IsLinearHyperpathFace c σ`. -/
@[simp, grind =]
theorem isLinearHyperpathFace_iff {n : ℕ} {c : ZMod n} {σ : Finset (ZMod n)} :
    IsLinearHyperpathFace c σ ↔ ∃ y ∈ σ, (c - 1) * y + ∑ x ∈ σ, x = 0 :=
  Iff.rfl

/-- Equivalence between `IsLinearHyperpathFace c σ` for a `(d + 1)`-element subset `σ` and the
existence of an enumeration `x : Fin (d + 1) ↪ ZMod n` of `σ` satisfying
`c * x_d + ∑_{j < d} x_j = 0` in `ZMod n`. -/
theorem isLinearHyperpathFace_iff_exists_order {n d : ℕ} {c : ZMod n} {σ : Finset (ZMod n)}
    (hcard : σ.card = d + 1) :
    IsLinearHyperpathFace c σ ↔
      ∃ x : Fin (d + 1) ↪ ZMod n,
        Finset.univ.image x = σ ∧
        c * x (Fin.last d) + ∑ j : Fin d, x j.castSucc = 0 := by
  classical
  constructor
  · rintro ⟨y, hy, hsum⟩
    have hcard_erase : (σ.erase y).card = d := by
      rw [Finset.card_erase_of_mem hy, hcard]; omega
    let e₀ : Fin d ≃ (σ.erase y) := (finCongr hcard_erase).symm.trans (σ.erase y).equivFin.symm
    let xFun : Fin (d + 1) → ZMod n := Fin.lastCases y (fun j ↦ (e₀ j).1)
    have hx_inj : Function.Injective xFun := by
      intro i j hij
      induction i using Fin.lastCases with
      | last =>
        induction j using Fin.lastCases with
        | last => rfl
        | cast j =>
          simp only [xFun, Fin.lastCases_last, Fin.lastCases_castSucc] at hij
          exact False.elim ((Finset.mem_erase.mp (e₀ j).2).1 hij.symm)
      | cast i =>
        induction j using Fin.lastCases with
        | last =>
          simp only [xFun, Fin.lastCases_last, Fin.lastCases_castSucc] at hij
          exact False.elim ((Finset.mem_erase.mp (e₀ i).2).1 hij)
        | cast j =>
          simp only [xFun, Fin.lastCases_castSucc] at hij
          exact congrArg Fin.castSucc (e₀.injective (Subtype.ext hij))
    refine ⟨⟨xFun, hx_inj⟩, ?_, ?_⟩
    · ext z
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨i, rfl⟩
        induction i using Fin.lastCases with
        | last => simpa [xFun] using hy
        | cast j => simpa [xFun] using Finset.erase_subset y σ (e₀ j).2
      · intro hz
        by_cases hzy : z = y
        · exact ⟨Fin.last d, by simp [xFun, hzy]⟩
        · exact ⟨(e₀.symm ⟨z, Finset.mem_erase.mpr ⟨hzy, hz⟩⟩).castSucc, by simp [xFun]⟩
    · simp only [Function.Embedding.coeFn_mk, xFun, Fin.lastCases_last, Fin.lastCases_castSucc]
      have hsum_erase : ∑ j : Fin d, (e₀ j).1 = ∑ z ∈ σ.erase y, z := by
        rw [← Finset.sum_coe_sort (σ.erase y)]
        exact e₀.sum_comp (fun z : σ.erase y ↦ (z : ZMod n))
      have hsplit : y + ∑ z ∈ σ.erase y, z = ∑ x ∈ σ, x :=
        Finset.add_sum_erase σ (fun x ↦ x) hy
      rw [hsum_erase]
      rw [← hsplit] at hsum
      linear_combination hsum
  · rintro ⟨x, himg, hsum⟩
    refine ⟨x (Fin.last d), ?_, ?_⟩
    · rw [← himg]
      exact Finset.mem_image_of_mem x (Finset.mem_univ _)
    · have hsum_all : ∑ z ∈ σ, z = x (Fin.last d) + ∑ j : Fin d, x j.castSucc := by
        rw [← himg, Finset.sum_image (fun _ _ _ _ h ↦ x.injective h), Fin.sum_univ_castSucc,
          add_comm]
      rw [hsum_all]
      linear_combination hsum

/-- Explicit `3`-vertex characterization of `IsLinearHyperpathFace`: for `{x₀, x₁, x₂}` of size `3`
(pairwise distinct vertices), `{x₀, x₁, x₂}` satisfies the `c`-weighted zero-sum condition if and
only if `c * x₀ + x₁ + x₂ = 0`, `c * x₁ + x₀ + x₂ = 0`, or `c * x₂ + x₀ + x₁ = 0`. -/
theorem isLinearHyperpathFace_three_iff {n : ℕ} {c x₀ x₁ x₂ : ZMod n}
    (h01 : x₀ ≠ x₁) (h02 : x₀ ≠ x₂) (h12 : x₁ ≠ x₂) :
    IsLinearHyperpathFace c ({x₀, x₁, x₂} : Finset (ZMod n)) ↔
      c * x₀ + x₁ + x₂ = 0 ∨ c * x₁ + x₀ + x₂ = 0 ∨ c * x₂ + x₀ + x₁ = 0 := by
  have hsum : ∑ x ∈ ({x₀, x₁, x₂} : Finset (ZMod n)), x = x₀ + x₁ + x₂ := by
    rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
      Finset.sum_singleton, add_assoc]
  rw [isLinearHyperpathFace_iff, hsum]
  simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left]
  refine or_congr ?_ (or_congr ?_ ?_) <;>
    exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩

/-- When `n` is prime and `c ≠ 1`, the vertex `y ∈ σ` multiplied by `c` in a face of `X_{d, n, c}`
is uniquely determined by the set `σ`. -/
theorem unique_special_vertex_of_ne_one {n : ℕ} [Fact n.Prime] {c : ZMod n} (hc1 : c ≠ 1)
    {σ : Finset (ZMod n)} {y₁ y₂ : ZMod n}
    (hy₁ : (c - 1) * y₁ + ∑ x ∈ σ, x = 0)
    (hy₂ : (c - 1) * y₂ + ∑ x ∈ σ, x = 0) :
    y₁ = y₂ := by
  have hsub : (c - 1) * (y₁ - y₂) = 0 := by linear_combination hy₁ - hy₂
  have hc_sub : c - 1 ≠ 0 := sub_ne_zero.mpr hc1
  exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left hc_sub)

/-- Distinguished `c`-weighted vertex `y ∈ σ` witnessing `IsLinearHyperpathFace c σ`. -/
noncomputable def specialVertex {n : ℕ} {c : ZMod n} {σ : Finset (ZMod n)}
    (h : IsLinearHyperpathFace c σ) : ZMod n :=
  h.choose

/-- The distinguished vertex `specialVertex h` belongs to `σ`. -/
theorem specialVertex_mem {n : ℕ} {c : ZMod n} {σ : Finset (ZMod n)}
    (h : IsLinearHyperpathFace c σ) : specialVertex h ∈ σ :=
  h.choose_spec.1

/-- The distinguished vertex `specialVertex h` satisfies
`(c - 1) * specialVertex h + ∑_{x ∈ σ} x = 0`. -/
theorem specialVertex_spec {n : ℕ} {c : ZMod n} {σ : Finset (ZMod n)}
    (h : IsLinearHyperpathFace c σ) :
    (c - 1) * specialVertex h + ∑ x ∈ σ, x = 0 :=
  h.choose_spec.2

/-- Uniqueness equation for `specialVertex` when `n` is prime and `c ≠ 1`. -/
theorem specialVertex_eq {n : ℕ} [Fact n.Prime] {c : ZMod n} (hc1 : c ≠ 1)
    {σ : Finset (ZMod n)} (h : IsLinearHyperpathFace c σ) {y : ZMod n}
    (hy : (c - 1) * y + ∑ x ∈ σ, x = 0) :
    specialVertex h = y :=
  unique_special_vertex_of_ne_one hc1 (specialVertex_spec h) hy

end HyperpathFaces

/-! ### 3. The algebraic simplicial complex `X_{d, n, c}` -/

section HyperpathComplex

/-- The `d`-dimensional algebraic simplicial complex `X_{d, n, c}` on vertex set `ZMod n`
(Dahari–Linial): for `d ≥ 1`, it has a full `(d - 1)`-dimensional skeleton, and a `(d + 1)`-element
subset `σ ⊆ ZMod n` is a `d`-face if and only if `IsLinearHyperpathFace c σ` holds (equivalently
`c x_d + ∑_{j = 0}^{d - 1} x_j = 0` for some ordering of `σ`). For `d = 0`, `max 1 d = 1` keeps all
singletons as `0`-faces. -/
def hyperpathComplex (d n : ℕ) (c : ZMod n) : AbstractSimplicialComplex (ZMod n) where
  faces := {σ : Finset (ZMod n) |
    σ.Nonempty ∧ (σ.card ≤ max 1 d ∨ (σ.card = d + 1 ∧ IsLinearHyperpathFace c σ))}
  isRelLowerSet_faces := by
    rintro σ ⟨hσne, hσ⟩
    refine ⟨hσne, fun {τ} hτσ hτne ↦ ⟨hτne, ?_⟩⟩
    rcases hσ with hle | ⟨hcard, hlin⟩
    · exact Or.inl ((Finset.card_le_card hτσ).trans hle)
    · by_cases hlt : τ.card ≤ max 1 d
      · exact Or.inl hlt
      · have heq : τ = σ := Finset.eq_of_subset_of_card_le hτσ (by omega)
        exact Or.inr ⟨heq ▸ hcard, heq ▸ hlin⟩
  singleton_mem v := ⟨Finset.singleton_nonempty v, Or.inl (by simp)⟩

/-- Definitional membership characterization for `AbstractSimplicialComplex.hyperpathComplex`. -/
theorem hyperpathComplex_def (d n : ℕ) (c : ZMod n) (σ : Finset (ZMod n)) :
    σ ∈ hyperpathComplex d n c ↔
      σ.Nonempty ∧ (σ.card ≤ max 1 d ∨ (σ.card = d + 1 ∧ IsLinearHyperpathFace c σ)) :=
  Iff.rfl

/-- Membership characterization for `hyperpathComplex d n c`. -/
@[simp, grind =]
theorem mem_hyperpathComplex_iff {d n : ℕ} {c : ZMod n} {σ : Finset (ZMod n)} :
    σ ∈ hyperpathComplex d n c ↔
      σ.Nonempty ∧ (σ.card ≤ max 1 d ∨ (σ.card = d + 1 ∧ IsLinearHyperpathFace c σ)) :=
  Iff.rfl

/-- For `d ≥ 1`, a finite subset `σ ⊆ ZMod n` is a face of `hyperpathComplex d n c` if and only if
`σ` is nonempty and either `σ.card ≤ d` or `σ.card = d + 1` with `IsLinearHyperpathFace c σ`. -/
theorem mem_hyperpathComplex_iff_of_pos {d n : ℕ} (hd : 1 ≤ d) {c : ZMod n}
    {σ : Finset (ZMod n)} :
    σ ∈ hyperpathComplex d n c ↔
      σ.Nonempty ∧ (σ.card ≤ d ∨ (σ.card = d + 1 ∧ IsLinearHyperpathFace c σ)) := by
  rw [mem_hyperpathComplex_iff, Nat.max_eq_right hd]

/-- A `(d + 1)`-element subset `σ ⊆ ZMod n` (with `d ≥ 1`) belongs to `hyperpathComplex d n c` if
and only if `IsLinearHyperpathFace c σ` holds. -/
theorem mem_hyperpathComplex_iff_of_card_eq {d n : ℕ} (hd : 1 ≤ d) {c : ZMod n}
    {σ : Finset (ZMod n)} (hcard : σ.card = d + 1) :
    σ ∈ hyperpathComplex d n c ↔ IsLinearHyperpathFace c σ := by
  rw [mem_hyperpathComplex_iff_of_pos hd]
  have hne : σ.Nonempty := Finset.card_pos.mp (by omega)
  simp [hne, hcard]

/-- Every `d`-cell `σ : (hyperpathComplex d n c).RealizationCell d` with `d ≥ 1` satisfies
`IsLinearHyperpathFace c σ.1.1`. -/
theorem isLinearHyperpathFace_of_realizationCell {d n : ℕ} (hd : 1 ≤ d) {c : ZMod n}
    (σ : (hyperpathComplex d n c).RealizationCell d) :
    IsLinearHyperpathFace c σ.1.1 :=
  (mem_hyperpathComplex_iff_of_card_eq hd σ.2).mp σ.1.2

/-- Decidable membership instance on `IsLinearHyperpathFace c`. -/
instance instDecidablePredIsLinearHyperpathFace {n : ℕ} (c : ZMod n) :
    DecidablePred (IsLinearHyperpathFace c) := fun _ ↦
  decidable_of_iff' _ isLinearHyperpathFace_iff

/-- Decidable membership instance on `hyperpathComplex d n c`. -/
instance decidableMemHyperpathComplex (d n : ℕ) (c : ZMod n) :
    DecidablePred (· ∈ hyperpathComplex d n c) := fun _ ↦
  decidable_of_iff' _ mem_hyperpathComplex_iff

/-- For `d ≥ 1`, `hyperpathComplex d n c` has dimension at most `d`. -/
theorem isAtMostDim_hyperpathComplex {d n : ℕ} (hd : 1 ≤ d) (c : ZMod n) :
    (hyperpathComplex d n c).IsAtMostDim d := by
  intro σ hσ
  rcases ((mem_hyperpathComplex_iff_of_pos hd).mp hσ).2 with hle | ⟨hcard, _⟩ <;> omega

/-- For `d ≥ 1`, `hyperpathComplex d n c` has a full `(d - 1)`-skeleton. -/
theorem hasFullSkeleton_hyperpathComplex {d n : ℕ} (hd : 1 ≤ d) (c : ZMod n) :
    (hyperpathComplex d n c).HasFullSkeleton (d - 1) := by
  intro σ hne hcard
  exact (mem_hyperpathComplex_iff_of_pos hd).mpr ⟨hne, Or.inl (by omega)⟩

end HyperpathComplex

/-! ### 4. Invariance under the multiplicative group `(ZMod n)ˣ` -/

section MultiplicativeAction

private theorem units_smul_injective {n : ℕ} (u : (ZMod n)ˣ) :
    Function.Injective (fun x : ZMod n ↦ (u : ZMod n) * x) :=
  fun _ _ h ↦ u.mul_right_inj.mp h

/-- Scaling a finite subset `σ ⊆ ZMod n` by a unit `u : (ZMod n)ˣ` preserves
`IsLinearHyperpathFace c`. -/
theorem isLinearHyperpathFace_image_units_smul {n : ℕ} {c : ZMod n} (u : (ZMod n)ˣ)
    {σ : Finset (ZMod n)} (h : IsLinearHyperpathFace c σ) :
    IsLinearHyperpathFace c (σ.image (fun x ↦ (u : ZMod n) * x)) := by
  obtain ⟨y, hy, hsum⟩ := h
  refine ⟨(u : ZMod n) * y, Finset.mem_image_of_mem _ hy, ?_⟩
  rw [Finset.sum_image (fun _ _ _ _ hxy ↦ units_smul_injective u hxy), ← Finset.mul_sum]
  calc (c - 1) * ((u : ZMod n) * y) + (u : ZMod n) * ∑ x ∈ σ, x
      = (u : ZMod n) * ((c - 1) * y + ∑ x ∈ σ, x) := by ring
    _ = 0 := by rw [hsum, mul_zero]

/-- Equivalence characterization of `IsLinearHyperpathFace c` under scaling by `u : (ZMod n)ˣ`. -/
@[grind =]
theorem isLinearHyperpathFace_image_units_smul_iff {n : ℕ} {c : ZMod n} (u : (ZMod n)ˣ)
    {σ : Finset (ZMod n)} :
    IsLinearHyperpathFace c (σ.image (fun x ↦ (u : ZMod n) * x)) ↔
      IsLinearHyperpathFace c σ := by
  constructor
  · intro h
    have himg : (σ.image (fun x ↦ (u : ZMod n) * x)).image
        (fun x ↦ ((u⁻¹ : (ZMod n)ˣ) : ZMod n) * x) = σ := by
      ext x
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        simpa [← mul_assoc] using hz
      · intro hx
        exact ⟨(u : ZMod n) * x, ⟨x, hx, rfl⟩, by simp [← mul_assoc]⟩
    simpa [himg] using isLinearHyperpathFace_image_units_smul u⁻¹ h
  · exact isLinearHyperpathFace_image_units_smul u

/-- The complex `hyperpathComplex d n c` is closed under the multiplicative action
`σ ↦ u • σ = {u * x | x ∈ σ}` of `u : (ZMod n)ˣ`. -/
theorem hyperpathComplex_smul_mem {d n : ℕ} {c : ZMod n} (u : (ZMod n)ˣ)
    {σ : Finset (ZMod n)} (hσ : σ ∈ hyperpathComplex d n c) :
    σ.image (fun x ↦ (u : ZMod n) * x) ∈ hyperpathComplex d n c := by
  rw [mem_hyperpathComplex_iff] at hσ ⊢
  rw [Finset.image_nonempty, Finset.card_image_of_injective σ (units_smul_injective u),
    isLinearHyperpathFace_image_units_smul_iff u]
  exact hσ

/-- Equivalence on `m`-cells of `hyperpathComplex d n c` induced by multiplication by a unit
`u : (ZMod n)ˣ`. -/
def hyperpathComplexUnitsEquiv (d n m : ℕ) (c : ZMod n) (u : (ZMod n)ˣ) :
    (hyperpathComplex d n c).RealizationCell m ≃ (hyperpathComplex d n c).RealizationCell m where
  toFun τ := ⟨⟨τ.1.1.image (fun x ↦ (u : ZMod n) * x), hyperpathComplex_smul_mem u τ.1.2⟩, by
    change (τ.1.1.image (fun x ↦ (u : ZMod n) * x)).card = m + 1
    rw [Finset.card_image_of_injective _ (units_smul_injective u), τ.2]⟩
  invFun τ := ⟨⟨τ.1.1.image (fun x ↦ ((u⁻¹ : (ZMod n)ˣ) : ZMod n) * x),
    hyperpathComplex_smul_mem u⁻¹ τ.1.2⟩, by
    change (τ.1.1.image (fun x ↦ ((u⁻¹ : (ZMod n)ˣ) : ZMod n) * x)).card = m + 1
    rw [Finset.card_image_of_injective _ (units_smul_injective u⁻¹), τ.2]⟩
  left_inv τ := by
    apply RealizationCell.ext
    ext x
    simp [Finset.mem_image, ← mul_assoc]
  right_inv τ := by
    apply RealizationCell.ext
    ext x
    simp [Finset.mem_image, ← mul_assoc]

@[simp, grind =]
theorem hyperpathComplexUnitsEquiv_apply_val (d n m : ℕ) (c : ZMod n) (u : (ZMod n)ˣ)
    (τ : (hyperpathComplex d n c).RealizationCell m) :
    (hyperpathComplexUnitsEquiv d n m c u τ).1.1 = τ.1.1.image (fun x ↦ (u : ZMod n) * x) :=
  rfl

@[simp, grind =]
theorem hyperpathComplexUnitsEquiv_symm (d n m : ℕ) (c : ZMod n) (u : (ZMod n)ˣ) :
    (hyperpathComplexUnitsEquiv d n m c u).symm = hyperpathComplexUnitsEquiv d n m c u⁻¹ :=
  rfl

end MultiplicativeAction

/-! ### 5. Rational boundary operator matrix `A_{n, c}` -/

section BoundaryOperatorMatrix

open scoped Papers.arxiv_2011_09936

/-- The rational boundary operator matrix of `X_{d, n, c}` in degree `d`, with rows indexed by
`(d - 1)`-cells and columns indexed by `(d - 1 + 1)`-cells oriented by `0 < 1 < ⋯ < n - 1`
(which equals `d`-cells whenever `1 ≤ d`, and definitionally for concrete `d = 1, 2, …`). -/
noncomputable def boundaryOperatorMatrix (d n : ℕ) [NeZero n] (c : ZMod n) :
    Matrix ((hyperpathComplex d n c).RealizationCell (d - 1))
      ((hyperpathComplex d n c).RealizationCell (d - 1 + 1)) ℚ :=
  (hyperpathComplex d n c).boundaryMatrix ℚ (d - 1)

/-- Definitional equation for `Papers.arxiv_2011_09936.boundaryOperatorMatrix`. -/
theorem boundaryOperatorMatrix_def (d n : ℕ) [NeZero n] (c : ZMod n) :
    boundaryOperatorMatrix d n c = (hyperpathComplex d n c).boundaryMatrix ℚ (d - 1) :=
  rfl

/-- Entry evaluation of `boundaryOperatorMatrix d n c`. -/
@[simp, grind =]
theorem boundaryOperatorMatrix_apply (d n : ℕ) [NeZero n] (c : ZMod n)
    (τ : (hyperpathComplex d n c).RealizationCell (d - 1))
    (σ : (hyperpathComplex d n c).RealizationCell (d - 1 + 1)) :
    boundaryOperatorMatrix d n c τ σ = TauCeti.OrderedSimplicialChain.boundaryCell ℚ σ τ :=
  rfl

/-- The rational `2`-dimensional boundary matrix `A_{n, c}` of `X_{2, n, c}`, of size
`C(n, 2) × |X_{2, n, c}|`. -/
noncomputable abbrev boundaryOperatorMatrixTwo (n : ℕ) [NeZero n] (c : ZMod n) :
    Matrix ((hyperpathComplex 2 n c).RealizationCell 1)
      ((hyperpathComplex 2 n c).RealizationCell 2) ℚ :=
  boundaryOperatorMatrix 2 n c

/-- `boundaryOperatorMatrix 2 n c` coincides definitionally with
`(hyperpathComplex 2 n c).boundaryMatrix ℚ 1`. -/
theorem boundaryOperatorMatrix_two (n : ℕ) [NeZero n] (c : ZMod n) :
    boundaryOperatorMatrix 2 n c = (hyperpathComplex 2 n c).boundaryMatrix ℚ 1 :=
  rfl

end BoundaryOperatorMatrix

end Papers.arxiv_2011_09936
