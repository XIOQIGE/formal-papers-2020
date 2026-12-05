module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paria Abbasi, Andreas Klingler, Tim Netzer,
   "Approximate completely positive semidefinite factorizations and their ranks",
   arXiv:2012.06471, https://arxiv.org/abs/2012.06471, DOI:
   https://doi.org/10.1016/j.laa.2023.08.005. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_06471.CpsdRank
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic

import TauCeti.Analysis.Matrix.GramFactorization
import TauCeti.Geometry.RealAlgebraic.CAD.Existence
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Image

/-!
# Closedness and Semialgebraicity of the Bounded-Size CPSD Filtration

This module formalizes Lemma `\label{lmm:2}` in Section 2 (*Notations and preliminaries*, lines
283–293) of Paria Abbasi, Andreas Klingler, and Tim Netzer, *Approximate Completely Positive
Semidefinite Rank* (`arXiv:2012.06471`, `main.tex`):

1. **Closedness of $\mathcal{CPSD}^n_{\leqslant r}$**: compactness of trace-bounded PSD tuples
   proves `isClosed_symmFrobeniusCpsdLeSet` and `isClosed_cpsdLeSet`.
2. **Semialgebraicity of $\mathcal{CPSD}^n_{\leqslant r}$**: expressing membership as an
   existential real polynomial projection and applying Tarski–Seidenberg quantifier elimination in
   `TauCeti` proves `isSemialgebraic_cpsdLeSet`, `isSemialgebraic_symmFrobeniusCpsdLeSet`,
   `isSemialgebraic_image_symmFrobeniusCpsdLeSet`, and
   `isClosed_and_isSemialgebraic_symmFrobeniusCpsdLeSet`.

## Main declarations

- `Papers.arxiv_2012_06471.isClosed_symmFrobeniusCpsdLeSet`,
  `Papers.arxiv_2012_06471.isClosed_cpsdLeSet`.
- `Papers.arxiv_2012_06471.isSemialgebraic_cpsdLeSet`,
  `Papers.arxiv_2012_06471.isSemialgebraic_symmFrobeniusCpsdLeSet`,
  `Papers.arxiv_2012_06471.isSemialgebraic_image_symmFrobeniusCpsdLeSet`,
  `Papers.arxiv_2012_06471.isClosed_and_isSemialgebraic_symmFrobeniusCpsdLeSet`.

## Source correspondence

`main.tex`, Section 2 (`\label{Sec:Not}`, lines 283–293):
- Lemma `\label{lmm:2}` (lines 283–293): `isClosed_symmFrobeniusCpsdLeSet`, `isClosed_cpsdLeSet`,
  `isSemialgebraic_cpsdLeSet`, `isSemialgebraic_symmFrobeniusCpsdLeSet`,
  `isSemialgebraic_image_symmFrobeniusCpsdLeSet`,
  `isClosed_and_isSemialgebraic_symmFrobeniusCpsdLeSet`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2012_06471

open Matrix Matrix.SymmFrobenius

/-! ### 1. Closedness of $\mathcal{CPSD}^n_{\leqslant r}$ -/

section SymmetrizeHelper

private noncomputable def symmetrizeLinearMap (n : Type*) :
    Matrix n n ℝ →ₗ[ℝ] SymmFrobenius n where
  toFun A := SymmFrobenius.ofIsSymm ((1 / 2 : ℝ) • (A + Aᵀ)) <| by
    rw [Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose,
      add_comm]
  map_add' A B := SymmFrobenius.toMatrix_injective <| by
    rw [map_add]
    change (1 / 2 : ℝ) • (A + B + (A + B)ᵀ) =
      (1 / 2 : ℝ) • (A + Aᵀ) + (1 / 2 : ℝ) • (B + Bᵀ)
    rw [Matrix.transpose_add]
    module
  map_smul' c A := SymmFrobenius.toMatrix_injective <| by
    rw [RingHom.id_apply, map_smul]
    change (1 / 2 : ℝ) • (c • A + (c • A)ᵀ) = c • ((1 / 2 : ℝ) • (A + Aᵀ))
    rw [Matrix.transpose_smul]
    module

private lemma continuous_symmetrizeLinearMap (n : Type*) [Fintype n] :
    Continuous (symmetrizeLinearMap n) :=
  LinearMap.continuous_of_finiteDimensional (symmetrizeLinearMap n)

private lemma symmetrizeLinearMap_of_isSymm {n : Type*} {A : Matrix n n ℝ} (hA : A.IsSymm) :
    symmetrizeLinearMap n A = SymmFrobenius.ofIsSymm A hA :=
  SymmFrobenius.toMatrix_injective <| by
    change (1 / 2 : ℝ) • (A + Aᵀ) = A
    rw [hA.eq]
    module

private lemma isClosed_setOf_isSymm (n : Type*) :
    IsClosed {A : Matrix n n ℝ | A.IsSymm} := by
  have heq : {A : Matrix n n ℝ | A.IsSymm} = ⋂ (i : n) (j : n), {A | A j i = A i j} := by
    ext A; simp [Matrix.IsSymm, ← Matrix.ext_iff]
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
    isClosed_eq ((continuous_apply i).comp (continuous_apply j))
      ((continuous_apply j).comp (continuous_apply i))

end SymmetrizeHelper

section Closedness

/-- For every finite index type `n` and bound `r : ℕ`, the bounded-size completely positive
semidefinite subset `symmFrobeniusCpsdLeSet n r` is closed in `Matrix.SymmFrobenius n`. -/
theorem isClosed_symmFrobeniusCpsdLeSet (n : Type*) [Fintype n] (r : ℕ) :
    IsClosed (symmFrobeniusCpsdLeSet n r) := by
  rw [← closure_subset_iff_isClosed]
  intro X₀ hX₀
  let b : n → ℝ := fun i ↦ max (X₀.toMatrix i i + 1) 1
  let V : Set (SymmFrobenius n) := ⋂ i : n, {X | X.toMatrix i i < b i}
  have hV_open : IsOpen V := isOpen_iInter_of_finite fun i ↦
    isOpen_lt (continuous_toMatrix_apply i i) continuous_const
  have hX₀V : X₀ ∈ V := Set.mem_iInter.mpr fun i ↦
    show X₀.toMatrix i i < b i from lt_of_lt_of_le (lt_add_one _) (le_max_left _ _)
  have hX₀_cl : X₀ ∈ closure (symmFrobeniusCpsdLeSet n r ∩ V) := by
    rw [mem_closure_iff] at hX₀ ⊢
    intro W hW hX₀W
    obtain ⟨Y, hYWV, hYC⟩ := hX₀ (W ∩ V) (hW.inter hV_open) ⟨hX₀W, hX₀V⟩
    exact ⟨Y, hYWV.1, hYC, hYWV.2⟩
  let K : Set (n → SymmFrobenius (Fin r)) := Set.univ.pi fun i ↦
    Metric.closedBall (0 : SymmFrobenius (Fin r)) √(b i) ∩
      (ProperCone.psdCone (Fin r) : Set (SymmFrobenius (Fin r)))
  have hK_comp : IsCompact K := isCompact_univ_pi fun i ↦
    (isCompact_closedBall (0 : SymmFrobenius (Fin r)) √(b i)).inter_right
      (ProperCone.psdCone (Fin r)).isClosed
  let Φ : (n → SymmFrobenius (Fin r)) → SymmFrobenius n :=
    fun B ↦ symmetrizeLinearMap n (Matrix.of fun i j ↦ inner ℝ (B i) (B j))
  have hΦ_cont : Continuous Φ := (continuous_symmetrizeLinearMap n).comp <|
    continuous_pi fun i ↦ continuous_pi fun j ↦
      (continuous_apply i : Continuous fun B : n → SymmFrobenius (Fin r) ↦ B i).inner
        (continuous_apply j : Continuous fun B : n → SymmFrobenius (Fin r) ↦ B j)
  have hΦ_apply : ∀ B i j, (Φ B).toMatrix i j = inner ℝ (B i) (B j) := fun B i j ↦ by
    have hsymm : (Matrix.of fun p q : n ↦ inner ℝ (B p) (B q)).IsSymm := by
      ext p q; simp [real_inner_comm]
    change (symmetrizeLinearMap n (Matrix.of fun p q ↦ inner ℝ (B p) (B q))).toMatrix i j = _
    rw [symmetrizeLinearMap_of_isSymm hsymm, toMatrix_ofIsSymm, Matrix.of_apply]
  have hCV_sub : symmFrobeniusCpsdLeSet n r ∩ V ⊆ Φ '' K := by
    rintro X ⟨hXC, hXV⟩
    obtain ⟨B, hBpsd, hBtr⟩ := mem_symmFrobeniusCpsdLeSet_iff_exists.mp hXC
    refine ⟨B, fun i _ ↦ ⟨?_, hBpsd i⟩,
      SymmFrobenius.ext fun i j ↦ (hΦ_apply B i j).trans (hBtr i j).symm⟩
    rw [Metric.mem_closedBall, dist_zero_right, ← Real.sqrt_sq (norm_nonneg (B i))]
    refine Real.sqrt_le_sqrt ?_
    rw [← real_inner_self_eq_norm_sq, ← hBtr i i]
    exact (Set.mem_iInter.mp hXV i).le
  have hΦK_sub : Φ '' K ⊆ symmFrobeniusCpsdLeSet n r := by
    rintro _ ⟨B, hBK, rfl⟩
    exact mem_symmFrobeniusCpsdLeSet_iff_exists.mpr
      ⟨B, fun i ↦ (hBK i (Set.mem_univ i)).2, fun i j ↦ hΦ_apply B i j⟩
  exact hΦK_sub ((hK_comp.image hΦ_cont).isClosed.closure_eq ▸ closure_mono hCV_sub hX₀_cl)

/-- For every finite index type `n` and bound `r : ℕ`, the bounded-size completely positive
semidefinite subset `cpsdLeSet n r` is closed in `Matrix n n ℝ`. -/
theorem isClosed_cpsdLeSet (n : Type*) [Finite n] (r : ℕ) :
    IsClosed (cpsdLeSet n r) := by
  cases nonempty_fintype n
  have heq : cpsdLeSet n r =
      {A : Matrix n n ℝ | A.IsSymm} ∩
        symmetrizeLinearMap n ⁻¹' symmFrobeniusCpsdLeSet n r := by
    ext A
    refine ⟨fun hA ↦ ?_, fun ⟨hAsymm, hpre⟩ ↦ ?_⟩
    · have hAsymm := isSymm_of_mem_cpsdLeSet hA
      refine ⟨hAsymm, ?_⟩
      rwa [Set.mem_preimage, symmetrizeLinearMap_of_isSymm hAsymm,
        mem_symmFrobeniusCpsdLeSet_iff, SymmFrobenius.toMatrix_ofIsSymm]
    · rwa [Set.mem_preimage, symmetrizeLinearMap_of_isSymm hAsymm,
        mem_symmFrobeniusCpsdLeSet_iff, SymmFrobenius.toMatrix_ofIsSymm] at hpre
  rw [heq]
  exact (isClosed_setOf_isSymm n).inter <|
    (isClosed_symmFrobeniusCpsdLeSet n r).preimage (continuous_symmetrizeLinearMap n)

end Closedness

/-! ### 2. Semialgebraicity of $\mathcal{CPSD}^n_{\leqslant r}$ -/

section Semialgebraic

private noncomputable def gramEntryPoly (n : Type*) (r : ℕ) (i j : n) :
    MvPolynomial ((n × n) ⊕ (n × Fin r × Fin r)) ℝ :=
  MvPolynomial.X (Sum.inl (i, j)) -
    ∑ q₁ : Fin r, ∑ q₂ : Fin r,
      (∑ p₁ : Fin r,
        MvPolynomial.X (Sum.inr (i, p₁, q₁)) * MvPolynomial.X (Sum.inr (i, p₁, q₂))) *
      (∑ p₂ : Fin r,
        MvPolynomial.X (Sum.inr (j, p₂, q₂)) * MvPolynomial.X (Sum.inr (j, p₂, q₁)))

private lemma eval_gramEntryPoly {n : Type*} (r : ℕ) (x : n × n → ℝ)
    (y : n × Fin r × Fin r → ℝ) (i j : n) :
    MvPolynomial.eval (Sum.elim x y) (gramEntryPoly n r i j) =
      x (i, j) -
        (((Matrix.of fun p q ↦ y (i, p, q))ᵀ * Matrix.of fun p q ↦ y (i, p, q)) *
          ((Matrix.of fun p q ↦ y (j, p, q))ᵀ * Matrix.of fun p q ↦ y (j, p, q))).trace := by
  simp only [gramEntryPoly, map_sub, map_sum, map_mul, MvPolynomial.eval_X, Sum.elim_inl,
    Sum.elim_inr]
  rfl

/-- For every finite index type `n` and bound `r : ℕ`, the coordinate locus of `cpsdLeSet n r` in
`n × n → ℝ` is semialgebraic. -/
theorem isSemialgebraic_cpsdLeSet (n : Type*) [Finite n] (r : ℕ) :
    TauCeti.IsSemialgebraic {x : n × n → ℝ | Matrix.of (Function.curry x) ∈ cpsdLeSet n r} := by
  let τ : Type _ := n × Fin r × Fin r
  let s : Set ((n × n) ⊕ τ → ℝ) :=
    ⋂ p : n × n, {z | MvPolynomial.eval z (gramEntryPoly n r p.1 p.2) = 0}
  have hs : TauCeti.IsSemialgebraic s :=
    TauCeti.IsSemialgebraic.iInter fun p ↦ TauCeti.isSemialgebraic_eval_eq_zero _
  convert hs.setOf_exists_sumElim using 1
  ext x
  simp only [Set.mem_ofPred_eq, mem_cpsdLeSet_iff, Matrix.of_apply, Function.curry_apply, s,
    Set.mem_iInter, Prod.forall]
  refine ⟨fun ⟨B, hB, htr⟩ ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩
  · choose Y hY using fun i ↦ posSemidef_iff_eq_conjTranspose_mul_self.mp (hB i)
    refine ⟨fun t ↦ Y t.1 t.2.1 t.2.2, fun i j ↦ ?_⟩
    rw [eval_gramEntryPoly, sub_eq_zero]
    have hYi : (Matrix.of fun p q ↦ Y i p q) = Y i := rfl
    have hYj : (Matrix.of fun p q ↦ Y j p q) = Y j := rfl
    rw [hYi, hYj, ← conjTranspose_eq_transpose_of_trivial,
      ← conjTranspose_eq_transpose_of_trivial, ← hY i, ← hY j, htr i j]
  · let Y : n → Matrix (Fin r) (Fin r) ℝ := fun i ↦ Matrix.of fun p q ↦ y (i, p, q)
    refine ⟨fun i ↦ (Y i)ᴴ * Y i, fun i ↦ posSemidef_conjTranspose_mul_self (Y i), fun i j ↦ ?_⟩
    have hij := hy i j
    rw [eval_gramEntryPoly, sub_eq_zero] at hij
    dsimp only [Y]
    rwa [conjTranspose_eq_transpose_of_trivial, conjTranspose_eq_transpose_of_trivial]

/-- For every finite index type `n` and bound `r : ℕ`, the matrix-entry image of
`symmFrobeniusCpsdLeSet n r` in `n × n → ℝ` is semialgebraic. -/
theorem isSemialgebraic_symmFrobeniusCpsdLeSet (n : Type*) [Finite n] (r : ℕ) :
    TauCeti.IsSemialgebraic
      ((fun (X : SymmFrobenius n) (p : n × n) ↦ X.toMatrix p.1 p.2) ''
        symmFrobeniusCpsdLeSet n r) := by
  have heq : ((fun (X : SymmFrobenius n) (p : n × n) ↦ X.toMatrix p.1 p.2) ''
        symmFrobeniusCpsdLeSet n r) =
      {x : n × n → ℝ | Matrix.of (Function.curry x) ∈ cpsdLeSet n r} := by
    ext x
    refine ⟨?_, fun hx ↦ ?_⟩
    · rintro ⟨X, hX, rfl⟩
      have hmat : (Matrix.of (Function.curry fun p : n × n ↦ X.toMatrix p.1 p.2)) = X.toMatrix :=
        Matrix.ext fun _ _ ↦ rfl
      simpa only [Set.mem_ofPred_eq, hmat] using mem_symmFrobeniusCpsdLeSet_iff.mp hX
    · have hsymm : (Matrix.of (Function.curry x)).IsSymm := isSymm_of_mem_cpsdLeSet hx
      refine ⟨ofIsSymm (Matrix.of (Function.curry x)) hsymm, ?_, by ext ⟨i, j⟩; simp⟩
      rwa [mem_symmFrobeniusCpsdLeSet_iff, toMatrix_ofIsSymm]
  rw [heq]
  exact isSemialgebraic_cpsdLeSet n r

/-- For any finite index type `n`, finite coordinate type `σ`, real linear equivalence
`e : Matrix.SymmFrobenius n ≃ₗ[ℝ] (σ → ℝ)`, and bound `r : ℕ`, the image
`e '' symmFrobeniusCpsdLeSet n r` is semialgebraic in `σ → ℝ`. -/
theorem isSemialgebraic_image_symmFrobeniusCpsdLeSet {n σ : Type*} [Finite n] [Finite σ]
    (e : SymmFrobenius n ≃ₗ[ℝ] (σ → ℝ)) (r : ℕ) :
    TauCeti.IsSemialgebraic (e '' symmFrobeniusCpsdLeSet n r) := by
  classical
  cases nonempty_fintype σ
  let f : n × n → MvPolynomial σ ℝ := fun p ↦
    ∑ s : σ, MvPolynomial.C ((e.symm (Pi.single s 1)).toMatrix p.1 p.2) * MvPolynomial.X s
  have hf_eval : ∀ (y : σ → ℝ) (p : n × n),
      MvPolynomial.eval y (f p) = (e.symm y).toMatrix p.1 p.2 := fun y p ↦ by
    have hy : y = ∑ s : σ, y s • Pi.single s (1 : ℝ) := by ext t; simp [Pi.single_apply]
    have hmat : (e.symm y).toMatrix p.1 p.2 =
        ∑ s : σ, (e.symm (y s • Pi.single s 1)).toMatrix p.1 p.2 := by
      have hsum : (e.symm y).toMatrix = ∑ s : σ, (e.symm (y s • Pi.single s 1)).toMatrix := by
        conv_lhs => rw [hy]
        rw [map_sum, map_sum]
      exact (congrArg (fun M : Matrix n n ℝ ↦ M p.1 p.2) hsum).trans
        (Matrix.sum_apply p.1 p.2 Finset.univ _)
    rw [hmat]
    simp only [f, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, map_smul,
      Matrix.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun s _ ↦ mul_comm _ _
  have heq : e '' symmFrobeniusCpsdLeSet n r =
      (fun (y : σ → ℝ) (p : n × n) ↦ MvPolynomial.eval y (f p)) ⁻¹'
        ((fun (X : SymmFrobenius n) (p : n × n) ↦ X.toMatrix p.1 p.2) ''
          symmFrobeniusCpsdLeSet n r) := by
    ext y
    simp only [Set.mem_preimage, Set.mem_image, hf_eval]
    refine ⟨fun ⟨X, hX, hyX⟩ ↦ ⟨X, hX, by simp [← hyX]⟩, fun ⟨X, hX, hmat⟩ ↦ ?_⟩
    have heqX : X = e.symm y := SymmFrobenius.ext fun i j ↦ congrFun hmat (i, j)
    exact ⟨X, hX, heqX ▸ e.apply_symm_apply y⟩
  rw [heq]
  exact (isSemialgebraic_symmFrobeniusCpsdLeSet n r).preimage_eval f

/-- For all `n r : ℕ`, the bounded-size completely positive semidefinite set
`symmFrobeniusCpsdLeSet (Fin n) r` is closed in `Matrix.SymmFrobenius (Fin n)` and semialgebraic
in matrix coordinates `Fin n × Fin n → ℝ`. -/
theorem isClosed_and_isSemialgebraic_symmFrobeniusCpsdLeSet (n r : ℕ) :
    IsClosed (symmFrobeniusCpsdLeSet (Fin n) r) ∧
      TauCeti.IsSemialgebraic
        ((fun (X : SymmFrobenius (Fin n)) (p : Fin n × Fin n) ↦ X.toMatrix p.1 p.2) ''
          symmFrobeniusCpsdLeSet (Fin n) r) :=
  ⟨isClosed_symmFrobeniusCpsdLeSet (Fin n) r, isSemialgebraic_symmFrobeniusCpsdLeSet (Fin n) r⟩

end Semialgebraic

end Papers.arxiv_2012_06471
