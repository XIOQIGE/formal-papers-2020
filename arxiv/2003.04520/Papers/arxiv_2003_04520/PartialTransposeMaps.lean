module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongtao Li, "Extensions of some matrix
   inequalities related to trace and partial traces", arXiv:2003.04520,
   https://arxiv.org/abs/2003.04520v2, DOI: https://doi.org/10.1016/j.laa.2022.01.006. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Order
public import Papers.arxiv_2003_04520.PartialTraceTranspose

import PaperLib.Analysis.Matrix.LogMajorization
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.Analysis.Matrix.PosSemidef.Determinant

/-!
# Positive Matrix Maps, Choi's Partial-Transpose Lemma, and Ando's Inequality

Formalization of the first part of Section 4 of Yongtao Li, *Extensions of some matrix
inequalities related to trace and partial traces* (`arXiv:2003.04520v2`,
`main.tex`, lines 730–916): map positivity/copositivity/PPT
hierarchy, complete positivity of `tr` and `det`, Choi's partial-transpose bounds, $\Phi_1^\pm$
and $\Phi_2^\pm$ and their commutation, Ando's and Li–Liu–Huang's inequalities, and Bell-state
Loewner incomparability.

## Main declarations

* `blockMap`, `IsPosMatrixMap`, `IsMPositive`, `IsCompletelyPositive`, `IsMCopositive`,
  `IsCompletelyCopositive`, `IsCompletelyPPT`, `traceMat`, `detMat`, `traceSmulOneSub`,
  `traceSmulOneAdd`, `isCompletelyPositive_traceMat`, `isCompletelyPositive_detMat`.
* `partialTranspose_le_*`, `neg_partialTranspose_le_*`, `isCompletelyCopositive_traceSmulOneSub`,
  `isMCopositive_two_traceSmulOne*`, `isCompletelyPPT_traceSmulOneAdd`.
* `phiLeftSub`, `phiRightSub`, `phiLeftAdd`, `phiRightAdd`, `phi*LinearMap`,
  `isPosMatrixMap_phi*`, `phiLeft*_phiRight*`.
* `ando_partialTrace_le`, `ando_partialTrace_sub_le`, `li_liu_huang_sub`, `li_liu_huang_add`,
  `pptCounterexample_incomparable`, `pptCounterexample_choi_bounds`.

## Source correspondence

`main.tex`, Section 4 (, lines 730–916):
* , , ,  (lines 732–770):
  `ando_partialTrace_le`, `ando_partialTrace_sub_le`, `pptCounterexample_incomparable`,
  `li_liu_huang_*`, `pptCounterexample_choi_bounds`.
* Map hierarchy, `tr`, `det`, `X ↦ (tr X) I ± X` (lines 774–808): `blockMap` through
  `traceSmulOneAdd`, `isCompletely*`, `isMCopositive_two_traceSmulOne*`.
*  (lines 821–830): `partialTranspose_le_*`, `neg_partialTranspose_le_*`.
* Maps $\Phi_1^\pm, \Phi_2^\pm$ & commutation (lines 841–915): `phi*`, `isPosMatrixMap_phi*`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2003_04520
open Matrix
open scoped ComplexOrder Kronecker MatrixOrder

private lemma complex_mul_le_mul_of_nonneg_left {a b c : ℂ} (hbc : b ≤ c) (ha : 0 ≤ a) :
    a * b ≤ a * c := by
  rw [RCLike.le_iff_re_im] at hbc ha
  simp only [RCLike.re_eq_complex_re, RCLike.im_eq_complex_im, Complex.zero_im] at hbc ha
  rw [RCLike.le_iff_re_im]
  simp only [RCLike.re_eq_complex_re, RCLike.im_eq_complex_im, Complex.mul_re, Complex.mul_im,
    ← ha.2, zero_mul, sub_zero, add_zero, hbc.2]
  exact ⟨mul_le_mul_of_nonneg_left hbc.1 ha.1, trivial⟩

/-! ### 1. Positivity, copositivity, and PPT hierarchy for matrix maps -/

section PositivityHierarchy

/-- Blockwise application `[Φ (blockMatrix A i j)]_{i,j}` of a map `Φ` to a block matrix `A`. -/
@[expose] def blockMap {m n k : Type*} (Φ : Matrix n n ℂ → Matrix k k ℂ)
    (A : Matrix (m × n) (m × n) ℂ) : Matrix (m × k) (m × k) ℂ :=
  Matrix.of fun p q ↦ Φ (blockMatrix A p.1 q.1) p.2 q.2
/-- Definitional expansion of `blockMap`. -/
theorem blockMap_def {m n k : Type*} (Φ : Matrix n n ℂ → Matrix k k ℂ)
    (A : Matrix (m × n) (m × n) ℂ) :
    blockMap Φ A = Matrix.of fun p q ↦ Φ (blockMatrix A p.1 q.1) p.2 q.2 := by rfl
@[simp, grind =] theorem blockMap_apply {m n k : Type*} (Φ : Matrix n n ℂ → Matrix k k ℂ)
    (A : Matrix (m × n) (m × n) ℂ) (i j : m) (a b : k) :
    blockMap Φ A (i, a) (j, b) = Φ (blockMatrix A i j) a b := by rfl
@[simp] theorem blockMap_partialTranspose {m n k : Type*} (Φ : Matrix n n ℂ → Matrix k k ℂ)
    (A : Matrix (m × n) (m × n) ℂ) :
    blockMap Φ (partialTranspose A) = partialTranspose (blockMap Φ A) := by rfl

/-- A matrix map `Φ : Matrix n n ℂ → Matrix k k ℂ` is positive if it preserves `PosSemidef`. -/
@[expose] def IsPosMatrixMap {n k : Type*} (Φ : Matrix n n ℂ → Matrix k k ℂ) : Prop :=
  ∀ ⦃A : Matrix n n ℂ⦄, A.PosSemidef → (Φ A).PosSemidef
/-- Definitional expansion of `IsPosMatrixMap`. -/
theorem isPosMatrixMap_def {n k : Type*} (Φ : Matrix n n ℂ → Matrix k k ℂ) :
    IsPosMatrixMap Φ = (∀ ⦃A : Matrix n n ℂ⦄, A.PosSemidef → (Φ A).PosSemidef) := by rfl
@[simp, grind =] theorem isPosMatrixMap_iff {n k : Type*} {Φ : Matrix n n ℂ → Matrix k k ℂ} :
    IsPosMatrixMap Φ ↔ ∀ ⦃A : Matrix n n ℂ⦄, A.PosSemidef → (Φ A).PosSemidef := by rfl

/-- A map `Φ` is `m`-positive if `blockMap Φ` preserves `PosSemidef` on `Fin m × n`. -/
@[expose] def IsMPositive {n k : Type*} (m : ℕ) (Φ : Matrix n n ℂ → Matrix k k ℂ) : Prop :=
  ∀ ⦃A : Matrix (Fin m × n) (Fin m × n) ℂ⦄, A.PosSemidef → (blockMap Φ A).PosSemidef
/-- Definitional expansion of `IsMPositive`. -/
theorem isMPositive_def {n k : Type*} (m : ℕ) (Φ : Matrix n n ℂ → Matrix k k ℂ) :
    IsMPositive m Φ = (∀ ⦃A : Matrix (Fin m × n) (Fin m × n) ℂ⦄,
      A.PosSemidef → (blockMap Φ A).PosSemidef) := by rfl
@[simp, grind =] theorem isMPositive_iff {n k : Type*} {m : ℕ} {Φ : Matrix n n ℂ → Matrix k k ℂ} :
    IsMPositive m Φ ↔ ∀ ⦃A : Matrix (Fin m × n) (Fin m × n) ℂ⦄,
      A.PosSemidef → (blockMap Φ A).PosSemidef := by rfl
/-- A matrix map is `1`-positive if and only if it is positive. -/
theorem isMPositive_one_iff {n k : Type*} {Φ : Matrix n n ℂ → Matrix k k ℂ} :
    IsMPositive 1 Φ ↔ IsPosMatrixMap Φ := by
  let en : Fin 1 × n ≃ n :=
    ⟨Prod.snd, (0, ·), fun p ↦ Prod.ext (Fin.eq_zero p.1).symm rfl, fun _ ↦ rfl⟩
  let ek : Fin 1 × k ≃ k :=
    ⟨Prod.snd, (0, ·), fun p ↦ Prod.ext (Fin.eq_zero p.1).symm rfl, fun _ ↦ rfl⟩
  refine ⟨fun hΦ A hA ↦ ?_, fun hΦ A hA ↦ ?_⟩
  · have hblk : blockMatrix (A.submatrix en en) 0 0 = A := rfl
    have hmap : (blockMap Φ (A.submatrix en en)).submatrix ek.symm ek.symm = Φ A := by
      ext a b; simp [ek, hblk]
    exact hmap ▸ (hΦ (hA.submatrix en)).submatrix _
  · have hmap : blockMap Φ A = (Φ (blockMatrix A 0 0)).submatrix ek ek := by
      ext ⟨i, a⟩ ⟨j, b⟩; rw [Fin.eq_zero i, Fin.eq_zero j]; rfl
    exact hmap ▸ (hΦ (hA.submatrix en.symm)).submatrix ek

/-- A map `Φ` is completely positive if it is `m`-positive for every integer `m ≥ 1`. -/
@[expose] def IsCompletelyPositive {n k : Type*} (Φ : Matrix n n ℂ → Matrix k k ℂ) : Prop :=
  ∀ m : ℕ, 1 ≤ m → IsMPositive m Φ
/-- Definitional expansion of `IsCompletelyPositive`. -/
theorem isCompletelyPositive_def {n k : Type*} (Φ : Matrix n n ℂ → Matrix k k ℂ) :
    IsCompletelyPositive Φ = (∀ m : ℕ, 1 ≤ m → IsMPositive m Φ) := by rfl
@[simp, grind =] theorem isCompletelyPositive_iff {n k : Type*} {Φ : Matrix n n ℂ → Matrix k k ℂ} :
    IsCompletelyPositive Φ ↔ ∀ m : ℕ, 1 ≤ m → IsMPositive m Φ := by rfl
/-- Every completely positive map is positive. -/
theorem IsCompletelyPositive.isPosMatrixMap {n k : Type*} {Φ : Matrix n n ℂ → Matrix k k ℂ}
    (hΦ : IsCompletelyPositive Φ) : IsPosMatrixMap Φ := isMPositive_one_iff.mp (hΦ 1 le_rfl)

/-- A map `Φ` is `m`-copositive if `blockMap Φ ∘ partialTranspose` preserves `PosSemidef`. -/
@[expose] def IsMCopositive {n k : Type*} (m : ℕ) (Φ : Matrix n n ℂ → Matrix k k ℂ) : Prop :=
  ∀ ⦃A : Matrix (Fin m × n) (Fin m × n) ℂ⦄, A.PosSemidef →
    (blockMap Φ (partialTranspose A)).PosSemidef
/-- Definitional expansion of `IsMCopositive`. -/
theorem isMCopositive_def {n k : Type*} (m : ℕ) (Φ : Matrix n n ℂ → Matrix k k ℂ) :
    IsMCopositive m Φ = (∀ ⦃A : Matrix (Fin m × n) (Fin m × n) ℂ⦄, A.PosSemidef →
      (blockMap Φ (partialTranspose A)).PosSemidef) := by rfl
@[simp, grind =] theorem isMCopositive_iff {n k : Type*} {m : ℕ} {Φ : Matrix n n ℂ → Matrix k k ℂ} :
    IsMCopositive m Φ ↔ ∀ ⦃A : Matrix (Fin m × n) (Fin m × n) ℂ⦄, A.PosSemidef →
      (blockMap Φ (partialTranspose A)).PosSemidef := by rfl
/-- A matrix map is `1`-copositive if and only if it is positive. -/
theorem isMCopositive_one_iff {n k : Type*} {Φ : Matrix n n ℂ → Matrix k k ℂ} :
    IsMCopositive 1 Φ ↔ IsPosMatrixMap Φ := by
  have hpt : ∀ A : Matrix (Fin 1 × n) (Fin 1 × n) ℂ, partialTranspose A = A := fun A ↦ by
    ext ⟨i, a⟩ ⟨j, b⟩; rw [Fin.eq_zero i, Fin.eq_zero j]; rfl
  simp [isMCopositive_iff, hpt, ← isMPositive_iff, isMPositive_one_iff]

/-- A map `Φ` is completely copositive if it is `m`-copositive for every integer `m ≥ 1`. -/
@[expose] def IsCompletelyCopositive {n k : Type*} (Φ : Matrix n n ℂ → Matrix k k ℂ) : Prop :=
  ∀ m : ℕ, 1 ≤ m → IsMCopositive m Φ
/-- Definitional expansion of `IsCompletelyCopositive`. -/
theorem isCompletelyCopositive_def {n k : Type*} (Φ : Matrix n n ℂ → Matrix k k ℂ) :
    IsCompletelyCopositive Φ = (∀ m : ℕ, 1 ≤ m → IsMCopositive m Φ) := by rfl
@[simp, grind =] theorem isCompletelyCopositive_iff {n k : Type*}
    {Φ : Matrix n n ℂ → Matrix k k ℂ} :
    IsCompletelyCopositive Φ ↔ ∀ m : ℕ, 1 ≤ m → IsMCopositive m Φ := by rfl
/-- Every completely copositive map is positive. -/
theorem IsCompletelyCopositive.isPosMatrixMap {n k : Type*} {Φ : Matrix n n ℂ → Matrix k k ℂ}
    (hΦ : IsCompletelyCopositive Φ) : IsPosMatrixMap Φ := isMCopositive_one_iff.mp (hΦ 1 le_rfl)

/-- A map `Φ` is completely PPT if it is both completely positive and completely copositive. -/
@[expose] def IsCompletelyPPT {n k : Type*} (Φ : Matrix n n ℂ → Matrix k k ℂ) : Prop :=
  IsCompletelyPositive Φ ∧ IsCompletelyCopositive Φ
/-- Definitional expansion of `IsCompletelyPPT`. -/
theorem isCompletelyPPT_def {n k : Type*} (Φ : Matrix n n ℂ → Matrix k k ℂ) :
    IsCompletelyPPT Φ = (IsCompletelyPositive Φ ∧ IsCompletelyCopositive Φ) := by rfl
@[simp, grind =] theorem isCompletelyPPT_iff {n k : Type*} {Φ : Matrix n n ℂ → Matrix k k ℂ} :
    IsCompletelyPPT Φ ↔ IsCompletelyPositive Φ ∧ IsCompletelyCopositive Φ := by rfl
/-- `Φ` is completely PPT if and only if `blockMap Φ A` is PPT for every `m ≥ 1` and PSD `A`. -/
theorem isCompletelyPPT_iff_forall_isPPT {n k : Type*} {Φ : Matrix n n ℂ → Matrix k k ℂ} :
    IsCompletelyPPT Φ ↔ ∀ m : ℕ, 1 ≤ m → ∀ ⦃A : Matrix (Fin m × n) (Fin m × n) ℂ⦄,
      A.PosSemidef → IsPPT (blockMap Φ A) :=
  ⟨fun ⟨hcp, hcc⟩ m hm _ hA ↦ ⟨hcp m hm hA, hcc m hm hA⟩,
    fun h ↦ ⟨fun m hm _ hA ↦ (h m hm hA).1, fun m hm _ hA ↦ (h m hm hA).2⟩⟩

/-- The `1 × 1` matrix-valued trace map sending `X` to `[[X.trace]]`. -/
def traceMat {n : Type*} [Fintype n] (X : Matrix n n ℂ) : Matrix (Fin 1) (Fin 1) ℂ :=
  Matrix.of fun _ _ ↦ X.trace
/-- Definitional expansion of `traceMat`. -/
theorem traceMat_def {n : Type*} [Fintype n] (X : Matrix n n ℂ) :
    traceMat X = Matrix.of fun _ _ ↦ X.trace := by rfl
@[simp, grind =] theorem traceMat_apply {n : Type*} [Fintype n] (X : Matrix n n ℂ) (i j : Fin 1) :
    traceMat X i j = X.trace := by rfl
/-- The matrix-valued trace map `traceMat` is completely positive. -/
theorem isCompletelyPositive_traceMat {n : Type*} [Fintype n] :
    IsCompletelyPositive (traceMat (n := n)) := fun _ _ A hA ↦ by
  have heq : blockMap traceMat A = A.partialTraceRight.submatrix Prod.fst Prod.fst := by
    ext ⟨i, a⟩ ⟨j, b⟩; simp [trace]
  exact heq ▸ hA.partialTraceRight.submatrix Prod.fst

/-- The `1 × 1` matrix-valued determinant map sending `X` to `[[X.det]]`. -/
def detMat {n : Type*} [Fintype n] [DecidableEq n] (X : Matrix n n ℂ) : Matrix (Fin 1) (Fin 1) ℂ :=
  Matrix.of fun _ _ ↦ X.det
/-- Definitional expansion of `detMat`. -/
theorem detMat_def {n : Type*} [Fintype n] [DecidableEq n] (X : Matrix n n ℂ) :
    detMat X = Matrix.of fun _ _ ↦ X.det := by rfl
@[simp, grind =] theorem detMat_apply {n : Type*} [Fintype n] [DecidableEq n] (X : Matrix n n ℂ)
    (i j : Fin 1) : detMat X i j = X.det := by rfl
/-- The matrix-valued determinant map `detMat` is completely positive, via compound matrices. -/
theorem isCompletelyPositive_detMat {n : Type*} [Fintype n] [DecidableEq n] :
    IsCompletelyPositive (detMat (n := n)) := by
  classical
  intro m _ A hA
  let d : ℕ := Fintype.card n; let e : Fin d ≃ n := (Fintype.equivFin n).symm
  let B : Matrix (Fin m × Fin d) (Fin m × Fin d) ℂ := A.submatrix (Prod.map id e) (Prod.map id e)
  let Bfin : Matrix (Fin (m * d)) (Fin (m * d)) ℂ :=
    B.submatrix finProdFinEquiv.symm finProdFinEquiv.symm
  have hC : (compoundMatrix d Bfin).PosSemidef :=
    ((hA.submatrix (Prod.map id e)).submatrix finProdFinEquiv.symm).compoundMatrix_posSemidef d
  let emb : Fin m × Fin 1 → (Fin d ↪o Fin (m * d)) := fun p ↦
    { toFun := fun r ↦ finProdFinEquiv (p.1, r)
      inj' := fun _ _ h ↦ (Prod.mk.inj (finProdFinEquiv.injective h)).2
      map_rel_iff' := fun {r₁ r₂} ↦ by
        change r₁.val + d * p.1.val ≤ r₂.val + d * p.1.val ↔ r₁.val ≤ r₂.val
        exact Nat.add_le_add_iff_right }
  have hsub : (compoundMatrix d Bfin).submatrix emb emb = blockMap detMat A := by
    ext ⟨i, a⟩ ⟨j, b⟩
    simp only [submatrix_apply, compoundMatrix_apply, blockMap_apply, detMat_apply]
    have hmat : Bfin.submatrix (emb (i, a)) (emb (j, b)) = (blockMatrix A i j).submatrix e e := by
      ext r s
      change B (finProdFinEquiv.symm (finProdFinEquiv (i, r)))
        (finProdFinEquiv.symm (finProdFinEquiv (j, s))) = A (i, e r) (j, e s)
      rw [finProdFinEquiv.symm_apply_apply, finProdFinEquiv.symm_apply_apply]; rfl
    rw [hmat, det_submatrix_equiv_self e]
  exact hsub ▸ hC.submatrix emb

/-- The reduction map `X ↦ X.trace • 1 - X`. -/
def traceSmulOneSub {n : Type*} [Fintype n] [DecidableEq n] (X : Matrix n n ℂ) : Matrix n n ℂ :=
  X.trace • (1 : Matrix n n ℂ) - X
/-- Definitional expansion of `traceSmulOneSub`. -/
theorem traceSmulOneSub_def {n : Type*} [Fintype n] [DecidableEq n] (X : Matrix n n ℂ) :
    traceSmulOneSub X = X.trace • (1 : Matrix n n ℂ) - X := by rfl
@[simp, grind =] theorem traceSmulOneSub_apply {n : Type*} [Fintype n] [DecidableEq n]
    (X : Matrix n n ℂ) (i j : n) :
    traceSmulOneSub X i j = (if i = j then X.trace else 0) - X i j := by
  by_cases hij : i = j <;> simp [traceSmulOneSub_def, hij]
/-- The unital map `X ↦ X.trace • 1 + X`. -/
def traceSmulOneAdd {n : Type*} [Fintype n] [DecidableEq n] (X : Matrix n n ℂ) : Matrix n n ℂ :=
  X.trace • (1 : Matrix n n ℂ) + X
/-- Definitional expansion of `traceSmulOneAdd`. -/
theorem traceSmulOneAdd_def {n : Type*} [Fintype n] [DecidableEq n] (X : Matrix n n ℂ) :
    traceSmulOneAdd X = X.trace • (1 : Matrix n n ℂ) + X := by rfl
@[simp, grind =] theorem traceSmulOneAdd_apply {n : Type*} [Fintype n] [DecidableEq n]
    (X : Matrix n n ℂ) (i j : n) :
    traceSmulOneAdd X i j = (if i = j then X.trace else 0) + X i j := by
  by_cases hij : i = j <;> simp [traceSmulOneAdd_def, hij]

end PositivityHierarchy

/-! ### 2. Choi's partial-transpose inequalities and copositivity of `X ↦ X.trace • 1 ± X` -/

section ChoiLemma

private lemma sum_ij_lp_r_eq {m n R : Type*} [Fintype m] [Fintype n] [Fintype R]
    (f : m → m → n → n → R → ℂ) :
    (∑ i, ∑ j, ∑ l, ∑ p, ∑ r, f i j l p r) = ∑ r, ∑ l, ∑ p, ∑ i, ∑ j, f i j l p r := by
  have s1 : (∑ i, ∑ j, ∑ l, ∑ p, ∑ r, f i j l p r) = ∑ i, ∑ j, ∑ r, ∑ l, ∑ p, f i j l p r :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
  have s2 : (∑ i, ∑ j, ∑ r, ∑ l, ∑ p, f i j l p r) = ∑ r, ∑ i, ∑ j, ∑ l, ∑ p, f i j l p r := by
    rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
  have s3 : (∑ r, ∑ i, ∑ j, ∑ l, ∑ p, f i j l p r) = ∑ r, ∑ l, ∑ i, ∑ j, ∑ p, f i j l p r :=
    Finset.sum_congr rfl fun _ _ ↦ by
      rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
  have s4 : (∑ r, ∑ l, ∑ i, ∑ j, ∑ p, f i j l p r) = ∑ r, ∑ l, ∑ p, ∑ i, ∑ j, f i j l p r :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
  exact s1.trans (s2.trans (s3.trans s4))

private lemma choi_quad_identity {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {A R : Matrix (m × n) (m × n) ℂ} (hR : R * Rᴴ = A) (x : m × n → ℂ) :
    let W : m × n → n → n → ℂ := fun r l p ↦ ∑ i : m, R (i, l) r * x (i, p)
    star x ⬝ᵥ (((partialTranspose A).partialTraceRight ⊗ₖ (1 : Matrix n n ℂ)) *ᵥ x) =
        (∑ r : m × n, ∑ l : n, ∑ p : n, star (W r l p) * W r l p) ∧
      star x ⬝ᵥ (partialTranspose A *ᵥ x) =
        (∑ r : m × n, ∑ l : n, ∑ p : n, star (W r p l) * W r l p) := by
  intro W
  have hA_ent : ∀ i₁ l₁ i₂ l₂,
      A (i₁, l₁) (i₂, l₂) = ∑ r : m × n, R (i₁, l₁) r * star (R (i₂, l₂) r) :=
    fun i₁ l₁ i₂ l₂ ↦ by
      simpa [Matrix.mul_apply, conjTranspose_apply] using
        (congrFun (congrFun hR (i₁, l₁)) (i₂, l₂)).symm
  have hW₁ : ∀ r l p, star (W r l p) * W r l p =
      ∑ i : m, ∑ j : m, star (x (i, p)) * (R (j, l) r * star (R (i, l) r)) * x (j, p) := by
    intro r l p; simp only [W, star_sum, star_mul]
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hW₂ : ∀ r l p, star (W r p l) * W r l p =
      ∑ i : m, ∑ j : m, star (x (i, l)) * (R (j, l) r * star (R (i, p) r)) * x (j, p) := by
    intro r l p; simp only [W, star_sum, star_mul]
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  constructor
  · have hL1 : star x ⬝ᵥ (((partialTranspose A).partialTraceRight ⊗ₖ (1 : Matrix n n ℂ)) *ᵥ x) =
        ∑ i : m, ∑ j : m, ∑ l : n, ∑ p : n, ∑ r : m × n,
          star (x (i, p)) * (R (j, l) r * star (R (i, l) r)) * x (j, p) := by
      conv_lhs =>
        simp only [dotProduct, mulVec, Fintype.sum_prod_type, kronecker_apply,
          partialTraceRight_apply, partialTranspose_apply, Matrix.one_apply, mul_ite, mul_one,
          mul_zero]
      have hite : ∀ i p, (∑ j : m, ∑ q : n, (if p = q then ∑ l : n, A (j, l) (i, l) else 0) *
          x (j, q)) = ∑ j : m, (∑ l : n, A (j, l) (i, l)) * x (j, p) := fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by simp [ite_mul, Finset.sum_ite_eq]
      have hstep : ∀ i p, star x (i, p) * ∑ j : m, (∑ l : n, A (j, l) (i, l)) * x (j, p) =
          ∑ j : m, ∑ l : n, ∑ r : m × n,
            star (x (i, p)) * (R (j, l) r * star (R (i, l) r)) * x (j, p) := fun i p ↦ by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp_rw [hA_ent, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
          change star (x (i, p)) * _ = _; ring
      simp_rw [hite, hstep]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [hL1, sum_ij_lp_r_eq]
    exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun l _ ↦
      Finset.sum_congr rfl fun p _ ↦ (hW₁ r l p).symm
  · have hL2 : star x ⬝ᵥ (partialTranspose A *ᵥ x) =
        ∑ i : m, ∑ j : m, ∑ l : n, ∑ p : n, ∑ r : m × n,
          star (x (i, l)) * (R (j, l) r * star (R (i, p) r)) * x (j, p) := by
      conv_lhs => simp only [dotProduct, mulVec, Fintype.sum_prod_type, partialTranspose_apply]
      have hstep : ∀ i l, star x (i, l) * ∑ j : m, ∑ p : n, A (j, l) (i, p) * x (j, p) =
          ∑ j : m, ∑ p : n, ∑ r : m × n,
            star (x (i, l)) * (R (j, l) r * star (R (i, p) r)) * x (j, p) := fun i l ↦ by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [hA_ent, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by change star (x (i, l)) * _ = _; ring
      simp_rw [hstep]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [hL2, sum_ij_lp_r_eq]
    exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun l _ ↦
      Finset.sum_congr rfl fun p _ ↦ (hW₂ r l p).symm

private lemma posSemidef_partialTraceRight_kronecker_one_sub_smul {m n : Type*} [Finite m]
    [Fintype n] [DecidableEq n] {A : Matrix (m × n) (m × n) ℂ} (hA : A.PosSemidef)
    (σ : ℝ) (hσ : σ ^ 2 = 1) :
    ((partialTranspose A).partialTraceRight ⊗ₖ (1 : Matrix n n ℂ) -
      (σ : ℂ) • partialTranspose A).PosSemidef := by
  classical
  let := Fintype.ofFinite m; let R : Matrix (m × n) (m × n) ℂ := CFC.sqrt A
  have hR_sq : R * Rᴴ = A := by
    rw [(nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq,
      CFC.sqrt_mul_sqrt_self A hA.nonneg]
  have hherm : ((partialTranspose A).partialTraceRight ⊗ₖ (1 : Matrix n n ℂ) -
      (σ : ℂ) • partialTranspose A).IsHermitian := by
    have hpt : (partialTranspose A).IsHermitian := partialTranspose_isHermitian hA.isHermitian
    have htr : (partialTranspose A).partialTraceRight.IsHermitian := by
      rw [IsHermitian, ← partialTraceRight_conjTranspose, hpt.eq]
    exact (by rw [IsHermitian, conjTranspose_kronecker, htr.eq, conjTranspose_one] :
      ((partialTranspose A).partialTraceRight ⊗ₖ (1 : Matrix n n ℂ)).IsHermitian).sub
      (by rw [IsHermitian, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hpt.eq])
  refine posSemidef_iff_dotProduct_mulVec.mpr ⟨hherm, fun x ↦ ?_⟩
  let W : m × n → n → n → ℂ := fun r l p ↦ ∑ i : m, R (i, l) r * x (i, p)
  obtain ⟨hterm1, hterm2⟩ := choi_quad_identity hR_sq x
  have hσc : (σ : ℂ) ^ 2 = 1 := by exact_mod_cast hσ
  have hquad : 2 * (star x ⬝ᵥ (((partialTranspose A).partialTraceRight ⊗ₖ (1 : Matrix n n ℂ) -
      (σ : ℂ) • partialTranspose A) *ᵥ x)) =
      ∑ r : m × n, ∑ l : n, ∑ p : n,
        star (W r l p - (σ : ℂ) * W r p l) * (W r l p - (σ : ℂ) * W r p l) := by
    rw [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul, hterm1, hterm2]
    have hdiag : (∑ r : m × n, ∑ l : n, ∑ p : n, star (W r p l) * W r p l) =
        ∑ r : m × n, ∑ l : n, ∑ p : n, star (W r l p) * W r l p :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    have hcross : (∑ r : m × n, ∑ l : n, ∑ p : n, star (W r l p) * W r p l) =
        ∑ r : m × n, ∑ l : n, ∑ p : n, star (W r p l) * W r l p :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    have hexp : ∀ r l p, star (W r l p - (σ : ℂ) * W r p l) * (W r l p - (σ : ℂ) * W r p l) =
        star (W r l p) * W r l p + (σ : ℂ) ^ 2 * (star (W r p l) * W r p l) -
          (σ : ℂ) * (star (W r l p) * W r p l) - (σ : ℂ) * (star (W r p l) * W r l p) :=
      fun _ _ _ ↦ by simp only [star_sub, star_mul, Complex.star_def, Complex.conj_ofReal]; ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hσc, one_mul]
    dsimp only [W] at hdiag hcross ⊢; rw [hdiag, hcross]; ring
  have hnonneg : 0 ≤ ∑ r : m × n, ∑ l : n, ∑ p : n,
      star (W r l p - (σ : ℂ) * W r p l) * (W r l p - (σ : ℂ) * W r p l) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by
      rw [Complex.star_def, mul_comm, Complex.mul_conj]
      exact (RCLike.ofReal_nonneg (K := ℂ)).mpr (Complex.normSq_nonneg _)
  rw [← hquad] at hnonneg
  have hhalf : (0 : ℂ) ≤ ((2⁻¹ : ℝ) : ℂ) :=
    (RCLike.ofReal_nonneg (K := ℂ)).mpr (inv_nonneg.mpr (by norm_num))
  have hmul := complex_mul_le_mul_of_nonneg_left hnonneg hhalf
  rwa [mul_zero, ← mul_assoc, show ((2⁻¹ : ℝ) : ℂ) * 2 = 1 by norm_num, one_mul] at hmul

/-- Choi's right partial-transpose upper bound: for positive semidefinite `A`,
`partialTranspose A ≤ (partialTranspose A).partialTraceRight ⊗ₖ 1`. -/
theorem partialTranspose_le_partialTraceRight_kronecker_one {m n : Type*}
    [Finite m] [Fintype n] [DecidableEq n] {A : Matrix (m × n) (m × n) ℂ} (hA : A.PosSemidef) :
    partialTranspose A ≤ (partialTranspose A).partialTraceRight ⊗ₖ (1 : Matrix n n ℂ) := by
  simpa only [Matrix.le_iff, Complex.ofReal_one, one_smul] using
    posSemidef_partialTraceRight_kronecker_one_sub_smul hA 1 (by norm_num)
/-- Choi's right partial-transpose lower bound: for positive semidefinite `A`,
`-partialTranspose A ≤ (partialTranspose A).partialTraceRight ⊗ₖ 1`. -/
theorem neg_partialTranspose_le_partialTraceRight_kronecker_one {m n : Type*}
    [Finite m] [Fintype n] [DecidableEq n] {A : Matrix (m × n) (m × n) ℂ} (hA : A.PosSemidef) :
    -partialTranspose A ≤ (partialTranspose A).partialTraceRight ⊗ₖ (1 : Matrix n n ℂ) := by
  simpa only [Matrix.le_iff, sub_neg_eq_add, Complex.ofReal_neg, Complex.ofReal_one, neg_smul,
    one_smul] using posSemidef_partialTraceRight_kronecker_one_sub_smul hA (-1) (by norm_num)

private lemma posSemidef_one_kronecker_partialTraceLeft_sub_smul {m n : Type*} [Fintype m]
    [DecidableEq m] [Finite n] {A : Matrix (m × n) (m × n) ℂ} (hA : A.PosSemidef)
    (σ : ℝ) (hσ : σ ^ 2 = 1) :
    ((1 : Matrix m m ℂ) ⊗ₖ A.partialTraceLeft - (σ : ℂ) • partialTranspose A).PosSemidef := by
  classical
  let := Fintype.ofFinite n
  have ht := (posSemidef_partialTraceRight_kronecker_one_sub_smul
    ((posSemidef_blockSwap A).mpr hA) σ hσ).transpose
  rw [partialTraceRight_partialTranspose, ← partialTraceLeft_eq_partialTraceRight_blockSwap,
    transpose_sub, transpose_smul, ← kroneckerMap_transpose, transpose_transpose, transpose_one,
    partialTranspose_blockSwap, transpose_transpose] at ht
  have hbk : blockSwap (A.partialTraceLeft ⊗ₖ (1 : Matrix m m ℂ) -
      (σ : ℂ) • blockSwap (partialTranspose A)) =
      (1 : Matrix m m ℂ) ⊗ₖ A.partialTraceLeft - (σ : ℂ) • partialTranspose A := by
    rw [blockSwap_sub, blockSwap_smul, blockSwap_kronecker, blockSwap_blockSwap]
  exact hbk ▸ (posSemidef_blockSwap _).mpr ht

/-- Choi's left partial-transpose upper bound: for positive semidefinite `A`,
`partialTranspose A ≤ 1 ⊗ₖ A.partialTraceLeft`. -/
theorem partialTranspose_le_one_kronecker_partialTraceLeft {m n : Type*}
    [Fintype m] [DecidableEq m] [Finite n] {A : Matrix (m × n) (m × n) ℂ} (hA : A.PosSemidef) :
    partialTranspose A ≤ (1 : Matrix m m ℂ) ⊗ₖ A.partialTraceLeft := by
  simpa only [Matrix.le_iff, Complex.ofReal_one, one_smul] using
    posSemidef_one_kronecker_partialTraceLeft_sub_smul hA 1 (by norm_num)
/-- Choi's left partial-transpose lower bound: for positive semidefinite `A`,
`-partialTranspose A ≤ 1 ⊗ₖ A.partialTraceLeft`. -/
theorem neg_partialTranspose_le_one_kronecker_partialTraceLeft {m n : Type*}
    [Fintype m] [DecidableEq m] [Finite n] {A : Matrix (m × n) (m × n) ℂ} (hA : A.PosSemidef) :
    -partialTranspose A ≤ (1 : Matrix m m ℂ) ⊗ₖ A.partialTraceLeft := by
  simpa only [Matrix.le_iff, sub_neg_eq_add, Complex.ofReal_neg, Complex.ofReal_one, neg_smul,
    one_smul] using posSemidef_one_kronecker_partialTraceLeft_sub_smul hA (-1) (by norm_num)

/-- The reduction map `X ↦ X.trace • 1 - X` is completely copositive. -/
theorem isCompletelyCopositive_traceSmulOneSub {n : Type*} [Fintype n] [DecidableEq n] :
    IsCompletelyCopositive (traceSmulOneSub (n := n)) := fun _ _ A hA ↦ by
  have hblk : blockMap traceSmulOneSub (partialTranspose A) =
      (partialTranspose A).partialTraceRight ⊗ₖ (1 : Matrix n n ℂ) - partialTranspose A := by
    ext ⟨i, a⟩ ⟨j, b⟩; simp [trace, Matrix.one_apply, mul_ite, mul_one, mul_zero]
  exact hblk ▸ Matrix.le_iff.mp (partialTranspose_le_partialTraceRight_kronecker_one hA)
/-- The reduction map `X ↦ X.trace • 1 - X` is `2`-copositive. -/
theorem isMCopositive_two_traceSmulOneSub {n : Type*} [Fintype n] [DecidableEq n] :
    IsMCopositive 2 (traceSmulOneSub (n := n)) :=
  isCompletelyCopositive_traceSmulOneSub 2 (by omega)
/-- The map `X ↦ X.trace • 1 + X` is completely positive. -/
theorem isCompletelyPositive_traceSmulOneAdd {n : Type*} [Fintype n] [DecidableEq n] :
    IsCompletelyPositive (traceSmulOneAdd (n := n)) := fun _ _ A hA ↦ by
  have hblk : blockMap traceSmulOneAdd A = A.partialTraceRight ⊗ₖ (1 : Matrix n n ℂ) + A := by
    ext ⟨i, a⟩ ⟨j, b⟩; simp [trace, Matrix.one_apply, mul_ite, mul_one, mul_zero]
  exact hblk ▸ (hA.partialTraceRight.kronecker PosSemidef.one).add hA
/-- The map `X ↦ X.trace • 1 + X` is completely copositive. -/
theorem isCompletelyCopositive_traceSmulOneAdd {n : Type*} [Fintype n] [DecidableEq n] :
    IsCompletelyCopositive (traceSmulOneAdd (n := n)) := fun _ _ A hA ↦ by
  have hblk : blockMap traceSmulOneAdd (partialTranspose A) =
      (partialTranspose A).partialTraceRight ⊗ₖ (1 : Matrix n n ℂ) + partialTranspose A := by
    ext ⟨i, a⟩ ⟨j, b⟩; simp [trace, Matrix.one_apply, mul_ite, mul_one, mul_zero]
  have hle := neg_partialTranspose_le_partialTraceRight_kronecker_one hA
  rw [Matrix.le_iff, sub_neg_eq_add] at hle; exact hblk ▸ hle
/-- The map `X ↦ X.trace • 1 + X` is `2`-copositive. -/
theorem isMCopositive_two_traceSmulOneAdd {n : Type*} [Fintype n] [DecidableEq n] :
    IsMCopositive 2 (traceSmulOneAdd (n := n)) :=
  isCompletelyCopositive_traceSmulOneAdd 2 (by omega)
/-- The map `X ↦ X.trace • 1 + X` is completely PPT. -/
theorem isCompletelyPPT_traceSmulOneAdd {n : Type*} [Fintype n] [DecidableEq n] :
    IsCompletelyPPT (traceSmulOneAdd (n := n)) :=
  ⟨isCompletelyPositive_traceSmulOneAdd, isCompletelyCopositive_traceSmulOneAdd⟩

end ChoiLemma

/-! ### 3. Partial-transpose maps $\Phi_1^\pm, \Phi_2^\pm$ and commutation identities -/

section PhiMaps
variable {m n : Type*}

/-- The bipartite linear map $\Phi_1^-(X) = I_m \otimes \mathrm{tr}_1(X^\tau) - X^\tau$. -/
def phiLeftSub [Fintype m] [DecidableEq m] (X : Matrix (m × n) (m × n) ℂ) :
    Matrix (m × n) (m × n) ℂ :=
  (1 : Matrix m m ℂ) ⊗ₖ (partialTranspose X).partialTraceLeft - partialTranspose X
/-- Definitional expansion of `phiLeftSub`. -/
theorem phiLeftSub_def [Fintype m] [DecidableEq m] (X : Matrix (m × n) (m × n) ℂ) :
    phiLeftSub X =
      (1 : Matrix m m ℂ) ⊗ₖ (partialTranspose X).partialTraceLeft - partialTranspose X := by rfl
/-- Rewriting `phiLeftSub X` via `(partialTranspose X).partialTraceLeft = X.partialTraceLeft`. -/
theorem phiLeftSub_eq [Fintype m] [DecidableEq m] (X : Matrix (m × n) (m × n) ℂ) :
    phiLeftSub X = (1 : Matrix m m ℂ) ⊗ₖ X.partialTraceLeft - partialTranspose X := by
  rw [phiLeftSub_def, partialTraceLeft_partialTranspose]
@[simp, grind =] theorem phiLeftSub_apply [Fintype m] [DecidableEq m]
    (X : Matrix (m × n) (m × n) ℂ) (i j : m) (l k : n) :
    phiLeftSub X (i, l) (j, k) =
      (if i = j then ∑ r : m, X (r, l) (r, k) else 0) - X (j, l) (i, k) := by
  rw [phiLeftSub_eq]; simp [Matrix.one_apply]

/-- The bipartite linear map $\Phi_2^-(X) = (\mathrm{tr}_2(X^\tau)) \otimes I_n - X^\tau$. -/
def phiRightSub [Fintype n] [DecidableEq n] (X : Matrix (m × n) (m × n) ℂ) :
    Matrix (m × n) (m × n) ℂ :=
  (partialTranspose X).partialTraceRight ⊗ₖ (1 : Matrix n n ℂ) - partialTranspose X
/-- Definitional expansion of `phiRightSub`. -/
theorem phiRightSub_def [Fintype n] [DecidableEq n] (X : Matrix (m × n) (m × n) ℂ) :
    phiRightSub X =
      (partialTranspose X).partialTraceRight ⊗ₖ (1 : Matrix n n ℂ) - partialTranspose X := by rfl
@[simp, grind =] theorem phiRightSub_apply [Fintype n] [DecidableEq n]
    (X : Matrix (m × n) (m × n) ℂ) (i j : m) (l k : n) :
    phiRightSub X (i, l) (j, k) =
      (if l = k then ∑ r : n, X (j, r) (i, r) else 0) - X (j, l) (i, k) := by
  rw [phiRightSub_def]; simp [Matrix.one_apply]

/-- The bipartite linear map $\Phi_1^+(X) = I_m \otimes \mathrm{tr}_1(X^\tau) + X^\tau$. -/
def phiLeftAdd [Fintype m] [DecidableEq m] (X : Matrix (m × n) (m × n) ℂ) :
    Matrix (m × n) (m × n) ℂ :=
  (1 : Matrix m m ℂ) ⊗ₖ (partialTranspose X).partialTraceLeft + partialTranspose X
/-- Definitional expansion of `phiLeftAdd`. -/
theorem phiLeftAdd_def [Fintype m] [DecidableEq m] (X : Matrix (m × n) (m × n) ℂ) :
    phiLeftAdd X =
      (1 : Matrix m m ℂ) ⊗ₖ (partialTranspose X).partialTraceLeft + partialTranspose X := by rfl
/-- Rewriting `phiLeftAdd X` via `(partialTranspose X).partialTraceLeft = X.partialTraceLeft`. -/
theorem phiLeftAdd_eq [Fintype m] [DecidableEq m] (X : Matrix (m × n) (m × n) ℂ) :
    phiLeftAdd X = (1 : Matrix m m ℂ) ⊗ₖ X.partialTraceLeft + partialTranspose X := by
  rw [phiLeftAdd_def, partialTraceLeft_partialTranspose]
@[simp, grind =] theorem phiLeftAdd_apply [Fintype m] [DecidableEq m]
    (X : Matrix (m × n) (m × n) ℂ) (i j : m) (l k : n) :
    phiLeftAdd X (i, l) (j, k) =
      (if i = j then ∑ r : m, X (r, l) (r, k) else 0) + X (j, l) (i, k) := by
  rw [phiLeftAdd_eq]; simp [Matrix.one_apply]

/-- The bipartite linear map $\Phi_2^+(X) = (\mathrm{tr}_2(X^\tau)) \otimes I_n + X^\tau$. -/
def phiRightAdd [Fintype n] [DecidableEq n] (X : Matrix (m × n) (m × n) ℂ) :
    Matrix (m × n) (m × n) ℂ :=
  (partialTranspose X).partialTraceRight ⊗ₖ (1 : Matrix n n ℂ) + partialTranspose X
/-- Definitional expansion of `phiRightAdd`. -/
theorem phiRightAdd_def [Fintype n] [DecidableEq n] (X : Matrix (m × n) (m × n) ℂ) :
    phiRightAdd X =
      (partialTranspose X).partialTraceRight ⊗ₖ (1 : Matrix n n ℂ) + partialTranspose X := by rfl
@[simp, grind =] theorem phiRightAdd_apply [Fintype n] [DecidableEq n]
    (X : Matrix (m × n) (m × n) ℂ) (i j : m) (l k : n) :
    phiRightAdd X (i, l) (j, k) =
      (if l = k then ∑ r : n, X (j, r) (i, r) else 0) + X (j, l) (i, k) := by
  rw [phiRightAdd_def]; simp [Matrix.one_apply]

/-- `phiLeftSub` bundled as a `ℂ`-linear map. -/
def phiLeftSubLinearMap [Fintype m] [DecidableEq m] :
    Matrix (m × n) (m × n) ℂ →ₗ[ℂ] Matrix (m × n) (m × n) ℂ where
  toFun := phiLeftSub
  map_add' _ _ := by simp [phiLeftSub_def, kronecker_add]; abel
  map_smul' _ _ := by simp [phiLeftSub_def, kronecker_smul, smul_sub]
/-- Definitional expansion of `phiLeftSubLinearMap`. -/
theorem phiLeftSubLinearMap_def [Fintype m] [DecidableEq m] :
    (phiLeftSubLinearMap : Matrix (m × n) (m × n) ℂ →ₗ[ℂ] Matrix (m × n) (m × n) ℂ).toFun =
      phiLeftSub := by rfl
@[simp, grind =] theorem phiLeftSubLinearMap_apply [Fintype m] [DecidableEq m]
    (X : Matrix (m × n) (m × n) ℂ) : phiLeftSubLinearMap X = phiLeftSub X := by rfl
/-- `phiRightSub` bundled as a `ℂ`-linear map. -/
def phiRightSubLinearMap [Fintype n] [DecidableEq n] :
    Matrix (m × n) (m × n) ℂ →ₗ[ℂ] Matrix (m × n) (m × n) ℂ where
  toFun := phiRightSub
  map_add' _ _ := by simp [phiRightSub_def, add_kronecker]; abel
  map_smul' _ _ := by simp [phiRightSub_def, smul_kronecker, smul_sub]
/-- Definitional expansion of `phiRightSubLinearMap`. -/
theorem phiRightSubLinearMap_def [Fintype n] [DecidableEq n] :
    (phiRightSubLinearMap : Matrix (m × n) (m × n) ℂ →ₗ[ℂ] Matrix (m × n) (m × n) ℂ).toFun =
      phiRightSub := by rfl
@[simp, grind =] theorem phiRightSubLinearMap_apply [Fintype n] [DecidableEq n]
    (X : Matrix (m × n) (m × n) ℂ) : phiRightSubLinearMap X = phiRightSub X := by rfl
/-- `phiLeftAdd` bundled as a `ℂ`-linear map. -/
def phiLeftAddLinearMap [Fintype m] [DecidableEq m] :
    Matrix (m × n) (m × n) ℂ →ₗ[ℂ] Matrix (m × n) (m × n) ℂ where
  toFun := phiLeftAdd
  map_add' _ _ := by simp [phiLeftAdd_def, kronecker_add]; abel
  map_smul' _ _ := by simp [phiLeftAdd_def, kronecker_smul, smul_add]
/-- Definitional expansion of `phiLeftAddLinearMap`. -/
theorem phiLeftAddLinearMap_def [Fintype m] [DecidableEq m] :
    (phiLeftAddLinearMap : Matrix (m × n) (m × n) ℂ →ₗ[ℂ] Matrix (m × n) (m × n) ℂ).toFun =
      phiLeftAdd := by rfl
@[simp, grind =] theorem phiLeftAddLinearMap_apply [Fintype m] [DecidableEq m]
    (X : Matrix (m × n) (m × n) ℂ) : phiLeftAddLinearMap X = phiLeftAdd X := by rfl
/-- `phiRightAdd` bundled as a `ℂ`-linear map. -/
def phiRightAddLinearMap [Fintype n] [DecidableEq n] :
    Matrix (m × n) (m × n) ℂ →ₗ[ℂ] Matrix (m × n) (m × n) ℂ where
  toFun := phiRightAdd
  map_add' _ _ := by simp [phiRightAdd_def, add_kronecker]; abel
  map_smul' _ _ := by simp [phiRightAdd_def, smul_kronecker, smul_add]
/-- Definitional expansion of `phiRightAddLinearMap`. -/
theorem phiRightAddLinearMap_def [Fintype n] [DecidableEq n] :
    (phiRightAddLinearMap : Matrix (m × n) (m × n) ℂ →ₗ[ℂ] Matrix (m × n) (m × n) ℂ).toFun =
      phiRightAdd := by rfl
@[simp, grind =] theorem phiRightAddLinearMap_apply [Fintype n] [DecidableEq n]
    (X : Matrix (m × n) (m × n) ℂ) : phiRightAddLinearMap X = phiRightAdd X := by rfl

/-- $\Phi_1^-$ is a positive matrix map. -/
theorem isPosMatrixMap_phiLeftSub [Fintype m] [DecidableEq m] [Finite n] :
    IsPosMatrixMap (phiLeftSub (m := m) (n := n)) := fun _ hA ↦ by
  rw [phiLeftSub_eq]; exact Matrix.le_iff.mp (partialTranspose_le_one_kronecker_partialTraceLeft hA)
/-- $\Phi_2^-$ is a positive matrix map. -/
theorem isPosMatrixMap_phiRightSub [Finite m] [Fintype n] [DecidableEq n] :
    IsPosMatrixMap (phiRightSub (m := m) (n := n)) := fun _ hA ↦ by
  rw [phiRightSub_def]
  exact Matrix.le_iff.mp (partialTranspose_le_partialTraceRight_kronecker_one hA)
/-- $\Phi_1^+$ is a positive matrix map. -/
theorem isPosMatrixMap_phiLeftAdd [Fintype m] [DecidableEq m] [Finite n] :
    IsPosMatrixMap (phiLeftAdd (m := m) (n := n)) := fun _ hA ↦ by
  have h := Matrix.le_iff.mp (neg_partialTranspose_le_one_kronecker_partialTraceLeft hA)
  rwa [sub_neg_eq_add, ← phiLeftAdd_eq] at h
/-- $\Phi_2^+$ is a positive matrix map. -/
theorem isPosMatrixMap_phiRightAdd [Finite m] [Fintype n] [DecidableEq n] :
    IsPosMatrixMap (phiRightAdd (m := m) (n := n)) := fun _ hA ↦ by
  have h := Matrix.le_iff.mp (neg_partialTranspose_le_partialTraceRight_kronecker_one hA)
  rwa [sub_neg_eq_add, ← phiRightAdd_def] at h

private lemma phiLeft_phiRight_sign_eq [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (σ₁ σ₂ : ℂ) (X : Matrix (m × n) (m × n) ℂ) :
    ((1 : Matrix m m ℂ) ⊗ₖ
        (partialTranspose ((partialTranspose X).partialTraceRight ⊗ₖ (1 : Matrix n n ℂ) +
          σ₂ • partialTranspose X)).partialTraceLeft +
      σ₁ • partialTranspose ((partialTranspose X).partialTraceRight ⊗ₖ (1 : Matrix n n ℂ) +
        σ₂ • partialTranspose X)) =
      X.trace • (1 : Matrix (m × n) (m × n) ℂ) + σ₂ • ((1 : Matrix m m ℂ) ⊗ₖ X.partialTraceLeft) +
        σ₁ • (X.partialTraceRight ⊗ₖ (1 : Matrix n n ℂ)) + (σ₁ * σ₂) • X := by
  have hpt : partialTranspose ((partialTranspose X).partialTraceRight ⊗ₖ (1 : Matrix n n ℂ) +
      σ₂ • partialTranspose X) = X.partialTraceRight ⊗ₖ (1 : Matrix n n ℂ) + σ₂ • X := by
    rw [partialTranspose_add, partialTranspose_smul, partialTranspose_kronecker_one,
      partialTraceRight_partialTranspose, transpose_transpose, partialTranspose_partialTranspose]
  have htr : (X.partialTraceRight ⊗ₖ (1 : Matrix n n ℂ) + σ₂ • X).partialTraceLeft =
      X.trace • (1 : Matrix n n ℂ) + σ₂ • X.partialTraceLeft := by
    rw [partialTraceLeft_add, partialTraceLeft_smul, partialTraceLeft_kronecker,
      trace_partialTraceRight]
  rw [hpt, htr, kronecker_add, kronecker_smul, kronecker_smul, one_kronecker_one, smul_add,
    smul_smul]; abel

private lemma phiRight_phiLeft_sign_eq [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (σ₁ σ₂ : ℂ) (X : Matrix (m × n) (m × n) ℂ) :
    ((partialTranspose ((1 : Matrix m m ℂ) ⊗ₖ (partialTranspose X).partialTraceLeft +
        σ₁ • partialTranspose X)).partialTraceRight ⊗ₖ (1 : Matrix n n ℂ) +
      σ₂ • partialTranspose ((1 : Matrix m m ℂ) ⊗ₖ (partialTranspose X).partialTraceLeft +
        σ₁ • partialTranspose X)) =
      X.trace • (1 : Matrix (m × n) (m × n) ℂ) + σ₂ • ((1 : Matrix m m ℂ) ⊗ₖ X.partialTraceLeft) +
        σ₁ • (X.partialTraceRight ⊗ₖ (1 : Matrix n n ℂ)) + (σ₁ * σ₂) • X := by
  rw [partialTraceLeft_partialTranspose]
  have hpt : partialTranspose ((1 : Matrix m m ℂ) ⊗ₖ X.partialTraceLeft +
      σ₁ • partialTranspose X) = (1 : Matrix m m ℂ) ⊗ₖ X.partialTraceLeft + σ₁ • X := by
    rw [partialTranspose_add, partialTranspose_smul, partialTranspose_one_kronecker,
      partialTranspose_partialTranspose]
  have htr : ((1 : Matrix m m ℂ) ⊗ₖ X.partialTraceLeft + σ₁ • X).partialTraceRight =
      X.trace • (1 : Matrix m m ℂ) + σ₁ • X.partialTraceRight := by
    rw [partialTraceRight_add, partialTraceRight_smul, partialTraceRight_kronecker,
      trace_partialTraceLeft]
  rw [hpt, htr, add_kronecker, smul_kronecker, smul_kronecker, one_kronecker_one, smul_add,
    smul_smul, mul_comm σ₂ σ₁]; abel

section Commutation
variable [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Explicit expansion of the composite map `phiLeftSub (phiRightSub X)`. -/
theorem phiLeftSub_phiRightSub_eq (X : Matrix (m × n) (m × n) ℂ) :
    phiLeftSub (phiRightSub X) = X.trace • (1 : Matrix (m × n) (m × n) ℂ) + X -
      ((1 : Matrix m m ℂ) ⊗ₖ X.partialTraceLeft + X.partialTraceRight ⊗ₖ (1 : Matrix n n ℂ)) := by
  have h := phiLeft_phiRight_sign_eq (-1) (-1) X
  simp only [neg_one_smul, neg_mul_neg, one_mul, one_smul] at h
  simp only [phiLeftSub_def, phiRightSub_def, sub_eq_add_neg]; rw [h]; abel
/-- Commutation of $\Phi_1^-$ and $\Phi_2^-$:
$\Phi_1^-(\Phi_2^-(X)) = \Phi_2^-(\Phi_1^-(X))$ for every bipartite matrix $X$. -/
theorem phiLeftSub_phiRightSub (X : Matrix (m × n) (m × n) ℂ) :
    phiLeftSub (phiRightSub X) = phiRightSub (phiLeftSub X) := by
  have h := (phiLeft_phiRight_sign_eq (-1) (-1) X).trans
    (phiRight_phiLeft_sign_eq (-1) (-1) X).symm
  simp only [neg_one_smul] at h
  simpa only [phiLeftSub_def, phiRightSub_def, sub_eq_add_neg] using h
/-- Explicit expansion of the composite map `phiLeftSub (phiRightAdd X)`. -/
theorem phiLeftSub_phiRightAdd_eq (X : Matrix (m × n) (m × n) ℂ) :
    phiLeftSub (phiRightAdd X) =
      (X.trace • (1 : Matrix (m × n) (m × n) ℂ) - X.partialTraceRight ⊗ₖ (1 : Matrix n n ℂ)) -
        (X - (1 : Matrix m m ℂ) ⊗ₖ X.partialTraceLeft) := by
  have h := phiLeft_phiRight_sign_eq (-1) 1 X
  simp only [one_smul, neg_one_smul, mul_one] at h
  simp only [phiLeftSub_def, phiRightAdd_def, sub_eq_add_neg]; rw [h]; abel
/-- Commutation of $\Phi_1^-$ and $\Phi_2^+$:
$\Phi_1^-(\Phi_2^+(X)) = \Phi_2^+(\Phi_1^-(X))$ for every bipartite matrix $X$. -/
theorem phiLeftSub_phiRightAdd (X : Matrix (m × n) (m × n) ℂ) :
    phiLeftSub (phiRightAdd X) = phiRightAdd (phiLeftSub X) := by
  have h := (phiLeft_phiRight_sign_eq (-1) 1 X).trans (phiRight_phiLeft_sign_eq (-1) 1 X).symm
  simp only [one_smul, neg_one_smul] at h
  simpa only [phiLeftSub_def, phiRightAdd_def, sub_eq_add_neg] using h
/-- Explicit expansion of the composite map `phiLeftAdd (phiRightSub X)`. -/
theorem phiLeftAdd_phiRightSub_eq (X : Matrix (m × n) (m × n) ℂ) :
    phiLeftAdd (phiRightSub X) =
      (X.trace • (1 : Matrix (m × n) (m × n) ℂ) + X.partialTraceRight ⊗ₖ (1 : Matrix n n ℂ)) -
        (X + (1 : Matrix m m ℂ) ⊗ₖ X.partialTraceLeft) := by
  have h := phiLeft_phiRight_sign_eq 1 (-1) X
  simp only [one_smul, neg_one_smul, one_mul] at h
  simp only [phiLeftAdd_def, phiRightSub_def, sub_eq_add_neg]; rw [h]; abel
/-- Commutation of $\Phi_1^+$ and $\Phi_2^-$:
$\Phi_1^+(\Phi_2^-(X)) = \Phi_2^-(\Phi_1^+(X))$ for every bipartite matrix $X$. -/
theorem phiLeftAdd_phiRightSub (X : Matrix (m × n) (m × n) ℂ) :
    phiLeftAdd (phiRightSub X) = phiRightSub (phiLeftAdd X) := by
  have h := (phiLeft_phiRight_sign_eq 1 (-1) X).trans (phiRight_phiLeft_sign_eq 1 (-1) X).symm
  simp only [one_smul, neg_one_smul] at h
  simpa only [phiLeftAdd_def, phiRightSub_def, sub_eq_add_neg] using h
/-- Commutation of $\Phi_1^+$ and $\Phi_2^+$:
$\Phi_1^+(\Phi_2^+(X)) = \Phi_2^+(\Phi_1^+(X))$ for every bipartite matrix $X$. -/
theorem phiLeftAdd_phiRightAdd (X : Matrix (m × n) (m × n) ℂ) :
    phiLeftAdd (phiRightAdd X) = phiRightAdd (phiLeftAdd X) := by
  have h := (phiLeft_phiRight_sign_eq 1 1 X).trans (phiRight_phiLeft_sign_eq 1 1 X).symm
  simp only [one_smul] at h
  simpa only [phiLeftAdd_def, phiRightAdd_def] using h

end Commutation
end PhiMaps

/-! ### 4. Ando's inequality, Li–Liu–Huang inequalities, and Bell-state incomparability -/

section AndoAndLLH
variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Ando's partial-trace Loewner inequality: for positive semidefinite `A`,
`1 ⊗ₖ A.partialTraceLeft + A.partialTraceRight ⊗ₖ 1 ≤ A.trace • 1 + A`. -/
theorem ando_partialTrace_le {A : Matrix (m × n) (m × n) ℂ} (hA : A.PosSemidef) :
    (1 : Matrix m m ℂ) ⊗ₖ A.partialTraceLeft + A.partialTraceRight ⊗ₖ (1 : Matrix n n ℂ) ≤
      A.trace • (1 : Matrix (m × n) (m × n) ℂ) + A := by
  have hpos := isPosMatrixMap_phiLeftSub (isPosMatrixMap_phiRightSub hA)
  rwa [phiLeftSub_phiRightSub_eq, ← Matrix.le_iff] at hpos
/-- Difference form of Ando's partial-trace inequality: for positive semidefinite `A`,
`1 ⊗ₖ A.partialTraceLeft - A ≤ A.trace • 1 - A.partialTraceRight ⊗ₖ 1`. -/
theorem ando_partialTrace_sub_le {A : Matrix (m × n) (m × n) ℂ} (hA : A.PosSemidef) :
    (1 : Matrix m m ℂ) ⊗ₖ A.partialTraceLeft - A ≤
      A.trace • (1 : Matrix (m × n) (m × n) ℂ) - A.partialTraceRight ⊗ₖ (1 : Matrix n n ℂ) := by
  have h := ando_partialTrace_le hA; rw [Matrix.le_iff] at h ⊢; convert h using 1; abel
/-- First Li–Liu–Huang partial-trace inequality: for positive semidefinite `A`,
`A - 1 ⊗ₖ A.partialTraceLeft ≤ A.trace • 1 - A.partialTraceRight ⊗ₖ 1`. -/
theorem li_liu_huang_sub {A : Matrix (m × n) (m × n) ℂ} (hA : A.PosSemidef) :
    A - (1 : Matrix m m ℂ) ⊗ₖ A.partialTraceLeft ≤
      A.trace • (1 : Matrix (m × n) (m × n) ℂ) - A.partialTraceRight ⊗ₖ (1 : Matrix n n ℂ) := by
  have hpos := isPosMatrixMap_phiLeftSub (isPosMatrixMap_phiRightAdd hA)
  rwa [phiLeftSub_phiRightAdd_eq, ← Matrix.le_iff] at hpos
/-- Second Li–Liu–Huang partial-trace inequality: for positive semidefinite `A`,
`A + 1 ⊗ₖ A.partialTraceLeft ≤ A.trace • 1 + A.partialTraceRight ⊗ₖ 1`. -/
theorem li_liu_huang_add {A : Matrix (m × n) (m × n) ℂ} (hA : A.PosSemidef) :
    A + (1 : Matrix m m ℂ) ⊗ₖ A.partialTraceLeft ≤
      A.trace • (1 : Matrix (m × n) (m × n) ℂ) + A.partialTraceRight ⊗ₖ (1 : Matrix n n ℂ) := by
  have hpos := isPosMatrixMap_phiLeftAdd (isPosMatrixMap_phiRightSub hA)
  rwa [phiLeftAdd_phiRightSub_eq, ← Matrix.le_iff] at hpos

/-- On `pptCounterexample`, `1 ⊗ₖ pptCounterexample.partialTraceLeft` and `pptCounterexample` are
incomparable in the Loewner order. -/
theorem pptCounterexample_incomparable :
    ¬ ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ pptCounterexample.partialTraceLeft ≤ pptCounterexample) ∧
      ¬ (pptCounterexample ≤
        (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ pptCounterexample.partialTraceLeft) := by
  have htr : pptCounterexample.partialTraceLeft = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [partialTraceLeft_apply]
  rw [htr, one_kronecker_one]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · let w : Fin 2 × Fin 2 → ℂ := fun p ↦ if p = (0, 1) then 1 else 0
    have hq := (Matrix.le_iff.mp h).re_dotProduct_nonneg w
    have hval : star w ⬝ᵥ (pptCounterexample - 1) *ᵥ w = (-1 : ℂ) := by simp [w, dotProduct, mulVec]
    rw [hval] at hq; norm_num at hq
  · let u : Fin 2 × Fin 2 → ℂ := fun p ↦ if p.1 = p.2 then 1 else 0
    have hq := (Matrix.le_iff.mp h).re_dotProduct_nonneg u
    have hval : star u ⬝ᵥ (1 - pptCounterexample) *ᵥ u = (-2 : ℂ) := by
      simp [u, dotProduct, mulVec, Fintype.sum_prod_type, Fin.sum_univ_two]; norm_num
    rw [hval] at hq; norm_num at hq

/-- Choi's, Ando's, and Li–Liu–Huang's inequalities instantiated on `pptCounterexample`. -/
theorem pptCounterexample_choi_bounds :
    let A := pptCounterexample
    (phiLeftSub A).PosSemidef ∧ (phiRightSub A).PosSemidef ∧
      (phiLeftAdd A).PosSemidef ∧ (phiRightAdd A).PosSemidef ∧
      (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ A.partialTraceLeft +
        A.partialTraceRight ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤
        A.trace • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) + A ∧
      A - (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ A.partialTraceLeft ≤
        A.trace • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) -
          A.partialTraceRight ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      A + (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ A.partialTraceLeft ≤
        A.trace • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) +
          A.partialTraceRight ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
  ⟨isPosMatrixMap_phiLeftSub posSemidef_pptCounterexample,
   isPosMatrixMap_phiRightSub posSemidef_pptCounterexample,
   isPosMatrixMap_phiLeftAdd posSemidef_pptCounterexample,
   isPosMatrixMap_phiRightAdd posSemidef_pptCounterexample,
   ando_partialTrace_le posSemidef_pptCounterexample,
   li_liu_huang_sub posSemidef_pptCounterexample,
   li_liu_huang_add posSemidef_pptCounterexample⟩

end AndoAndLLH

end Papers.arxiv_2003_04520
