module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dene Lepine, "Explicit formulas for Eigenvalues of Capelli operators for the Lie superalgebra
\frak{osp}(1|2n)", arXiv:2011.08357v1, https://arxiv.org/abs/2011.08357.
Original paper copyright (c) 2020 Dene Lepine, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (CC BY 4.0 Section 5;
see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Algebra.LieSuperalgebra.Basic
public import PaperLib.Algebra.LieSuperalgebra.UniversalEnveloping
public import Mathlib.Data.Matrix.Basis
public import Papers.arxiv_2011_08357.SuperPoly

import PaperLib.Algebra.Superalgebra.Exterior
import TauCeti.LinearAlgebra.CliffordAlgebra.Grading

/-!
# Orthosymplectic Lie Superalgebra `osp(1|2n)`, `gosp(1|2n)`, and Enveloping Operators

Formalizes the Lie superalgebras `gl(1|2n)`, `osp(1|2n)`, and `gosp(1|2n)`, the generator
decomposition of `osp(1|2n)`, the representation on `SuperPoly n`, the universal enveloping
algebra `SuperUEA n`, the Casimir element `casimirUEA n`, and `gosp(1|2n)`-invariant
differential operators from Section 2 of Dene Lepine, *Explicit formulas for Eigenvalues of
Capelli operators for the Lie superalgebra `\frak{osp}(1|2n)`*
(`CdCalculation.tex`, `arXiv:2011.08357v1`).

## Main declarations

- `idxParity`, `oddIdx₁`, `oddIdx₂`, `glGrading`, `ospFormMatrix`, `supertranspose`,
  `ospSubmodule`, `Osp`, `ospGrading`, `Gosp`, `gospZ`, `gospGrading`.
- `cartanH`, `ospA`, `ospB`, `ospBDiag`, `ospC`, `ospCDiag`, `ospP`, `ospQ`,
  `osp_eq_linearCombination`.
- `glAction`, `eulerOp`, `gospAction`, `SuperUEA`, `ueaIota`, `ueaToPolyDiff`,
  `ueaToPolyDiff_mem_homogeneous`, `casimirUEA`, `zUEA`, `polyDiffInvariant`,
  `ueaToPolyDiff_zUEA_mem_polyDiffInvariant`.

## Source correspondence

- `CdCalculation.tex` (`arXiv:2011.08357v1`), Section 2
  (lines 160–205 and 306–320), Eq. (2.1).
-/

@[expose] public section

open scoped DirectSum TensorProduct

namespace Papers.arxiv_2011_08357

/-! ### Lie superalgebras `gl(1|2n)`, `osp(1|2n)`, and `gosp(1|2n)` -/

section LieSuperalgebras

/-- Parity of standard basis index `i : Fin (2 * n + 1)`: `0` is even, `1..2n` are odd. -/
def idxParity {n : ℕ} (i : Fin (2 * n + 1)) : ZMod 2 := if i.val = 0 then 0 else 1
@[simp, grind =] theorem idxParity_zero (n : ℕ) : idxParity (0 : Fin (2 * n + 1)) = 0 := rfl
@[simp, grind =] theorem idxParity_succ {n : ℕ} (i : Fin (2 * n)) : idxParity i.succ = 1 := by
  simp [idxParity, Fin.val_succ]

/-- Odd index `i + 1` in `Fin (2 * n + 1)` for `i : Fin n`. -/
def oddIdx₁ {n : ℕ} (i : Fin n) : Fin (2 * n + 1) := ⟨i.val + 1, by omega⟩
/-- Odd index `i + n + 1` in `Fin (2 * n + 1)` for `i : Fin n`. -/
def oddIdx₂ {n : ℕ} (i : Fin n) : Fin (2 * n + 1) := ⟨n + i.val + 1, by omega⟩

@[simp] theorem oddIdx₁_val {n : ℕ} (i : Fin n) : (oddIdx₁ i).val = i.val + 1 := rfl
@[simp] theorem oddIdx₂_val {n : ℕ} (i : Fin n) : (oddIdx₂ i).val = n + i.val + 1 := rfl
@[simp] theorem idxParity_oddIdx₁ {n : ℕ} (i : Fin n) : idxParity (oddIdx₁ i) = 1 := by
  simp [idxParity, oddIdx₁]
@[simp] theorem idxParity_oddIdx₂ {n : ℕ} (i : Fin n) : idxParity (oddIdx₂ i) = 1 := by
  simp [idxParity, oddIdx₂]

@[simp] private lemma oddIdx₁_inj {n : ℕ} (i j : Fin n) : oddIdx₁ i = oddIdx₁ j ↔ i = j :=
  ⟨fun h ↦ Fin.ext (by have := congrArg Fin.val h; simp at this; omega), congrArg _⟩
@[simp] private lemma oddIdx₂_inj {n : ℕ} (i j : Fin n) : oddIdx₂ i = oddIdx₂ j ↔ i = j :=
  ⟨fun h ↦ Fin.ext (by have := congrArg Fin.val h; simp at this; omega), congrArg _⟩
@[simp] private lemma oddIdx₁_ne_oddIdx₂ {n : ℕ} (i j : Fin n) : oddIdx₁ i ≠ oddIdx₂ j := fun h ↦
  by have := congrArg Fin.val h; simp at this; omega
@[simp] private lemma oddIdx₂_ne_oddIdx₁ {n : ℕ} (i j : Fin n) : oddIdx₂ i ≠ oddIdx₁ j :=
  (oddIdx₁_ne_oddIdx₂ j i).symm
@[simp] private lemma oddIdx₁_ne_zero {n : ℕ} (i : Fin n) : oddIdx₁ i ≠ 0 :=
  Fin.ne_of_val_ne (by simp)
@[simp] private lemma zero_ne_oddIdx₁ {n : ℕ} (i : Fin n) : (0 : Fin (2 * n + 1)) ≠ oddIdx₁ i :=
  (oddIdx₁_ne_zero i).symm
@[simp] private lemma oddIdx₂_ne_zero {n : ℕ} (i : Fin n) : oddIdx₂ i ≠ 0 :=
  Fin.ne_of_val_ne (by simp)
@[simp] private lemma zero_ne_oddIdx₂ {n : ℕ} (i : Fin n) : (0 : Fin (2 * n + 1)) ≠ oddIdx₂ i :=
  (oddIdx₂_ne_zero i).symm

private lemma fin_cases_1_2n {n : ℕ} (a : Fin (2 * n + 1)) :
    a = 0 ∨ (∃ i : Fin n, a = oddIdx₁ i) ∨ (∃ i : Fin n, a = oddIdx₂ i) := by
  by_cases h0 : a.val = 0
  · exact Or.inl (Fin.ext h0)
  · by_cases h1 : a.val ≤ n
    · exact Or.inr (Or.inl ⟨⟨a.val - 1, by omega⟩, Fin.ext (by simp; omega)⟩)
    · exact Or.inr (Or.inr ⟨⟨a.val - n - 1, by omega⟩, Fin.ext (by simp; omega)⟩)

/-- `ZMod 2`-grading on `(2n+1) × (2n+1)` matrices defining `gl(1|2n)`. -/
def glGrading (n : ℕ) (d : ZMod 2) :
    Submodule ℂ (Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ) where
  carrier := {M | ∀ i j, idxParity i + idxParity j ≠ d → M i j = 0}
  zero_mem' _ _ _ := rfl
  add_mem' ha hb i j hij := by simp [ha i j hij, hb i j hij]
  smul_mem' c _ ha i j hij := by simp [ha i j hij]

@[simp, grind =] theorem mem_glGrading_iff {n : ℕ} {d : ZMod 2}
    {M : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ} :
    M ∈ glGrading n d ↔ ∀ i j, idxParity i + idxParity j ≠ d → M i j = 0 := Iff.rfl

instance instGradedAlgebraGlGrading (n : ℕ) : GradedAlgebra (glGrading n) :=
  let glProj (d : ZMod 2) :
      Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ →ₗ[ℂ] ↥(glGrading n d) :=
    { toFun := fun M ↦ ⟨Matrix.of fun i j ↦ if idxParity i + idxParity j = d then M i j else 0,
        fun _ _ hij ↦ by simp [hij]⟩
      map_add' := fun _ _ ↦ Subtype.ext <| Matrix.ext fun _ _ ↦ by
        simp only [Matrix.add_apply, Matrix.of_apply, Submodule.coe_add]; split_ifs <;> simp
      map_smul' := fun _ _ ↦ Subtype.ext <| Matrix.ext fun _ _ ↦ by
        simp only [Matrix.smul_apply, Matrix.of_apply, SetLike.val_smul, RingHom.id_apply]
        split_ifs <;> simp }
  { toDecomposition := DirectSum.Decomposition.ofLinearMap (glGrading n)
      ((DirectSum.lof ℂ (ZMod 2) (fun d ↦ ↥(glGrading n d)) 0).comp (glProj 0) +
        (DirectSum.lof ℂ (ZMod 2) (fun d ↦ ↥(glGrading n d)) 1).comp (glProj 1))
      (LinearMap.ext fun M ↦ Matrix.ext fun i j ↦ by
        simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add,
          DirectSum.coeLinearMap_lof, glProj, LinearMap.coe_mk, AddHom.coe_mk,
          Matrix.add_apply, Matrix.of_apply, LinearMap.id_apply]
        rcases Superalgebra.eq_zero_or_eq_one (idxParity i + idxParity j) with h | h <;> simp [h])
      (DirectSum.linearMap_ext ℂ fun d ↦ LinearMap.ext fun M ↦ by
        have hself : glProj d (M : Matrix _ _ ℂ) = M := Subtype.ext <| Matrix.ext fun i j ↦ by
          simp only [glProj, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
          by_cases h : idxParity i + idxParity j = d
          · simp [h]
          · simp [h, M.2 i j h]
        have hother : glProj (d + 1) (M : Matrix _ _ ℂ) = 0 := Subtype.ext <|
          Matrix.ext fun i j ↦ by
            simp only [glProj, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
              Submodule.coe_zero, Matrix.zero_apply]
            by_cases h : idxParity i + idxParity j = d + 1
            · have hne : idxParity i + idxParity j ≠ d := fun h' ↦ by
                rw [h'] at h; rcases Superalgebra.eq_zero_or_eq_one d with rfl | rfl <;>
                  revert h <;> decide
              simp [h, M.2 i j hne]
            · simp [h]
        simp only [LinearMap.comp_apply, LinearMap.add_apply, DirectSum.coeLinearMap_lof,
          LinearMap.id_apply]
        rcases Superalgebra.eq_zero_or_eq_one d with rfl | rfl
        · rw [show (0 : ZMod 2) + 1 = 1 by decide] at hother; rw [hself, hother, map_zero, add_zero]
        · rw [show (1 : ZMod 2) + 1 = 0 by decide] at hother
          rw [hself, hother, map_zero, zero_add])
    one_mem := fun i j hij ↦ by
      have hij' : i ≠ j := fun h ↦ hij <| by
        subst h
        rcases Superalgebra.eq_zero_or_eq_one (idxParity i) with h | h <;> rw [h] <;> decide
      simp [Matrix.one_apply_ne hij']
    mul_mem := fun {d₁ d₂ A B} hA hB i j hij ↦ by
      rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hk : idxParity i + idxParity k = d₁
      · have hk2 : idxParity k + idxParity j ≠ d₂ := fun h2 ↦ hij <| by
          rw [← hk, ← h2]
          rcases Superalgebra.eq_zero_or_eq_one (idxParity i) with hi | hi <;>
            rcases Superalgebra.eq_zero_or_eq_one (idxParity j) with hj | hj <;>
            rcases Superalgebra.eq_zero_or_eq_one (idxParity k) with hk' | hk' <;>
            simp only [hi, hj, hk'] <;> decide
        rw [hB k j hk2, mul_zero]
      · rw [hA i k hk, zero_mul] }

/-- Lie superalgebra structure on `gl(1|2n)` via `ofGradedAlgebra`. -/
instance instLieSuperalgebraGlGrading (n : ℕ) :
    LieSuperalgebra ℂ (glGrading n) := LieSuperalgebra.ofGradedAlgebra (glGrading n)

theorem single_mem_glGrading {n : ℕ} (a b : Fin (2 * n + 1)) (c : ℂ) :
    Matrix.single a b c ∈ glGrading n (idxParity a + idxParity b) := fun i j hij ↦ by
  by_cases ha : a = i ∧ b = j
  · rcases ha with ⟨rfl, rfl⟩; exact (hij rfl).elim
  · exact Matrix.single_apply_of_ne a b c i j ha

/-- Orthosymplectic bilinear form matrix `𝔍_{1|2n}` on `ℂ^{1|2n}`. -/
def ospFormMatrix (n : ℕ) : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ :=
  Matrix.of fun a b ↦
    if a.val = 0 ∧ b.val = 0 then 1
    else if 1 ≤ a.val ∧ a.val + n = b.val then 1
    else if 1 ≤ b.val ∧ b.val + n = a.val then -1
    else 0

@[simp] private lemma ospFormMatrix_zero_left (n : ℕ) (k : Fin (2 * n + 1)) :
    ospFormMatrix n 0 k = if k = 0 then 1 else 0 := by
  rw [ospFormMatrix, Matrix.of_apply]
  rcases fin_cases_1_2n k with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ <;> simp [oddIdx₁_val, oddIdx₂_val]
@[simp] private lemma ospFormMatrix_zero_right (n : ℕ) (k : Fin (2 * n + 1)) :
    ospFormMatrix n k 0 = if k = 0 then 1 else 0 := by
  rw [ospFormMatrix, Matrix.of_apply]
  rcases fin_cases_1_2n k with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ <;> simp [oddIdx₁_val, oddIdx₂_val]
@[simp] private lemma ospFormMatrix_odd₁_left (n : ℕ) (i : Fin n) (k : Fin (2 * n + 1)) :
    ospFormMatrix n (oddIdx₁ i) k = if k = oddIdx₂ i then 1 else 0 := by
  have hi := i.isLt; rw [ospFormMatrix, Matrix.of_apply]
  rcases fin_cases_1_2n k with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩
  · simp [oddIdx₁_val]
  · have hj := j.isLt
    simp [oddIdx₁_val, oddIdx₁_ne_oddIdx₂, show ¬(i.val + 1 + n = j.val + 1) by omega,
      show ¬(j.val + 1 + n = i.val + 1) by omega]
  · have hj := j.isLt; by_cases hij : j = i
    · subst hij
      simp [oddIdx₁_val, oddIdx₂_val, show j.val + 1 + n = n + j.val + 1 by omega]
    · have hne := Fin.val_ne_of_ne hij
      simp [oddIdx₁_val, oddIdx₂_val, oddIdx₂_inj, hij,
        show ¬(i.val + 1 + n = n + j.val + 1) by omega,
        show ¬(n + j.val + 1 + n = i.val + 1) by omega]
@[simp] private lemma ospFormMatrix_odd₂_left (n : ℕ) (i : Fin n) (k : Fin (2 * n + 1)) :
    ospFormMatrix n (oddIdx₂ i) k = if k = oddIdx₁ i then -1 else 0 := by
  have hi := i.isLt; rw [ospFormMatrix, Matrix.of_apply]
  rcases fin_cases_1_2n k with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩
  · simp [oddIdx₂_val]
  · have hj := j.isLt; by_cases hij : j = i
    · subst hij
      simp [oddIdx₁_val, oddIdx₂_val, show ¬(n + j.val + 1 + n = j.val + 1) by omega,
        show j.val + 1 + n = n + j.val + 1 by omega]
    · have hne := Fin.val_ne_of_ne hij
      simp [oddIdx₁_val, oddIdx₂_val, oddIdx₁_inj, hij,
        show ¬(n + i.val + 1 + n = j.val + 1) by omega,
        show ¬(j.val + 1 + n = n + i.val + 1) by omega]
  · have hj := j.isLt
    simp [oddIdx₂_val, oddIdx₂_ne_oddIdx₁, show ¬(n + i.val + 1 + n = n + j.val + 1) by omega,
      show ¬(n + j.val + 1 + n = n + i.val + 1) by omega]
@[simp] private lemma ospFormMatrix_odd₁_right (n : ℕ) (k : Fin (2 * n + 1)) (j : Fin n) :
    ospFormMatrix n k (oddIdx₁ j) = if k = oddIdx₂ j then -1 else 0 := by
  rcases fin_cases_1_2n k with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · simp [ospFormMatrix_zero_left]
  · simp [ospFormMatrix_odd₁_left]
  · simp only [ospFormMatrix_odd₂_left, oddIdx₁_inj, oddIdx₂_inj, eq_comm]
@[simp] private lemma ospFormMatrix_odd₂_right (n : ℕ) (k : Fin (2 * n + 1)) (j : Fin n) :
    ospFormMatrix n k (oddIdx₂ j) = if k = oddIdx₁ j then 1 else 0 := by
  rcases fin_cases_1_2n k with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · simp [ospFormMatrix_zero_left]
  · simp only [ospFormMatrix_odd₁_left, oddIdx₁_inj, oddIdx₂_inj, eq_comm]
  · simp [ospFormMatrix_odd₂_left]

theorem ospFormMatrix_mem_glGrading_zero (n : ℕ) : ospFormMatrix n ∈ glGrading n 0 :=
  fun a b hab ↦ by
    rcases fin_cases_1_2n a with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
      rcases fin_cases_1_2n b with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩
    all_goals
      simp only [idxParity_zero, idxParity_oddIdx₁, idxParity_oddIdx₂] at hab
      first | exact absurd (by decide) hab | simp

/-- Supertranspose `M^{st}` of a `(2n+1) × (2n+1)` matrix. -/
def supertranspose {n : ℕ} (M : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ) :
    Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ :=
  Matrix.of fun i j ↦ if idxParity i = 0 ∧ idxParity j = 1 then -M j i else M j i

@[simp, grind =] theorem supertranspose_apply {n : ℕ}
    (M : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ) (i j : Fin (2 * n + 1)) :
    supertranspose M i j = if idxParity i = 0 ∧ idxParity j = 1 then -M j i else M j i := rfl

private lemma supertranspose_add {n : ℕ} (A B : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ) :
    supertranspose (A + B) = supertranspose A + supertranspose B := by
  ext i j; simp only [supertranspose_apply, Matrix.add_apply]; split_ifs <;> ring

private lemma supertranspose_smul {n : ℕ} (c : ℂ)
    (A : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ) :
    supertranspose (c • A) = c • supertranspose A := by
  ext i j; simp only [supertranspose_apply, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> ring

private lemma supertranspose_mem_glGrading {n : ℕ} {d : ZMod 2}
    {M : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ} (hM : M ∈ glGrading n d) :
    supertranspose M ∈ glGrading n d := fun i j hij ↦ by simp [hM j i (by rwa [add_comm])]

/-- Graded anti-homomorphism property `(X * Y)^{st} = (-1)^{|X||Y|} Y^{st} * X^{st}`. -/
theorem supertranspose_mul_of_mem {n : ℕ} {dX dY : ZMod 2}
    {X Y : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ}
    (hX : X ∈ glGrading n dX) (hY : Y ∈ glGrading n dY) :
    supertranspose (X * Y) =
      Superalgebra.koszulSign dX dY • (supertranspose Y * supertranspose X) := by
  ext i j; rw [supertranspose_apply, Matrix.mul_apply]
  have hterm (k : Fin (2 * n + 1)) :
      (if idxParity i = 0 ∧ idxParity j = 1 then -(X j k * Y k i) else X j k * Y k i) =
        Superalgebra.koszulSign dX dY • (supertranspose Y i k * supertranspose X k j) := by
    by_cases hXk : idxParity j + idxParity k = dX
    · by_cases hYk : idxParity k + idxParity i = dY
      · rw [← hXk, ← hYk]; simp only [supertranspose_apply, Superalgebra.koszulSign_smul_eq_ite]
        rcases Superalgebra.eq_zero_or_eq_one (idxParity i) with hi | hi <;>
          rcases Superalgebra.eq_zero_or_eq_one (idxParity j) with hj | hj <;>
          rcases Superalgebra.eq_zero_or_eq_one (idxParity k) with hk | hk <;>
          simp [hi, hj, hk] <;> ring
      · have hY0 := hY k i hYk; simp [supertranspose_apply, hY0]
    · have hX0 := hX j k hXk; simp [supertranspose_apply, hX0]
  rw [Matrix.smul_apply, Matrix.mul_apply, Finset.smul_sum]
  by_cases h : idxParity i = 0 ∧ idxParity j = 1
  · simp only [h, and_self, ↓reduceIte]; rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by simpa [h] using hterm k
  · simp only [h, ↓reduceIte]
    exact Finset.sum_congr rfl fun k _ ↦ by simpa [h] using hterm k

/-- Submodule of `gl(1|2n)` preserving the orthosymplectic form `ospFormMatrix n`. -/
def ospSubmodule (n : ℕ) :
    Submodule ℂ (Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ) where
  carrier := {M | supertranspose M * ospFormMatrix n + ospFormMatrix n * M = 0}
  zero_mem' := by
    have hz : supertranspose (0 : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ) = 0 := by
      ext i j; simp
    simp [hz]
  add_mem' {A B} hA hB := by
    change supertranspose (A + B) * ospFormMatrix n + ospFormMatrix n * (A + B) = 0
    ext i j
    have hst : supertranspose (A + B) = supertranspose A + supertranspose B := by
      ext a b; simp only [supertranspose_apply, Matrix.add_apply]; split_ifs <;> ring
    have ha := congrArg (fun X : Matrix _ _ ℂ ↦ X i j) hA
    have hb := congrArg (fun X : Matrix _ _ ℂ ↦ X i j) hB
    simp only [hst, add_mul, mul_add, Matrix.add_apply, Matrix.zero_apply] at ha hb ⊢
    linear_combination ha + hb
  smul_mem' c {A} hA := by
    change supertranspose (c • A) * ospFormMatrix n + ospFormMatrix n * (c • A) = 0
    ext i j
    have hst : supertranspose (c • A) = c • supertranspose A := by
      ext a b; simp only [supertranspose_apply, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> ring
    have ha := congrArg (fun X : Matrix _ _ ℂ ↦ X i j) hA
    simp only [hst, smul_mul_assoc, mul_smul_comm, ← smul_add, Matrix.smul_apply,
      Matrix.zero_apply, smul_eq_mul] at ha ⊢
    rw [ha, mul_zero]

@[simp, grind =] theorem mem_ospSubmodule_iff {n : ℕ}
    {M : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ} :
    M ∈ ospSubmodule n ↔ supertranspose M * ospFormMatrix n + ospFormMatrix n * M = 0 := Iff.rfl

/-- `ospSubmodule n` is a graded submodule of `(Matrix ..., glGrading n)`. -/
theorem isGradedSubmodule_ospSubmodule (n : ℕ) :
    Superalgebra.IsGradedSubmodule (glGrading n) (ospSubmodule n) := by
  intro d M hM; rw [mem_ospSubmodule_iff] at hM ⊢
  let J := ospFormMatrix n; have hJ : J ∈ glGrading n 0 := ospFormMatrix_mem_glGrading_zero n
  have hsum : M = Superalgebra.proj (glGrading n) d M +
      Superalgebra.proj (glGrading n) (d + 1) M := by
    rcases Superalgebra.eq_zero_or_eq_one d with rfl | rfl
    · exact (Superalgebra.proj_zero_add_proj_one (glGrading n) M).symm
    · rw [show (1 : ZMod 2) + 1 = 0 by decide, add_comm (Superalgebra.proj (glGrading n) 1 M)]
      exact (Superalgebra.proj_zero_add_proj_one (glGrading n) M).symm
  have hmem (k : ZMod 2) : supertranspose (Superalgebra.proj (glGrading n) k M) * J +
      J * Superalgebra.proj (glGrading n) k M ∈ glGrading n k := by
    have h1 : supertranspose (Superalgebra.proj (glGrading n) k M) * J ∈ glGrading n (k + 0) :=
      SetLike.mul_mem_graded (supertranspose_mem_glGrading (Superalgebra.proj_mem _ k M)) hJ
    have h2 : J * Superalgebra.proj (glGrading n) k M ∈ glGrading n (0 + k) :=
      SetLike.mul_mem_graded hJ (Superalgebra.proj_mem _ k M)
    rw [add_zero] at h1; rw [zero_add] at h2; exact add_mem h1 h2
  have hdecomp : (supertranspose (Superalgebra.proj (glGrading n) d M) * J +
        J * Superalgebra.proj (glGrading n) d M) +
      (supertranspose (Superalgebra.proj (glGrading n) (d + 1) M) * J +
        J * Superalgebra.proj (glGrading n) (d + 1) M) = 0 := by
    conv_rhs => rw [← hM, hsum, supertranspose_add, add_mul, mul_add]
    abel
  have hproj := congrArg (Superalgebra.proj (glGrading n) d) hdecomp
  rw [map_add, map_zero, Superalgebra.proj_of_mem_same _ (hmem d),
    Superalgebra.proj_of_mem_ne _ (hmem (d + 1))
      (by rcases Superalgebra.eq_zero_or_eq_one d with rfl | rfl <;> decide),
    add_zero] at hproj
  exact hproj

/-- `ospSubmodule n` is closed under the `gl(1|2n)` superbracket. -/
theorem bracket_mem_ospSubmodule (n : ℕ) :
    ∀ X ∈ ospSubmodule n, ∀ Y ∈ ospSubmodule n,
      LieSuperalgebra.bracket (glGrading n) X Y ∈ ospSubmodule n := by
  have hhom : ∀ {dX dY : ZMod 2} {X Y : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ},
      X ∈ glGrading n dX → Y ∈ glGrading n dY → X ∈ ospSubmodule n → Y ∈ ospSubmodule n →
      Superalgebra.supercommutator dX dY X Y ∈ ospSubmodule n := by
    intro dX dY X Y hXd hYd hX hY; rw [mem_ospSubmodule_iff] at hX hY ⊢
    have hX' : supertranspose X * ospFormMatrix n = -(ospFormMatrix n * X) :=
      eq_neg_of_add_eq_zero_left hX
    have hY' : supertranspose Y * ospFormMatrix n = -(ospFormMatrix n * Y) :=
      eq_neg_of_add_eq_zero_left hY
    have hst_neg (A : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ) :
        supertranspose (-A) = -supertranspose A := by
      simpa using supertranspose_smul (-1 : ℂ) A
    rw [Superalgebra.supercommutator_def, sub_eq_add_neg, supertranspose_add, hst_neg,
      supertranspose_mul_of_mem hXd hYd]
    rcases Int.units_eq_one_or (Superalgebra.koszulSign dX dY) with h | h <;>
      simp only [h, one_smul, Units.neg_smul, hst_neg, neg_neg, supertranspose_mul_of_mem hYd hXd,
        Superalgebra.koszulSign_comm dY dX, add_mul, mul_add]
    · simp only [neg_mul, mul_neg, mul_assoc]; rw [hX', hY']
      simp only [mul_neg, neg_neg, ← mul_assoc]; rw [hX', hY']; simp only [neg_mul, mul_assoc]; abel
    · simp only [neg_mul, mul_assoc]; rw [hX', hY']
      simp only [mul_neg, neg_neg, ← mul_assoc]; rw [hX', hY']; simp only [neg_mul, mul_assoc]; abel
  intro X hX Y hY
  rw [← Superalgebra.proj_zero_add_proj_one (glGrading n) X,
    ← Superalgebra.proj_zero_add_proj_one (glGrading n) Y]
  simp only [map_add, LinearMap.add_apply]
  refine add_mem (add_mem ?_ ?_) (add_mem ?_ ?_) <;>
    · rw [LieSuperalgebra.ofGradedAlgebra_bracket_apply_of_mem (glGrading n)
        (Superalgebra.proj_mem _ _ _) (Superalgebra.proj_mem _ _ _)]
      exact hhom (Superalgebra.proj_mem _ _ _) (Superalgebra.proj_mem _ _ _)
        (isGradedSubmodule_ospSubmodule n _ X hX) (isGradedSubmodule_ospSubmodule n _ Y hY)

/-- The orthosymplectic Lie superalgebra `𝔬𝔰𝔭(1|2n)`. -/
abbrev Osp (n : ℕ) := ↥(ospSubmodule n)

/-- Inherited `ZMod 2`-grading on `Osp n`. -/
abbrev ospGrading (n : ℕ) := Superalgebra.subGrading (glGrading n) (ospSubmodule n)

instance instDecompositionOspGrading (n : ℕ) : DirectSum.Decomposition (ospGrading n) :=
  Superalgebra.decompositionSubGrading (glGrading n) (isGradedSubmodule_ospSubmodule n)

/-- Lie superalgebra instance on `(Osp n, ospGrading n)`. -/
instance instLieSuperalgebraOspGrading (n : ℕ) :
    LieSuperalgebra ℂ (ospGrading n) :=
  LieSuperalgebra.subalgebra (glGrading n) (isGradedSubmodule_ospSubmodule n)
    (bracket_mem_ospSubmodule n)

/-- Central extension `𝔤 = 𝔤𝔬𝔰𝔭(1|2n) = ℂ Z ⊕ 𝔬𝔰𝔭(1|2n)`. -/
abbrev Gosp (n : ℕ) := ℂ × Osp n

/-- Central generator `Z = (1, 0)` of `Gosp n`. -/
def gospZ (n : ℕ) : Gosp n := (1, 0)

/-- `ZMod 2`-grading on `Gosp n`, placing `ℂ Z` in even parity `0`. -/
def gospGrading (n : ℕ) (d : ZMod 2) : Submodule ℂ (Gosp n) :=
  (Superalgebra.purelyEvenGrading ℂ ℂ d).prod (ospGrading n d)

@[simp, grind =] theorem mem_gospGrading_zero_iff {n : ℕ} {x : Gosp n} :
    x ∈ gospGrading n 0 ↔ x.2 ∈ ospGrading n 0 := by simp [gospGrading]
@[simp, grind =] theorem mem_gospGrading_one_iff {n : ℕ} {x : Gosp n} :
    x ∈ gospGrading n 1 ↔ x.1 = 0 ∧ x.2 ∈ ospGrading n 1 := by simp [gospGrading]

theorem gospZ_mem_gospGrading_zero (n : ℕ) : gospZ n ∈ gospGrading n 0 := by simp [gospZ, zero_mem]

instance instDecompositionGospGrading (n : ℕ) : DirectSum.Decomposition (gospGrading n) :=
  let p₀ : Gosp n →ₗ[ℂ] ↥(gospGrading n 0) :=
    { toFun := fun x ↦ ⟨(x.1, Superalgebra.proj (ospGrading n) 0 x.2),
        mem_gospGrading_zero_iff.mpr (Superalgebra.proj_mem _ 0 x.2)⟩
      map_add' := fun _ _ ↦ Subtype.ext (Prod.ext rfl (map_add _ _ _))
      map_smul' := fun _ _ ↦ Subtype.ext (Prod.ext rfl (map_smul _ _ _)) }
  let p₁ : Gosp n →ₗ[ℂ] ↥(gospGrading n 1) :=
    { toFun := fun x ↦ ⟨(0, Superalgebra.proj (ospGrading n) 1 x.2),
        mem_gospGrading_one_iff.mpr ⟨rfl, Superalgebra.proj_mem _ 1 x.2⟩⟩
      map_add' := fun _ _ ↦ Subtype.ext (Prod.ext (by simp) (map_add _ _ _))
      map_smul' := fun _ _ ↦ Subtype.ext (Prod.ext (by simp) (map_smul _ _ _)) }
  DirectSum.Decomposition.ofLinearMap (gospGrading n)
    ((DirectSum.lof ℂ (ZMod 2) (fun d ↦ ↥(gospGrading n d)) 0).comp p₀ +
      (DirectSum.lof ℂ (ZMod 2) (fun d ↦ ↥(gospGrading n d)) 1).comp p₁)
    (LinearMap.ext fun x ↦ Prod.ext (by simp [p₀, p₁]) (by
      simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add,
        DirectSum.coeLinearMap_lof, Prod.snd_add, LinearMap.id_apply, p₀, p₁]
      exact Superalgebra.proj_zero_add_proj_one (ospGrading n) x.2))
    (DirectSum.linearMap_ext ℂ fun d ↦ LinearMap.ext fun y ↦ by
      simp only [LinearMap.comp_apply, LinearMap.add_apply, DirectSum.coeLinearMap_lof,
        LinearMap.id_apply]
      rcases Superalgebra.eq_zero_or_eq_one d with rfl | rfl
      · have hy := mem_gospGrading_zero_iff.mp y.2
        rw [show p₀ (y : Gosp n) = y from
            Subtype.ext (Prod.ext rfl (Superalgebra.proj_of_mem_same _ hy)),
          show p₁ (y : Gosp n) = 0 from
            Subtype.ext (Prod.ext rfl (Superalgebra.proj_of_mem_ne _ hy (by decide))),
          map_zero, add_zero]
      · obtain ⟨hy1, hy2⟩ := mem_gospGrading_one_iff.mp y.2
        rw [show p₀ (y : Gosp n) = 0 from
            Subtype.ext (Prod.ext hy1 (Superalgebra.proj_of_mem_ne _ hy2 (by decide))),
          show p₁ (y : Gosp n) = y from
            Subtype.ext (Prod.ext hy1.symm (Superalgebra.proj_of_mem_same _ hy2)),
          map_zero, zero_add])

/-- Lie superalgebra instance on `Gosp n` extending `Osp n` trivially by `ℂ Z`. -/
instance instLieSuperalgebraGospGrading (n : ℕ) : LieSuperalgebra ℂ (gospGrading n) where
  bracket := LinearMap.mk₂ ℂ (fun x y ↦ (0, LieSuperalgebra.bracket (ospGrading n) x.2 y.2))
    (fun _ _ _ ↦ Prod.ext (by simp) (by simp)) (fun _ _ _ ↦ Prod.ext (by simp) (by simp))
    (fun _ _ _ ↦ Prod.ext (by simp) (by simp)) (fun _ _ _ ↦ Prod.ext (by simp) (by simp))
  bracket_mem_grading {i j x y} hx hy := by
    have hx2 : x.2 ∈ ospGrading n i := by
      rcases Superalgebra.eq_zero_or_eq_one i with rfl | rfl <;> simp_all
    have hy2 : y.2 ∈ ospGrading n j := by
      rcases Superalgebra.eq_zero_or_eq_one j with rfl | rfl <;> simp_all
    have hbr := LieSuperalgebra.bracket_mem_grading (ℒ := ospGrading n) hx2 hy2
    rcases Superalgebra.eq_zero_or_eq_one (i + j) with hij | hij <;> simp_all [gospGrading]
  bracket_skew {i j x y} hx hy := by
    have hx2 : x.2 ∈ ospGrading n i := by
      rcases Superalgebra.eq_zero_or_eq_one i with rfl | rfl <;> simp_all
    have hy2 : y.2 ∈ ospGrading n j := by
      rcases Superalgebra.eq_zero_or_eq_one j with rfl | rfl <;> simp_all
    exact Prod.ext (by simp) (LieSuperalgebra.bracket_skew hx2 hy2)
  bracket_jacobi {i j x y} z hx hy := by
    have hx2 : x.2 ∈ ospGrading n i := by
      rcases Superalgebra.eq_zero_or_eq_one i with rfl | rfl <;> simp_all
    have hy2 : y.2 ∈ ospGrading n j := by
      rcases Superalgebra.eq_zero_or_eq_one j with rfl | rfl <;> simp_all
    exact Prod.ext (by simp) (LieSuperalgebra.bracket_jacobi z.2 hx2 hy2)

@[simp, grind =] theorem gosp_bracket_gospZ_left (n : ℕ) (x : Gosp n) :
    LieSuperalgebra.bracket (gospGrading n) (gospZ n) x = 0 := by
  change ((0 : ℂ), LieSuperalgebra.bracket (ospGrading n) 0 x.2) = 0; simp

@[simp, grind =] theorem gosp_bracket_gospZ_right (n : ℕ) (x : Gosp n) :
    LieSuperalgebra.bracket (gospGrading n) x (gospZ n) = 0 := by
  change ((0 : ℂ), LieSuperalgebra.bracket (ospGrading n) x.2 0) = 0; simp

end LieSuperalgebras

section OspGenerators

/-- Entrywise characterization of membership in `ospSubmodule n`. -/
theorem mem_ospSubmodule_iff_entries {n : ℕ}
    {M : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ} :
    M ∈ ospSubmodule n ↔
      M 0 0 = 0 ∧ (∀ i : Fin n, M 0 (oddIdx₁ i) = -M (oddIdx₂ i) 0) ∧
      (∀ i : Fin n, M 0 (oddIdx₂ i) = M (oddIdx₁ i) 0) ∧
      (∀ i j : Fin n, M (oddIdx₁ i) (oddIdx₂ j) = M (oddIdx₁ j) (oddIdx₂ i)) ∧
      (∀ i j : Fin n, M (oddIdx₂ i) (oddIdx₁ j) = M (oddIdx₂ j) (oddIdx₁ i)) ∧
      (∀ i j : Fin n, M (oddIdx₂ j) (oddIdx₂ i) = -M (oddIdx₁ i) (oddIdx₁ j)) := by
  rw [mem_ospSubmodule_iff]; constructor
  · intro h
    have he (a b) : (supertranspose M * ospFormMatrix n + ospFormMatrix n * M) a b = 0 :=
      congrArg (fun X : Matrix _ _ ℂ ↦ X a b) h
    refine ⟨?_, fun i ↦ ?_, fun i ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
    · suffices M 0 0 + M 0 0 = 0 by linear_combination (1 / 2 : ℂ) * this
      have h0 := he 0 0; simpa [Matrix.mul_apply, supertranspose_apply] using h0
    · suffices M (oddIdx₂ i) 0 + M 0 (oddIdx₁ i) = 0 by linear_combination this
      have h0 := he 0 (oddIdx₁ i); simpa [Matrix.mul_apply, supertranspose_apply] using h0
    · suffices -M (oddIdx₁ i) 0 + M 0 (oddIdx₂ i) = 0 by linear_combination this
      have h0 := he 0 (oddIdx₂ i); simpa [Matrix.mul_apply, supertranspose_apply] using h0
    · suffices M (oddIdx₁ j) (oddIdx₂ i) + -M (oddIdx₁ i) (oddIdx₂ j) = 0 by
        linear_combination -this
      have h0 := he (oddIdx₂ i) (oddIdx₂ j); simpa [Matrix.mul_apply, supertranspose_apply] using h0
    · suffices -M (oddIdx₂ j) (oddIdx₁ i) + M (oddIdx₂ i) (oddIdx₁ j) = 0 by
        exact sub_eq_zero.mp (by rw [sub_eq_add_neg, add_comm]; exact this)
      have h0 := he (oddIdx₁ i) (oddIdx₁ j); simpa [Matrix.mul_apply, supertranspose_apply] using h0
    · suffices -M (oddIdx₂ j) (oddIdx₂ i) + -M (oddIdx₁ i) (oddIdx₁ j) = 0 by
        linear_combination -this
      have h0 := he (oddIdx₂ i) (oddIdx₁ j); simpa [Matrix.mul_apply, supertranspose_apply] using h0
  · rintro ⟨h00, h01, h02, h12, h21, h22⟩; ext a b
    rcases fin_cases_1_2n a with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
      rcases fin_cases_1_2n b with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
      simp [Matrix.mul_apply, supertranspose_apply]
    · simp [h00]
    · linear_combination h01 j
    · linear_combination h02 j
    · linear_combination h01 i
    · linear_combination h21 i j
    · linear_combination h22 j i
    · linear_combination h02 i
    · linear_combination -h22 i j
    · linear_combination -h12 i j

/-- Standard Cartan generator `H_i = E_{i+1, i+1} - E_{i+n+1, i+n+1}` of `Osp n`. -/
def cartanH (n : ℕ) (i : Fin n) : Osp n :=
  ⟨Matrix.single (oddIdx₁ i) (oddIdx₁ i) 1 - Matrix.single (oddIdx₂ i) (oddIdx₂ i) 1,
    mem_ospSubmodule_iff_entries.mpr (by simp [Matrix.single_apply, and_comm])⟩

/-- Even root/Cartan generator `A_{i,j} = E_{i+1, j+1} - E_{j+n+1, i+n+1}` of `Osp n`. -/
def ospA (n : ℕ) (i j : Fin n) : Osp n :=
  ⟨Matrix.single (oddIdx₁ i) (oddIdx₁ j) 1 - Matrix.single (oddIdx₂ j) (oddIdx₂ i) 1,
    mem_ospSubmodule_iff_entries.mpr (by simp [Matrix.single_apply, and_comm])⟩

/-- Even upper-triangular generator `B_{i,j} = E_{i+1, j+n+1} + E_{j+1, i+n+1}` of `Osp n`. -/
def ospB (n : ℕ) (i j : Fin n) : Osp n :=
  ⟨Matrix.single (oddIdx₁ i) (oddIdx₂ j) 1 + Matrix.single (oddIdx₁ j) (oddIdx₂ i) 1,
    mem_ospSubmodule_iff_entries.mpr (by simp [Matrix.single_apply, and_comm, add_comm])⟩

/-- Even diagonal generator `E_{i+1, i+n+1}` of `Osp n`. -/
def ospBDiag (n : ℕ) (i : Fin n) : Osp n :=
  ⟨Matrix.single (oddIdx₁ i) (oddIdx₂ i) 1,
    mem_ospSubmodule_iff_entries.mpr (by simp [Matrix.single_apply, and_comm])⟩

/-- Even lower-triangular generator `C_{i,j} = E_{i+n+1, j+1} + E_{j+n+1, i+1}` of `Osp n`. -/
def ospC (n : ℕ) (i j : Fin n) : Osp n :=
  ⟨Matrix.single (oddIdx₂ i) (oddIdx₁ j) 1 + Matrix.single (oddIdx₂ j) (oddIdx₁ i) 1,
    mem_ospSubmodule_iff_entries.mpr (by simp [Matrix.single_apply, and_comm, add_comm])⟩

/-- Even diagonal generator `E_{i+n+1, i+1}` of `Osp n`. -/
def ospCDiag (n : ℕ) (i : Fin n) : Osp n :=
  ⟨Matrix.single (oddIdx₂ i) (oddIdx₁ i) 1,
    mem_ospSubmodule_iff_entries.mpr (by simp [Matrix.single_apply, and_comm])⟩

/-- Odd generator `P_i = E_{i+1, 0} + E_{0, i+n+1}` of `Osp n`. -/
def ospP (n : ℕ) (i : Fin n) : Osp n :=
  ⟨Matrix.single (oddIdx₁ i) 0 1 + Matrix.single 0 (oddIdx₂ i) 1,
    mem_ospSubmodule_iff_entries.mpr (by simp [Matrix.single_apply])⟩

/-- Odd generator `Q_i = E_{i+n+1, 0} - E_{0, i+1}` of `Osp n`. -/
def ospQ (n : ℕ) (i : Fin n) : Osp n :=
  ⟨Matrix.single (oddIdx₂ i) 0 1 - Matrix.single 0 (oddIdx₁ i) 1,
    mem_ospSubmodule_iff_entries.mpr (by simp [Matrix.single_apply])⟩

theorem cartanH_val (n : ℕ) (i : Fin n) :
    (cartanH n i).1 =
      Matrix.single (oddIdx₁ i) (oddIdx₁ i) 1 - Matrix.single (oddIdx₂ i) (oddIdx₂ i) 1 := rfl
theorem ospA_val (n : ℕ) (i j : Fin n) :
    (ospA n i j).1 =
      Matrix.single (oddIdx₁ i) (oddIdx₁ j) 1 - Matrix.single (oddIdx₂ j) (oddIdx₂ i) 1 := rfl
theorem ospB_val (n : ℕ) (i j : Fin n) :
    (ospB n i j).1 =
      Matrix.single (oddIdx₁ i) (oddIdx₂ j) 1 + Matrix.single (oddIdx₁ j) (oddIdx₂ i) 1 := rfl
theorem ospBDiag_val (n : ℕ) (i : Fin n) :
    (ospBDiag n i).1 = Matrix.single (oddIdx₁ i) (oddIdx₂ i) 1 := rfl
theorem ospC_val (n : ℕ) (i j : Fin n) :
    (ospC n i j).1 =
      Matrix.single (oddIdx₂ i) (oddIdx₁ j) 1 + Matrix.single (oddIdx₂ j) (oddIdx₁ i) 1 := rfl
theorem ospCDiag_val (n : ℕ) (i : Fin n) :
    (ospCDiag n i).1 = Matrix.single (oddIdx₂ i) (oddIdx₁ i) 1 := rfl
theorem ospP_val (n : ℕ) (i : Fin n) :
    (ospP n i).1 = Matrix.single (oddIdx₁ i) 0 1 + Matrix.single 0 (oddIdx₂ i) 1 := rfl
theorem ospQ_val (n : ℕ) (i : Fin n) :
    (ospQ n i).1 = Matrix.single (oddIdx₂ i) 0 1 - Matrix.single 0 (oddIdx₁ i) 1 := rfl

private lemma single_odd_mem_gl0 {n : ℕ} (a b : Fin (2 * n + 1))
    (ha : idxParity a = 1) (hb : idxParity b = 1) :
    Matrix.single a b (1 : ℂ) ∈ glGrading n 0 := by
  simpa [ha, hb, show (1 : ZMod 2) + 1 = 0 by decide] using single_mem_glGrading a b 1

theorem cartanH_mem_ospGrading (n : ℕ) (i : Fin n) : cartanH n i ∈ ospGrading n 0 := by
  rw [Superalgebra.mem_subGrading_iff]
  exact sub_mem (single_odd_mem_gl0 _ _ (idxParity_oddIdx₁ i) (idxParity_oddIdx₁ i))
    (single_odd_mem_gl0 _ _ (idxParity_oddIdx₂ i) (idxParity_oddIdx₂ i))
theorem ospA_mem_ospGrading (n : ℕ) (i j : Fin n) : ospA n i j ∈ ospGrading n 0 := by
  rw [Superalgebra.mem_subGrading_iff]
  exact sub_mem (single_odd_mem_gl0 _ _ (idxParity_oddIdx₁ i) (idxParity_oddIdx₁ j))
    (single_odd_mem_gl0 _ _ (idxParity_oddIdx₂ j) (idxParity_oddIdx₂ i))
theorem ospB_mem_ospGrading (n : ℕ) (i j : Fin n) : ospB n i j ∈ ospGrading n 0 := by
  rw [Superalgebra.mem_subGrading_iff]
  exact add_mem (single_odd_mem_gl0 _ _ (idxParity_oddIdx₁ i) (idxParity_oddIdx₂ j))
    (single_odd_mem_gl0 _ _ (idxParity_oddIdx₁ j) (idxParity_oddIdx₂ i))
theorem ospBDiag_mem_ospGrading (n : ℕ) (i : Fin n) : ospBDiag n i ∈ ospGrading n 0 := by
  rw [Superalgebra.mem_subGrading_iff]
  exact single_odd_mem_gl0 _ _ (idxParity_oddIdx₁ i) (idxParity_oddIdx₂ i)
theorem ospC_mem_ospGrading (n : ℕ) (i j : Fin n) : ospC n i j ∈ ospGrading n 0 := by
  rw [Superalgebra.mem_subGrading_iff]
  exact add_mem (single_odd_mem_gl0 _ _ (idxParity_oddIdx₂ i) (idxParity_oddIdx₁ j))
    (single_odd_mem_gl0 _ _ (idxParity_oddIdx₂ j) (idxParity_oddIdx₁ i))
theorem ospCDiag_mem_ospGrading (n : ℕ) (i : Fin n) : ospCDiag n i ∈ ospGrading n 0 := by
  rw [Superalgebra.mem_subGrading_iff]
  exact single_odd_mem_gl0 _ _ (idxParity_oddIdx₂ i) (idxParity_oddIdx₁ i)
theorem ospP_mem_ospGrading (n : ℕ) (i : Fin n) : ospP n i ∈ ospGrading n 1 := by
  rw [Superalgebra.mem_subGrading_iff]
  exact add_mem (by simpa using single_mem_glGrading (oddIdx₁ i) 0 1)
    (by simpa using single_mem_glGrading 0 (oddIdx₂ i) 1)
theorem ospQ_mem_ospGrading (n : ℕ) (i : Fin n) : ospQ n i ∈ ospGrading n 1 := by
  rw [Superalgebra.mem_subGrading_iff]
  exact sub_mem (by simpa using single_mem_glGrading (oddIdx₂ i) 0 1)
    (by simpa using single_mem_glGrading 0 (oddIdx₁ i) 1)

/-- Every element of `Osp n` is an explicit linear combination of the generators
`cartanH`, `ospA` (`i ≠ j`), `ospBDiag`, `ospB` (`i < j`), `ospCDiag`, `ospC` (`i < j`),
`ospP`, and `ospQ`. -/
theorem osp_eq_linearCombination {n : ℕ} (M : Osp n) :
    M =
      (∑ i : Fin n, M.1 (oddIdx₁ i) (oddIdx₁ i) • cartanH n i) +
      (∑ i : Fin n, ∑ j : Fin n,
        if i ≠ j then M.1 (oddIdx₁ i) (oddIdx₁ j) • ospA n i j else 0) +
      (∑ i : Fin n, M.1 (oddIdx₁ i) (oddIdx₂ i) • ospBDiag n i) +
      (∑ i : Fin n, ∑ j : Fin n,
        if i < j then M.1 (oddIdx₁ i) (oddIdx₂ j) • ospB n i j else 0) +
      (∑ i : Fin n, M.1 (oddIdx₂ i) (oddIdx₁ i) • ospCDiag n i) +
      (∑ i : Fin n, ∑ j : Fin n,
        if i < j then M.1 (oddIdx₂ i) (oddIdx₁ j) • ospC n i j else 0) +
      (∑ i : Fin n, M.1 (oddIdx₁ i) 0 • ospP n i) +
      (∑ i : Fin n, M.1 (oddIdx₂ i) 0 • ospQ n i) := by
  obtain ⟨h00, h01, h02, h12, h21, h22⟩ := mem_ospSubmodule_iff_entries.mp M.2
  have hite (p : Prop) [Decidable p] (X : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ) (a b) :
      (if p then X else 0) a b = if p then X a b else 0 := by split_ifs <;> rfl
  refine Subtype.ext <| Matrix.ext fun a b ↦ ?_
  dsimp only [cartanH, ospA, ospBDiag, ospB, ospCDiag, ospC, ospP, ospQ]
  simp only [Submodule.coe_add, Submodule.coe_sum, SetLike.val_smul, apply_ite Subtype.val,
    Submodule.coe_zero, Matrix.add_apply, Matrix.sum_apply, hite, Matrix.smul_apply, smul_eq_mul,
    Matrix.sub_apply, Matrix.single_apply]
  have h_cartan (a b : Fin (2 * n + 1)) :
      (∑ i : Fin n, M.1 (oddIdx₁ i) (oddIdx₁ i) *
        ((if oddIdx₁ i = a ∧ oddIdx₁ i = b then (1 : ℂ) else 0) -
          if oddIdx₂ i = a ∧ oddIdx₂ i = b then 1 else 0)) =
      (∑ i : Fin n, if oddIdx₁ i = a ∧ oddIdx₁ i = b then M.1 (oddIdx₁ i) (oddIdx₁ i) else 0) -
      (∑ i : Fin n, if oddIdx₂ i = a ∧ oddIdx₂ i = b then M.1 (oddIdx₁ i) (oddIdx₁ i) else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> ring
  have h_ospA (a b : Fin (2 * n + 1)) :
      (∑ i : Fin n, ∑ j : Fin n,
        if i ≠ j then M.1 (oddIdx₁ i) (oddIdx₁ j) *
          ((if oddIdx₁ i = a ∧ oddIdx₁ j = b then (1 : ℂ) else 0) -
            if oddIdx₂ j = a ∧ oddIdx₂ i = b then 1 else 0) else 0) =
      (∑ i : Fin n, ∑ j : Fin n,
        if i ≠ j ∧ oddIdx₁ i = a ∧ oddIdx₁ j = b then M.1 (oddIdx₁ i) (oddIdx₁ j) else 0) -
      (∑ i : Fin n, ∑ j : Fin n,
        if i ≠ j ∧ oddIdx₂ j = a ∧ oddIdx₂ i = b then M.1 (oddIdx₁ i) (oddIdx₁ j) else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases h1 : i ≠ j
    · by_cases h2 : oddIdx₁ i = a ∧ oddIdx₁ j = b
      · have h3 : ¬(oddIdx₂ j = a ∧ oddIdx₂ i = b) := fun h ↦
          oddIdx₁_ne_oddIdx₂ i j (h2.1.trans h.1.symm)
        simp [h1, h2, h3]
      · by_cases h3 : oddIdx₂ j = a ∧ oddIdx₂ i = b <;> simp [h1, h2, h3]
    · simp [h1]
  have h_ospB (a b : Fin (2 * n + 1)) :
      (∑ i : Fin n, ∑ j : Fin n,
        if i < j then M.1 (oddIdx₁ i) (oddIdx₂ j) *
          ((if oddIdx₁ i = a ∧ oddIdx₂ j = b then (1 : ℂ) else 0) +
            if oddIdx₁ j = a ∧ oddIdx₂ i = b then 1 else 0) else 0) =
      (∑ i : Fin n, ∑ j : Fin n,
        if i < j ∧ oddIdx₁ i = a ∧ oddIdx₂ j = b then M.1 (oddIdx₁ i) (oddIdx₂ j) else 0) +
      (∑ i : Fin n, ∑ j : Fin n,
        if i < j ∧ oddIdx₁ j = a ∧ oddIdx₂ i = b then M.1 (oddIdx₁ i) (oddIdx₂ j) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases h1 : i < j
    · by_cases h2 : oddIdx₁ i = a ∧ oddIdx₂ j = b
      · have h3 : ¬(oddIdx₁ j = a ∧ oddIdx₂ i = b) := fun h ↦
          h1.ne ((oddIdx₁_inj i j).mp (h2.1.trans h.1.symm))
        simp [h1, h2, h3]
      · by_cases h3 : oddIdx₁ j = a ∧ oddIdx₂ i = b <;> simp [h1, h2, h3]
    · simp [h1]
  have h_ospC (a b : Fin (2 * n + 1)) :
      (∑ i : Fin n, ∑ j : Fin n,
        if i < j then M.1 (oddIdx₂ i) (oddIdx₁ j) *
          ((if oddIdx₂ i = a ∧ oddIdx₁ j = b then (1 : ℂ) else 0) +
            if oddIdx₂ j = a ∧ oddIdx₁ i = b then 1 else 0) else 0) =
      (∑ i : Fin n, ∑ j : Fin n,
        if i < j ∧ oddIdx₂ i = a ∧ oddIdx₁ j = b then M.1 (oddIdx₂ i) (oddIdx₁ j) else 0) +
      (∑ i : Fin n, ∑ j : Fin n,
        if i < j ∧ oddIdx₂ j = a ∧ oddIdx₁ i = b then M.1 (oddIdx₂ i) (oddIdx₁ j) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases h1 : i < j
    · by_cases h2 : oddIdx₂ i = a ∧ oddIdx₁ j = b
      · have h3 : ¬(oddIdx₂ j = a ∧ oddIdx₁ i = b) := fun h ↦
          h1.ne ((oddIdx₂_inj i j).mp (h2.1.trans h.1.symm))
        simp [h1, h2, h3]
      · by_cases h3 : oddIdx₂ j = a ∧ oddIdx₁ i = b <;> simp [h1, h2, h3]
    · simp [h1]
  rw [h_cartan, h_ospA, h_ospB, h_ospC]
  rcases fin_cases_1_2n a with rfl | ⟨p, rfl⟩ | ⟨p, rfl⟩ <;>
    rcases fin_cases_1_2n b with rfl | ⟨q, rfl⟩ | ⟨q, rfl⟩
  · simp [h00]
  · simp [h01 q]
  · simp [h02 q]
  · simp
  · simp only [oddIdx₁_inj]
    have s1 : (∑ i : Fin n, if i = p ∧ i = q then M.1 (oddIdx₁ i) (oddIdx₁ i) else 0) =
        if p = q then M.1 (oddIdx₁ p) (oddIdx₁ p) else 0 := by
      by_cases hpq : p = q
      · subst hpq
        rw [Finset.sum_eq_single p (fun i _ hi ↦ by simp [hi]) (by simp)]
        simp
      · rw [ite_eq_right fun h ↦ absurd h hpq]
        exact Finset.sum_eq_zero fun i _ ↦ ite_eq_right fun h ↦ absurd (h.1.symm.trans h.2) hpq
    have s2 : (∑ i : Fin n, ∑ j : Fin n,
        if i ≠ j ∧ i = p ∧ j = q then M.1 (oddIdx₁ i) (oddIdx₁ j) else 0) =
        if p ≠ q then M.1 (oddIdx₁ p) (oddIdx₁ q) else 0 := by
      by_cases hpq : p = q
      · subst hpq
        rw [ite_eq_right fun h ↦ absurd rfl h]
        exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦
          ite_eq_right fun h ↦ absurd (h.2.1.trans h.2.2.symm) h.1
      · rw [Finset.sum_eq_single p
            (fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦ ite_eq_right fun h ↦ absurd h.2.1 hi)
            (by simp),
          Finset.sum_eq_single q
            (fun j _ hj ↦ ite_eq_right fun h ↦ absurd h.2.2 hj) (by simp)]
        simp [hpq]
    rw [s1, s2]
    by_cases hpq : p = q <;> simp [hpq]
  · simp only [oddIdx₁_inj, oddIdx₂_inj, oddIdx₁_ne_oddIdx₂, oddIdx₂_ne_oddIdx₁,
      zero_ne_oddIdx₁, zero_ne_oddIdx₂, mul_ite, mul_one, mul_zero,
      false_and, and_false, ite_false, Finset.sum_const_zero, sub_zero, add_zero, zero_add]
    have s1 : (∑ i : Fin n, if i = p ∧ i = q then M.1 (oddIdx₁ i) (oddIdx₂ i) else 0) =
        if p = q then M.1 (oddIdx₁ p) (oddIdx₂ p) else 0 := by
      by_cases hpq : p = q
      · subst hpq
        rw [Finset.sum_eq_single p (fun i _ hi ↦ by simp [hi]) (by simp)]
        simp
      · rw [ite_eq_right fun h ↦ absurd h hpq]
        exact Finset.sum_eq_zero fun i _ ↦ ite_eq_right fun h ↦ absurd (h.1.symm.trans h.2) hpq
    have s2 : (∑ i : Fin n, ∑ j : Fin n,
        if i < j ∧ i = p ∧ j = q then M.1 (oddIdx₁ i) (oddIdx₂ j) else 0) =
        if p < q then M.1 (oddIdx₁ p) (oddIdx₂ q) else 0 := by
      by_cases hpq : p < q
      · rw [Finset.sum_eq_single p
            (fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦ ite_eq_right fun h ↦ absurd h.2.1 hi)
            (by simp),
          Finset.sum_eq_single q
            (fun j _ hj ↦ ite_eq_right fun h ↦ absurd h.2.2 hj) (by simp)]
        simp [hpq]
      · rw [ite_eq_right fun h ↦ absurd h hpq]
        exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦
          ite_eq_right fun h ↦ absurd (h.2.1 ▸ h.2.2 ▸ h.1) hpq
    have s3 : (∑ i : Fin n, ∑ j : Fin n,
        if i < j ∧ j = p ∧ i = q then M.1 (oddIdx₁ i) (oddIdx₂ j) else 0) =
        if q < p then M.1 (oddIdx₁ q) (oddIdx₂ p) else 0 := by
      by_cases hqp : q < p
      · rw [Finset.sum_eq_single q
            (fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦ ite_eq_right fun h ↦ absurd h.2.2 hi)
            (by simp),
          Finset.sum_eq_single p
            (fun j _ hj ↦ ite_eq_right fun h ↦ absurd h.2.1 hj) (by simp)]
        simp [hqp]
      · rw [ite_eq_right fun h ↦ absurd h hqp]
        exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦
          ite_eq_right fun h ↦ absurd (h.2.2 ▸ h.2.1 ▸ h.1) hqp
    rw [s1, s2, s3]
    rcases lt_trichotomy p q with hpq | rfl | hqp
    · simp [hpq, hpq.ne, not_lt.mpr hpq.le]
    · simp
    · simp [hqp, hqp.ne', not_lt.mpr hqp.le, h12]
  · simp
  · simp only [oddIdx₁_inj, oddIdx₂_inj, oddIdx₁_ne_oddIdx₂, oddIdx₂_ne_oddIdx₁,
      zero_ne_oddIdx₁, zero_ne_oddIdx₂, mul_ite, mul_one, mul_zero,
      false_and, and_false, ite_false, Finset.sum_const_zero, sub_zero, add_zero, zero_add]
    have s1 : (∑ i : Fin n, if i = p ∧ i = q then M.1 (oddIdx₂ i) (oddIdx₁ i) else 0) =
        if p = q then M.1 (oddIdx₂ p) (oddIdx₁ p) else 0 := by
      by_cases hpq : p = q
      · subst hpq
        rw [Finset.sum_eq_single p (fun i _ hi ↦ by simp [hi]) (by simp)]
        simp
      · rw [ite_eq_right fun h ↦ absurd h hpq]
        exact Finset.sum_eq_zero fun i _ ↦ ite_eq_right fun h ↦ absurd (h.1.symm.trans h.2) hpq
    have s2 : (∑ i : Fin n, ∑ j : Fin n,
        if i < j ∧ i = p ∧ j = q then M.1 (oddIdx₂ i) (oddIdx₁ j) else 0) =
        if p < q then M.1 (oddIdx₂ p) (oddIdx₁ q) else 0 := by
      by_cases hpq : p < q
      · rw [Finset.sum_eq_single p
            (fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦ ite_eq_right fun h ↦ absurd h.2.1 hi)
            (by simp),
          Finset.sum_eq_single q
            (fun j _ hj ↦ ite_eq_right fun h ↦ absurd h.2.2 hj) (by simp)]
        simp [hpq]
      · rw [ite_eq_right fun h ↦ absurd h hpq]
        exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦
          ite_eq_right fun h ↦ absurd (h.2.1 ▸ h.2.2 ▸ h.1) hpq
    have s3 : (∑ i : Fin n, ∑ j : Fin n,
        if i < j ∧ j = p ∧ i = q then M.1 (oddIdx₂ i) (oddIdx₁ j) else 0) =
        if q < p then M.1 (oddIdx₂ q) (oddIdx₁ p) else 0 := by
      by_cases hqp : q < p
      · rw [Finset.sum_eq_single q
            (fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦ ite_eq_right fun h ↦ absurd h.2.2 hi)
            (by simp),
          Finset.sum_eq_single p
            (fun j _ hj ↦ ite_eq_right fun h ↦ absurd h.2.1 hj) (by simp)]
        simp [hqp]
      · rw [ite_eq_right fun h ↦ absurd h hqp]
        exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦
          ite_eq_right fun h ↦ absurd (h.2.2 ▸ h.2.1 ▸ h.1) hqp
    rw [s1, s2, s3]
    rcases lt_trichotomy p q with hpq | rfl | hqp
    · simp [hpq, hpq.ne, not_lt.mpr hpq.le]
    · simp
    · simp [hqp, hqp.ne', not_lt.mpr hqp.le, h21]
  · simp only [oddIdx₂_inj]
    have s1 : (∑ i : Fin n, if i = p ∧ i = q then M.1 (oddIdx₁ i) (oddIdx₁ i) else 0) =
        if p = q then M.1 (oddIdx₁ p) (oddIdx₁ p) else 0 := by
      by_cases hpq : p = q
      · subst hpq
        rw [Finset.sum_eq_single p (fun i _ hi ↦ by simp [hi]) (by simp)]
        simp
      · rw [ite_eq_right fun h ↦ absurd h hpq]
        exact Finset.sum_eq_zero fun i _ ↦ ite_eq_right fun h ↦ absurd (h.1.symm.trans h.2) hpq
    have s2 : (∑ i : Fin n, ∑ j : Fin n,
        if i ≠ j ∧ j = p ∧ i = q then M.1 (oddIdx₁ i) (oddIdx₁ j) else 0) =
        if q ≠ p then M.1 (oddIdx₁ q) (oddIdx₁ p) else 0 := by
      by_cases hqp : q = p
      · subst hqp
        rw [ite_eq_right fun h ↦ absurd rfl h]
        exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦
          ite_eq_right fun h ↦ absurd (h.2.2.trans h.2.1.symm) h.1
      · rw [Finset.sum_eq_single q
            (fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦ ite_eq_right fun h ↦ absurd h.2.2 hi)
            (by simp),
          Finset.sum_eq_single p
            (fun j _ hj ↦ ite_eq_right fun h ↦ absurd h.2.1 hj) (by simp)]
        simp [hqp]
    rw [s1, s2, h22 q p]
    by_cases hpq : p = q
    · subst hpq; simp
    · have hqp : q ≠ p := Ne.symm hpq
      simp [hpq, hqp]

end OspGenerators

/-! ### Representation on `SuperPoly`, Universal Enveloping Algebra, Casimir, and Invariants -/

section ActionAndUEA

/-- Coordinate multiplication operator `z_a` (`y` for `0`, `x_i` for `i.succ`). -/
noncomputable def coordMul (n : ℕ) : Fin (2 * n + 1) → Module.End ℂ (SuperPoly n) :=
  Fin.cases (mulY n) (mulX n)

/-- Coordinate superderivation `∂_a` (`∂_y` for `0`, `∂_i` for `i.succ`). -/
noncomputable def coordDeriv (n : ℕ) : Fin (2 * n + 1) → Module.End ℂ (SuperPoly n) :=
  Fin.cases (derivY n) (derivX n)

@[simp] theorem coordMul_zero (n : ℕ) : coordMul n 0 = mulY n := rfl
@[simp] theorem coordMul_succ (n : ℕ) (i : Fin (2 * n)) : coordMul n i.succ = mulX n i := rfl
@[simp] theorem coordDeriv_zero (n : ℕ) : coordDeriv n 0 = derivY n := rfl
@[simp] theorem coordDeriv_succ (n : ℕ) (i : Fin (2 * n)) : coordDeriv n i.succ = derivX n i := rfl

private lemma coordMul_isHomogeneous (n : ℕ) (a : Fin (2 * n + 1)) :
    TauCeti.LinearMap.IsHomogeneous (coordMul n a)
      (superPolyParityGrading n) (superPolyParityGrading n) (idxParity a) := by
  rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨i, rfl⟩
  · simpa [coordMul] using isHomogeneous_mulY n
  · simpa [coordMul] using isHomogeneous_mulX n i

private lemma coordDeriv_isHomogeneous (n : ℕ) (a : Fin (2 * n + 1)) :
    TauCeti.LinearMap.IsHomogeneous (coordDeriv n a)
      (superPolyParityGrading n) (superPolyParityGrading n) (idxParity a) := by
  rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨i, rfl⟩
  · simpa [coordDeriv] using (isSuperderivation_derivY n).isHomogeneous
  · simpa [coordDeriv] using (isSuperderivation_derivX n i).isHomogeneous

private lemma coordMul_comp_coordMul (n : ℕ) (a c : Fin (2 * n + 1)) :
    coordMul n a ∘ₗ coordMul n c =
      Superalgebra.koszulSign (idxParity a) (idxParity c) • (coordMul n c ∘ₗ coordMul n a) := by
  rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨i, rfl⟩ <;>
    rcases Fin.eq_zero_or_eq_succ c with rfl | ⟨j, rfl⟩
  · simp [coordMul]
  · simp [coordMul, mulY_comp_mulX]
  · simp [coordMul, mulY_comp_mulX]
  · simp only [coordMul, Fin.cases_succ, idxParity_succ, Superalgebra.koszulSign_one_one]
    exact LinearMap.ext fun x ↦ by
      simpa using eq_neg_of_add_eq_zero_left (LinearMap.congr_fun (mulX_comp_mulX_add n i j) x)

private lemma coordDeriv_comp_coordDeriv (n : ℕ) (b d : Fin (2 * n + 1)) :
    coordDeriv n b ∘ₗ coordDeriv n d =
      Superalgebra.koszulSign (idxParity b) (idxParity d) •
        (coordDeriv n d ∘ₗ coordDeriv n b) := by
  rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨i, rfl⟩ <;>
    rcases Fin.eq_zero_or_eq_succ d with rfl | ⟨j, rfl⟩
  · simp [coordDeriv]
  · simp [coordDeriv, derivY_comp_derivX]
  · simp [coordDeriv, derivY_comp_derivX]
  · simp only [coordDeriv, Fin.cases_succ, idxParity_succ, Superalgebra.koszulSign_one_one]
    exact LinearMap.ext fun x ↦ by
      simpa using eq_neg_of_add_eq_zero_left (LinearMap.congr_fun (derivX_comp_derivX_add n i j) x)

private lemma coordDeriv_comp_coordMul (n : ℕ) (b c : Fin (2 * n + 1)) :
    coordDeriv n b ∘ₗ coordMul n c =
      (if b = c then 1 else 0) +
        Superalgebra.koszulSign (idxParity b) (idxParity c) •
          (coordMul n c ∘ₗ coordDeriv n b) := by
  rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨i, rfl⟩ <;>
    rcases Fin.eq_zero_or_eq_succ c with rfl | ⟨j, rfl⟩
  · simp only [coordDeriv, coordMul, Fin.cases_zero, idxParity_zero,
      Superalgebra.koszulSign_zero_left, one_smul, ↓reduceIte]
    exact LinearMap.ext fun x ↦ by
      simpa using eq_add_of_sub_eq (LinearMap.congr_fun (derivY_comp_mulY_sub n) x)
  · simp [coordDeriv, coordMul, derivY_comp_mulX, (Fin.succ_ne_zero j).symm]
  · simp [coordDeriv, coordMul, derivX_comp_mulY, Fin.succ_ne_zero i]
  · simp only [coordDeriv, coordMul, Fin.cases_succ, idxParity_succ,
      Superalgebra.koszulSign_one_one, Fin.succ_inj]
    exact LinearMap.ext fun x ↦ by
      have hx := eq_sub_of_add_eq (LinearMap.congr_fun (derivX_comp_mulX_add n i j) x)
      rw [sub_eq_add_neg] at hx
      split_ifs at hx ⊢ <;> simpa using hx

/-- Standard action of `gl(1|2n)` on `SuperPoly n`: `E_{a, b} ↦ z_a ∘ ∂_b`. -/
noncomputable def glAction (n : ℕ) :
    Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ →ₗ[ℂ] Module.End ℂ (SuperPoly n) :=
  Matrix.liftLinear ℂ fun a b ↦ LinearMap.toSpanSingleton ℂ _ (coordMul n a ∘ₗ coordDeriv n b)

theorem glAction_apply (n : ℕ) (M : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ) :
    glAction n M = ∑ a, ∑ b, M a b • (coordMul n a ∘ₗ coordDeriv n b) := by
  rw [glAction, Matrix.liftLinear_apply]; simp

@[simp, grind =] theorem glAction_single (n : ℕ) (a b : Fin (2 * n + 1)) (c : ℂ) :
    glAction n (Matrix.single a b c) = c • (coordMul n a ∘ₗ coordDeriv n b) := by
  rw [glAction, Matrix.liftLinear_single, LinearMap.toSpanSingleton_apply]

/-- `glAction n` maps parity-`d` matrices to parity-`d` linear endomorphisms of `SuperPoly n`. -/
theorem glAction_mem_grading (n : ℕ) {d : ZMod 2}
    {M : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ} (hM : M ∈ glGrading n d) :
    TauCeti.LinearMap.IsHomogeneous (glAction n M)
      (superPolyParityGrading n) (superPolyParityGrading n) d := by
  rw [glAction_apply, TauCeti.LinearMap.isHomogeneous_def]; intro p x hx
  simp only [LinearMap.sum_apply, LinearMap.smul_apply]
  refine Submodule.sum_mem _ fun a _ ↦ Submodule.sum_mem _ fun b _ ↦ ?_
  by_cases hab : idxParity a + idxParity b = d
  · refine Submodule.smul_mem _ _ ?_
    have hp : p + d = p + (idxParity b + idxParity a) := by rw [← hab, add_comm (idxParity a)]
    exact hp ▸ ((coordMul_isHomogeneous n a).comp (coordDeriv_isHomogeneous n b)).map_mem hx
  · rw [hM a b hab, zero_smul]; exact zero_mem _

private lemma supercommutator_sum_left {A ι : Type*} [Ring A] (i j : ZMod 2)
    (s : Finset ι) (f : ι → A) (y : A) :
    Superalgebra.supercommutator i j (∑ k ∈ s, f k) y =
      ∑ k ∈ s, Superalgebra.supercommutator i j (f k) y := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [Superalgebra.supercommutator_add_left, ih]

private lemma supercommutator_sum_right {A ι : Type*} [Ring A] (i j : ZMod 2)
    (x : A) (s : Finset ι) (g : ι → A) :
    Superalgebra.supercommutator i j x (∑ k ∈ s, g k) =
      ∑ k ∈ s, Superalgebra.supercommutator i j x (g k) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [Superalgebra.supercommutator_add_right, ih]

private lemma glAction_supercommutator_single (n : ℕ) (a b c d : Fin (2 * n + 1)) :
    glAction n (Superalgebra.supercommutator (idxParity a + idxParity b)
      (idxParity c + idxParity d) (Matrix.single a b 1) (Matrix.single c d 1)) =
      Superalgebra.supercommutator (idxParity a + idxParity b) (idxParity c + idxParity d)
        (glAction n (Matrix.single a b 1)) (glAction n (Matrix.single c d 1)) := by
  rw [Superalgebra.supercommutator_def, Superalgebra.supercommutator_def, glAction_single,
    glAction_single, one_smul, one_smul, Module.End.mul_eq_comp, Module.End.mul_eq_comp]
  have hsplit (p q r s : Fin (2 * n + 1)) :
      (coordMul n p ∘ₗ coordDeriv n q) ∘ₗ (coordMul n r ∘ₗ coordDeriv n s) =
        (if q = r then coordMul n p ∘ₗ coordDeriv n s else 0) +
          Superalgebra.koszulSign (idxParity q) (idxParity r) •
            ((coordMul n p ∘ₗ coordMul n r) ∘ₗ (coordDeriv n q ∘ₗ coordDeriv n s)) := by
    refine LinearMap.ext fun x ↦ ?_
    change coordMul n p ((coordDeriv n q ∘ₗ coordMul n r) (coordDeriv n s x)) = _
    rw [coordDeriv_comp_coordMul]
    rcases Int.units_eq_one_or (Superalgebra.koszulSign (idxParity q) (idxParity r)) with h | h <;>
      split_ifs with hqr <;> simp [h, hqr]
  have hquad :
      Superalgebra.koszulSign (idxParity b) (idxParity c) •
          ((coordMul n a ∘ₗ coordMul n c) ∘ₗ (coordDeriv n b ∘ₗ coordDeriv n d)) =
        (Superalgebra.koszulSign (idxParity a + idxParity b) (idxParity c + idxParity d) *
          Superalgebra.koszulSign (idxParity d) (idxParity a)) •
          ((coordMul n c ∘ₗ coordMul n a) ∘ₗ (coordDeriv n d ∘ₗ coordDeriv n b)) := by
    rw [coordMul_comp_coordMul n a c, coordDeriv_comp_coordDeriv n b d]
    simp only [LinearMap.smul_comp, LinearMap.comp_smul, smul_smul]; congr 1
    rcases Superalgebra.eq_zero_or_eq_one (idxParity a) with ha | ha <;>
      rcases Superalgebra.eq_zero_or_eq_one (idxParity b) with hb | hb <;>
      rcases Superalgebra.eq_zero_or_eq_one (idxParity c) with hc | hc <;>
      rcases Superalgebra.eq_zero_or_eq_one (idxParity d) with hd | hd <;>
      simp only [ha, hb, hc, hd] <;> decide
  rw [hsplit a b c d, hsplit c d a b, hquad, smul_add, smul_smul]
  have hcancel : ∀ U V W : Module.End ℂ (SuperPoly n), (U + W) - (V + W) = U - V :=
    fun _ _ _ ↦ by abel
  rw [hcancel]
  by_cases hbc : b = c <;> by_cases hda : d = a
  · rw [hbc, hda, Matrix.single_mul_single_same, Matrix.single_mul_single_same, one_mul]
    simp only [↓reduceIte, map_sub, glAction_single, one_smul]
    rcases Int.units_eq_one_or
        (Superalgebra.koszulSign (idxParity a + idxParity b) (idxParity b + idxParity a)) with
      h | h <;> simp
  · rw [hbc, Matrix.single_mul_single_same, one_mul, Matrix.single_mul_single_of_ne (h := hda)]
    simp [hda]
  · rw [hda, Matrix.single_mul_single_of_ne (h := hbc), Matrix.single_mul_single_same, one_mul]
    simp only [zero_sub, map_neg, hbc, ↓reduceIte]
    rcases Int.units_eq_one_or
        (Superalgebra.koszulSign (idxParity a + idxParity b) (idxParity c + idxParity a)) with
      h | h <;> simp [h]
  · rw [Matrix.single_mul_single_of_ne (h := hbc), Matrix.single_mul_single_of_ne (h := hda)]
    simp [hbc, hda]

/-- `glAction n` preserves homogeneous Koszul supercommutators. -/
theorem glAction_bracket (n : ℕ) {d₁ d₂ : ZMod 2}
    {X Y : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ}
    (hX : X ∈ glGrading n d₁) (hY : Y ∈ glGrading n d₂) :
    glAction n (LieSuperalgebra.bracket (glGrading n) X Y) =
      Superalgebra.supercommutator d₁ d₂ (glAction n X) (glAction n Y) := by
  rw [LieSuperalgebra.ofGradedAlgebra_bracket_apply_of_mem (glGrading n) hX hY]
  have expand (M : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ) {d : ZMod 2}
      (hM : M ∈ glGrading n d) :
      M = ∑ a, ∑ b, if idxParity a + idxParity b = d then Matrix.single a b (M a b) else 0 := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single M]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    split_ifs with h
    · rfl
    · simp [hM a b h]
  have hterm (p q r s : Fin (2 * n + 1)) (u v : ℂ)
      (hpq : idxParity p + idxParity q = d₁) (hrs : idxParity r + idxParity s = d₂) :
      glAction n (Superalgebra.supercommutator d₁ d₂ (Matrix.single p q u) (Matrix.single r s v)) =
        Superalgebra.supercommutator d₁ d₂
          (glAction n (Matrix.single p q u)) (glAction n (Matrix.single r s v)) := by
    have hs (x y : Fin (2 * n + 1)) (w : ℂ) : Matrix.single x y w = w • Matrix.single x y 1 := by
      simp
    rw [hs p q u, hs r s v, Superalgebra.supercommutator_smul_left,
      Superalgebra.supercommutator_smul_right, map_smul, map_smul, map_smul, map_smul,
      Superalgebra.supercommutator_smul_left, Superalgebra.supercommutator_smul_right,
      ← hpq, ← hrs, glAction_supercommutator_single]
  conv_lhs => rw [expand X hX, expand Y hY]
  conv_rhs => rw [expand X hX, expand Y hY]
  simp only [supercommutator_sum_left, supercommutator_sum_right, map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
    Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
  split_ifs with h₁ h₂
  · exact hterm _ _ _ _ _ _ h₁ h₂
  all_goals simp

/-- The Euler degree operator `E = y ∂_y + ∑ i, x_i ∂_i` on `SuperPoly n`. -/
noncomputable def eulerOp (n : ℕ) : Module.End ℂ (SuperPoly n) :=
  mulY n ∘ₗ derivY n + ∑ i : Fin (2 * n), mulX n i ∘ₗ derivX n i

theorem eulerOp_def (n : ℕ) :
    eulerOp n = mulY n ∘ₗ derivY n + ∑ i : Fin (2 * n), mulX n i ∘ₗ derivX n i := rfl

theorem eulerOp_eq_glAction_one (n : ℕ) : eulerOp n = glAction n 1 := by
  rw [glAction_apply]
  have hdiag : (∑ a : Fin (2 * n + 1), ∑ b : Fin (2 * n + 1),
      (1 : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ) a b •
        (coordMul n a ∘ₗ coordDeriv n b)) =
      ∑ a : Fin (2 * n + 1), coordMul n a ∘ₗ coordDeriv n a := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_eq_single a (fun b _ hb ↦ by simp [Matrix.one_apply_ne hb.symm]) (by simp)]
    simp
  rw [hdiag, Fin.sum_univ_succ, eulerOp]; rfl

@[simp, grind =] theorem eulerOp_monom (n a : ℕ) (S : Finset (Fin (2 * n))) :
    eulerOp n (monom n a S) = ((a + S.card : ℕ) : ℂ) • monom n a S := by
  rw [eulerOp, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.comp_apply, derivY_monom]
  have hy : (mulY n) (if a = 0 then 0 else (a : ℂ) • monom n (a - 1) S) =
      (a : ℂ) • monom n a S := by rcases a with _ | a <;> simp
  have hx : ∑ i : Fin (2 * n), (mulX n i ∘ₗ derivX n i) (monom n a S) =
      (S.card : ℂ) • monom n a S := by
    have hterm (i : Fin (2 * n)) :
        (mulX n i ∘ₗ derivX n i) (monom n a S) = if i ∈ S then monom n a S else 0 := by
      rw [LinearMap.comp_apply, derivX_monom]
      split_ifs with hi
      · rw [map_zsmul, mulX_monom, ite_eq_right fun h ↦ absurd h (Finset.notMem_erase i S),
          Finset.insert_erase hi, ← Int.cast_smul_eq_zsmul ℂ, ← Int.cast_smul_eq_zsmul ℂ,
          smul_smul]
        have hfilt : ((S.erase i).filter (· < i)).card = (S.filter (· < i)).card := by
          congr 1; ext j
          simp only [Finset.mem_filter, Finset.mem_erase]
          exact ⟨fun ⟨⟨_, hj⟩, hlt⟩ ↦ ⟨hj, hlt⟩, fun ⟨hj, hlt⟩ ↦ ⟨⟨ne_of_lt hlt, hj⟩, hlt⟩⟩
        rw [hfilt, ← Int.cast_mul, ← pow_add, ← two_mul]
        simp [pow_mul]
      · simp
    simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
      ← Nat.cast_smul_eq_nsmul ℂ]
  rw [hy, hx, Nat.cast_add, add_smul]

/-- `eulerOp n` acts on `superPolyHomog n k` as scalar multiplication by `k`. -/
theorem eulerOp_apply_of_mem_homog {n k : ℕ} {p : SuperPoly n}
    (hp : p ∈ superPolyHomog n k) : eulerOp n p = (k : ℂ) • p := by
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ hx hy ↦ by rw [map_add, hx, hy, smul_add])
    (fun c _ _ hx ↦ by rw [map_smul, hx, smul_comm]) hp
  rintro _ ⟨⟨⟨a, S⟩, hdeg⟩, rfl⟩; change eulerOp n (monom n a S) = (k : ℂ) • monom n a S
  rw [eulerOp_monom, hdeg]

/-- Action of `Gosp n = ℂ × Osp n` on `SuperPoly n`: `(c, X) ↦ c • eulerOp n + glAction n X.1`. -/
noncomputable def gospAction (n : ℕ) : Gosp n →ₗ[ℂ] Module.End ℂ (SuperPoly n) where
  toFun x := x.1 • eulerOp n + glAction n x.2.1
  map_add' x y := by simp [add_smul]; abel
  map_smul' c x := by simp [smul_smul, smul_add]
theorem gospAction_apply (n : ℕ) (x : Gosp n) :
    gospAction n x = x.1 • eulerOp n + glAction n x.2.1 := rfl

theorem gospAction_mem_grading (n : ℕ) {d : ZMod 2} {x : Gosp n} (hx : x ∈ gospGrading n d) :
    TauCeti.LinearMap.IsHomogeneous (gospAction n x)
      (superPolyParityGrading n) (superPolyParityGrading n) d := by
  rw [gospAction_apply]
  rcases Superalgebra.eq_zero_or_eq_one d with rfl | rfl
  · have heul : TauCeti.LinearMap.IsHomogeneous (eulerOp n)
        (superPolyParityGrading n) (superPolyParityGrading n) 0 := by
      rw [eulerOp_eq_glAction_one]; exact glAction_mem_grading n (SetLike.one_mem_graded _)
    exact (heul.smul x.1).add (glAction_mem_grading n
      ((Superalgebra.mem_subGrading_iff).mp (mem_gospGrading_zero_iff.mp hx)))
  · obtain ⟨hx1, hx2⟩ := mem_gospGrading_one_iff.mp hx; rw [hx1, zero_smul, zero_add]
    exact glAction_mem_grading n ((Superalgebra.mem_subGrading_iff).mp hx2)

/-- `gospAction n` preserves Koszul superbrackets on homogeneous elements of `Gosp n`. -/
theorem gospAction_bracket (n : ℕ) {d₁ d₂ : ZMod 2} {x y : Gosp n}
    (hx : x ∈ gospGrading n d₁) (hy : y ∈ gospGrading n d₂) :
    gospAction n (LieSuperalgebra.bracket (gospGrading n) x y) =
      Superalgebra.supercommutator d₁ d₂ (gospAction n x) (gospAction n y) := by
  have hx2 : x.2.1 ∈ glGrading n d₁ := by
    rcases Superalgebra.eq_zero_or_eq_one d₁ with rfl | rfl <;>
      simp_all [Superalgebra.mem_subGrading_iff]
  have hy2 : y.2.1 ∈ glGrading n d₂ := by
    rcases Superalgebra.eq_zero_or_eq_one d₂ with rfl | rfl <;>
      simp_all [Superalgebra.mem_subGrading_iff]
  have heul_comm {d : ZMod 2} {M : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ}
      (hM : M ∈ glGrading n d) :
      eulerOp n * glAction n M = glAction n M * eulerOp n := by
    have h0 : Superalgebra.supercommutator 0 d (eulerOp n) (glAction n M) = 0 := by
      rw [eulerOp_eq_glAction_one, ← glAction_bracket n (SetLike.one_mem_graded _) hM,
        LieSuperalgebra.ofGradedAlgebra_bracket_apply_of_mem (glGrading n)
          (SetLike.one_mem_graded _) hM,
        Superalgebra.supercommutator_zero_left, one_mul, mul_one, sub_self, map_zero]
    rw [Superalgebra.supercommutator_zero_left] at h0; exact sub_eq_zero.mp h0
  have hbr_lhs : gospAction n (LieSuperalgebra.bracket (gospGrading n) x y) =
      glAction n (LieSuperalgebra.bracket (glGrading n) x.2.1 y.2.1) := by
    change gospAction n (0, LieSuperalgebra.bracket (ospGrading n) x.2 y.2) = _
    rw [gospAction_apply, zero_smul, zero_add, LieSuperalgebra.coe_subalgebra_bracket]
  rw [hbr_lhs, glAction_bracket n hx2 hy2]
  have hcomm : x.1 * y.1 = y.1 * x.1 := mul_comm _ _
  rcases Superalgebra.eq_zero_or_eq_one d₁ with rfl | rfl <;>
    rcases Superalgebra.eq_zero_or_eq_one d₂ with rfl | rfl <;>
    simp only [gospAction_apply, Superalgebra.supercommutator_def,
      Superalgebra.koszulSign_zero_left, Superalgebra.koszulSign_zero_right,
      Superalgebra.koszulSign_one_one, one_smul, add_mul, mul_add, smul_mul_assoc,
      mul_smul_comm, smul_add, smul_smul, heul_comm hx2, heul_comm hy2, hcomm]
  · abel
  · rw [(mem_gospGrading_one_iff.mp hy).1]; simp
  · rw [(mem_gospGrading_one_iff.mp hx).1]; simp
  · rw [(mem_gospGrading_one_iff.mp hx).1, (mem_gospGrading_one_iff.mp hy).1]; simp

/-- Every operator in the image of `gospAction n` lies in `PolyDiffOp n`. -/
theorem gospAction_mem_polyDiffOp (n : ℕ) (x : Gosp n) : gospAction n x ∈ PolyDiffOp n := by
  have hgl (M : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ) : glAction n M ∈ PolyDiffOp n := by
    rw [glAction_apply]
    refine Subalgebra.sum_mem _ fun a _ ↦ Subalgebra.sum_mem _ fun b _ ↦
      Subalgebra.smul_mem _ (Subalgebra.mul_mem _ ?_ ?_) _
    · rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨i, rfl⟩
      exacts [mulY_mem_polyDiffOp n, mulX_mem_polyDiffOp n i]
    · rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨i, rfl⟩
      exacts [derivY_mem_polyDiffOp n, derivX_mem_polyDiffOp n i]
  rw [gospAction_apply, eulerOp_eq_glAction_one]
  exact add_mem (Subalgebra.smul_mem _ (hgl 1) x.1) (hgl x.2.1)

/-- Universal enveloping superalgebra `𝔘(𝔤𝔬𝔰𝔭(1|2n))` via canonical
`LieSuperalgebra.UniversalEnveloping`. -/
abbrev SuperUEA (n : ℕ) := LieSuperalgebra.UniversalEnveloping ℂ (gospGrading n)

/-- Canonical `ℂ`-linear inclusion `𝔤𝔬𝔰𝔭(1|2n) →ₗ[ℂ] 𝔘(𝔤𝔬𝔰𝔭(1|2n))`. -/
noncomputable abbrev ueaIota (n : ℕ) : Gosp n →ₗ[ℂ] SuperUEA n :=
  LieSuperalgebra.ι (gospGrading n)

/-- Ring structure on `PolyDiffOp n` inherited from `Module.End ℂ (SuperPoly n)`. -/
noncomputable instance instRingPolyDiffOp (n : ℕ) : Ring ↥(PolyDiffOp n) :=
  @Subalgebra.toRing ℂ (Module.End ℂ (SuperPoly n)) Complex.commRing Module.End.instRing
    inferInstance (PolyDiffOp n)

/-- Canonical `ℂ`-algebra homomorphism `𝔘(𝔤) →ₐ[ℂ] 𝒫𝒟(ℂ^{1|2n})` induced by `gospAction n`. -/
@[no_expose] noncomputable def ueaToPolyDiff (n : ℕ) : SuperUEA n →ₐ[ℂ] PolyDiffOp n :=
  let 𝒜 : ZMod 2 → Submodule ℂ (PolyDiffOp n) := fun i ↦
    (TauCeti.LinearMap.homogeneousSubmodule (R := ℂ) (S := ℂ)
      (superPolyParityGrading n) (superPolyParityGrading n) i).comap
        (PolyDiffOp n).val.toLinearMap
  let f : Gosp n →ₗ[ℂ] ↥(PolyDiffOp n) :=
    { toFun := fun x ↦ ⟨gospAction n x, gospAction_mem_polyDiffOp n x⟩
      map_add' := fun x y ↦ Subtype.ext (map_add (gospAction n) x y)
      map_smul' := fun c x ↦ Subtype.ext (map_smul (gospAction n) c x) }
  LieSuperalgebra.lift (gospGrading n) 𝒜 f
    (⟨fun _ _ hx ↦ TauCeti.LinearMap.mem_homogeneousSubmodule.mpr (gospAction_mem_grading n hx),
      fun _ _ _ _ hx hy ↦ Subtype.ext (gospAction_bracket n hx hy)⟩ :
      LieSuperalgebra.IsLieSuperHom (gospGrading n) 𝒜 f)

@[simp, grind =] theorem coe_ueaToPolyDiff_ueaIota (n : ℕ) (x : Gosp n) :
    (ueaToPolyDiff n (ueaIota n x) : Module.End ℂ (SuperPoly n)) = gospAction n x := by
  let 𝒜 : ZMod 2 → Submodule ℂ (PolyDiffOp n) := fun i ↦
    (TauCeti.LinearMap.homogeneousSubmodule (R := ℂ) (S := ℂ)
      (superPolyParityGrading n) (superPolyParityGrading n) i).comap
        (PolyDiffOp n).val.toLinearMap
  let f : Gosp n →ₗ[ℂ] ↥(PolyDiffOp n) :=
    { toFun := fun x ↦ ⟨gospAction n x, gospAction_mem_polyDiffOp n x⟩
      map_add' := fun x y ↦ Subtype.ext (map_add (gospAction n) x y)
      map_smul' := fun c x ↦ Subtype.ext (map_smul (gospAction n) c x) }
  have hf : LieSuperalgebra.IsLieSuperHom (gospGrading n) 𝒜 f :=
    ⟨fun _ _ hx ↦ TauCeti.LinearMap.mem_homogeneousSubmodule.mpr (gospAction_mem_grading n hx),
      fun _ _ _ _ hx hy ↦ Subtype.ext (gospAction_bracket n hx hy)⟩
  exact congrArg Subtype.val (LieSuperalgebra.lift_ι_apply (gospGrading n) 𝒜 f hf x)

/-- `ueaToPolyDiff n` maps parity-`i` elements of `envelopingGrading ℂ (gospGrading n)` to
parity-`i` homogeneous endomorphisms of `SuperPoly n`. -/
theorem ueaToPolyDiff_mem_homogeneous {n : ℕ} {i : ZMod 2} {u : SuperUEA n}
    (hu : u ∈ LieSuperalgebra.envelopingGrading ℂ (gospGrading n) i) :
    TauCeti.LinearMap.IsHomogeneous (ueaToPolyDiff n u : Module.End ℂ (SuperPoly n))
      (superPolyParityGrading n) (superPolyParityGrading n) i := by
  let ℰ := TauCeti.LinearMap.homogeneousSubmodule (R := ℂ) (S := ℂ)
    (superPolyParityGrading n) (superPolyParityGrading n)
  have hf : LieSuperalgebra.IsLieSuperHom (gospGrading n) ℰ (gospAction n) :=
    ⟨fun _ _ hx ↦ TauCeti.LinearMap.mem_homogeneousSubmodule.mpr (gospAction_mem_grading n hx),
      fun _ _ _ _ hx hy ↦ gospAction_bracket n hx hy⟩
  have hcomp : (PolyDiffOp n).val.comp (ueaToPolyDiff n) =
      LieSuperalgebra.lift (gospGrading n) ℰ (gospAction n) hf :=
    LieSuperalgebra.algHom_ext (gospGrading n) <| LinearMap.ext fun x ↦ by
      simp [coe_ueaToPolyDiff_ueaIota]
  have hmem := LieSuperalgebra.lift_mem_grading ℰ (gospAction n) hf hu
  rw [← hcomp] at hmem
  exact TauCeti.LinearMap.mem_homogeneousSubmodule.mp hmem

/-- Central element `zUEA n = ι(Z)` in `SuperUEA n`. -/
noncomputable def zUEA (n : ℕ) : SuperUEA n := ueaIota n (gospZ n)

@[simp, grind =] theorem coe_ueaToPolyDiff_zUEA (n : ℕ) :
    (ueaToPolyDiff n (zUEA n) : Module.End ℂ (SuperPoly n)) = eulerOp n := by
  rw [zUEA, coe_ueaToPolyDiff_ueaIota, gospAction_apply, gospZ]; simp

/-- `zUEA n` belongs to the center of `SuperUEA n`. -/
theorem zUEA_mem_center (n : ℕ) : zUEA n ∈ Subalgebra.center ℂ (SuperUEA n) := by
  rw [LieSuperalgebra.mem_center_iff_forall_comm_ι]
  intro y
  have hcomm := LieSuperalgebra.commutator_ι_of_mem_zero_right (gospGrading n) y
    (gospZ_mem_gospGrading_zero n)
  rw [gosp_bracket_gospZ_right, map_zero, sub_eq_zero] at hcomm
  exact hcomm

/-- Quadratic Casimir element `C` of `𝔬𝔰𝔭(1|2n)` inside `SuperUEA n`. -/
noncomputable def casimirUEA (n : ℕ) : SuperUEA n :=
  (∑ i : Fin n, ∑ j : Fin n, ueaIota n (0, ospA n i j) * ueaIota n (0, ospA n j i)) +
  (∑ i : Fin n, ∑ j : Fin n, (1 / 2 : ℂ) •
    (ueaIota n (0, ospB n i j) * ueaIota n (0, ospC n i j) +
      ueaIota n (0, ospC n i j) * ueaIota n (0, ospB n i j))) +
  (∑ i : Fin n,
    (ueaIota n (0, ospP n i) * ueaIota n (0, ospQ n i) -
      ueaIota n (0, ospQ n i) * ueaIota n (0, ospP n i)))

theorem casimirUEA_def (n : ℕ) :
    casimirUEA n =
      (∑ i : Fin n, ∑ j : Fin n, ueaIota n (0, ospA n i j) * ueaIota n (0, ospA n j i)) +
      (∑ i : Fin n, ∑ j : Fin n, (1 / 2 : ℂ) •
        (ueaIota n (0, ospB n i j) * ueaIota n (0, ospC n i j) +
          ueaIota n (0, ospC n i j) * ueaIota n (0, ospB n i j))) +
      (∑ i : Fin n,
        (ueaIota n (0, ospP n i) * ueaIota n (0, ospQ n i) -
          ueaIota n (0, ospQ n i) * ueaIota n (0, ospP n i))) := rfl

theorem polyDiffInvariant_mul_mem (n : ℕ) {A B : PolyDiffOp n} {d : ZMod 2} {x : Gosp n}
    (hA : Superalgebra.supercommutator 0 d (Superalgebra.homogeneousPart (superPolyParityGrading n)
        (superPolyParityGrading n) 0 (A : Module.End ℂ (SuperPoly n))) (gospAction n x) = 0 ∧
      Superalgebra.supercommutator 1 d (Superalgebra.homogeneousPart (superPolyParityGrading n)
        (superPolyParityGrading n) 1 (A : Module.End ℂ (SuperPoly n))) (gospAction n x) = 0)
    (hB : Superalgebra.supercommutator 0 d (Superalgebra.homogeneousPart (superPolyParityGrading n)
        (superPolyParityGrading n) 0 (B : Module.End ℂ (SuperPoly n))) (gospAction n x) = 0 ∧
      Superalgebra.supercommutator 1 d (Superalgebra.homogeneousPart (superPolyParityGrading n)
        (superPolyParityGrading n) 1 (B : Module.End ℂ (SuperPoly n))) (gospAction n x) = 0) :
    Superalgebra.supercommutator 0 d (Superalgebra.homogeneousPart (superPolyParityGrading n)
        (superPolyParityGrading n) 0 ((A * B : PolyDiffOp n) : Module.End ℂ (SuperPoly n)))
        (gospAction n x) = 0 ∧
      Superalgebra.supercommutator 1 d (Superalgebra.homogeneousPart (superPolyParityGrading n)
        (superPolyParityGrading n) 1 ((A * B : PolyDiffOp n) : Module.End ℂ (SuperPoly n)))
        (gospAction n x) = 0 := by
  let P := Superalgebra.homogeneousPart (superPolyParityGrading n) (superPolyParityGrading n)
  obtain ⟨hP0, hP1⟩ := endHomogPart_mul n (A : Module.End ℂ (SuperPoly n)) B
  have hprod {k₁ k₂ k : ZMod 2} (hk : k₁ + k₂ = k)
      (hU : Superalgebra.supercommutator k₁ d (P k₁ A) (gospAction n x) = 0)
      (hV : Superalgebra.supercommutator k₂ d (P k₂ B) (gospAction n x) = 0) :
      Superalgebra.supercommutator k d (P k₁ A * P k₂ B) (gospAction n x) = 0 := by
    subst hk
    rw [Superalgebra.supercommutator_mul_left, hU, hV, mul_zero, zero_mul, smul_zero, add_zero]
  rw [Subalgebra.coe_mul, hP0, hP1, Superalgebra.supercommutator_add_left,
    Superalgebra.supercommutator_add_left]
  exact ⟨by rw [hprod (by decide) hA.1 hB.1, hprod (by decide) hA.2 hB.2, add_zero],
    by rw [hprod (by decide) hA.1 hB.2, hprod (by decide) hA.2 hB.1, add_zero]⟩

/-- Subalgebra `𝒫𝒟(V)^𝔤` of `𝔤`-invariant polynomial-coefficient differential operators. -/
noncomputable def polyDiffInvariant (n : ℕ) : Subalgebra ℂ (PolyDiffOp n) where
  carrier := {D | ∀ (d : ZMod 2) (x : Gosp n), x ∈ gospGrading n d →
    Superalgebra.supercommutator 0 d
      (Superalgebra.homogeneousPart (superPolyParityGrading n) (superPolyParityGrading n) 0
        (D : Module.End ℂ (SuperPoly n))) (gospAction n x) = 0 ∧
    Superalgebra.supercommutator 1 d
      (Superalgebra.homogeneousPart (superPolyParityGrading n) (superPolyParityGrading n) 1
        (D : Module.End ℂ (SuperPoly n))) (gospAction n x) = 0}
  one_mem' d x _ := by
    have h1 := TauCeti.LinearMap.isHomogeneous_id (R := ℂ) (superPolyParityGrading n)
    rw [Subalgebra.coe_one, Module.End.one_eq_id,
      Superalgebra.homogeneousPart_of_isHomogeneous (superPolyParityGrading n) _ h1,
      Superalgebra.homogeneousPart_eq_zero_of_isHomogeneous_ne (superPolyParityGrading n) _ h1
        (by decide), ← Module.End.one_eq_id]
    simp [Superalgebra.supercommutator_def]
  zero_mem' d x _ := by
    change Superalgebra.supercommutator 0 d
        (Superalgebra.homogeneousPart (superPolyParityGrading n) (superPolyParityGrading n) 0 0)
        _ = 0 ∧
      Superalgebra.supercommutator 1 d
        (Superalgebra.homogeneousPart (superPolyParityGrading n) (superPolyParityGrading n) 1 0)
        _ = 0
    simp only [← Superalgebra.proj_homogeneousSubmodule_apply (superPolyParityGrading n)
        (superPolyParityGrading n), map_zero, Superalgebra.supercommutator_zero_arg_left, and_self]
  add_mem' {A B} hA hB d x hx := by
    let P := Superalgebra.homogeneousPart (superPolyParityGrading n) (superPolyParityGrading n)
    have hadd (k : ZMod 2) : P k ((A : Module.End ℂ (SuperPoly n)) + B) = P k A + P k B := by
      simp only [P, ← Superalgebra.proj_homogeneousSubmodule_apply (superPolyParityGrading n)
        (superPolyParityGrading n), map_add]
    change Superalgebra.supercommutator 0 d (P 0 ((A : Module.End ℂ (SuperPoly n)) + B)) _ = 0 ∧
      Superalgebra.supercommutator 1 d (P 1 ((A : Module.End ℂ (SuperPoly n)) + B)) _ = 0
    rw [hadd 0, hadd 1, Superalgebra.supercommutator_add_left,
      Superalgebra.supercommutator_add_left, (hA d x hx).1, (hB d x hx).1, (hA d x hx).2,
      (hB d x hx).2, add_zero]
    exact ⟨rfl, rfl⟩
  mul_mem' {A B} hA hB d x hx := polyDiffInvariant_mul_mem n (hA d x hx) (hB d x hx)
  algebraMap_mem' c d x _ := by
    have hc : TauCeti.LinearMap.IsHomogeneous (algebraMap ℂ (Module.End ℂ (SuperPoly n)) c)
        (superPolyParityGrading n) (superPolyParityGrading n) 0 :=
      TauCeti.LinearMap.mem_homogeneousSubmodule.mp (SetLike.algebraMap_mem_graded (A :=
        TauCeti.LinearMap.homogeneousSubmodule (R := ℂ) (S := ℂ)
          (superPolyParityGrading n) (superPolyParityGrading n)) c)
    have hc0 : ((algebraMap ℂ (PolyDiffOp n) c : PolyDiffOp n) : Module.End ℂ (SuperPoly n)) =
        algebraMap ℂ (Module.End ℂ (SuperPoly n)) c := rfl
    rw [hc0, Superalgebra.homogeneousPart_of_isHomogeneous (superPolyParityGrading n) _ hc,
      Superalgebra.homogeneousPart_eq_zero_of_isHomogeneous_ne (superPolyParityGrading n) _ hc
        (by decide)]
    exact ⟨by rw [Superalgebra.supercommutator_zero_left, Algebra.commutes, sub_self], by simp⟩

@[simp, grind =] theorem mem_polyDiffInvariant_iff {n : ℕ} {D : PolyDiffOp n} :
    D ∈ polyDiffInvariant n ↔ ∀ (d : ZMod 2) (x : Gosp n), x ∈ gospGrading n d →
      Superalgebra.supercommutator 0 d
        (Superalgebra.homogeneousPart (superPolyParityGrading n) (superPolyParityGrading n) 0
          (D : Module.End ℂ (SuperPoly n))) (gospAction n x) = 0 ∧
      Superalgebra.supercommutator 1 d
        (Superalgebra.homogeneousPart (superPolyParityGrading n) (superPolyParityGrading n) 1
          (D : Module.End ℂ (SuperPoly n))) (gospAction n x) = 0 := Iff.rfl

/-- The image of `zUEA n` in `PolyDiffOp n` is `𝔤`-invariant. -/
theorem ueaToPolyDiff_zUEA_mem_polyDiffInvariant (n : ℕ) :
    ueaToPolyDiff n (zUEA n) ∈ polyDiffInvariant n := by
  rw [mem_polyDiffInvariant_iff]; intro d x hx; rw [coe_ueaToPolyDiff_zUEA]
  have heul : TauCeti.LinearMap.IsHomogeneous (eulerOp n)
      (superPolyParityGrading n) (superPolyParityGrading n) 0 := by
    rw [eulerOp_eq_glAction_one]; exact glAction_mem_grading n (SetLike.one_mem_graded _)
  rw [Superalgebra.homogeneousPart_of_isHomogeneous (superPolyParityGrading n) _ heul,
    Superalgebra.homogeneousPart_eq_zero_of_isHomogeneous_ne (superPolyParityGrading n) _ heul
      (by decide)]
  refine ⟨?_, by simp⟩
  have hbr := gospAction_bracket n (gospZ_mem_gospGrading_zero n) hx
  have hgZ : gospAction n (gospZ n) = eulerOp n := by
    rw [gospAction_apply, gospZ]; simp
  rwa [gosp_bracket_gospZ_left, map_zero, hgZ, eq_comm] at hbr

end ActionAndUEA

end Papers.arxiv_2011_08357
