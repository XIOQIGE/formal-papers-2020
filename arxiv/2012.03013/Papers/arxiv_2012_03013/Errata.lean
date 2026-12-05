module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Pavel Pudlák, "On matrices potentially useful for tree codes", arXiv:2012.03013 (v1),
https://arxiv.org/abs/2012.03013v1. Original paper copyright (c) 2020 the author(s), licensed under
Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Algebra.Field.ZMod
public import Papers.arxiv_2012_03013.BlockMatrices
public import Papers.arxiv_2012_03013.TreeCodeConstruction
import Mathlib.Tactic.NormNum

/-!
# Counterexamples for Statement Discrepancies in `arXiv:2012.03013v1`

This module formalizes concrete counterexample witnesses on canonical `Matrix`, `BlockMatrix`,
and `TauCeti.LinearCode` carriers for the five compiled-source statement discrepancies in Pavel
Pudlák, *"On matrices potentially useful for tree codes"* (`arXiv:2012.03013v1`), under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2012_03013.errata_reducible_k_eq_n_counterexample`: at `n = 2`, allowing `k = n`
  in the reducibility upper-right zero-block condition (`IsReducibleLiteral`) makes
  `allStarPattern 2 2` vacuously reducible even though it is an lb-pattern with `*` on every
  superdiagonal entry and satisfies `IsIrreducible`.
* `Papers.arxiv_2012_03013.errata_n_eq_one_superdiag_vacuous_counterexample`: at `n = 1`, the
  superdiagonal star condition holds vacuously for `allZeroPattern 1 1`, which is an lb-pattern
  whose sole consistent integer matrix is `0` with determinant `0`, showing why irreducibility
  requires admissibility (`P_{0,0} = *` when `n = 1`).
* `Papers.arxiv_2012_03013.errata_normal_form_block_size_counterexample`: at `(s, t) = (3, 1)`,
  an `(s, t)`-block has dimension `3 × 1` (`1 < 3`), so no `3 × 3` identity matrix can occur as a
  submatrix of any block, whereas normal form with `t × t` (`1 × 1`) top blocks is realized by
  `interleaveIdentity`.
* `Papers.arxiv_2012_03013.errata_prop3_conditional_sense_counterexample`: at `t = 1, k = 2,
  q = 2` over `ZMod 2`, out of the `64` `(2, 1)`-block lower-triangular matrices of block
  dimension `2`, `48` have full-rank trailing `2 × 1` submatrix, and `42` of those `48` have full
  rank `2`, giving conditional full-rank probability `42 / 48 = 7 / 8 ≥ 2 ^ (-2)` while the
  conditional rank-deficiency probability is `6 / 48 = 1 / 8 < 2 ^ (-2)`.
* `Papers.arxiv_2012_03013.errata_singleton_intermediate_bound_counterexample`: an explicit
  normal-form linear `(3, 1)`-tree code `C` of block length `n = 2` over `ZMod 2` has rate `1 / 3`
  and minimum relative distance `1`, exceeding the reversed intermediate bounds `(3 - 1) / (3 -
  1 / 2) = 4 / 5` on `δ` and `1 + (1 - 1 / 3) / (3 * 2 - 1) = 17 / 15` on `r + δ` at `k = 2`.

## Source correspondence

Compiled source `matrices.tex` (`arXiv:2012.03013v1`):
* Section 4 (`L211`): normal-form identity/zero top-block dimensions (`s × s` written vs `t × t`
  at `L233, L246`).
* Section 4 (`L225-L231`): conditional event polarity in the random full-rank estimate (`L228`).
* Section 4 (`L248-L254`): intermediate fractional inequality direction in the Singleton-bound
  calculation.
* Section 5 (`L266, L292`): boundary cases `k = n` and `n = 1` in the reducibility/superdiagonal
  characterization of irreducible lb-patterns.

## Formalization Notes

Documents the five formalization notes summarized in `README.md#formalization-notes` via
machine-checked witnesses on canonical carriers.
-/

public section

namespace Papers.arxiv_2012_03013

open scoped Matrix

/-! ### 1. Boundary `k = n` in literal reducibility -/

/-- The `2 × 2` all-star pattern is a left-bottom pattern with `*` on its superdiagonal and is
irreducible when reducibility requires a proper cut `1 ≤ k < n`, yet it also satisfies the literal
`1 ≤ k ≤ n` reducibility predicate (`IsReducibleLiteral`) via the vacuous `k = 2` column range. -/
theorem errata_reducible_k_eq_n_counterexample :
    IsLBPattern (allStarPattern 2 2) ∧
      (∀ i : Fin (2 - 1), allStarPattern 2 2 ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ = true) ∧
      IsReducibleLiteral (allStarPattern 2 2) ∧
      IsIrreducible (allStarPattern 2 2) := by
  refine ⟨isLBPattern_allStarPattern 2 2, fun _ ↦ rfl, ?_, ?_⟩
  · rw [isReducibleLiteral_def]
    exact ⟨2, by omega, le_rfl, fun _ j ↦ absurd j.2 (by omega)⟩
  · exact (isIrreducible_iff_superdiag (isAdmissible_allStarPattern 2)).mpr fun _ ↦ rfl

/-! ### 2. Boundary `n = 1` in the superdiagonal irreducibility criterion -/

/-- The `1 × 1` all-zero pattern is a left-bottom pattern that vacuously satisfies the
superdiagonal star condition on `Fin (1 - 1)`, yet it is neither admissible nor irreducible, and
the `1 × 1` zero integer matrix is consistent with it while having determinant `0`. -/
theorem errata_n_eq_one_superdiag_vacuous_counterexample :
    IsLBPattern (allZeroPattern 1 1) ∧
      (∀ i : Fin (1 - 1), allZeroPattern 1 1 ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ = true) ∧
      ¬ IsAdmissible (allZeroPattern 1 1) ∧
      ¬ IsIrreducible (allZeroPattern 1 1) ∧
      IsConsistentWith (0 : Matrix (Fin 1) (Fin 1) ℤ) (allZeroPattern 1 1) ∧
      (0 : Matrix (Fin 1) (Fin 1) ℤ).det = 0 := by
  refine ⟨isLBPattern_allZeroPattern 1 1, fun i ↦ absurd i.2 (by omega), ?_, ?_, ?_, ?_⟩
  · intro hAdm
    exact Bool.false_ne_true (hAdm.diag 0)
  · intro hIrr
    exact Bool.false_ne_true (((isIrreducible_def _).mp hIrr).1.diag 0)
  · exact (isConsistentWith_allZeroPattern_iff (0 : Matrix (Fin 1) (Fin 1) ℤ)).mpr rfl
  · simp

/-! ### 3. Top-block dimensions in normal form (`t × t` vs `s × s`) -/

/-- For `(s, t) = (3, 1)`, `1 < 3`, there is no column embedding `Fin 3 ↪ Fin 1`, and every
`3 × 1` block over `ZMod 2` has rank at most `1` and admits no `3 × 3` submatrix equal to the
`3 × 3` identity matrix; by contrast, normal form with `1 × 1` top identity/zero blocks is
realized on block length `2` by `interleaveIdentity 0`. -/
theorem errata_normal_form_block_size_counterexample :
    (1 : ℕ) < 3 ∧
      IsEmpty (Fin 3 ↪ Fin 1) ∧
      (∀ B : Matrix (Fin 3) (Fin 1) (ZMod 2), B.rank ≤ 1 ∧
        ∀ (r : Fin 3 → Fin 3) (c : Fin 3 → Fin 1),
          B.submatrix r c ≠ (1 : Matrix (Fin 3) (Fin 3) (ZMod 2))) ∧
      IsNormalFormBlockMatrix (by decide : 1 ≤ 3)
        (interleaveIdentity (0 : BlockMatrix 2 2 2 1 (ZMod 2))) ∧
      IsLinearTreeCode 2 3 1
        (blockColCode (interleaveIdentity (0 : BlockMatrix 2 2 2 1 (ZMod 2)))) := by
  have hZeroCons :
      IsBlockConsistentWith (0 : BlockMatrix 2 2 2 1 (ZMod 2)) (triangularPattern 2) := by
    rw [isBlockConsistentWith_def]
    intro _ _ _
    rfl
  refine ⟨by omega, ⟨fun f ↦ ?_⟩, fun B ↦ ⟨Matrix.rank_le_width B, fun r c hEq ↦ ?_⟩,
    isNormalFormBlockMatrix_normalFormExtend (by decide : 1 ≤ 3) hZeroCons,
    isLinearTreeCode_blockColCode_normalFormExtend (by decide : 1 ≤ 3) hZeroCons⟩
  · have h01 : (0 : Fin 3) = 1 := f.injective (Subsingleton.elim (f 0) (f 1))
    exact absurd (congrArg Fin.val h01) (by omega)
  · have hc : c 0 = c 1 := Subsingleton.elim (c 0) (c 1)
    have h00 := congrFun (congrFun hEq 0) 0
    have h01 := congrFun (congrFun hEq 0) 1
    simp only [Matrix.submatrix_apply, hc] at h00 h01
    have hOneZero : (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) 0 0 =
        (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) 0 1 := h00.symm.trans h01
    simp at hOneZero

/-! ### 4. Event polarity in the conditional full-rank probability bound -/

private lemma fin_two_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  revert i
  decide

private lemma zmod_two_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a
  decide

private lemma zmod_two_add_self (a : ZMod 2) : a + a = 0 := by revert a; decide

private lemma zmod_two_eq_of_add_eq_zero {a b : ZMod 2} (h : a + b = 0) : a = b := by
  revert a b h; decide

private def mkTriBlock2 (u v w : Fin 2 → ZMod 2) : BlockMatrix 2 2 2 1 (ZMod 2) :=
  Matrix.of fun i j ↦
    if i = 0 then
      if j = 0 then Matrix.of fun r _ ↦ u r else 0
    else
      if j = 0 then Matrix.of fun r _ ↦ v r else Matrix.of fun r _ ↦ w r

private lemma isBlockConsistentWith_mkTriBlock2 (u v w : Fin 2 → ZMod 2) :
    IsBlockConsistentWith (mkTriBlock2 u v w) (triangularPattern 2) := by
  rw [isBlockConsistentWith_def]
  intro i j hij
  rcases fin_two_cases i with rfl | rfl <;> rcases fin_two_cases j with rfl | rfl
  · simp at hij
  · rfl
  · simp at hij
  · simp at hij

private def triBlock2Equiv :
    {M : BlockMatrix 2 2 2 1 (ZMod 2) // IsBlockConsistentWith M (triangularPattern 2)} ≃
      (Fin 2 → ZMod 2) × (Fin 2 → ZMod 2) × (Fin 2 → ZMod 2) where
  toFun M := (fun r ↦ M.1 0 0 r 0, fun r ↦ M.1 1 0 r 0, fun r ↦ M.1 1 1 r 0)
  invFun p :=
    ⟨mkTriBlock2 p.1 p.2.1 p.2.2, isBlockConsistentWith_mkTriBlock2 p.1 p.2.1 p.2.2⟩
  left_inv M := by
    ext i j r c; rw [Subsingleton.elim c 0]
    rcases fin_two_cases i with rfl | rfl <;> rcases fin_two_cases j with rfl | rfl
    · simp [mkTriBlock2]
    · simp [mkTriBlock2, (isBlockConsistentWith_def M.1 _).mp M.2 0 1 rfl]
    · simp [mkTriBlock2]
    · simp [mkTriBlock2]
  right_inv := fun ⟨u, v, w⟩ ↦ by ext r <;> simp [mkTriBlock2]

private lemma principalBlock_flattenBlockMatrixFin_two (M : BlockMatrix 2 2 2 1 (ZMod 2)) :
    principalBlock (flattenBlockMatrixFin M) 2 2 1 1 (by decide) (by decide) = M 1 1 := by
  ext r c
  have hc : c = 0 := Subsingleton.elim c 0
  subst hc
  rcases fin_two_cases r with rfl | rfl
  · exact flattenBlockMatrixFin_apply M 1 0 1 0
  · exact flattenBlockMatrixFin_apply M 1 1 1 0

private lemma injective_mulVec_col_iff (w : Fin 2 → ZMod 2) :
    Function.Injective (Matrix.of fun r (_ : Fin 1) ↦ w r).mulVec ↔ w ≠ 0 := by
  constructor
  · intro hInj hw
    let x₀ : Fin 1 → ZMod 2 := fun _ ↦ 0
    let x₁ : Fin 1 → ZMod 2 := fun _ ↦ 1
    have hEq : (Matrix.of fun r (_ : Fin 1) ↦ w r) *ᵥ x₀ =
        (Matrix.of fun r (_ : Fin 1) ↦ w r) *ᵥ x₁ := by
      ext r
      simp [Matrix.mulVec, dotProduct, hw]
    have h01 : (0 : ZMod 2) = 1 := congrFun (hInj hEq) 0
    exact zero_ne_one h01
  · intro hw x y hxy
    have ⟨r, hr⟩ : ∃ r : Fin 2, w r ≠ 0 := by
      by_contra! hAll
      exact hw (funext hAll)
    have hrEq : w r * x 0 = w r * y 0 := by
      simpa [Matrix.mulVec, dotProduct] using congrFun hxy r
    ext c
    rw [Subsingleton.elim c 0]
    exact mul_left_cancel₀ hr hrEq

private lemma flattenBlockMatrix_mkTriBlock2_mulVec_zero (u v w : Fin 2 → ZMod 2)
    (x : Fin 2 × Fin 1 → ZMod 2) (r : Fin 2) :
    ((flattenBlockMatrix (mkTriBlock2 u v w)) *ᵥ x) (0, r) = u r * x (0, 0) := by
  simp only [Matrix.mulVec, dotProduct, flattenBlockMatrix_apply]
  rw [Fintype.sum_prod_type]
  simp [Fin.sum_univ_two, mkTriBlock2]

private lemma flattenBlockMatrix_mkTriBlock2_mulVec_one (u v w : Fin 2 → ZMod 2)
    (x : Fin 2 × Fin 1 → ZMod 2) (r : Fin 2) :
    ((flattenBlockMatrix (mkTriBlock2 u v w)) *ᵥ x) (1, r) =
      v r * x (0, 0) + w r * x (1, 0) := by
  simp only [Matrix.mulVec, dotProduct, flattenBlockMatrix_apply]
  rw [Fintype.sum_prod_type]
  simp [Fin.sum_univ_two, mkTriBlock2]

private lemma not_injective_mulVec_mkTriBlock2_iff {u v w : Fin 2 → ZMod 2} (hw : w ≠ 0) :
    ¬ Function.Injective (flattenBlockMatrix (mkTriBlock2 u v w)).mulVec ↔
      u = 0 ∧ (v = 0 ∨ v = w) := by
  constructor
  · intro hNotInj
    rw [Function.Injective] at hNotInj
    push Not at hNotInj
    obtain ⟨x, y, hxyEq, hxyNe⟩ := hNotInj
    let z : Fin 2 × Fin 1 → ZMod 2 := x - y
    have hzNe : z ≠ 0 := sub_ne_zero.mpr hxyNe
    have hzZero : (flattenBlockMatrix (mkTriBlock2 u v w)) *ᵥ z = 0 := by
      simp [z, Matrix.mulVec_sub, hxyEq]
    have h0 : ∀ r : Fin 2, u r * z (0, 0) = 0 := fun r ↦ by
      have h := congrFun hzZero (0, r)
      rwa [flattenBlockMatrix_mkTriBlock2_mulVec_zero] at h
    have h1 : ∀ r : Fin 2, v r * z (0, 0) + w r * z (1, 0) = 0 := fun r ↦ by
      have h := congrFun hzZero (1, r)
      rwa [flattenBlockMatrix_mkTriBlock2_mulVec_one] at h
    rcases zmod_two_cases (z (0, 0)) with hz0 | hz0 <;>
      rcases zmod_two_cases (z (1, 0)) with hz1 | hz1
    · exfalso
      apply hzNe
      ext ⟨i, c⟩
      rw [Subsingleton.elim c 0]
      rcases fin_two_cases i with rfl | rfl <;> simp [hz0, hz1]
    · exfalso
      apply hw
      ext r
      have hr := h1 r
      simpa [hz0, hz1] using hr
    · refine ⟨funext fun r ↦ by simpa [hz0] using h0 r, Or.inl (funext fun r ↦ ?_)⟩
      simpa [hz0, hz1] using h1 r
    · refine ⟨funext fun r ↦ by simpa [hz0] using h0 r, Or.inr (funext fun r ↦ ?_)⟩
      have hr : v r + w r = 0 := by simpa [hz0, hz1] using h1 r
      exact zmod_two_eq_of_add_eq_zero hr
  · rintro ⟨hu, hv | hv⟩ hInj
    · rw [hu, hv] at hInj
      let x : Fin 2 × Fin 1 → ZMod 2 := fun p ↦ if p.1 = 0 then 1 else 0
      have hxEq : (flattenBlockMatrix (mkTriBlock2 0 0 w)) *ᵥ x =
          (flattenBlockMatrix (mkTriBlock2 0 0 w)) *ᵥ 0 := by
        ext ⟨i, r⟩
        rcases fin_two_cases i with rfl | rfl
        · simp [flattenBlockMatrix_mkTriBlock2_mulVec_zero]
        · simp [flattenBlockMatrix_mkTriBlock2_mulVec_one, x]
      have h10 : (1 : ZMod 2) = 0 := congrFun (hInj hxEq) (0, 0)
      exact one_ne_zero h10
    · rw [hu, hv] at hInj
      let x : Fin 2 × Fin 1 → ZMod 2 := fun _ ↦ 1
      have hxEq : (flattenBlockMatrix (mkTriBlock2 0 w w)) *ᵥ x =
          (flattenBlockMatrix (mkTriBlock2 0 w w)) *ᵥ 0 := by
        ext ⟨i, r⟩
        rcases fin_two_cases i with rfl | rfl
        · simp [flattenBlockMatrix_mkTriBlock2_mulVec_zero]
        · simp [flattenBlockMatrix_mkTriBlock2_mulVec_one, x, zmod_two_add_self]
      have h10 : (1 : ZMod 2) = 0 := congrFun (hInj hxEq) (0, 0)
      exact one_ne_zero h10

private lemma natCard_consistent_and_eq (Q : BlockMatrix 2 2 2 1 (ZMod 2) → Prop) :
    Nat.card {M : BlockMatrix 2 2 2 1 (ZMod 2) //
      IsBlockConsistentWith M (triangularPattern 2) ∧ Q M} =
    Nat.card {p : (Fin 2 → ZMod 2) × (Fin 2 → ZMod 2) × (Fin 2 → ZMod 2) //
      Q (mkTriBlock2 p.1 p.2.1 p.2.2)} := by
  have hLeft (M : {M : BlockMatrix 2 2 2 1 (ZMod 2) //
      IsBlockConsistentWith M (triangularPattern 2) ∧ Q M}) :
      mkTriBlock2 (triBlock2Equiv ⟨M.1, M.2.1⟩).1
        (triBlock2Equiv ⟨M.1, M.2.1⟩).2.1 (triBlock2Equiv ⟨M.1, M.2.1⟩).2.2 = M.1 :=
    congrArg Subtype.val (triBlock2Equiv.symm_apply_apply ⟨M.1, M.2.1⟩)
  exact Nat.card_congr
    { toFun := fun M ↦ ⟨triBlock2Equiv ⟨M.1, M.2.1⟩, (hLeft M).symm ▸ M.2.2⟩
      invFun := fun p ↦ ⟨mkTriBlock2 p.1.1 p.1.2.1 p.1.2.2,
        isBlockConsistentWith_mkTriBlock2 p.1.1 p.1.2.1 p.1.2.2, p.2⟩
      left_inv := fun M ↦ Subtype.ext (hLeft M)
      right_inv := fun p ↦ Subtype.ext (triBlock2Equiv.apply_symm_apply p.1) }

private lemma injective_trailing_mkTriBlock2_iff (u v w : Fin 2 → ZMod 2)
    (hr : 2 + 2 ≤ 2 * 2) (hc : 1 + 1 ≤ 2 * 1) :
    Function.Injective
      (principalBlock (flattenBlockMatrixFin (mkTriBlock2 u v w)) 2 2 1 1 hr hc).mulVec ↔
      w ≠ 0 := by
  have hBlock : principalBlock (flattenBlockMatrixFin (mkTriBlock2 u v w)) 2 2 1 1 hr hc =
      (mkTriBlock2 u v w) 1 1 := principalBlock_flattenBlockMatrixFin_two (mkTriBlock2 u v w)
  rw [hBlock]
  have hM11 : (mkTriBlock2 u v w) 1 1 = Matrix.of fun r (_ : Fin 1) ↦ w r := by
    ext r c
    rw [Subsingleton.elim c 0]
    simp [mkTriBlock2]
  rw [hM11, injective_mulVec_col_iff]

/-- Over `ZMod 2` (`q = 2`) at `t = 1` and `k = 2`, there are `64` `(2, 1)`-block matrices
consistent with `triangularPattern 2`, of which `48` have full-rank trailing `2 × 1` block
`M[2..3 | 1..1]`; among those `48`, `42` have full rank `2` while `6` fail to have full rank, so
the conditional full-rank probability is `42 / 48 = 7 / 8 ≥ 2 ^ (-2)` whereas the conditional
rank-deficiency probability is `6 / 48 = 1 / 8 < 2 ^ (-2)`. -/
theorem errata_prop3_conditional_sense_counterexample :
    let nConsistent := Nat.card {M : BlockMatrix 2 2 2 1 (ZMod 2) //
      IsBlockConsistentWith M (triangularPattern 2)}
    let nTrailing := Nat.card {M : BlockMatrix 2 2 2 1 (ZMod 2) //
      IsBlockConsistentWith M (triangularPattern 2) ∧
        Function.Injective
          (principalBlock (flattenBlockMatrixFin M) 2 2 1 1 (by decide) (by decide)).mulVec}
    let nBoth := Nat.card {M : BlockMatrix 2 2 2 1 (ZMod 2) //
      IsBlockConsistentWith M (triangularPattern 2) ∧
        Function.Injective
          (principalBlock (flattenBlockMatrixFin M) 2 2 1 1 (by decide) (by decide)).mulVec ∧
        Function.Injective (flattenBlockMatrixFin M).mulVec}
    let nFail := Nat.card {M : BlockMatrix 2 2 2 1 (ZMod 2) //
      IsBlockConsistentWith M (triangularPattern 2) ∧
        Function.Injective
          (principalBlock (flattenBlockMatrixFin M) 2 2 1 1 (by decide) (by decide)).mulVec ∧
        ¬ Function.Injective (flattenBlockMatrixFin M).mulVec}
    nConsistent = 64 ∧
      nTrailing = 48 ∧
      nBoth = 42 ∧
      nFail = 6 ∧
      (nBoth : ℝ) / (nTrailing : ℝ) = 7 / 8 ∧
      (2 : ℝ) ^ (-(2 : ℤ)) ≤ (nBoth : ℝ) / (nTrailing : ℝ) ∧
      (nFail : ℝ) / (nTrailing : ℝ) < (2 : ℝ) ^ (-(2 : ℤ)) := by
  classical
  intro nConsistent nTrailing nBoth nFail
  have hConsCard : nConsistent = 64 := by
    dsimp only [nConsistent]
    rw [Nat.card_eq_fintype_card, Fintype.card_congr triBlock2Equiv]
    simp
  let wNonzero : Finset (Fin 2 → ZMod 2) := Finset.univ.erase 0
  have hwCard : wNonzero.card = 3 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp
  let trailTuples := Finset.univ.filter fun p :
      (Fin 2 → ZMod 2) × (Fin 2 → ZMod 2) × (Fin 2 → ZMod 2) ↦
    Function.Injective
      (principalBlock (flattenBlockMatrixFin (mkTriBlock2 p.1 p.2.1 p.2.2))
        2 2 1 1 (by decide) (by decide)).mulVec
  have hTrailTuplesCard : trailTuples.card = 48 := by
    have hEq : trailTuples = Finset.univ ×ˢ (Finset.univ ×ˢ wNonzero) := by
      ext ⟨u, v, w⟩
      simp only [trailTuples, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [injective_trailing_mkTriBlock2_iff]
      simp [wNonzero]
    rw [hEq, Finset.card_product, Finset.card_product, hwCard]
    simp
  have hTrailCard : nTrailing = 48 := by
    dsimp only [nTrailing]
    rw [natCard_consistent_and_eq, Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact hTrailTuplesCard
  let failFilter := trailTuples.filter fun p ↦
    ¬ Function.Injective (flattenBlockMatrixFin (mkTriBlock2 p.1 p.2.1 p.2.2)).mulVec
  have hFailFilterCard : failFilter.card = 6 := by
    let failTuples : Finset ((Fin 2 → ZMod 2) × (Fin 2 → ZMod 2) × (Fin 2 → ZMod 2)) :=
      wNonzero.biUnion fun w ↦ {(0, 0, w), (0, w, w)}
    have hEq : failFilter = failTuples := by
      ext ⟨u, v, w⟩
      simp only [failFilter, trailTuples, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [injective_trailing_mkTriBlock2_iff, injective_mulVec_flattenBlockMatrixFin_iff]
      simp only [failTuples, Finset.mem_biUnion, wNonzero, Finset.mem_erase, Finset.mem_univ,
        and_true, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro h
        rcases (not_injective_mulVec_mkTriBlock2_iff h.1).mp h.2 with ⟨hu, hv | hv⟩
        · exact ⟨w, h.1, Or.inl (Prod.ext hu (Prod.ext hv rfl))⟩
        · exact ⟨w, h.1, Or.inr (Prod.ext hu (Prod.ext hv rfl))⟩
      · rintro ⟨w', hw', h | h⟩ <;> rcases Prod.mk.inj h with ⟨rfl, h2⟩ <;>
          rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
        · exact ⟨hw', (not_injective_mulVec_mkTriBlock2_iff hw').mpr ⟨rfl, Or.inl rfl⟩⟩
        · exact ⟨hw', (not_injective_mulVec_mkTriBlock2_iff hw').mpr ⟨rfl, Or.inr rfl⟩⟩
    rw [hEq, Finset.card_biUnion]
    · have hPair : ∀ w ∈ wNonzero, ({(0, (0 : Fin 2 → ZMod 2), w), (0, w, w)} :
          Finset ((Fin 2 → ZMod 2) × (Fin 2 → ZMod 2) × (Fin 2 → ZMod 2))).card = 2 :=
        fun w hw ↦ Finset.card_pair fun h ↦
          (Finset.mem_erase.mp hw).1 (Prod.mk.inj (Prod.mk.inj h).2).1.symm
      rw [Finset.sum_congr rfl hPair, Finset.sum_const, hwCard]
      rfl
    · intro w₁ _ w₂ _ hwNe
      refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ hwNe ?_
      have h₁ : p.2.2 = w₁ := by
        rcases Finset.mem_insert.mp hp₁ with rfl | h
        · rfl
        · rw [Finset.mem_singleton.mp h]
      have h₂ : p.2.2 = w₂ := by
        rcases Finset.mem_insert.mp hp₂ with rfl | h
        · rfl
        · rw [Finset.mem_singleton.mp h]
      exact h₁.symm.trans h₂
  have hFailCard : nFail = 6 := by
    dsimp only [nFail]
    rw [natCard_consistent_and_eq, Nat.card_eq_fintype_card, Fintype.card_subtype,
      ← hFailFilterCard]
    congr 1
    ext p
    simp [failFilter, trailTuples]
  have hBothCard : nBoth = 42 := by
    dsimp only [nBoth]
    rw [natCard_consistent_and_eq, Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hPart := Finset.card_filter_add_card_filter_not (s := trailTuples)
      (fun p ↦ Function.Injective (flattenBlockMatrixFin (mkTriBlock2 p.1 p.2.1 p.2.2)).mulVec)
    have hEq : (Finset.univ.filter fun p :
        (Fin 2 → ZMod 2) × (Fin 2 → ZMod 2) × (Fin 2 → ZMod 2) ↦
        Function.Injective
          (principalBlock (flattenBlockMatrixFin (mkTriBlock2 p.1 p.2.1 p.2.2))
            2 2 1 1 (by decide) (by decide)).mulVec ∧
          Function.Injective (flattenBlockMatrixFin (mkTriBlock2 p.1 p.2.1 p.2.2)).mulVec) =
        trailTuples.filter fun p ↦
          Function.Injective (flattenBlockMatrixFin (mkTriBlock2 p.1 p.2.1 p.2.2)).mulVec := by
      ext p
      simp [trailTuples]
    rw [hEq]
    change _ + failFilter.card = trailTuples.card at hPart
    omega
  refine ⟨hConsCard, hTrailCard, hBothCard, hFailCard, ?_, ?_, ?_⟩ <;> rw [hTrailCard]
  · rw [hBothCard]; norm_num
  · rw [hBothCard]; norm_num
  · rw [hFailCard]; norm_num

/-! ### 5. Reversed intermediate inequality in the Singleton-bound proof -/

private def singletonCounterexampleBase : BlockMatrix 2 2 2 1 (ZMod 2) :=
  Matrix.of fun i j ↦
    if i = 1 ∧ j = 0 then
      Matrix.of fun r _ ↦ if r = 0 then 1 else 0
    else
      0

private lemma isBlockConsistentWith_singletonCounterexampleBase :
    IsBlockConsistentWith singletonCounterexampleBase (triangularPattern 2) := by
  rw [isBlockConsistentWith_def]
  intro i j hij
  rcases fin_two_cases i with rfl | rfl <;> rcases fin_two_cases j with rfl | rfl
  · simp at hij
  · rfl
  · simp at hij
  · simp at hij

private lemma interleaveIdentity_singletonCounterexampleBase_mulVec_00
    (x : Fin 2 × Fin 1 → ZMod 2) :
    ((flattenBlockMatrix (interleaveIdentity singletonCounterexampleBase)) *ᵥ x) (0, 0) =
      x (0, 0) := by
  simp only [Matrix.mulVec, dotProduct, flattenBlockMatrix_apply]
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, Fin.sum_univ_one, normalFormExtend_apply, Fin.val_zero,
    Nat.zero_lt_one, ↓reduceDIte]
  change 1 * x (0, 0) + 0 * x (1, 0) = x (0, 0)
  simp

private lemma interleaveIdentity_singletonCounterexampleBase_mulVec_10
    (x : Fin 2 × Fin 1 → ZMod 2) :
    ((flattenBlockMatrix (interleaveIdentity singletonCounterexampleBase)) *ᵥ x) (1, 0) =
      x (1, 0) := by
  simp only [Matrix.mulVec, dotProduct, flattenBlockMatrix_apply]
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, Fin.sum_univ_one, normalFormExtend_apply, Fin.val_zero,
    Nat.zero_lt_one, ↓reduceDIte]
  change 0 * x (0, 0) + 1 * x (1, 0) = x (1, 0)
  simp

private lemma interleaveIdentity_singletonCounterexampleBase_mulVec_11
    (x : Fin 2 × Fin 1 → ZMod 2) :
    ((flattenBlockMatrix (interleaveIdentity singletonCounterexampleBase)) *ᵥ x) (1, 1) =
      x (0, 0) := by
  simp only [Matrix.mulVec, dotProduct, flattenBlockMatrix_apply]
  rw [Fintype.sum_prod_type]
  simp [Fin.sum_univ_two, singletonCounterexampleBase]

private lemma exists_block_one_ne_zero_of_mem_counterexampleCode
    {y : Fin 2 × Fin 3 → ZMod 2}
    (hyC : y ∈ blockColCode (interleaveIdentity singletonCounterexampleBase)) (hyNe : y ≠ 0) :
    ∃ r : Fin 3, y (1, r) ≠ 0 := by
  obtain ⟨x, rfl⟩ := mem_blockColCode_iff.mp hyC
  by_contra! hZero
  apply hyNe
  have hx0 : x (0, 0) = 0 := by
    have h := hZero 1
    rwa [interleaveIdentity_singletonCounterexampleBase_mulVec_11] at h
  have hx1 : x (1, 0) = 0 := by
    have h := hZero 0
    rwa [interleaveIdentity_singletonCounterexampleBase_mulVec_10] at h
  have hxZero : x = 0 := by
    ext ⟨i, c⟩
    rw [Subsingleton.elim c 0]
    rcases fin_two_cases i with rfl | rfl <;> simp [hx0, hx1]
  rw [hxZero, Matrix.mulVec_zero]

private lemma blockRelWeight_eq_one_of_mem_counterexampleCode
    {y : Fin 2 × Fin 3 → ZMod 2}
    (hyC : y ∈ blockColCode (interleaveIdentity singletonCounterexampleBase)) (hyNe : y ≠ 0) :
    blockRelWeight y = 1 := by
  refine le_antisymm (blockRelWeight_le_one y) ((le_blockRelWeight_iff hyNe).mpr fun l hl ↦ ?_)
  let j₀ : Fin 2 := blockFirstNonzero y hyNe
  have hj₀Lt : j₀.1 < 2 := j₀.isLt
  rcases Nat.eq_zero_or_pos l with rfl | hlPos
  · have hPos : 1 ≤ windowNonzeroBlocks y j₀.1 0 :=
      pos_windowNonzeroBlocks_of_blockFirstNonzero y hyNe 0
    simpa using (Nat.cast_le (α := ℝ).mpr hPos)
  · have hj₀0 : j₀.1 = 0 := by omega
    have hl1 : l = 1 := by omega
    have hj₀Eq : blockFirstNonzero y hyNe = 0 := Fin.ext hj₀0
    rw [hj₀0, hl1]
    have hWin2 : windowNonzeroBlocks y 0 1 = 2 := by
      rw [windowNonzeroBlocks_eq_card_filter]
      have hFilterUniv : (@Finset.filter (Fin 2)
          (fun i ↦ 0 ≤ i.1 ∧ i.1 ≤ 0 + 1 ∧ ∃ r : Fin 3, y (i, r) ≠ 0)
          (Classical.decPred _) Finset.univ) = Finset.univ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        rcases fin_two_cases i with rfl | rfl
        · refine ⟨by decide, by decide, ?_⟩
          have hFirst := blockFirstNonzero_exists_apply_ne_zero y hyNe
          rwa [hj₀Eq] at hFirst
        · exact ⟨by decide, by decide,
            exists_block_one_ne_zero_of_mem_counterexampleCode hyC hyNe⟩
      rw [hFilterUniv]
      simp
    rw [hWin2]
    norm_num

/-- There exists a `(2, 1)`-block lower-triangular matrix `M` of block dimension `2` over `ZMod 2`
whose normal-form extension `interleaveIdentity M` generates a linear `(3, 1)`-tree code `C` of
block length `2` having rate `1 / 3` and minimum relative distance `1`, exceeding both `(3 - 1) /
(3 - 1 / 2) = 4 / 5` and `1 + (1 - 1 / 3) / (3 * 2 - 1) = 17 / 15` (the `s = 3, t = 1, n = 2,
k = 2` specializations of the intermediate fractional expressions). -/
theorem errata_singleton_intermediate_bound_counterexample :
    ∃ M : BlockMatrix 2 2 2 1 (ZMod 2),
      IsBlockConsistentWith M (triangularPattern 2) ∧
      IsNormalFormBlockMatrix (by decide : 1 ≤ 3) (interleaveIdentity M) ∧
      IsLinearTreeCode 2 3 1 (blockColCode (interleaveIdentity M)) ∧
      treeCodeRate (blockColCode (interleaveIdentity M)) = 1 / 3 ∧
      treeCodeMinRelDist (blockColCode (interleaveIdentity M)) = 1 ∧
      ((3 : ℝ) - 1) / ((3 : ℝ) - 1 / (2 : ℝ)) <
        treeCodeMinRelDist (blockColCode (interleaveIdentity M)) ∧
      1 + (1 - (1 : ℝ) / 3) / ((3 : ℝ) * 2 - 1) <
        treeCodeRate (blockColCode (interleaveIdentity M)) +
          treeCodeMinRelDist (blockColCode (interleaveIdentity M)) := by
  let M := singletonCounterexampleBase
  let C := blockColCode (interleaveIdentity M)
  have hCons : IsBlockConsistentWith M (triangularPattern 2) :=
    isBlockConsistentWith_singletonCounterexampleBase
  have hNorm : IsNormalFormBlockMatrix (by decide : 1 ≤ 3) (interleaveIdentity M) :=
    isNormalFormBlockMatrix_normalFormExtend (by decide : 1 ≤ 3) hCons
  have hTree : IsLinearTreeCode 2 3 1 C :=
    isLinearTreeCode_blockColCode_normalFormExtend (by decide : 1 ≤ 3) hCons
  have hRate : treeCodeRate C = 1 / 3 := by
    simpa using treeCodeRate_blockColCode_normalFormExtend
      (by decide : 1 ≤ 2) (by decide : 1 ≤ 3) hCons
  have hCNeBot : C ≠ ⊥ := by
    intro hBot
    let x₁ : Fin 2 × Fin 1 → ZMod 2 := fun _ ↦ 1
    let y₁ := (flattenBlockMatrix (interleaveIdentity M)) *ᵥ x₁
    have hy₁C : y₁ ∈ C := mem_blockColCode_iff.mpr ⟨x₁, rfl⟩
    rw [hBot, Submodule.mem_bot] at hy₁C
    have hy₁00 : y₁ (0, 0) = 1 :=
      interleaveIdentity_singletonCounterexampleBase_mulVec_00 x₁
    rw [hy₁C] at hy₁00
    exact zero_ne_one hy₁00
  have hDist : treeCodeMinRelDist C = 1 :=
    le_antisymm (treeCodeMinRelDist_le_one C)
      ((le_treeCodeMinRelDist_iff hCNeBot).mpr fun y hyC hyNe ↦
        (blockRelWeight_eq_one_of_mem_counterexampleCode hyC hyNe).ge)
  refine ⟨M, hCons, hNorm, hTree, hRate, hDist, ?_, ?_⟩
  · rw [hDist]
    norm_num
  · rw [hRate, hDist]
    norm_num

end Papers.arxiv_2012_03013
