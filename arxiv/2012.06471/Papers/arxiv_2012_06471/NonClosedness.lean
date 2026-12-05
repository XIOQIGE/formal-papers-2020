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

public import Papers.arxiv_2012_06471.Filtration

import Mathlib.NumberTheory.Real.Irrational

/-!
# Non-Closedness of $\mathcal{CPSD}^n$ and Unboundedness of `cpsdRank` for $n \ge 10$

This module formalizes the non-closedness of $\mathcal{CPSD}^n$ and the resulting unboundedness
corollary for `cpsdRank` in Section 2 (*Notations and preliminaries*, lines 237, 294–298) of Paria
Abbasi, Andreas Klingler, and Tim Netzer, *Approximate Completely Positive Semidefinite Rank*
(`arXiv:2012.06471`, `main.tex`), proved unconditionally under
standard Lean axioms:

1. **Sturmian 5-projection rational-scalar sums**: `exists_five_symmProj_sum_eq_smul_one`
   constructs, for every `1 ≤ r ≤ m`, five real symmetric orthogonal projections in
   `Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ` summing to `(2 + r / (2 * m + 1)) • 1`.
2. **Non-closedness of $\mathcal{CPSD}^n$ for $n \ge 10$**: approximating the irrational scalar
   $2 + \sqrt{2} / 4$ produces a limit point in the closure of `cpsdCone (Fin n)` outside
   `cpsdCone (Fin n)`, yielding `not_isClosed_cpsdCone_of_ten_le` and
   `not_isClosed_isCompletelyPosSemidef_of_ten_le`.
3. **Unboundedness of `cpsdRank` for $n \ge 10$**: combining non-closedness with closedness of
   `cpsdLeSet (Fin n) r` proves `not_bddAbove_cpsdRank_of_ten_le` and
   `forall_exists_cpsdRank_gt_of_ten_le`.

## Main declarations

- `Papers.arxiv_2012_06471.exists_five_symmProj_sum_eq_smul_one`.
- `Papers.arxiv_2012_06471.not_isClosed_cpsdCone_of_ten_le`,
  `Papers.arxiv_2012_06471.not_isClosed_isCompletelyPosSemidef_of_ten_le`.
- `Papers.arxiv_2012_06471.not_bddAbove_cpsdRank_of_ten_le`,
  `Papers.arxiv_2012_06471.forall_exists_cpsdRank_gt_of_ten_le`.

## Source correspondence

`main.tex`, Section 2 (`\label{Sec:Not}`, lines 237, 294–298):
- Non-closedness of $\mathcal{CPSD}^n$ for $n \ge 10$ (lines 237, 297–298):
  `exists_five_symmProj_sum_eq_smul_one`, `not_isClosed_cpsdCone_of_ten_le`,
  `not_isClosed_isCompletelyPosSemidef_of_ten_le`.
- Corollary on unboundedness of `cpsd-rank` for $n \ge 10$ (lines 294–298):
  `not_bddAbove_cpsdRank_of_ten_le`, `forall_exists_cpsdRank_gt_of_ten_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2012_06471

open Matrix Matrix.SymmFrobenius

/-! ### 1. Sturmian 5-projection construction with rational scalar sum -/

section SturmianProjections

private lemma posSemidef_of_isSymm_of_mul_self_eq {α : Type*} [Fintype α] {Q : Matrix α α ℝ}
    (hQ : Q.IsSymm) (hIdem : Q * Q = Q) : Q.PosSemidef := by
  have hfac : Q = Qᴴ * Q := by rw [conjTranspose_eq_transpose_of_trivial, hQ.eq, hIdem]
  exact hfac ▸ posSemidef_conjTranspose_mul_self Q

private lemma isSymm_and_idem_one_sub {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ}
    (hSymm : Q.IsSymm) (hIdem : Q * Q = Q) :
    (1 - Q).IsSymm ∧ (1 - Q) * (1 - Q) = 1 - Q := by
  refine ⟨Matrix.isSymm_one.sub hSymm, ?_⟩
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hIdem]
  abel

private def rankOneProj2 (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.vecMulVec ![a, b] ![a, b]

private lemma isSymm_rankOneProj2 (a b : ℝ) : (rankOneProj2 a b).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rankOneProj2, Matrix.transpose_apply, Matrix.vecMulVec_apply, mul_comm]

private lemma mul_self_rankOneProj2 {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    rankOneProj2 a b * rankOneProj2 a b = rankOneProj2 a b := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [rankOneProj2, Matrix.mul_apply, Matrix.vecMulVec_apply, Fin.sum_univ_two,
      Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  · linear_combination a ^ 2 * hab
  · linear_combination a * b * hab
  · linear_combination a * b * hab
  · linear_combination b ^ 2 * hab

private noncomputable def projPlus (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  rankOneProj2 √((1 - t) / 2) √((1 + t) / 2)

private noncomputable def projMinus (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  rankOneProj2 √((1 - t) / 2) (-√((1 + t) / 2))

private lemma sq_sqrt_pair_sum {t : ℝ} (ht₁ : -1 ≤ t) (ht₂ : t ≤ 1) :
    √((1 - t) / 2) ^ 2 + √((1 + t) / 2) ^ 2 = 1 := by
  rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]; ring

private lemma isSymm_projPlus (t : ℝ) : (projPlus t).IsSymm := isSymm_rankOneProj2 _ _
private lemma isSymm_projMinus (t : ℝ) : (projMinus t).IsSymm := isSymm_rankOneProj2 _ _
private lemma mul_self_projPlus {t : ℝ} (ht₁ : -1 ≤ t) (ht₂ : t ≤ 1) :
    projPlus t * projPlus t = projPlus t := mul_self_rankOneProj2 (sq_sqrt_pair_sum ht₁ ht₂)
private lemma mul_self_projMinus {t : ℝ} (ht₁ : -1 ≤ t) (ht₂ : t ≤ 1) :
    projMinus t * projMinus t = projMinus t :=
  mul_self_rankOneProj2 (by rw [neg_sq]; exact sq_sqrt_pair_sum ht₁ ht₂)

private lemma projPlus_add_projMinus {t : ℝ} (ht₁ : -1 ≤ t) (ht₂ : t ≤ 1) :
    projPlus t + projMinus t = Matrix.diagonal ![1 - t, 1 + t] := by
  have ha : √((1 - t) / 2) * √((1 - t) / 2) = (1 - t) / 2 := Real.mul_self_sqrt (by linarith)
  have hb : √((1 + t) / 2) * √((1 + t) / 2) = (1 + t) / 2 := Real.mul_self_sqrt (by linarith)
  ext i j
  fin_cases i <;> fin_cases j
  · simp only [projPlus, projMinus, rankOneProj2, Matrix.add_apply, Matrix.vecMulVec_apply,
      Matrix.diagonal_apply, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, ↓reduceIte]
    linarith [ha]
  · simp [projPlus, projMinus, rankOneProj2]
  · simp [projPlus, projMinus, rankOneProj2]
  · simp only [projPlus, projMinus, rankOneProj2, Matrix.add_apply, Matrix.vecMulVec_apply,
      Matrix.diagonal_apply, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
      ↓reduceIte, neg_mul, mul_neg, neg_neg]
    linarith [hb]

private def blockDiag2 {m : ℕ} (M : Fin m → Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin m × Fin 2) (Fin m × Fin 2) ℝ :=
  Matrix.of fun p q ↦ if p.1 = q.1 then M p.1 p.2 q.2 else 0

private lemma isSymm_blockDiag2 {m : ℕ} {M : Fin m → Matrix (Fin 2) (Fin 2) ℝ}
    (hM : ∀ j, (M j).IsSymm) : (blockDiag2 M).IsSymm := by
  ext p q
  simp only [blockDiag2, Matrix.transpose_apply, Matrix.of_apply]
  by_cases hpq : p.1 = q.1
  · simp only [hpq, ↓reduceIte]
    exact (hM q.1).apply p.2 q.2
  · simp [hpq, Ne.symm hpq]

private lemma mul_self_blockDiag2 {m : ℕ} {M : Fin m → Matrix (Fin 2) (Fin 2) ℝ}
    (hM : ∀ j, M j * M j = M j) : blockDiag2 M * blockDiag2 M = blockDiag2 M := by
  ext p q
  simp only [blockDiag2, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type]
  by_cases hpq : p.1 = q.1
  · simp only [hpq, ↓reduceIte]
    rw [Finset.sum_eq_single q.1]
    · simp only [↓reduceIte]
      exact congrFun (congrFun (hM q.1) p.2) q.2
    · intro k _ hkq
      exact Finset.sum_eq_zero fun b _ ↦ by simp [Ne.symm hkq]
    · exact fun h ↦ False.elim (h (Finset.mem_univ q.1))
  · simp only [hpq, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
    by_cases hpk : p.1 = k
    · subst hpk; simp [hpq]
    · simp [hpk]

private lemma blockDiag2_add {m : ℕ} (M₁ M₂ : Fin m → Matrix (Fin 2) (Fin 2) ℝ) :
    blockDiag2 M₁ + blockDiag2 M₂ = blockDiag2 (fun j ↦ M₁ j + M₂ j) := by
  ext p q; simp only [blockDiag2, Matrix.add_apply, Matrix.of_apply]; split_ifs <;> simp

private lemma blockDiag2_diagonal {m : ℕ} (d : Fin m → Fin 2 → ℝ) :
    blockDiag2 (fun j ↦ Matrix.diagonal (d j)) = Matrix.diagonal (fun p ↦ d p.1 p.2) := by
  ext ⟨j₁, b₁⟩ ⟨j₂, b₂⟩
  simp only [blockDiag2, Matrix.of_apply, Matrix.diagonal_apply, Prod.mk.injEq]
  by_cases hj : j₁ = j₂ <;> simp [hj]

private def oddPairEquiv (m : ℕ) : Unit ⊕ (Fin m × Fin 2) ≃ Fin (2 * m + 1) where
  toFun
    | .inl () => ⟨0, by omega⟩
    | .inr (j, b) => ⟨2 * j.1 + 1 + b.1, by omega⟩
  invFun k :=
    if hk : k.1 = 0 then .inl ()
    else .inr (⟨(k.1 - 1) / 2, by omega⟩, ⟨(k.1 - 1) % 2, by omega⟩)
  left_inv
    | .inl () => by simp
    | .inr (⟨j, hj⟩, ⟨b, hb⟩) => by
        have hne : 2 * j + 1 + b ≠ 0 := by omega
        simp only [hne, ↓reduceDIte, Sum.inr.injEq, Prod.mk.injEq, Fin.mk.injEq]; omega
  right_inv := fun ⟨k, hk⟩ ↦ by
    by_cases hk0 : k = 0
    · subst hk0; simp
    · simp only [hk0, ↓reduceDIte, Fin.mk.injEq]; omega

private def evenPairEquiv (m : ℕ) : (Fin m × Fin 2) ⊕ Unit ≃ Fin (2 * m + 1) where
  toFun
    | .inl (j, b) => ⟨2 * j.1 + b.1, by omega⟩
    | .inr () => ⟨2 * m, by omega⟩
  invFun k :=
    if hk : k.1 < 2 * m then .inl (⟨k.1 / 2, by omega⟩, ⟨k.1 % 2, by omega⟩) else .inr ()
  left_inv
    | .inl (⟨j, hj⟩, ⟨b, hb⟩) => by
        have hlt : 2 * j + b < 2 * m := by omega
        simp only [hlt, ↓reduceDIte, Sum.inl.injEq, Prod.mk.injEq, Fin.mk.injEq]; omega
    | .inr () => by simp
  right_inv := fun ⟨k, hk⟩ ↦ by
    by_cases hlt : k < 2 * m
    · simp only [hlt, ↓reduceDIte, Fin.mk.injEq]; omega
    · have heq : k = 2 * m := by omega
      subst heq; simp

private lemma reindex_add_eq {α β : Type*} (e : α ≃ β) (M₁ M₂ : Matrix α α ℝ) :
    M₁.reindex e e + M₂.reindex e e = (M₁ + M₂).reindex e e := by
  ext i j; simp [Matrix.reindex_apply, Matrix.submatrix_apply]

private lemma reindex_diagonal_eq {α β : Type*} [DecidableEq α] [DecidableEq β] (e : α ≃ β)
    (d : α → ℝ) : (Matrix.diagonal d).reindex e e = Matrix.diagonal (d ∘ e.symm) := by
  ext i j; simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.diagonal_apply]

private lemma fromBlocks_diagonal_zero {α β : Type*} [DecidableEq α] [DecidableEq β]
    (d₁ : α → ℝ) (d₂ : β → ℝ) :
    Matrix.fromBlocks (Matrix.diagonal d₁) 0 0 (Matrix.diagonal d₂) =
      Matrix.diagonal (Sum.elim d₁ d₂) := by
  ext (i | i) (j | j) <;> simp [Matrix.diagonal_apply]

private lemma reindex_fromBlocks_symm_idem {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (e : (α ⊕ β) ≃ γ) {A : Matrix α α ℝ} {D : Matrix β β ℝ}
    (hAs : A.IsSymm) (hAi : A * A = A) (hDs : D.IsSymm) (hDi : D * D = D) :
    ((Matrix.fromBlocks A 0 0 D).reindex e e).IsSymm ∧
      (Matrix.fromBlocks A 0 0 D).reindex e e * (Matrix.fromBlocks A 0 0 D).reindex e e =
        (Matrix.fromBlocks A 0 0 D).reindex e e :=
  ⟨(by rw [Matrix.IsSymm, Matrix.fromBlocks_transpose]; simp [hAs.eq, hDs.eq] :
      (Matrix.fromBlocks A 0 0 D).IsSymm).submatrix e.symm,
    by rw [reindex_apply, submatrix_mul_equiv, Matrix.fromBlocks_multiply]; simp [hAi, hDi]⟩

private lemma exists_sturmian_sequences {m r : ℕ} (hr : 1 ≤ r) (hrm : r ≤ m) :
    let δ : ℝ := (r : ℝ) / ((2 * m + 1 : ℕ) : ℝ)
    ∃ (θ : ℕ → ℝ) (s : ℕ → ℕ),
      0 < δ ∧ δ < 1 / 2 ∧
      θ 0 = 0 ∧ θ m = δ ∧ (∀ j, 0 ≤ θ j ∧ θ j < 1) ∧
      (∀ j, s j = 0 ∨ s j = 1) ∧ ∀ j, θ (j + 1) - θ j = (s j : ℝ) - 2 * δ := by
  intro δ
  have hd_pos : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) := by positivity
  have hδ_pos : 0 < δ := div_pos (Nat.cast_pos.mpr (by omega)) hd_pos
  have h2δ_lt_one : 2 * δ < 1 := by
    dsimp only [δ]
    rw [← mul_div_assoc, div_lt_one hd_pos]
    have hr_le : (2 * r : ℝ) ≤ 2 * m := by exact_mod_cast Nat.mul_le_mul_left 2 hrm
    push_cast; linarith
  let C : ℕ → ℕ := fun j ↦ ⌈2 * (j : ℝ) * δ⌉₊
  have h2mδ_eq : 2 * (m : ℝ) * δ = (r : ℝ) - δ := by
    have hmul : ((2 * m + 1 : ℕ) : ℝ) * δ = (r : ℝ) := mul_div_cancel₀ (r : ℝ) hd_pos.ne'
    push_cast at hmul; linarith
  have hC_m : C m = r := by
    dsimp only [C]
    rw [Nat.ceil_eq_iff (by omega), Nat.cast_sub hr, Nat.cast_one, h2mδ_eq]
    exact ⟨by linarith, by linarith⟩
  let θ : ℕ → ℝ := fun j ↦ (C j : ℝ) - 2 * (j : ℝ) * δ
  let s : ℕ → ℕ := fun j ↦ C (j + 1) - C j
  have hC_mono : ∀ j, C j ≤ C (j + 1) := fun j ↦
    Nat.ceil_mono (by push_cast; nlinarith [hδ_pos])
  have hs_01 : ∀ j, s j = 0 ∨ s j = 1 := fun j ↦ by
    have hlt : (C (j + 1) : ℝ) < ((C j + 2 : ℕ) : ℝ) := by
      have h1 : (C (j + 1) : ℝ) < 2 * ((j + 1 : ℕ) : ℝ) * δ + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have h2 : 2 * (j : ℝ) * δ ≤ (C j : ℝ) := Nat.le_ceil _
      push_cast at h1 ⊢; linarith
    have hnat : C (j + 1) < C j + 2 := Nat.cast_lt.mp hlt
    have hm := hC_mono j
    dsimp only [s]; omega
  refine ⟨θ, s, hδ_pos, by linarith, by simp [θ, C], ?_, fun j ↦ ⟨?_, ?_⟩, hs_01, fun j ↦ ?_⟩
  · dsimp only [θ]; rw [hC_m, h2mδ_eq]; ring
  · exact sub_nonneg.mpr (Nat.le_ceil _)
  · linarith [Nat.ceil_lt_add_one (show 0 ≤ 2 * (j : ℝ) * δ by positivity)]
  · have hs_cast : (s j : ℝ) = (C (j + 1) : ℝ) - (C j : ℝ) := by
      dsimp only [s]; rw [Nat.cast_sub (hC_mono j)]
    dsimp only [θ]; rw [hs_cast]; push_cast; ring

/-- **Sturmian 5-projection sum**: for every `m r : ℕ` with `1 ≤ r` and `r ≤ m`, setting
`d := 2 * m + 1` and `γ := 2 + r / d`, there exist five real symmetric idempotent positive
semidefinite matrices `P : Fin 5 → Matrix (Fin d) (Fin d) ℝ` summing to `γ • 1`. -/
theorem exists_five_symmProj_sum_eq_smul_one {m r : ℕ} (hr : 1 ≤ r) (hrm : r ≤ m) :
    let d : ℕ := 2 * m + 1
    let γ : ℝ := 2 + (r : ℝ) / (d : ℝ)
    ∃ P : Fin 5 → Matrix (Fin d) (Fin d) ℝ,
      (∀ x, (P x).IsSymm) ∧ (∀ x, P x * P x = P x) ∧ (∀ x, (P x).PosSemidef) ∧
        ∑ x : Fin 5, P x = γ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  intro d γ
  let δ : ℝ := (r : ℝ) / (d : ℝ)
  obtain ⟨θ, s, hδ_pos, hδ_lt_half, hθ_zero, hθ_m, hθ_bounds, hs_zero_or_one, hθ_step⟩ :=
    exists_sturmian_sequences hr hrm
  have ht₁_bound : ∀ j : Fin m, -1 ≤ θ (j.1 + 1) ∧ θ (j.1 + 1) ≤ 1 := fun j ↦
    ⟨by linarith [(hθ_bounds (j.1 + 1)).1], (hθ_bounds (j.1 + 1)).2.le⟩
  have ht₂_bound : ∀ j : Fin m, -1 ≤ θ j.1 - δ ∧ θ j.1 - δ ≤ 1 := fun j ↦
    ⟨by linarith [(hθ_bounds j.1).1, hδ_lt_half], by linarith [(hθ_bounds j.1).2, hδ_pos]⟩
  let e₁ := oddPairEquiv m
  let e₂ := evenPairEquiv m
  let P₀ : Matrix (Fin d) (Fin d) ℝ :=
    (Matrix.fromBlocks 1 0 0 (blockDiag2 fun j : Fin m ↦ projPlus (θ (j.1 + 1)))).reindex e₁ e₁
  let P₁ : Matrix (Fin d) (Fin d) ℝ :=
    (Matrix.fromBlocks 0 0 0 (blockDiag2 fun j : Fin m ↦ projMinus (θ (j.1 + 1)))).reindex e₁ e₁
  let P₂ : Matrix (Fin d) (Fin d) ℝ :=
    (Matrix.fromBlocks (blockDiag2 fun j : Fin m ↦ projPlus (θ j.1 - δ)) 0 0 1).reindex e₂ e₂
  let P₃ : Matrix (Fin d) (Fin d) ℝ :=
    (Matrix.fromBlocks (blockDiag2 fun j : Fin m ↦ projMinus (θ j.1 - δ)) 0 0 0).reindex e₂ e₂
  let p₄ : Fin d → ℝ := fun k ↦ if k.1 % 2 = 1 then (s (k.1 / 2) : ℝ) else 0
  let P₄ : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal p₄
  let P : Fin 5 → Matrix (Fin d) (Fin d) ℝ := ![P₀, P₁, P₂, P₃, P₄]
  have hP0 := reindex_fromBlocks_symm_idem e₁ Matrix.isSymm_one (Matrix.one_mul 1)
    (isSymm_blockDiag2 fun _ ↦ isSymm_projPlus _)
    (mul_self_blockDiag2 fun j ↦ mul_self_projPlus (ht₁_bound j).1 (ht₁_bound j).2)
  have hP1 := reindex_fromBlocks_symm_idem e₁ Matrix.isSymm_zero (Matrix.zero_mul 0)
    (isSymm_blockDiag2 fun _ ↦ isSymm_projMinus _)
    (mul_self_blockDiag2 fun j ↦ mul_self_projMinus (ht₁_bound j).1 (ht₁_bound j).2)
  have hP2 := reindex_fromBlocks_symm_idem e₂
    (isSymm_blockDiag2 fun _ ↦ isSymm_projPlus _)
    (mul_self_blockDiag2 fun j ↦ mul_self_projPlus (ht₂_bound j).1 (ht₂_bound j).2)
    Matrix.isSymm_one (Matrix.one_mul 1)
  have hP3 := reindex_fromBlocks_symm_idem e₂
    (isSymm_blockDiag2 fun _ ↦ isSymm_projMinus _)
    (mul_self_blockDiag2 fun j ↦ mul_self_projMinus (ht₂_bound j).1 (ht₂_bound j).2)
    Matrix.isSymm_zero (Matrix.zero_mul 0)
  have hP4_idem : P₄ * P₄ = P₄ := by
    rw [Matrix.diagonal_mul_diagonal]; congr 1; ext k; dsimp only [p₄]
    split_ifs with hk
    · rcases hs_zero_or_one (k.1 / 2) with h0 | h1 <;> simp [*]
    · ring
  have hSymm : ∀ x : Fin 5, (P x).IsSymm := fun x ↦ by
    fin_cases x; exacts [hP0.1, hP1.1, hP2.1, hP3.1, Matrix.isSymm_diagonal p₄]
  have hIdem : ∀ x : Fin 5, P x * P x = P x := fun x ↦ by
    fin_cases x; exacts [hP0.2, hP1.2, hP2.2, hP3.2, hP4_idem]
  refine ⟨P, hSymm, hIdem, fun x ↦ posSemidef_of_isSymm_of_mul_self_eq (hSymm x) (hIdem x), ?_⟩
  have h1u : (1 : Matrix Unit Unit ℝ) = Matrix.diagonal (fun _ : Unit ↦ (1 : ℝ)) := by
    ext ⟨⟩ ⟨⟩; rfl
  have hP01 : P₀ + P₁ = Matrix.diagonal
      (Sum.elim (fun _ : Unit ↦ (1 : ℝ))
        (fun p : Fin m × Fin 2 ↦ ![1 - θ (p.1.1 + 1), 1 + θ (p.1.1 + 1)] p.2) ∘ e₁.symm) := by
    dsimp only [P₀, P₁]
    rw [reindex_add_eq, Matrix.fromBlocks_add, add_zero, add_zero, add_zero, blockDiag2_add,
      funext fun j : Fin m ↦ projPlus_add_projMinus (ht₁_bound j).1 (ht₁_bound j).2,
      blockDiag2_diagonal, h1u, fromBlocks_diagonal_zero, reindex_diagonal_eq]
  have hP23 : P₂ + P₃ = Matrix.diagonal
      (Sum.elim (fun p : Fin m × Fin 2 ↦ ![1 - (θ p.1.1 - δ), 1 + (θ p.1.1 - δ)] p.2)
        (fun _ : Unit ↦ (1 : ℝ)) ∘ e₂.symm) := by
    dsimp only [P₂, P₃]
    rw [reindex_add_eq, Matrix.fromBlocks_add, add_zero, add_zero, add_zero, blockDiag2_add,
      funext fun j : Fin m ↦ projPlus_add_projMinus (ht₂_bound j).1 (ht₂_bound j).2,
      blockDiag2_diagonal, h1u, fromBlocks_diagonal_zero, reindex_diagonal_eq]
  have hγ1 : γ • (1 : Matrix (Fin d) (Fin d) ℝ) = Matrix.diagonal (fun _ : Fin d ↦ γ) := by
    ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
  rw [Fin.sum_univ_five]
  change P₀ + P₁ + P₂ + P₃ + P₄ = γ • 1
  rw [add_assoc (P₀ + P₁) P₂ P₃, hP01, hP23, hγ1]
  change Matrix.diagonal _ + Matrix.diagonal _ + Matrix.diagonal p₄ = Matrix.diagonal _
  rw [Matrix.diagonal_add, Matrix.diagonal_add]
  congr 1; ext ⟨k, hk⟩
  simp only [Function.comp_apply]
  change _ + _ + p₄ ⟨k, hk⟩ = 2 + δ
  by_cases hpar : k % 2 = 0
  · let j : ℕ := k / 2
    have hkj : k = 2 * j := by omega
    have hv1 : Sum.elim (fun _ : Unit ↦ (1 : ℝ))
        (fun p : Fin m × Fin 2 ↦ ![1 - θ (p.1.1 + 1), 1 + θ (p.1.1 + 1)] p.2)
        (e₁.symm ⟨k, hk⟩) = 1 + θ j := by
      by_cases hj0 : j = 0
      · have hk0 : k = 0 := by omega
        subst hk0
        rw [hj0, hθ_zero]
        simp [e₁, oddPairEquiv]
      · have hpos : k ≠ 0 := by omega
        have hdiv : (k - 1) / 2 + 1 = j := by omega
        have hmod : (k - 1) % 2 = 1 := by omega
        simp [e₁, oddPairEquiv, hpos, hmod, hdiv]
    have hv2 : Sum.elim
        (fun p : Fin m × Fin 2 ↦ ![1 - (θ p.1.1 - δ), 1 + (θ p.1.1 - δ)] p.2)
        (fun _ : Unit ↦ (1 : ℝ)) (e₂.symm ⟨k, hk⟩) = 1 - (θ j - δ) := by
      by_cases hjlt : j < m
      · have hklt : k < 2 * m := by omega
        simp [e₂, evenPairEquiv, hklt, hpar, show k / 2 = j from rfl]
      · have hjeq : j = m := by omega
        have hkeq : ¬ k < 2 * m := by omega
        simp only [e₂, evenPairEquiv, Equiv.coe_fn_symm_mk, hkeq, ↓reduceDIte, Sum.elim_inr, hjeq,
          hθ_m]
        dsimp only [δ, d]
        ring
    rw [hv1, hv2, show p₄ ⟨k, hk⟩ = 0 by simp [p₄, hpar]]; ring
  · have hmod1 : k % 2 = 1 := by omega
    let j : ℕ := k / 2
    have hpos : k ≠ 0 := by omega
    have hklt : k < 2 * m := by omega
    have hdiv1 : (k - 1) / 2 = j := by omega
    have hmod0 : (k - 1) % 2 = 0 := by omega
    have hv1 : Sum.elim (fun _ : Unit ↦ (1 : ℝ))
        (fun p : Fin m × Fin 2 ↦ ![1 - θ (p.1.1 + 1), 1 + θ (p.1.1 + 1)] p.2)
        (e₁.symm ⟨k, hk⟩) = 1 - θ (j + 1) := by simp [e₁, oddPairEquiv, hpos, hmod0, hdiv1]
    have hv2 : Sum.elim
        (fun p : Fin m × Fin 2 ↦ ![1 - (θ p.1.1 - δ), 1 + (θ p.1.1 - δ)] p.2)
        (fun _ : Unit ↦ (1 : ℝ)) (e₂.symm ⟨k, hk⟩) = 1 + (θ j - δ) := by
      simp [e₂, evenPairEquiv, hklt, hmod1, show k / 2 = j from rfl]
    rw [hv1, hv2, show p₄ ⟨k, hk⟩ = (s j : ℝ) by simp [p₄, hmod1, j]]
    linarith [hθ_step j]

end SturmianProjections

/-! ### 2. Non-closedness of $\mathcal{CPSD}^n$ for $n \ge 10$ and rank unboundedness -/

section NonClosednessHelpers

private lemma continuous_sum_univ {ι X α : Type*} [Fintype ι] [TopologicalSpace X]
    [TopologicalSpace α] [AddCommMonoid α] [ContinuousAdd α] {f : ι → X → α}
    (hf : ∀ i, Continuous (f i)) : Continuous fun x ↦ ∑ i : ι, f i x := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert i s his ih =>
      simp_rw [Finset.sum_insert his]
      exact (hf i).add ih

private lemma trace_eq_finrank_range_of_idem {W : Type*} [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ W] {Q : Module.End ℝ W} (hQ : Q ∘ₗ Q = Q) :
    LinearMap.trace ℝ W Q = (Module.finrank ℝ (LinearMap.range Q) : ℝ) := by
  have hfac : (LinearMap.range Q).subtype ∘ₗ Q.rangeRestrict = Q :=
    LinearMap.subtype_comp_rangeRestrict Q
  have hid : Q.rangeRestrict ∘ₗ (LinearMap.range Q).subtype = LinearMap.id := by
    ext ⟨_, ⟨x, rfl⟩⟩; exact LinearMap.congr_fun hQ x
  conv_lhs => rw [← hfac]
  rw [LinearMap.trace_comp_comm', hid, LinearMap.trace_id]

private lemma irrational_two_add_sqrt_two_div_four : Irrational (2 + √2 / 4) := by
  rintro ⟨q, hq⟩
  refine irrational_sqrt_two ⟨4 * (q - 2), ?_⟩
  push_cast; linarith

private lemma exists_sturmian_param_seq :
    ∃ r : ℕ → ℕ, (∀ k, 1 ≤ r k ∧ r k ≤ k + 2) ∧
      Filter.Tendsto (fun k : ℕ ↦ 2 + (r k : ℝ) / ((2 * (k + 2) + 1 : ℕ) : ℝ))
        Filter.atTop (nhds (2 + √2 / 4)) := by
  let α : ℝ := √2 / 4
  have hsqrt_gt : (1 : ℝ) < √2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hsqrt_lt : √2 < 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hα_gt : 1 / 4 < α := by dsimp only [α]; linarith
  have hα_lt : α < 1 / 2 := by dsimp only [α]; linarith
  let d : ℕ → ℕ := fun k ↦ 2 * (k + 2) + 1
  let r : ℕ → ℕ := fun k ↦ ⌊α * (d k : ℝ)⌋₊
  refine ⟨r, fun k ↦ ⟨?_, ?_⟩, ?_⟩
  · have hd5 : (5 : ℝ) ≤ (d k : ℝ) := by exact_mod_cast (show 5 ≤ d k by dsimp [d]; omega)
    exact Nat.le_floor (by push_cast; nlinarith)
  · have hnn : 0 ≤ α * (d k : ℝ) := by positivity
    have hlt : α * (d k : ℝ) < ((k + 2) + 1 : ℕ) := by
      have hdk : (d k : ℝ) = 2 * ((k : ℝ) + 2) + 1 := by dsimp only [d]; push_cast; ring
      push_cast; nlinarith
    exact Nat.lt_succ_iff.mp ((Nat.floor_lt hnn).mpr hlt)
  · refine tendsto_const_nhds.add ?_
    have hlo : ∀ k : ℕ, α - 1 / ((k : ℝ) + 1) ≤ (r k : ℝ) / (d k : ℝ) := fun k ↦ by
      have hd_pos : (0 : ℝ) < (d k : ℝ) := by positivity
      have hk_le_d : (k : ℝ) + 1 ≤ (d k : ℝ) := by
        exact_mod_cast (show k + 1 ≤ d k by dsimp [d]; omega)
      have hfloor : α * (d k : ℝ) - 1 < (r k : ℝ) := Nat.sub_one_lt_floor _
      have hdiv1 : α - 1 / (d k : ℝ) ≤ (r k : ℝ) / (d k : ℝ) := by
        rw [sub_div' hd_pos.ne']; exact div_le_div_of_nonneg_right hfloor.le hd_pos.le
      linarith [one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (k : ℝ) + 1) hk_le_d]
    have hhi : ∀ k : ℕ, (r k : ℝ) / (d k : ℝ) ≤ α := fun k ↦
      (div_le_iff₀ (by positivity)).mpr (Nat.floor_le (by positivity))
    have hlim_lo : Filter.Tendsto (fun k : ℕ ↦ α - 1 / ((k : ℝ) + 1))
        Filter.atTop (nhds (α - 0)) :=
      tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
    rw [sub_zero] at hlim_lo
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlim_lo tendsto_const_nhds hlo hhi

private def idx10 {n : ℕ} (hn : 10 ≤ n) (x : Fin 5) (b : Fin 2) : Fin n :=
  ⟨2 * x.1 + b.1, by omega⟩

private def wSum0 {n : ℕ} (hn : 10 ≤ n) : Fin n → ℝ := fun i ↦
  (if i = idx10 hn 0 0 then 1 else 0) + (if i = idx10 hn 0 1 then 1 else 0)

private def wDiff {n : ℕ} (hn : 10 ≤ n) (x : Fin 5) : Fin n → ℝ := fun i ↦
  (if i = idx10 hn x 0 then 1 else 0) + (if i = idx10 hn x 1 then 1 else 0) - wSum0 hn i

private def wProj {n : ℕ} (hn : 10 ≤ n) (c : ℝ) : Fin n → ℝ := fun i ↦
  (∑ x : Fin 5, if i = idx10 hn x 0 then (1 : ℝ) else 0) - c * wSum0 hn i

private lemma sum_wSum0_smul {n : ℕ} (hn : 10 ≤ n) {V : Type*} [AddCommGroup V] [Module ℝ V]
    (F : Fin n → V) : ∑ i : Fin n, wSum0 hn i • F i = F (idx10 hn 0 0) + F (idx10 hn 0 1) := by
  simp [wSum0, add_smul, ite_smul, Finset.sum_add_distrib]

private lemma sum_wDiff_smul {n : ℕ} (hn : 10 ≤ n) (x : Fin 5) {V : Type*} [AddCommGroup V]
    [Module ℝ V] (F : Fin n → V) :
    ∑ i : Fin n, wDiff hn x i • F i =
      (F (idx10 hn x 0) + F (idx10 hn x 1)) - (F (idx10 hn 0 0) + F (idx10 hn 0 1)) := by
  simp [wDiff, sub_smul, add_smul, ite_smul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    sum_wSum0_smul]

private lemma sum_wProj_smul {n : ℕ} (hn : 10 ≤ n) (c : ℝ) {V : Type*} [AddCommGroup V]
    [Module ℝ V] (F : Fin n → V) :
    ∑ i : Fin n, wProj hn c i • F i =
      (∑ x : Fin 5, F (idx10 hn x 0)) - c • (F (idx10 hn 0 0) + F (idx10 hn 0 1)) := by
  simp only [wProj, sub_smul, Finset.sum_smul, ite_smul, one_smul, zero_smul,
    Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum, sum_wSum0_smul]
  congr 1; rw [Finset.sum_comm]; simp

private def matQuadForm {n : ℕ} (w : Fin n → ℝ) (N : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, w i * w j * N i j

private lemma matQuadForm_eq_trace_sq {n D : ℕ} (w : Fin n → ℝ)
    {N : Matrix (Fin n) (Fin n) ℝ} {C : Fin n → Matrix (Fin D) (Fin D) ℝ}
    (hN : ∀ i j, N i j = (C i * C j).trace) :
    matQuadForm w N = ((∑ i : Fin n, w i • C i) * (∑ j : Fin n, w j • C j)).trace := by
  rw [Finset.sum_mul, Matrix.trace_sum]
  simp only [matQuadForm, hN, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma continuous_matQuadForm_param {n : ℕ} {w : ℝ → Fin n → ℝ}
    (hw : ∀ i, Continuous fun c : ℝ ↦ w c i) :
    Continuous fun p : ℝ × SymmFrobenius (Fin n) ↦ matQuadForm (w p.1) p.2.toMatrix := by
  dsimp only [matQuadForm]
  refine continuous_sum_univ fun i ↦ continuous_sum_univ fun j ↦ ?_
  exact (((hw i).comp continuous_fst).mul ((hw j).comp continuous_fst)).mul
    ((SymmFrobenius.continuous_toMatrix_apply i j).comp continuous_snd)

private lemma continuous_matQuadForm_const {n : ℕ} (w : Fin n → ℝ) :
    Continuous fun Y : SymmFrobenius (Fin n) ↦ matQuadForm w Y.toMatrix :=
  (continuous_matQuadForm_param (w := fun _ ↦ w) (fun _ ↦ continuous_const)).comp
    (Continuous.prodMk_right (0 : ℝ))

private lemma not_isCompletelyPosSemidef_of_limit_identities {n : ℕ} (hn : 10 ≤ n)
    {M : Matrix (Fin n) (Fin n) ℝ} {γ_star : ℝ} (hIrr : Irrational γ_star)
    (hDiff0 : ∀ x : Fin 5, matQuadForm (wDiff hn x) M = 0)
    (hNorm1 : matQuadForm (wSum0 hn) M = 1)
    (hOrth0 : ∀ x : Fin 5, M (idx10 hn x 0) (idx10 hn x 1) = 0)
    (hProj0 : matQuadForm (wProj hn γ_star) M = 0) :
    ¬ IsCompletelyPosSemidef M := by
  intro hM
  obtain ⟨N, _, B, hB, hMtr⟩ := isCompletelyPosSemidef_iff.mp hM
  have hSymmB : ∀ i, (B i).IsSymm := fun i ↦ isHermitian_iff_isSymm.mp (hB i).isHermitian
  let S : Matrix (Fin N) (Fin N) ℝ := B (idx10 hn 0 0) + B (idx10 hn 0 1)
  have hS_psd : S.PosSemidef := (hB (idx10 hn 0 0)).add (hB (idx10 hn 0 1))
  have hS_symm : S.IsSymm := isHermitian_iff_isSymm.mp hS_psd.isHermitian
  have hS_norm : (S * S).trace = 1 := by
    have h := hNorm1; rw [matQuadForm_eq_trace_sq _ hMtr, sum_wSum0_smul] at h; exact h
  have hS_ne : S ≠ 0 := fun h0 ↦ by simp [h0] at hS_norm
  have hEq_zero_of_trace_sq : ∀ {L : Matrix (Fin N) (Fin N) ℝ},
      L.IsSymm → (L * L).trace = 0 → L = 0 := fun {L} hL htr0 ↦ by
    have hconj : Lᴴ * L = L * L := by rw [conjTranspose_eq_transpose_of_trivial, hL.eq]
    exact trace_conjTranspose_mul_self_eq_zero_iff.mp ((congrArg Matrix.trace hconj).trans htr0)
  have hPair_sum : ∀ x : Fin 5, B (idx10 hn x 0) + B (idx10 hn x 1) = S := fun x ↦ by
    have htr := hDiff0 x; rw [matQuadForm_eq_trace_sq _ hMtr, sum_wDiff_smul] at htr
    exact sub_eq_zero.mp (hEq_zero_of_trace_sq (((hSymmB _).add (hSymmB _)).sub hS_symm) htr)
  have hPair_mul : ∀ x : Fin 5, B (idx10 hn x 0) * B (idx10 hn x 1) = 0 ∧
      B (idx10 hn x 1) * B (idx10 hn x 0) = 0 := fun x ↦ by
    have h1 : B (idx10 hn x 0) * B (idx10 hn x 1) = 0 :=
      ((hB _).trace_mul_eq_zero_iff (hB _)).mp ((hMtr _ _).symm.trans (hOrth0 x))
    exact ⟨h1, ((hB _).mul_eq_zero_comm (hB _)).mp h1⟩
  have hFive_sum : ∑ x : Fin 5, B (idx10 hn x 0) = γ_star • S := by
    have htr := hProj0; rw [matQuadForm_eq_trace_sq _ hMtr, sum_wProj_smul] at htr
    have hsum_symm : (∑ x : Fin 5, B (idx10 hn x 0)).IsSymm := by
      ext p q; simp only [Matrix.transpose_apply, Matrix.sum_apply]
      exact Finset.sum_congr rfl fun x _ ↦ (hSymmB _).apply p q
    exact sub_eq_zero.mp (hEq_zero_of_trace_sq (hsum_symm.sub (hS_symm.smul γ_star)) htr)
  obtain ⟨v₀, lam, hlam_ne, hv₀_ne, hSv₀⟩ := hS_psd.isHermitian.exists_eigenvector_of_ne_zero hS_ne
  have hv₀_dot_pos : 0 < v₀ ⬝ᵥ v₀ := by
    obtain ⟨p₀, hp₀⟩ := Function.ne_iff.mp hv₀_ne
    exact Finset.sum_pos' (fun p _ ↦ mul_self_nonneg (v₀ p))
      ⟨p₀, Finset.mem_univ p₀, mul_self_pos.mpr hp₀⟩
  have hlam_pos : 0 < lam := by
    have hnn := hS_psd.dotProduct_mulVec_nonneg v₀
    rw [star_trivial, hSv₀, dotProduct_smul, smul_eq_mul] at hnn
    exact lt_of_le_of_ne (nonneg_of_mul_nonneg_left hnn hv₀_dot_pos) hlam_ne.symm
  let W : Submodule ℝ (Fin N → ℝ) := LinearMap.ker (S.toLin' - lam • LinearMap.id)
  have hmem_W : ∀ w : Fin N → ℝ, w ∈ W ↔ S *ᵥ w = lam • w := fun w ↦ by
    simp [W, LinearMap.mem_ker, sub_eq_zero]
  have hW_nontriv : Nontrivial W :=
    ⟨⟨⟨v₀, (hmem_W v₀).mpr hSv₀⟩, 0, fun h ↦ hv₀_ne (congrArg Subtype.val h)⟩⟩
  have hW_pos : 0 < Module.finrank ℝ W := Module.finrank_pos
  have hBx_mul_S : ∀ x : Fin 5, B (idx10 hn x 0) * S = B (idx10 hn x 0) * B (idx10 hn x 0) ∧
      S * B (idx10 hn x 0) = B (idx10 hn x 0) * B (idx10 hn x 0) := fun x ↦
    ⟨by rw [← hPair_sum x, Matrix.mul_add, (hPair_mul x).1, add_zero],
      by rw [← hPair_sum x, Matrix.add_mul, (hPair_mul x).2, add_zero]⟩
  have hBx_inv : ∀ x : Fin 5, ∀ w ∈ W, (B (idx10 hn x 0)).toLin' w ∈ W := fun x w hw ↦ by
    rw [hmem_W] at hw ⊢
    change S *ᵥ (B (idx10 hn x 0) *ᵥ w) = lam • (B (idx10 hn x 0) *ᵥ w)
    rw [Matrix.mulVec_mulVec, (hBx_mul_S x).2, ← (hBx_mul_S x).1, ← Matrix.mulVec_mulVec, hw,
      Matrix.mulVec_smul]
  let Q : Fin 5 → Module.End ℝ W :=
    fun x ↦ lam⁻¹ • (B (idx10 hn x 0)).toLin'.restrict (hBx_inv x)
  have hQ_idem : ∀ x : Fin 5, Q x ∘ₗ Q x = Q x := fun x ↦ by
    apply LinearMap.ext; rintro ⟨w, hw⟩; apply Subtype.ext
    simp only [Q, LinearMap.coe_comp, Function.comp_apply, LinearMap.smul_apply,
      LinearMap.restrict_apply, SetLike.val_smul, toLin'_apply]
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← (hBx_mul_S x).1, ← Matrix.mulVec_mulVec,
      (hmem_W w).mp hw, Matrix.mulVec_smul, smul_smul, smul_smul,
      inv_mul_cancel_right₀ hlam_pos.ne']
  have hQ_sum : ∑ x : Fin 5, Q x = γ_star • LinearMap.id := by
    apply LinearMap.ext; rintro ⟨w, hw⟩; apply Subtype.ext
    rw [Fin.sum_univ_five]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.restrict_apply,
      LinearMap.id_apply, Q, Submodule.coe_add, SetLike.val_smul, toLin'_apply]
    have hsum5 : B (idx10 hn 0 0) *ᵥ w + B (idx10 hn 1 0) *ᵥ w + B (idx10 hn 2 0) *ᵥ w +
        B (idx10 hn 3 0) *ᵥ w + B (idx10 hn 4 0) *ᵥ w = (∑ x : Fin 5, B (idx10 hn x 0)) *ᵥ w := by
      rw [Fin.sum_univ_five]; simp [Matrix.add_mulVec]
    rw [← smul_add, ← smul_add, ← smul_add, ← smul_add, hsum5, hFive_sum, Matrix.smul_mulVec,
      (hmem_W w).mp hw, smul_smul, smul_smul]
    have hsc : lam⁻¹ * γ_star * lam = γ_star := by
      rw [mul_comm lam⁻¹ γ_star, mul_assoc, inv_mul_cancel₀ hlam_pos.ne', mul_one]
    rw [hsc]
  have htr_eq := congrArg (LinearMap.trace ℝ W) hQ_sum
  rw [map_sum, map_smul, LinearMap.trace_id, smul_eq_mul] at htr_eq
  have htr_lhs : (∑ x : Fin 5, LinearMap.trace ℝ W (Q x)) =
      ∑ x : Fin 5, (Module.finrank ℝ (LinearMap.range (Q x)) : ℝ) :=
    Finset.sum_congr rfl fun x _ ↦ trace_eq_finrank_range_of_idem (hQ_idem x)
  rw [htr_lhs] at htr_eq
  have hW_ne : (Module.finrank ℝ W : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hW_pos.ne'
  refine hIrr ⟨((∑ x : Fin 5, Module.finrank ℝ (LinearMap.range (Q x)) : ℕ) : ℚ) /
    (Module.finrank ℝ W : ℚ), ?_⟩
  push_cast
  exact (div_eq_iff hW_ne).mpr htr_eq

private lemma symmIdemGram_mem_cpsdCone_and_closedBall {n D : ℕ} (hD : 1 ≤ D)
    {R : Fin n → Matrix (Fin D) (Fin D) ℝ} (hR : ∀ i, (R i).IsSymm ∧ R i * R i = R i) :
    let A : Fin n → Matrix (Fin D) (Fin D) ℝ := fun i ↦ (1 / √(D : ℝ)) • R i
    let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ (A i * A j).trace
    ∃ hMsymm : M.IsSymm,
      SymmFrobenius.ofIsSymm M hMsymm ∈
          (cpsdCone (Fin n) : Set (SymmFrobenius (Fin n))) ∧
        SymmFrobenius.ofIsSymm M hMsymm ∈ Metric.closedBall (0 : SymmFrobenius (Fin n)) n := by
  intro A M
  have hA_psd : ∀ i, (A i).PosSemidef := fun i ↦
    (posSemidef_of_isSymm_of_mul_self_eq (hR i).1 (hR i).2).smul (by positivity)
  have hM_cpsd : IsCompletelyPosSemidef M :=
    isCompletelyPosSemidef_iff.mpr ⟨D, hD, A, hA_psd, fun _ _ ↦ rfl⟩
  refine ⟨hM_cpsd.isSymm, by simpa using hM_cpsd, ?_⟩
  have hR_tr : ∀ i, (R i * R i).trace ≤ (D : ℝ) := fun i ↦ by
    rw [(hR i).2]
    have h1sub := isSymm_and_idem_one_sub (hR i).1 (hR i).2
    have h1sub_psd := posSemidef_of_isSymm_of_mul_self_eq h1sub.1 h1sub.2
    have hdiag_le : ∀ p : Fin D, R i p p ≤ 1 := fun p ↦ by
      classical
      have hnn := h1sub_psd.dotProduct_mulVec_nonneg (Pi.single p 1)
      have heval : star (Pi.single p (1 : ℝ)) ⬝ᵥ ((1 - R i) *ᵥ Pi.single p 1) = 1 - R i p p := by
        simp
      linarith
    exact (Finset.sum_le_sum fun p _ ↦ hdiag_le p).trans_eq (by simp)
  have hentry : ∀ i j : Fin n, M i j ∈ Set.Icc (0 : ℝ) 1 := fun i j ↦ by
    refine ⟨(hA_psd i).trace_mul_nonneg (hA_psd j), ?_⟩
    let Xi : SymmFrobenius (Fin D) := SymmFrobenius.ofIsSymm (A i) ((hR i).1.smul _)
    let Xj : SymmFrobenius (Fin D) := SymmFrobenius.ofIsSymm (A j) ((hR j).1.smul _)
    have hnorm_le : ∀ (q : Fin n) (Xq : SymmFrobenius (Fin D)),
        Xq.toMatrix = A q → ‖Xq‖ ≤ 1 := fun q Xq hXq ↦ by
      have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
      have hsq : ‖Xq‖ ^ 2 ≤ 1 := by
        rw [Xq.norm_sq_eq_trace_sq, hXq]
        dsimp only [A]
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul,
          one_div_mul_one_div, Real.mul_self_sqrt hD_pos.le, one_div_mul_eq_div]
        exact (div_le_one hD_pos).mpr (hR_tr q)
      nlinarith [norm_nonneg Xq]
    calc M i j = inner ℝ Xi Xj := by
          rw [SymmFrobenius.inner_eq_trace_mul, SymmFrobenius.toMatrix_ofIsSymm,
            SymmFrobenius.toMatrix_ofIsSymm]; rfl
      _ ≤ ‖Xi‖ * ‖Xj‖ := real_inner_le_norm Xi Xj
      _ ≤ 1 * 1 := mul_le_mul (hnorm_le i Xi rfl) (hnorm_le j Xj rfl) (norm_nonneg _) zero_le_one
      _ = 1 := mul_one 1
  rw [Metric.mem_closedBall, dist_zero_right]
  let X₀ := SymmFrobenius.ofIsSymm M hM_cpsd.isSymm
  have hsq : ‖X₀‖ ^ 2 ≤ (n : ℝ) ^ 2 := by
    rw [X₀.norm_sq_eq_sum_sq]
    calc ∑ i : Fin n, ∑ j : Fin n, (X₀.toMatrix i j) ^ 2
      _ ≤ ∑ _ : Fin n, ∑ _ : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦
          Finset.sum_le_sum fun j _ ↦ by
            have h := hentry i j
            simp only [X₀, SymmFrobenius.toMatrix_ofIsSymm]; nlinarith [h.1, h.2]
      _ = (n : ℝ) ^ 2 := by simp [sq]
  nlinarith [norm_nonneg X₀, Nat.cast_nonneg (α := ℝ) n]

private lemma exists_cpsd_limit_counterexample {n : ℕ} (hn : 10 ≤ n) :
    ∃ X : SymmFrobenius (Fin n),
      X ∈ closure (cpsdCone (Fin n) : Set (SymmFrobenius (Fin n))) ∧
        ¬ IsCompletelyPosSemidef X.toMatrix := by
  obtain ⟨r, hr_bounds, hγ_lim⟩ := exists_sturmian_param_seq
  let d : ℕ → ℕ := fun k ↦ 2 * (k + 2) + 1
  let γ : ℕ → ℝ := fun k ↦ 2 + (r k : ℝ) / (d k : ℝ)
  choose P hPsymm hPidem _ hPsum using fun k : ℕ ↦
    exists_five_symmProj_sum_eq_smul_one (hr_bounds k).1 (hr_bounds k).2
  let R : ∀ k : ℕ, Fin n → Matrix (Fin (d k)) (Fin (d k)) ℝ := fun k i ↦
    if hi : i.1 < 10 then
      if i.1 % 2 = 0 then P k ⟨i.1 / 2, by omega⟩ else 1 - P k ⟨i.1 / 2, by omega⟩
    else 0
  have hR_idx0 : ∀ (k : ℕ) (x : Fin 5), R k (idx10 hn x 0) = P k x := fun k ⟨x, hx⟩ ↦ by
    have hlt : 2 * x + 0 < 10 := by omega
    have hmod : (2 * x + 0) % 2 = 0 := by omega
    simp only [R, idx10, Fin.val_zero, hlt, ↓reduceDIte, hmod, ↓reduceIte]
    exact congrArg (P k) (by ext; dsimp only; omega)
  have hR_idx1 : ∀ (k : ℕ) (x : Fin 5), R k (idx10 hn x 1) = 1 - P k x := fun k ⟨x, hx⟩ ↦ by
    have hlt : 2 * x + 1 < 10 := by omega
    have hmod : ¬ (2 * x + 1) % 2 = 0 := by omega
    simp only [R, idx10, Fin.val_one, hlt, ↓reduceDIte, hmod, ↓reduceIte]
    exact congrArg (1 - P k ·) (by ext; dsimp only; omega)
  have hR_symm_idem : ∀ (k : ℕ) (i : Fin n),
      (R k i).IsSymm ∧ R k i * R k i = R k i := fun k i ↦ by
    dsimp only [R]; split_ifs with hi hpar
    · exact ⟨hPsymm k _, hPidem k _⟩
    · exact isSymm_and_idem_one_sub (hPsymm k _) (hPidem k _)
    · exact ⟨Matrix.isSymm_zero, by simp⟩
  let A : ∀ k : ℕ, Fin n → Matrix (Fin (d k)) (Fin (d k)) ℝ :=
    fun k i ↦ (1 / √(d k : ℝ)) • R k i
  let seqM : ℕ → Matrix (Fin n) (Fin n) ℝ := fun k ↦ Matrix.of fun i j ↦ (A k i * A k j).trace
  choose hseq_symm hseq_cone hseq_ball using fun k : ℕ ↦
    symmIdemGram_mem_cpsdCone_and_closedBall (show 1 ≤ d k by dsimp [d]; omega) (hR_symm_idem k)
  let seqX : ℕ → SymmFrobenius (Fin n) := fun k ↦ SymmFrobenius.ofIsSymm (seqM k) (hseq_symm k)
  have hseq_ball' : ∀ k, seqX k ∈ Metric.closedBall (0 : SymmFrobenius (Fin n)) n := hseq_ball
  have hγ_lim' : Filter.Tendsto γ Filter.atTop (nhds (2 + √2 / 4)) := hγ_lim
  obtain ⟨X, _, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_closedBall (0 : SymmFrobenius (Fin n)) n).tendsto_subseq hseq_ball'
  refine ⟨X, mem_closure_of_tendsto hφ_lim (Filter.Eventually.of_forall fun l ↦ hseq_cone (φ l)),
    ?_⟩
  have hPairA : ∀ (k : ℕ) (x : Fin 5), A k (idx10 hn x 0) + A k (idx10 hn x 1) =
      (1 / √(d k : ℝ)) • (1 : Matrix (Fin (d k)) (Fin (d k)) ℝ) := fun k x ↦ by
    simp only [A, ← smul_add, hR_idx0, hR_idx1, add_sub_cancel]
  have hDiff_k : ∀ (x : Fin 5) (k : ℕ), matQuadForm (wDiff hn x) (seqX k).toMatrix = 0 :=
    fun x k ↦ by
    rw [SymmFrobenius.toMatrix_ofIsSymm,
      matQuadForm_eq_trace_sq (wDiff hn x) (N := seqM k) (C := A k) (fun _ _ ↦ rfl),
      sum_wDiff_smul, hPairA, hPairA, sub_self, Matrix.mul_zero, Matrix.trace_zero]
  have hNorm_k : ∀ k : ℕ, matQuadForm (wSum0 hn) (seqX k).toMatrix = 1 := fun k ↦ by
    have hd_pos : (0 : ℝ) < (d k : ℝ) := by positivity
    rw [SymmFrobenius.toMatrix_ofIsSymm,
      matQuadForm_eq_trace_sq (wSum0 hn) (N := seqM k) (C := A k) (fun _ _ ↦ rfl),
      sum_wSum0_smul, hPairA, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul,
      Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, one_div_mul_one_div,
      Real.mul_self_sqrt hd_pos.le, one_div_mul_cancel hd_pos.ne']
  have hOrth_k : ∀ (x : Fin 5) (k : ℕ),
      (seqX k).toMatrix (idx10 hn x 0) (idx10 hn x 1) = 0 := fun x k ↦ by
    change (A k (idx10 hn x 0) * A k (idx10 hn x 1)).trace = 0
    simp only [A, hR_idx0, hR_idx1, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_sub,
      Matrix.mul_one, hPidem k x, sub_self, smul_zero, Matrix.trace_zero]
  have hProj_k : ∀ k : ℕ, matQuadForm (wProj hn (γ k)) (seqX k).toMatrix = 0 := fun k ↦ by
    rw [SymmFrobenius.toMatrix_ofIsSymm,
      matQuadForm_eq_trace_sq (wProj hn (γ k)) (N := seqM k) (C := A k) (fun _ _ ↦ rfl),
      sum_wProj_smul, hPairA]
    have h5 : ∑ x : Fin 5, A k (idx10 hn x 0) = (γ k) • (1 / √(d k : ℝ)) • 1 := by
      simp only [A, hR_idx0, ← Finset.smul_sum, hPsum k]; exact smul_comm _ _ 1
    rw [h5, sub_self, Matrix.mul_zero, Matrix.trace_zero]
  have hDiff_X : ∀ x : Fin 5, matQuadForm (wDiff hn x) X.toMatrix = 0 := fun x ↦
    tendsto_nhds_unique (((continuous_matQuadForm_const _).tendsto X).comp hφ_lim)
      (by simp [Function.comp_def, hDiff_k])
  have hNorm_X : matQuadForm (wSum0 hn) X.toMatrix = 1 :=
    tendsto_nhds_unique (((continuous_matQuadForm_const _).tendsto X).comp hφ_lim)
      (by simp [Function.comp_def, hNorm_k])
  have hOrth_X : ∀ x : Fin 5, X.toMatrix (idx10 hn x 0) (idx10 hn x 1) = 0 := fun x ↦
    tendsto_nhds_unique
      (((SymmFrobenius.continuous_toMatrix_apply (idx10 hn x 0) (idx10 hn x 1)).tendsto X).comp
        hφ_lim) (by simp [Function.comp_def, hOrth_k])
  have hProj_X : matQuadForm (wProj hn (2 + √2 / 4)) X.toMatrix = 0 := by
    have hcont := continuous_matQuadForm_param (w := wProj hn) fun _ ↦
      continuous_const.sub (continuous_id.mul continuous_const)
    have hpair_lim := (hγ_lim'.comp hφ_mono.tendsto_atTop).prodMk_nhds hφ_lim
    exact tendsto_nhds_unique ((hcont.tendsto (2 + √2 / 4, X)).comp hpair_lim)
      (by simp [Function.comp_def, hProj_k])
  exact not_isCompletelyPosSemidef_of_limit_identities hn irrational_two_add_sqrt_two_div_four
    hDiff_X hNorm_X hOrth_X hProj_X

end NonClosednessHelpers

section NonClosednessAndUnboundedness

/-- For every `n ≥ 10`, the completely positive semidefinite cone `cpsdCone (Fin n)` is not closed
in `Matrix.SymmFrobenius (Fin n)`. -/
theorem not_isClosed_cpsdCone_of_ten_le {n : ℕ} (hn : 10 ≤ n) :
    ¬ IsClosed (cpsdCone (Fin n) : Set (Matrix.SymmFrobenius (Fin n))) := by
  intro hClosed
  obtain ⟨X, hX_cl, hX_not⟩ := exists_cpsd_limit_counterexample hn
  rw [hClosed.closure_eq, SetLike.mem_coe, mem_cpsdCone_iff] at hX_cl
  exact hX_not hX_cl

/-- For every `n ≥ 10`, the set `{A : Matrix (Fin n) (Fin n) ℝ | IsCompletelyPosSemidef A}` of
completely positive semidefinite `n × n` real matrices is not closed in `Matrix (Fin n) (Fin n) ℝ`.
-/
theorem not_isClosed_isCompletelyPosSemidef_of_ten_le {n : ℕ} (hn : 10 ≤ n) :
    ¬ IsClosed {A : Matrix (Fin n) (Fin n) ℝ | IsCompletelyPosSemidef A} := by
  intro hClosed
  refine not_isClosed_cpsdCone_of_ten_le hn ?_
  have heq : (cpsdCone (Fin n) : Set (SymmFrobenius (Fin n))) =
      SymmFrobenius.toMatrix ⁻¹' {A : Matrix (Fin n) (Fin n) ℝ | IsCompletelyPosSemidef A} := by
    ext X; simp
  rw [heq]
  exact hClosed.preimage SymmFrobenius.continuous_toMatrix

/-- **Unboundedness of `cpsd-rank` for `n ≥ 10`**: for every `n ≥ 10`, the completely positive
semidefinite ranks of elements in `{A : Matrix (Fin n) (Fin n) ℝ | IsCompletelyPosSemidef A}` are
not bounded above. -/
theorem not_bddAbove_cpsdRank_of_ten_le {n : ℕ} (hn : 10 ≤ n) :
    ¬ BddAbove (cpsdRank '' {A : Matrix (Fin n) (Fin n) ℝ | IsCompletelyPosSemidef A}) := by
  rintro ⟨R₀, hR₀⟩
  let r : ℕ := max R₀ 1
  have hr : 1 ≤ r := le_max_right R₀ 1
  have heq : {A : Matrix (Fin n) (Fin n) ℝ | IsCompletelyPosSemidef A} = cpsdLeSet (Fin n) r := by
    ext A
    rw [mem_cpsdLeSet_iff_cpsdRank_le hr, Set.mem_ofPred_eq]
    exact ⟨fun hA ↦ ⟨hA, (hR₀ ⟨A, hA, rfl⟩).trans (le_max_left R₀ 1)⟩, fun h ↦ h.1⟩
  exact not_isClosed_isCompletelyPosSemidef_of_ten_le hn
    (heq ▸ isClosed_cpsdLeSet (Fin n) r)

/-- For every `n ≥ 10` and every bound `R : ℕ`, there exists an `n × n` completely positive
semidefinite real matrix `A` with `R < cpsdRank A`. -/
theorem forall_exists_cpsdRank_gt_of_ten_le {n : ℕ} (hn : 10 ≤ n) (R : ℕ) :
    ∃ A : Matrix (Fin n) (Fin n) ℝ, IsCompletelyPosSemidef A ∧ R < cpsdRank A := by
  by_contra! hle
  exact not_bddAbove_cpsdRank_of_ten_le hn ⟨R, by rintro _ ⟨A, hA, rfl⟩; exact hle A hA⟩

end NonClosednessAndUnboundedness

end Papers.arxiv_2012_06471
