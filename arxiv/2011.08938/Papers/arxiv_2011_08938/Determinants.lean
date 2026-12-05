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

import PaperLib.Combinatorics.SpectralGraph.JoinSpectrum
import PaperLib.LinearAlgebra.Matrix.SchurComplement

/-!
# Adjacency Determinants and Inverses of Bridge and Suspension Graphs (`arxiv-2011.08938`)

Formalization of Section 2 of Chris Florez, Jonathan Higgins, Kyle Huang, Thomas Michael Keller, and
Dawei Shen, *The Adjacency Spectra of Some Families of Minimally Connected Prime Graphs*
(`arXiv:2011.08938`, https://arxiv.org/abs/2011.08938):

1. **Determinant of complete bridge graphs $B_{m,n}$**: over any commutative ring $R$,
   $\det A(B_{m,n}) = (-1)^{m+n-1}(3 - (m + n))$, proved uniformly for all $m, n \ge 1$ by
   evaluating the characteristic polynomial at $0$, together with injectivity of $\det A(B_{m,n})$
   as a function of $m + n$.
2. **Complement determinant of $B_{m,n}$**: $\det A(\overline{B_{m,n}}) = 0$ whenever $m + n \ne 4$,
   while $\det A(\overline{B_{2,2}}) = 1$ by self-complementarity of $B_{2,2}$.
3. **Explicit inverse $A(B_{m,n})^{-1}$**: closed-form block matrix `completeBridgeInv` over any
   field $R$ with $(m : R) + n - 3 \ne 0$, verifying $A(B_{m,n}) A(B_{m,n})^{-1} = I$ and the three
   non-bridge entry formulas on both `Fin m ⊕ Fin n` and `Fin (m + n)`.
4. **Determinant of suspension graphs $S(m,n)$**: over any commutative ring $R$,
   $\det A(S(m,n)) = (-1)^{m+n}(4mn - 5(m + n) + 6)$, proved over $\mathbb{Q}$ via Schur
   complement when $m + n \ne 3$, checked directly at $(2,1)$ and $(1,2)$, and transferred from
   $\mathbb{Z}$ to arbitrary commutative rings.
5. **Section 2 examples ($B_{4,3}$ and $S(4,3)$)**: verification of all $49$ entries of
   $A(B_{4,3})^{-1}$, $\det A(S(4,3)) = -19$, and explicit matrix analysis of the printed
   $8 \times 8$ display for $A(S(4,3))$.

## Main declarations

- **Complete bridge and complement determinants**:
  `det_adjMatrix_completeBridgeGraph`,
  `det_adjMatrix_completeBridgeGraph_int_eq_iff`,
  `det_adjMatrix_completeBridgeGraph_eq_iff`,
  `det_adjMatrix_compl_completeBridgeGraph_of_ne_four`,
  `det_adjMatrix_compl_completeBridgeGraph_two_two`.
- **Explicit inverse of `A(B_{m,n})`**: `completeBridgeInv`,
  `completeBridgeInv_def`, `completeBridgeInv_transpose`,
  `adjMatrix_completeBridgeGraph_mul_completeBridgeInv`,
  `inv_adjMatrix_completeBridgeGraph_eq`,
  `adjMatrix_completeBridgeGraph_inv_apply_diag`,
  `adjMatrix_completeBridgeGraph_inv_apply_same_side`,
  `adjMatrix_completeBridgeGraph_inv_apply_cross_side`,
  `adjMatrix_completeBridgeGraph_reindex_inv_apply_diag`,
  `adjMatrix_completeBridgeGraph_reindex_inv_apply_same_side`,
  `adjMatrix_completeBridgeGraph_reindex_inv_apply_cross_side`,
  and the real specializations `*_real`.
- **Suspension graph determinant**: `det_adjMatrix_suspensionGraph`.
- **Section 2 examples & printed-matrix discrepancy**:
  `det_adjMatrix_suspensionGraph_four_three`,
  `printedBridgeFourThreeInvMatrix`,
  `printedBridgeFourThreeInvMatrix_def`,
  `reindex_inv_adjMatrix_completeBridgeGraph_four_three`,
  `adjMatrix_completeBridgeGraph_four_three_inv_apply`,
  `printedSuspensionFourThreeMatrix`,
  `printedSuspensionFourThreeMatrix_def`,
  `det_printedSuspensionFourThreeMatrix_eq_zero`,
  `printedSuspensionFourThreeMatrix_det_ne_adjMatrix_suspensionGraph`,
  `printedSuspensionFourThreeMatrix_eq_ite_adjMatrix_suspensionGraph`.

## Source correspondence

- Section 2:
  `det_adjMatrix_completeBridgeGraph`.
- Section 2 (determinant equality criterion for $B_{m,n}$):
  `det_adjMatrix_completeBridgeGraph_eq_iff`, `det_adjMatrix_completeBridgeGraph_int_eq_iff`.
- Section 2 (complement determinant, ):
  `det_adjMatrix_compl_completeBridgeGraph_of_ne_four`,
  `det_adjMatrix_compl_completeBridgeGraph_two_two`.
- Section 2: `completeBridgeInv`,
  `adjMatrix_completeBridgeGraph_mul_completeBridgeInv`, `inv_adjMatrix_completeBridgeGraph_eq`,
  `adjMatrix_completeBridgeGraph_inv_apply_*`, `adjMatrix_completeBridgeGraph_reindex_inv_apply_*`.
- Section 2: `det_adjMatrix_suspensionGraph`.
- Section 2 ($S(4,3)$ and $B_{4,3}$ examples): `det_adjMatrix_suspensionGraph_four_three`,
  `printedBridgeFourThreeInvMatrix`, `adjMatrix_completeBridgeGraph_four_three_inv_apply`,
  `printedSuspensionFourThreeMatrix`, `det_printedSuspensionFourThreeMatrix_eq_zero`,
  `printedSuspensionFourThreeMatrix_det_ne_adjMatrix_suspensionGraph`.

## Formalization Notes

- In `arXiv:2011.08938` (Section 2, printed $8 \times 8$ display of $A(S(4,3))$), the bridge edge
  entries $(4,5)$ and $(5,4)$ (1-based; $(3,4)$ and $(4,3)$ in 0-based `Fin 8`) are printed as `0`
  instead of `1`. Consequently row 8 equals the sum of rows 4 and 5, so the printed matrix
  `printedSuspensionFourThreeMatrix` has determinant `0` rather than `-19`
  (`det_printedSuspensionFourThreeMatrix_eq_zero`, `det_adjMatrix_suspensionGraph_four_three`).
-/

@[expose] public section

open SimpleGraph Matrix
open scoped Matrix

namespace Papers.arxiv_2011_08938

/-! ### 1. Determinants of Complete Bridge Graphs and Their Complements -/

section BridgeDeterminant

private lemma eval_zero_charpoly_adjMatrix_top_pred (k : ℕ) (hk : 1 ≤ k) (R : Type*)
    [CommRing R] :
    ((⊤ : SimpleGraph (Fin (k - 1))).adjMatrix R).charpoly.eval 0 = 2 - (k : R) := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · rw [Nat.sub_self, Matrix.charpoly_isEmpty, Polynomial.eval_one, Nat.cast_one]
    norm_num
  · have hk1 : 1 ≤ k - 1 := by omega
    have hne : Nonempty (Fin (k - 1)) := ⟨⟨0, hk1⟩⟩
    have hcast : ((k - 1 - 1 : ℕ) : R) = (k : R) - 2 := by
      rw [show k - 1 - 1 = k - 2 by omega, Nat.cast_sub hk2]
      norm_num
    rw [charpoly_adjMatrix_top, Fintype.card_fin]
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast,
      Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one, zero_sub, zero_add, one_pow,
      mul_one, hcast]
    ring

private lemma det_eq_neg_one_pow_card_mul_eval_zero_charpoly {V R : Type*} [Fintype V]
    [DecidableEq V] [CommRing R] (M : Matrix V V R) :
    M.det = (-1 : R) ^ Fintype.card V * M.charpoly.eval 0 := by
  rw [Matrix.eval_charpoly, Matrix.scalar_apply, Matrix.diagonal_zero, zero_sub, Matrix.det_neg,
    ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

/-- Over any commutative ring `R`, the adjacency matrix of the complete bridge graph
`completeBridgeGraph m n hm hn` has determinant `(-1) ^ (m + n - 1) * (3 - (m + n))`. -/
theorem det_adjMatrix_completeBridgeGraph {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (R : Type*) [CommRing R] :
    ((completeBridgeGraph m n hm hn).adjMatrix R).det =
      (-1 : R) ^ (m + n - 1) * (3 - ((m : R) + n)) := by
  rw [det_eq_neg_one_pow_card_mul_eval_zero_charpoly, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_fin, charpoly_adjMatrix_completeBridgeGraph]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_natCast,
    Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one, zero_sub, zero_add, one_pow,
    mul_one, eval_zero_charpoly_adjMatrix_top_pred m hm R,
    eval_zero_charpoly_adjMatrix_top_pred n hn R]
  have hmcast : ((m - 1 : ℕ) : R) = (m : R) - 1 := by rw [Nat.cast_sub hm, Nat.cast_one]
  have hncast : ((n - 1 : ℕ) : R) = (n : R) - 1 := by rw [Nat.cast_sub hn, Nat.cast_one]
  have hpow : (-1 : R) ^ (m + n) = (-1 : R) ^ (m + n - 1) * (-1 : R) := by
    rw [← pow_succ, show m + n - 1 + 1 = m + n by omega]
  rw [hmcast, hncast, hpow]
  ring

private lemma neg_one_pow_sub_one_mul_three_sub_inj {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (h : (-1 : ℤ) ^ (a - 1) * (3 - (a : ℤ)) = (-1 : ℤ) ^ (b - 1) * (3 - (b : ℤ))) :
    a = b := by
  have habs := congrArg Int.natAbs h
  simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one, one_pow, one_mul]
    at habs
  rcases le_or_gt a 3 with ha3 | ha4
  · interval_cases a
    · have hb4 : b = 2 ∨ b = 4 := by omega
      rcases hb4 with rfl | rfl
      · rfl
      · norm_num at h
    · omega
  · have hb4 : 4 ≤ b := by
      by_contra hlt
      have hb3 : b ≤ 3 := by omega
      interval_cases b
      · have ha4_eq : a = 4 := by omega
        subst ha4_eq
        norm_num at h
      · omega
    omega

/-- Two complete bridge graphs `B_{m,n}` and `B_{m',n'}` have equal integer adjacency determinants
if and only if `m + n = m' + n'`. -/
theorem det_adjMatrix_completeBridgeGraph_int_eq_iff {m n m' n' : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hm' : 1 ≤ m') (hn' : 1 ≤ n') :
    ((completeBridgeGraph m n hm hn).adjMatrix ℤ).det =
        ((completeBridgeGraph m' n' hm' hn').adjMatrix ℤ).det ↔
      m + n = m' + n' := by
  rw [det_adjMatrix_completeBridgeGraph hm hn ℤ, det_adjMatrix_completeBridgeGraph hm' hn' ℤ]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact neg_one_pow_sub_one_mul_three_sub_inj (by omega) (by omega) h
  · have hZ : (m : ℤ) + n = (m' : ℤ) + n' := by exact_mod_cast h
    simp [h, hZ]

/-- Two complete bridge graphs `B_{m,n}` and `B_{m',n'}` have equal real adjacency determinants if
and only if `m + n = m' + n'`. -/
theorem det_adjMatrix_completeBridgeGraph_eq_iff {m n m' n' : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hm' : 1 ≤ m') (hn' : 1 ≤ n') :
    ((completeBridgeGraph m n hm hn).adjMatrix ℝ).det =
        ((completeBridgeGraph m' n' hm' hn').adjMatrix ℝ).det ↔
      m + n = m' + n' := by
  have hmap (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
      ((completeBridgeGraph a b ha hb).adjMatrix ℝ).det =
        (((completeBridgeGraph a b ha hb).adjMatrix ℤ).det : ℝ) :=
    (map_det_adjMatrix _ (Int.castRingHom ℝ)).symm
  rw [hmap m n hm hn, hmap m' n' hm' hn', Int.cast_inj,
    det_adjMatrix_completeBridgeGraph_int_eq_iff hm hn hm' hn']

private lemma det_adjMatrix_compl_completeBridgeGraph_of_ne_two_two {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hne : (m, n) ≠ (2, 2)) (R : Type*) [CommRing R] :
    ((completeBridgeGraph m n hm hn)ᶜ.adjMatrix R).det = 0 := by
  by_cases hm3 : 3 ≤ m
  · refine Matrix.det_zero_of_column_eq
      (show Sum.inl (⟨0, hm⟩ : Fin m) ≠ Sum.inl ⟨1, by omega⟩ by simp [Fin.ext_iff]) fun x ↦ ?_
    rcases x with u | w
    · simp [adjMatrix_apply, compl_adj]
    · have h0 : (0 : ℕ) ≠ m - 1 := by omega
      have h1 : (1 : ℕ) ≠ m - 1 := by omega
      simp [adjMatrix_apply, compl_adj, Fin.ext_iff, h0, h1]
  · by_cases hn3 : 3 ≤ n
    · refine Matrix.det_zero_of_column_eq
        (show Sum.inr (⟨1, by omega⟩ : Fin n) ≠ Sum.inr ⟨2, by omega⟩ by simp [Fin.ext_iff])
        fun x ↦ ?_
      rcases x with u | w
      · simp [adjMatrix_apply, compl_adj, Fin.ext_iff]
      · simp [adjMatrix_apply, compl_adj]
    · have hm2 : m ≤ 2 := by omega
      have hn2 : n ≤ 2 := by omega
      interval_cases m <;> interval_cases n
      · refine Matrix.det_eq_zero_of_row_eq_zero (.inl 0) fun y ↦ ?_
        rcases y with u | w
        · fin_cases u; simp [adjMatrix_apply]
        · fin_cases w; simp [adjMatrix_apply, compl_adj]
      · refine Matrix.det_eq_zero_of_row_eq_zero (.inr 0) fun y ↦ ?_
        rcases y with u | w
        · fin_cases u; simp [adjMatrix_apply, compl_adj]
        · fin_cases w <;> simp [adjMatrix_apply, compl_adj]
      · refine Matrix.det_eq_zero_of_row_eq_zero (.inl 1) fun y ↦ ?_
        rcases y with u | w
        · fin_cases u <;> simp [adjMatrix_apply, compl_adj]
        · fin_cases w; simp [adjMatrix_apply, compl_adj]
      · exact absurd rfl hne

/-- Over any commutative ring `R`, the complement of `completeBridgeGraph m n hm hn` has
adjacency determinant `0` whenever `m + n ≠ 4`. -/
theorem det_adjMatrix_compl_completeBridgeGraph_of_ne_four {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (h4 : m + n ≠ 4) (R : Type*) [CommRing R] :
    ((completeBridgeGraph m n hm hn)ᶜ.adjMatrix R).det = 0 :=
  det_adjMatrix_compl_completeBridgeGraph_of_ne_two_two hm hn
    (fun h ↦ by cases h; exact h4 rfl) R

/-- Over any commutative ring `R`, the complement of `completeBridgeGraph 2 2` has adjacency
determinant `1`. -/
theorem det_adjMatrix_compl_completeBridgeGraph_two_two (R : Type*) [CommRing R] :
    ((completeBridgeGraph 2 2 (by decide) (by decide))ᶜ.adjMatrix R).det = 1 := by
  rw [← completeBridgeGraphTwoTwoIsoCompl.det_adjMatrix_eq R, det_adjMatrix_completeBridgeGraph]
  norm_num

end BridgeDeterminant

/-! ### 2. Explicit Inverse of `A(B_{m,n})` -/

section BridgeInverse

/-- Explicit closed-form inverse of `(completeBridgeGraph m n hm hn).adjMatrix R` over any field
`R` with `(m : R) + n - 3 ≠ 0`. -/
def completeBridgeInv (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) (R : Type*) [Field R] :
    Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) R :=
  let bL : Fin m := ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩
  let bR : Fin n := ⟨0, hn⟩
  let d : R := (m : R) + n - 3
  Matrix.of fun x y ↦ match x, y with
    | .inl i, .inl j =>
        if i = bL then
          (if j = bL then -(((m : R) - 2) * ((n : R) - 1)) / d else ((n : R) - 1) / d)
        else if j = bL then ((n : R) - 1) / d
        else 1 / d - if i = j then 1 else 0
    | .inl i, .inr j =>
        if i = bL then
          (if j = bR then -(((m : R) - 2) * ((n : R) - 2)) / d else ((m : R) - 2) / d)
        else if j = bR then ((n : R) - 2) / d
        else -1 / d
    | .inr i, .inl j =>
        if j = bL then
          (if i = bR then -(((m : R) - 2) * ((n : R) - 2)) / d else ((m : R) - 2) / d)
        else if i = bR then ((n : R) - 2) / d
        else -1 / d
    | .inr i, .inr j =>
        if i = bR then
          (if j = bR then -(((n : R) - 2) * ((m : R) - 1)) / d else ((m : R) - 1) / d)
        else if j = bR then ((m : R) - 1) / d
        else 1 / d - if i = j then 1 else 0

/-- Definitional expansion of `completeBridgeInv`. -/
theorem completeBridgeInv_def (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) (R : Type*) [Field R] :
    completeBridgeInv m n hm hn R =
      let bL : Fin m := ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩
      let bR : Fin n := ⟨0, hn⟩
      let d : R := (m : R) + n - 3
      Matrix.of fun x y ↦ match x, y with
        | .inl i, .inl j =>
            if i = bL then
              (if j = bL then -(((m : R) - 2) * ((n : R) - 1)) / d else ((n : R) - 1) / d)
            else if j = bL then ((n : R) - 1) / d
            else 1 / d - if i = j then 1 else 0
        | .inl i, .inr j =>
            if i = bL then
              (if j = bR then -(((m : R) - 2) * ((n : R) - 2)) / d else ((m : R) - 2) / d)
            else if j = bR then ((n : R) - 2) / d
            else -1 / d
        | .inr i, .inl j =>
            if j = bL then
              (if i = bR then -(((m : R) - 2) * ((n : R) - 2)) / d else ((m : R) - 2) / d)
            else if i = bR then ((n : R) - 2) / d
            else -1 / d
        | .inr i, .inr j =>
            if i = bR then
              (if j = bR then -(((n : R) - 2) * ((m : R) - 1)) / d else ((m : R) - 1) / d)
            else if j = bR then ((m : R) - 1) / d
            else 1 / d - if i = j then 1 else 0 :=
  rfl

section BridgeInvAPI

variable {m n : ℕ} {hm : 1 ≤ m} {hn : 1 ≤ n} (R : Type*) [Field R]

/-- `completeBridgeInv` is symmetric. -/
theorem completeBridgeInv_transpose :
    (completeBridgeInv m n hm hn R)ᵀ = completeBridgeInv m n hm hn R := by
  ext (i | i) (j | j)
  · simp only [Matrix.transpose_apply, completeBridgeInv_def, Matrix.of_apply]
    by_cases hi : i = ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ <;>
      by_cases hj : j = ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ <;>
      simp [hi, hj, eq_comm]
  · simp [completeBridgeInv_def]
  · simp [completeBridgeInv_def]
  · simp only [Matrix.transpose_apply, completeBridgeInv_def, Matrix.of_apply]
    by_cases hi : i = ⟨0, hn⟩ <;> by_cases hj : j = ⟨0, hn⟩ <;> simp [hi, hj, eq_comm]

@[simp]
theorem completeBridgeInv_inl_inl_bridge_bridge :
    completeBridgeInv m n hm hn R (.inl ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩)
        (.inl ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩) =
      -(((m : R) - 2) * ((n : R) - 1)) / ((m : R) + n - 3) := by
  simp [completeBridgeInv_def]

@[simp]
theorem completeBridgeInv_inl_inl_bridge_ne {j : Fin m}
    (hj : j ≠ ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩) :
    completeBridgeInv m n hm hn R (.inl ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩) (.inl j) =
      ((n : R) - 1) / ((m : R) + n - 3) := by
  simp [completeBridgeInv_def, hj]

@[simp]
theorem completeBridgeInv_inl_inl_ne_bridge {i : Fin m}
    (hi : i ≠ ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩) :
    completeBridgeInv m n hm hn R (.inl i) (.inl ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩) =
      ((n : R) - 1) / ((m : R) + n - 3) := by
  simp [completeBridgeInv_def, hi]

@[simp]
theorem completeBridgeInv_inl_inl_ne_ne {i j : Fin m}
    (hi : i ≠ ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩)
    (hj : j ≠ ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩) :
    completeBridgeInv m n hm hn R (.inl i) (.inl j) =
      1 / ((m : R) + n - 3) - if i = j then 1 else 0 := by
  simp [completeBridgeInv_def, hi, hj]

@[simp]
theorem completeBridgeInv_inl_inr_bridge_bridge :
    completeBridgeInv m n hm hn R (.inl ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩) (.inr ⟨0, hn⟩) =
      -(((m : R) - 2) * ((n : R) - 2)) / ((m : R) + n - 3) := by
  simp [completeBridgeInv_def]

@[simp]
theorem completeBridgeInv_inl_inr_bridge_ne {j : Fin n} (hj : j ≠ ⟨0, hn⟩) :
    completeBridgeInv m n hm hn R (.inl ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩) (.inr j) =
      ((m : R) - 2) / ((m : R) + n - 3) := by
  simp [completeBridgeInv_def, hj]

@[simp]
theorem completeBridgeInv_inl_inr_ne_bridge {i : Fin m}
    (hi : i ≠ ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩) :
    completeBridgeInv m n hm hn R (.inl i) (.inr ⟨0, hn⟩) =
      ((n : R) - 2) / ((m : R) + n - 3) := by
  simp [completeBridgeInv_def, hi]

@[simp]
theorem completeBridgeInv_inl_inr_ne_ne {i : Fin m} {j : Fin n}
    (hi : i ≠ ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩) (hj : j ≠ ⟨0, hn⟩) :
    completeBridgeInv m n hm hn R (.inl i) (.inr j) = -1 / ((m : R) + n - 3) := by
  simp [completeBridgeInv_def, hi, hj]

@[simp]
theorem completeBridgeInv_inr_inl_bridge_bridge :
    completeBridgeInv m n hm hn R (.inr ⟨0, hn⟩) (.inl ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩) =
      -(((m : R) - 2) * ((n : R) - 2)) / ((m : R) + n - 3) := by
  simp [completeBridgeInv_def]

@[simp]
theorem completeBridgeInv_inr_inl_bridge_ne {j : Fin m}
    (hj : j ≠ ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩) :
    completeBridgeInv m n hm hn R (.inr ⟨0, hn⟩) (.inl j) =
      ((n : R) - 2) / ((m : R) + n - 3) := by
  simp [completeBridgeInv_def, hj]

@[simp]
theorem completeBridgeInv_inr_inl_ne_bridge {i : Fin n} (hi : i ≠ ⟨0, hn⟩) :
    completeBridgeInv m n hm hn R (.inr i) (.inl ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩) =
      ((m : R) - 2) / ((m : R) + n - 3) := by
  simp [completeBridgeInv_def, hi]

@[simp]
theorem completeBridgeInv_inr_inl_ne_ne {i : Fin n} {j : Fin m}
    (hi : i ≠ ⟨0, hn⟩) (hj : j ≠ ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩) :
    completeBridgeInv m n hm hn R (.inr i) (.inl j) = -1 / ((m : R) + n - 3) := by
  simp [completeBridgeInv_def, hi, hj]

@[simp]
theorem completeBridgeInv_inr_inr_bridge_bridge :
    completeBridgeInv m n hm hn R (.inr ⟨0, hn⟩) (.inr ⟨0, hn⟩) =
      -(((n : R) - 2) * ((m : R) - 1)) / ((m : R) + n - 3) := by
  simp [completeBridgeInv_def]

@[simp]
theorem completeBridgeInv_inr_inr_bridge_ne {j : Fin n} (hj : j ≠ ⟨0, hn⟩) :
    completeBridgeInv m n hm hn R (.inr ⟨0, hn⟩) (.inr j) =
      ((m : R) - 1) / ((m : R) + n - 3) := by
  simp [completeBridgeInv_def, hj]

@[simp]
theorem completeBridgeInv_inr_inr_ne_bridge {i : Fin n} (hi : i ≠ ⟨0, hn⟩) :
    completeBridgeInv m n hm hn R (.inr i) (.inr ⟨0, hn⟩) =
      ((m : R) - 1) / ((m : R) + n - 3) := by
  simp [completeBridgeInv_def, hi]

@[simp]
theorem completeBridgeInv_inr_inr_ne_ne {i j : Fin n}
    (hi : i ≠ ⟨0, hn⟩) (hj : j ≠ ⟨0, hn⟩) :
    completeBridgeInv m n hm hn R (.inr i) (.inr j) =
      1 / ((m : R) + n - 3) - if i = j then 1 else 0 := by
  simp [completeBridgeInv_def, hi, hj]

end BridgeInvAPI

private lemma sum_ite_ne_mul {k : ℕ} {R : Type*} [Semiring R] (i : Fin k) (f : Fin k → R) :
    (∑ x : Fin k, (if i ≠ x then (1 : R) else 0) * f x) = ∑ x ∈ Finset.univ.erase i, f x := by
  have hite : (∑ x : Fin k, (if i ≠ x then (1 : R) else 0) * f x) =
      ∑ x : Fin k, if x ≠ i then f x else 0 := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases h : x = i
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [hite, ← Finset.sum_filter, Finset.filter_ne']

private lemma sum_erase_eq_add_erase_erase {k : ℕ} {R : Type*} [AddCommMonoid R] {i b : Fin k}
    (hib : i ≠ b) (f : Fin k → R) :
    ∑ x ∈ Finset.univ.erase i, f x = f b + ∑ x ∈ (Finset.univ.erase b).erase i, f x := by
  have heq : Finset.univ.erase i = insert b ((Finset.univ.erase b).erase i) := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert]
    constructor
    · intro hxi
      by_cases hxb : x = b
      · exact Or.inl hxb
      · exact Or.inr ⟨hxi, hxb⟩
    · rintro (rfl | ⟨hxi, _⟩)
      · exact hib.symm
      · exact hxi
  rw [heq, Finset.sum_insert (by simp)]

private lemma card_finset_univ_erase_fin {k : ℕ} (a : Fin k) :
    (Finset.univ.erase a).card = k - 1 := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]

private lemma card_finset_univ_erase_erase_fin {k : ℕ} {a b : Fin k} (hab : a ≠ b) :
    ((Finset.univ.erase a).erase b).card = k - 2 := by
  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ _⟩),
    card_finset_univ_erase_fin]
  omega

private lemma sum_completeBridgeInv_inl_of_forall_ne {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (R : Type*) [Field R] (s : Finset (Fin m))
    (hs : ∀ k ∈ s, k ≠ ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩) :
    (∀ j : Fin m, j ≠ ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ →
      ∑ k ∈ s, completeBridgeInv m n hm hn R (.inl k) (.inl j) =
        (s.card : R) * (1 / ((m : R) + n - 3)) - if j ∈ s then 1 else 0) ∧
    (∑ k ∈ s, completeBridgeInv m n hm hn R (.inl k)
        (.inl ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩) =
      (s.card : R) * (((n : R) - 1) / ((m : R) + n - 3))) ∧
    (∑ k ∈ s, completeBridgeInv m n hm hn R (.inl k) (.inr ⟨0, hn⟩) =
      (s.card : R) * (((n : R) - 2) / ((m : R) + n - 3))) ∧
    (∀ j : Fin n, j ≠ ⟨0, hn⟩ →
      ∑ k ∈ s, completeBridgeInv m n hm hn R (.inl k) (.inr j) =
        (s.card : R) * (-1 / ((m : R) + n - 3))) := by
  refine ⟨fun j hj ↦ ?_, ?_, ?_, fun j hj ↦ ?_⟩
  · calc
      ∑ k ∈ s, completeBridgeInv m n hm hn R (.inl k) (.inl j)
          = ∑ k ∈ s, (1 / ((m : R) + n - 3) - if k = j then 1 else 0) :=
        Finset.sum_congr rfl fun k hk ↦ completeBridgeInv_inl_inl_ne_ne R (hs k hk) hj
      _ = (s.card : R) * (1 / ((m : R) + n - 3)) - if j ∈ s then 1 else 0 := by
        simp [Finset.sum_sub_distrib, nsmul_eq_mul, Finset.sum_ite_eq']
  · calc
      ∑ k ∈ s, completeBridgeInv m n hm hn R (.inl k) (.inl ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩)
          = ∑ _k ∈ s, ((n : R) - 1) / ((m : R) + n - 3) :=
        Finset.sum_congr rfl fun k hk ↦ completeBridgeInv_inl_inl_ne_bridge R (hs k hk)
      _ = (s.card : R) * (((n : R) - 1) / ((m : R) + n - 3)) := by simp [nsmul_eq_mul]
  · calc
      ∑ k ∈ s, completeBridgeInv m n hm hn R (.inl k) (.inr ⟨0, hn⟩)
          = ∑ _k ∈ s, ((n : R) - 2) / ((m : R) + n - 3) :=
        Finset.sum_congr rfl fun k hk ↦ completeBridgeInv_inl_inr_ne_bridge R (hs k hk)
      _ = (s.card : R) * (((n : R) - 2) / ((m : R) + n - 3)) := by simp [nsmul_eq_mul]
  · calc
      ∑ k ∈ s, completeBridgeInv m n hm hn R (.inl k) (.inr j)
          = ∑ _k ∈ s, (-1 / ((m : R) + n - 3)) :=
        Finset.sum_congr rfl fun k hk ↦ completeBridgeInv_inl_inr_ne_ne R (hs k hk) hj
      _ = (s.card : R) * (-1 / ((m : R) + n - 3)) := by simp [nsmul_eq_mul]

private lemma sum_completeBridgeInv_inr_of_forall_ne {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (R : Type*) [Field R] (s : Finset (Fin n)) (hs : ∀ l ∈ s, l ≠ ⟨0, hn⟩) :
    (∀ j : Fin m, j ≠ ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ →
      ∑ l ∈ s, completeBridgeInv m n hm hn R (.inr l) (.inl j) =
        (s.card : R) * (-1 / ((m : R) + n - 3))) ∧
    (∑ l ∈ s, completeBridgeInv m n hm hn R (.inr l)
        (.inl ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩) =
      (s.card : R) * (((m : R) - 2) / ((m : R) + n - 3))) ∧
    (∑ l ∈ s, completeBridgeInv m n hm hn R (.inr l) (.inr ⟨0, hn⟩) =
      (s.card : R) * (((m : R) - 1) / ((m : R) + n - 3))) ∧
    (∀ j : Fin n, j ≠ ⟨0, hn⟩ →
      ∑ l ∈ s, completeBridgeInv m n hm hn R (.inr l) (.inr j) =
        (s.card : R) * (1 / ((m : R) + n - 3)) - if j ∈ s then 1 else 0) := by
  refine ⟨fun j hj ↦ ?_, ?_, ?_, fun j hj ↦ ?_⟩
  · calc
      ∑ l ∈ s, completeBridgeInv m n hm hn R (.inr l) (.inl j)
          = ∑ _l ∈ s, (-1 / ((m : R) + n - 3)) :=
        Finset.sum_congr rfl fun l hl ↦ completeBridgeInv_inr_inl_ne_ne R (hs l hl) hj
      _ = (s.card : R) * (-1 / ((m : R) + n - 3)) := by simp [nsmul_eq_mul]
  · calc
      ∑ l ∈ s, completeBridgeInv m n hm hn R (.inr l) (.inl ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩)
          = ∑ _l ∈ s, ((m : R) - 2) / ((m : R) + n - 3) :=
        Finset.sum_congr rfl fun l hl ↦ completeBridgeInv_inr_inl_ne_bridge R (hs l hl)
      _ = (s.card : R) * (((m : R) - 2) / ((m : R) + n - 3)) := by simp [nsmul_eq_mul]
  · calc
      ∑ l ∈ s, completeBridgeInv m n hm hn R (.inr l) (.inr ⟨0, hn⟩)
          = ∑ _l ∈ s, ((m : R) - 1) / ((m : R) + n - 3) :=
        Finset.sum_congr rfl fun l hl ↦ completeBridgeInv_inr_inr_ne_bridge R (hs l hl)
      _ = (s.card : R) * (((m : R) - 1) / ((m : R) + n - 3)) := by simp [nsmul_eq_mul]
  · calc
      ∑ l ∈ s, completeBridgeInv m n hm hn R (.inr l) (.inr j)
          = ∑ l ∈ s, (1 / ((m : R) + n - 3) - if l = j then 1 else 0) :=
        Finset.sum_congr rfl fun l hl ↦ completeBridgeInv_inr_inr_ne_ne R (hs l hl) hj
      _ = (s.card : R) * (1 / ((m : R) + n - 3)) - if j ∈ s then 1 else 0 := by
        simp [Finset.sum_sub_distrib, nsmul_eq_mul, Finset.sum_ite_eq']

private lemma mul_completeBridgeInv_inl_bridge {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (R : Type*) [Field R] (hmn : ((m : R) + n - 3) ≠ 0) (y : Fin m ⊕ Fin n) :
    ((completeBridgeGraph m n hm hn).adjMatrix R * completeBridgeInv m n hm hn R)
        (.inl ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩) y =
      (1 : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) R)
        (.inl ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩) y := by
  let bL : Fin m := ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩
  let bR : Fin n := ⟨0, hn⟩
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  have hL : (∑ k : Fin m, (completeBridgeGraph m n hm hn).adjMatrix R (.inl bL) (.inl k) *
        completeBridgeInv m n hm hn R (.inl k) y) =
      ∑ k ∈ Finset.univ.erase bL, completeBridgeInv m n hm hn R (.inl k) y := by
    simpa [adjMatrix_apply] using
      sum_ite_ne_mul bL (fun k ↦ completeBridgeInv m n hm hn R (.inl k) y)
  have hR : (∑ l : Fin n, (completeBridgeGraph m n hm hn).adjMatrix R (.inl bL) (.inr l) *
        completeBridgeInv m n hm hn R (.inr l) y) =
      completeBridgeInv m n hm hn R (.inr bR) y := by
    rw [Finset.sum_eq_single bR]
    · simp [adjMatrix_apply, bL, bR]
    · intro l _ hlb
      simp [adjMatrix_apply, bL, bR, hlb]
    · intro hmem; exact absurd (Finset.mem_univ bR) hmem
  rw [hL, hR]
  have hsum := sum_completeBridgeInv_inl_of_forall_ne hm hn R (Finset.univ.erase bL)
    fun k hk ↦ (Finset.mem_erase.mp hk).1
  have hcard : ((Finset.univ.erase bL).card : R) = (m : R) - 1 := by
    rw [card_finset_univ_erase_fin, Nat.cast_sub hm, Nat.cast_one]
  rcases y with j | j
  · by_cases hj : j = bL
    · subst hj
      rw [hsum.2.1, completeBridgeInv_inr_inl_bridge_bridge, hcard]
      simp only [bL, ↓reduceIte]
      field_simp [hmn]
      ring
    · rw [hsum.1 j hj, completeBridgeInv_inr_inl_bridge_ne R hj, hcard]
      have hmem : j ∈ Finset.univ.erase bL := Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩
      have hne : (Sum.inl ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ : Fin m ⊕ Fin n) ≠ Sum.inl j := by
        simp only [ne_eq, Sum.inl.injEq]
        exact Ne.symm hj
      simp only [hmem, ↓reduceIte, hne]
      field_simp [hmn]
      ring
  · by_cases hj : j = bR
    · subst hj
      rw [hsum.2.2.1, completeBridgeInv_inr_inr_bridge_bridge, hcard]
      simp only [reduceCtorEq, ↓reduceIte]
      field_simp [hmn]
      ring
    · rw [hsum.2.2.2 j hj, completeBridgeInv_inr_inr_bridge_ne R hj, hcard]
      simp only [reduceCtorEq, ↓reduceIte]
      field_simp [hmn]
      ring

private lemma mul_completeBridgeInv_inl_ne {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (R : Type*) [Field R] (hmn : ((m : R) + n - 3) ≠ 0) {i : Fin m}
    (hi : i ≠ ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩) (y : Fin m ⊕ Fin n) :
    ((completeBridgeGraph m n hm hn).adjMatrix R * completeBridgeInv m n hm hn R) (.inl i) y =
      (1 : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) R) (.inl i) y := by
  let bL : Fin m := ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩
  let bR : Fin n := ⟨0, hn⟩
  have hm2 : 2 ≤ m := by omega
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  have hL : (∑ k : Fin m, (completeBridgeGraph m n hm hn).adjMatrix R (.inl i) (.inl k) *
        completeBridgeInv m n hm hn R (.inl k) y) =
      completeBridgeInv m n hm hn R (.inl bL) y +
        ∑ k ∈ (Finset.univ.erase bL).erase i, completeBridgeInv m n hm hn R (.inl k) y := by
    have h0 : (∑ k : Fin m, (completeBridgeGraph m n hm hn).adjMatrix R (.inl i) (.inl k) *
          completeBridgeInv m n hm hn R (.inl k) y) =
        ∑ k ∈ Finset.univ.erase i, completeBridgeInv m n hm hn R (.inl k) y := by
      simpa [adjMatrix_apply] using
        sum_ite_ne_mul i (fun k ↦ completeBridgeInv m n hm hn R (.inl k) y)
    rw [h0, sum_erase_eq_add_erase_erase hi]
  have hR : (∑ l : Fin n, (completeBridgeGraph m n hm hn).adjMatrix R (.inl i) (.inr l) *
        completeBridgeInv m n hm hn R (.inr l) y) = 0 := by
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    simp [adjMatrix_apply, hi]
  rw [hL, hR, add_zero]
  have hsum := sum_completeBridgeInv_inl_of_forall_ne hm hn R ((Finset.univ.erase bL).erase i)
    fun k hk ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
  have hcard : (((Finset.univ.erase bL).erase i).card : R) = (m : R) - 2 := by
    rw [card_finset_univ_erase_erase_fin (Ne.symm hi), Nat.cast_sub hm2, Nat.cast_ofNat]
  rcases y with j | j
  · by_cases hj : j = bL
    · subst hj
      rw [hsum.2.1, completeBridgeInv_inl_inl_bridge_bridge, hcard]
      have hne : (Sum.inl i : Fin m ⊕ Fin n) ≠ Sum.inl bL := by
        simpa only [ne_eq, Sum.inl.injEq] using hi
      simp only [hne, ↓reduceIte]
      field_simp [hmn]
      ring
    · rw [hsum.1 j hj, completeBridgeInv_inl_inl_bridge_ne R hj, hcard]
      by_cases hij : i = j
      · subst hij
        have hnotmem : i ∉ (Finset.univ.erase bL).erase i := by simp
        simp only [hnotmem, ↓reduceIte]
        field_simp [hmn]
        ring
      · have hmem : j ∈ (Finset.univ.erase bL).erase i :=
          Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩⟩
        have hne : (Sum.inl i : Fin m ⊕ Fin n) ≠ Sum.inl j := by simp [hij]
        simp only [hmem, ↓reduceIte, hne]
        field_simp [hmn]
        ring
  · by_cases hj : j = bR
    · subst hj
      rw [hsum.2.2.1, completeBridgeInv_inl_inr_bridge_bridge, hcard]
      simp only [reduceCtorEq, ↓reduceIte]
      field_simp [hmn]
      ring
    · rw [hsum.2.2.2 j hj, completeBridgeInv_inl_inr_bridge_ne R hj, hcard]
      simp only [reduceCtorEq, ↓reduceIte]
      field_simp [hmn]
      ring

private lemma mul_completeBridgeInv_inr_bridge {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (R : Type*) [Field R] (hmn : ((m : R) + n - 3) ≠ 0) (y : Fin m ⊕ Fin n) :
    ((completeBridgeGraph m n hm hn).adjMatrix R * completeBridgeInv m n hm hn R)
        (.inr ⟨0, hn⟩) y =
      (1 : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) R) (.inr ⟨0, hn⟩) y := by
  let bL : Fin m := ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩
  let bR : Fin n := ⟨0, hn⟩
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  have hL : (∑ k : Fin m, (completeBridgeGraph m n hm hn).adjMatrix R (.inr bR) (.inl k) *
        completeBridgeInv m n hm hn R (.inl k) y) =
      completeBridgeInv m n hm hn R (.inl bL) y := by
    rw [Finset.sum_eq_single bL]
    · simp [adjMatrix_apply, bL, bR]
    · intro k _ hkb
      simp [adjMatrix_apply, bL, bR, hkb]
    · intro hmem; exact absurd (Finset.mem_univ bL) hmem
  have hR : (∑ l : Fin n, (completeBridgeGraph m n hm hn).adjMatrix R (.inr bR) (.inr l) *
        completeBridgeInv m n hm hn R (.inr l) y) =
      ∑ l ∈ Finset.univ.erase bR, completeBridgeInv m n hm hn R (.inr l) y := by
    simpa [adjMatrix_apply] using
      sum_ite_ne_mul bR (fun l ↦ completeBridgeInv m n hm hn R (.inr l) y)
  rw [hL, hR]
  have hsum := sum_completeBridgeInv_inr_of_forall_ne hm hn R (Finset.univ.erase bR)
    fun l hl ↦ (Finset.mem_erase.mp hl).1
  have hcard : ((Finset.univ.erase bR).card : R) = (n : R) - 1 := by
    rw [card_finset_univ_erase_fin, Nat.cast_sub hn, Nat.cast_one]
  rcases y with j | j
  · by_cases hj : j = bL
    · subst hj
      rw [hsum.2.1, completeBridgeInv_inl_inl_bridge_bridge, hcard]
      simp only [reduceCtorEq, ↓reduceIte]
      field_simp [hmn]
      ring
    · rw [hsum.1 j hj, completeBridgeInv_inl_inl_bridge_ne R hj, hcard]
      simp only [reduceCtorEq, ↓reduceIte]
      field_simp [hmn]
      ring
  · by_cases hj : j = bR
    · subst hj
      rw [hsum.2.2.1, completeBridgeInv_inl_inr_bridge_bridge, hcard]
      simp only [bR, ↓reduceIte]
      field_simp [hmn]
      ring
    · rw [hsum.2.2.2 j hj, completeBridgeInv_inl_inr_bridge_ne R hj, hcard]
      have hmem : j ∈ Finset.univ.erase bR := Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩
      have hne : (Sum.inr ⟨0, hn⟩ : Fin m ⊕ Fin n) ≠ Sum.inr j := by
        simp only [ne_eq, Sum.inr.injEq]
        exact Ne.symm hj
      simp only [hmem, ↓reduceIte, hne]
      field_simp [hmn]
      ring

private lemma mul_completeBridgeInv_inr_ne {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (R : Type*) [Field R] (hmn : ((m : R) + n - 3) ≠ 0) {i : Fin n} (hi : i ≠ ⟨0, hn⟩)
    (y : Fin m ⊕ Fin n) :
    ((completeBridgeGraph m n hm hn).adjMatrix R * completeBridgeInv m n hm hn R) (.inr i) y =
      (1 : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) R) (.inr i) y := by
  let bL : Fin m := ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩
  let bR : Fin n := ⟨0, hn⟩
  have hn2 : 2 ≤ n := by omega
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  have hL : (∑ k : Fin m, (completeBridgeGraph m n hm hn).adjMatrix R (.inr i) (.inl k) *
        completeBridgeInv m n hm hn R (.inl k) y) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp [adjMatrix_apply, hi]
  have hR : (∑ l : Fin n, (completeBridgeGraph m n hm hn).adjMatrix R (.inr i) (.inr l) *
        completeBridgeInv m n hm hn R (.inr l) y) =
      completeBridgeInv m n hm hn R (.inr bR) y +
        ∑ l ∈ (Finset.univ.erase bR).erase i, completeBridgeInv m n hm hn R (.inr l) y := by
    have h0 : (∑ l : Fin n, (completeBridgeGraph m n hm hn).adjMatrix R (.inr i) (.inr l) *
          completeBridgeInv m n hm hn R (.inr l) y) =
        ∑ l ∈ Finset.univ.erase i, completeBridgeInv m n hm hn R (.inr l) y := by
      simpa [adjMatrix_apply] using
        sum_ite_ne_mul i (fun l ↦ completeBridgeInv m n hm hn R (.inr l) y)
    rw [h0, sum_erase_eq_add_erase_erase hi]
  rw [hL, hR, zero_add]
  have hsum := sum_completeBridgeInv_inr_of_forall_ne hm hn R ((Finset.univ.erase bR).erase i)
    fun l hl ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
  have hcard : (((Finset.univ.erase bR).erase i).card : R) = (n : R) - 2 := by
    rw [card_finset_univ_erase_erase_fin (Ne.symm hi), Nat.cast_sub hn2, Nat.cast_ofNat]
  rcases y with j | j
  · by_cases hj : j = bL
    · subst hj
      rw [hsum.2.1, completeBridgeInv_inr_inl_bridge_bridge, hcard]
      simp only [reduceCtorEq, ↓reduceIte]
      field_simp [hmn]
      ring
    · rw [hsum.1 j hj, completeBridgeInv_inr_inl_bridge_ne R hj, hcard]
      simp only [reduceCtorEq, ↓reduceIte]
      field_simp [hmn]
      ring
  · by_cases hj : j = bR
    · subst hj
      rw [hsum.2.2.1, completeBridgeInv_inr_inr_bridge_bridge, hcard]
      have hne : (Sum.inr i : Fin m ⊕ Fin n) ≠ Sum.inr bR := by
        simpa only [ne_eq, Sum.inr.injEq] using hi
      simp only [hne, ↓reduceIte]
      field_simp [hmn]
      ring
    · rw [hsum.2.2.2 j hj, completeBridgeInv_inr_inr_bridge_ne R hj, hcard]
      by_cases hij : i = j
      · subst hij
        have hnotmem : i ∉ (Finset.univ.erase bR).erase i := by simp
        simp only [hnotmem, ↓reduceIte]
        field_simp [hmn]
        ring
      · have hmem : j ∈ (Finset.univ.erase bR).erase i :=
          Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩⟩
        have hne : (Sum.inr i : Fin m ⊕ Fin n) ≠ Sum.inr j := by simp [hij]
        simp only [hmem, ↓reduceIte, hne]
        field_simp [hmn]
        ring

/-- Over any field `R` with `(m : R) + n - 3 ≠ 0`, `completeBridgeInv m n hm hn R` is a right
inverse to `(completeBridgeGraph m n hm hn).adjMatrix R`. -/
theorem adjMatrix_completeBridgeGraph_mul_completeBridgeInv {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (R : Type*) [Field R] (hmn : ((m : R) + n - 3) ≠ 0) :
    (completeBridgeGraph m n hm hn).adjMatrix R * completeBridgeInv m n hm hn R = 1 := by
  ext (i | i) y
  · by_cases hi : i = ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩
    · subst hi; exact mul_completeBridgeInv_inl_bridge hm hn R hmn y
    · exact mul_completeBridgeInv_inl_ne hm hn R hmn hi y
  · by_cases hi : i = ⟨0, hn⟩
    · subst hi; exact mul_completeBridgeInv_inr_bridge hm hn R hmn y
    · exact mul_completeBridgeInv_inr_ne hm hn R hmn hi y

/-- Over any field `R` with `(m : R) + n - 3 ≠ 0`, `((completeBridgeGraph m n hm hn).adjMatrix R)⁻¹`
equals `completeBridgeInv m n hm hn R`. -/
theorem inv_adjMatrix_completeBridgeGraph_eq {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (R : Type*) [Field R] (hmn : ((m : R) + n - 3) ≠ 0) :
    ((completeBridgeGraph m n hm hn).adjMatrix R)⁻¹ = completeBridgeInv m n hm hn R :=
  Matrix.inv_eq_right_inv (adjMatrix_completeBridgeGraph_mul_completeBridgeInv hm hn R hmn)

/-- Diagonal non-bridge entries of `((completeBridgeGraph m n hm hn).adjMatrix R)⁻¹` equal
`-((m + n - 4) / (m + n - 3))`. -/
theorem adjMatrix_completeBridgeGraph_inv_apply_diag {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (R : Type*) [Field R] (hmn : ((m : R) + n - 3) ≠ 0) {x : Fin m ⊕ Fin n}
    (hxL : x ≠ .inl ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩) (hxR : x ≠ .inr ⟨0, hn⟩) :
    ((completeBridgeGraph m n hm hn).adjMatrix R)⁻¹ x x =
      -(((m : R) + n - 4) / ((m : R) + n - 3)) := by
  rw [inv_adjMatrix_completeBridgeGraph_eq hm hn R hmn]
  rcases x with i | i
  · have hi : i ≠ ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ := fun h ↦ hxL (congrArg Sum.inl h)
    rw [completeBridgeInv_inl_inl_ne_ne R hi hi]
    simp only [↓reduceIte]
    field_simp [hmn]
    ring
  · have hi : i ≠ ⟨0, hn⟩ := fun h ↦ hxR (congrArg Sum.inr h)
    rw [completeBridgeInv_inr_inr_ne_ne R hi hi]
    simp only [↓reduceIte]
    field_simp [hmn]
    ring

/-- Off-diagonal same-side non-bridge entries of `((completeBridgeGraph m n hm hn).adjMatrix R)⁻¹`
equal `1 / (m + n - 3)`. -/
theorem adjMatrix_completeBridgeGraph_inv_apply_same_side {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (R : Type*) [Field R] (hmn : ((m : R) + n - 3) ≠ 0) {x y : Fin m ⊕ Fin n}
    (hxL : x ≠ .inl ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩) (hxR : x ≠ .inr ⟨0, hn⟩)
    (hyL : y ≠ .inl ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩) (hyR : y ≠ .inr ⟨0, hn⟩)
    (hxy : x ≠ y) (hside : x.isLeft = y.isLeft) :
    ((completeBridgeGraph m n hm hn).adjMatrix R)⁻¹ x y = 1 / ((m : R) + n - 3) := by
  rw [inv_adjMatrix_completeBridgeGraph_eq hm hn R hmn]
  rcases x with i | i <;> rcases y with j | j
  · have hi : i ≠ ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ := fun h ↦ hxL (congrArg Sum.inl h)
    have hj : j ≠ ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ := fun h ↦ hyL (congrArg Sum.inl h)
    have hij : i ≠ j := fun h ↦ hxy (congrArg Sum.inl h)
    simp [completeBridgeInv_inl_inl_ne_ne R hi hj, hij]
  · simp at hside
  · simp at hside
  · have hi : i ≠ ⟨0, hn⟩ := fun h ↦ hxR (congrArg Sum.inr h)
    have hj : j ≠ ⟨0, hn⟩ := fun h ↦ hyR (congrArg Sum.inr h)
    have hij : i ≠ j := fun h ↦ hxy (congrArg Sum.inr h)
    simp [completeBridgeInv_inr_inr_ne_ne R hi hj, hij]

/-- Cross-side non-bridge entries of `((completeBridgeGraph m n hm hn).adjMatrix R)⁻¹` equal
`-1 / (m + n - 3)`. -/
theorem adjMatrix_completeBridgeGraph_inv_apply_cross_side {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (R : Type*) [Field R] (hmn : ((m : R) + n - 3) ≠ 0) {x y : Fin m ⊕ Fin n}
    (hxL : x ≠ .inl ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩) (hxR : x ≠ .inr ⟨0, hn⟩)
    (hyL : y ≠ .inl ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩) (hyR : y ≠ .inr ⟨0, hn⟩)
    (hside : x.isLeft ≠ y.isLeft) :
    ((completeBridgeGraph m n hm hn).adjMatrix R)⁻¹ x y = -1 / ((m : R) + n - 3) := by
  rw [inv_adjMatrix_completeBridgeGraph_eq hm hn R hmn]
  rcases x with i | i <;> rcases y with j | j
  · exact absurd rfl hside
  · have hi : i ≠ ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ := fun h ↦ hxL (congrArg Sum.inl h)
    have hj : j ≠ ⟨0, hn⟩ := fun h ↦ hyR (congrArg Sum.inr h)
    exact completeBridgeInv_inl_inr_ne_ne R hi hj
  · have hi : i ≠ ⟨0, hn⟩ := fun h ↦ hxR (congrArg Sum.inr h)
    have hj : j ≠ ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ := fun h ↦ hyL (congrArg Sum.inl h)
    exact completeBridgeInv_inr_inl_ne_ne R hi hj
  · exact absurd rfl hside

private lemma finSumFinEquiv_symm_ne_bridges_of_lt_or_gt {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {i : Fin (m + n)} (hi : i.1 < m - 1 ∨ m < i.1) :
    finSumFinEquiv.symm i ≠ .inl ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ ∧
      finSumFinEquiv.symm i ≠ .inr ⟨0, hn⟩ := by
  rcases hi with hil | hir
  · have hi_eq : i = Fin.castAdd n ⟨i.1, by omega⟩ := Fin.ext rfl
    rw [hi_eq, finSumFinEquiv_symm_apply_castAdd]
    refine ⟨?_, by simp⟩
    intro h
    have hval := congrArg (fun x : Fin m ↦ x.1) (Sum.inl.inj h)
    dsimp only at hval
    omega
  · have hi_eq : i = Fin.natAdd m ⟨i.1 - m, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hi_eq, finSumFinEquiv_symm_apply_natAdd]
    refine ⟨by simp, ?_⟩
    intro h
    have hval := congrArg (fun x : Fin n ↦ x.1) (Sum.inr.inj h)
    dsimp only at hval
    omega

private lemma finSumFinEquiv_symm_isLeft_iff {m n : ℕ} (i : Fin (m + n)) :
    (finSumFinEquiv.symm i).isLeft = true ↔ i.1 < m := by
  cases h : finSumFinEquiv.symm i with
  | inl u =>
    have hi : i = finSumFinEquiv (.inl u) := finSumFinEquiv.symm_apply_eq.mp h
    rw [hi, finSumFinEquiv_apply_left]
    simp [u.isLt]
  | inr w =>
    have hi : i = finSumFinEquiv (.inr w) := finSumFinEquiv.symm_apply_eq.mp h
    rw [hi, finSumFinEquiv_apply_right]
    simp

/-- Diagonal non-bridge entries of the `Fin (m + n)`-reindexed inverse
`(Matrix.reindex finSumFinEquiv finSumFinEquiv ((completeBridgeGraph m n hm hn).adjMatrix R))⁻¹`
equal `-((m + n - 4) / (m + n - 3))`. -/
theorem adjMatrix_completeBridgeGraph_reindex_inv_apply_diag {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (R : Type*) [Field R] (hmn : ((m : R) + n - 3) ≠ 0) {i : Fin (m + n)}
    (hi : i.1 < m - 1 ∨ m < i.1) :
    (Matrix.reindex finSumFinEquiv finSumFinEquiv
        ((completeBridgeGraph m n hm hn).adjMatrix R))⁻¹ i i =
      -(((m : R) + n - 4) / ((m : R) + n - 3)) := by
  rw [Matrix.inv_reindex, Matrix.reindex_apply, Matrix.submatrix_apply]
  have hbr := finSumFinEquiv_symm_ne_bridges_of_lt_or_gt hm hn hi
  exact adjMatrix_completeBridgeGraph_inv_apply_diag hm hn R hmn hbr.1 hbr.2

/-- Off-diagonal same-side non-bridge entries of the `Fin (m + n)`-reindexed inverse equal
`1 / (m + n - 3)`. -/
theorem adjMatrix_completeBridgeGraph_reindex_inv_apply_same_side {m n : ℕ} (hm : 1 ≤ m)
    (hn : 1 ≤ n) (R : Type*) [Field R] (hmn : ((m : R) + n - 3) ≠ 0) {i j : Fin (m + n)}
    (hij : i ≠ j) (hside : (i.1 < m - 1 ∧ j.1 < m - 1) ∨ (m < i.1 ∧ m < j.1)) :
    (Matrix.reindex finSumFinEquiv finSumFinEquiv
        ((completeBridgeGraph m n hm hn).adjMatrix R))⁻¹ i j = 1 / ((m : R) + n - 3) := by
  rw [Matrix.inv_reindex, Matrix.reindex_apply, Matrix.submatrix_apply]
  have hi_br := finSumFinEquiv_symm_ne_bridges_of_lt_or_gt hm hn
    (hside.elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.1))
  have hj_br := finSumFinEquiv_symm_ne_bridges_of_lt_or_gt hm hn
    (hside.elim (fun h ↦ Or.inl h.2) (fun h ↦ Or.inr h.2))
  have hsame : (finSumFinEquiv.symm i).isLeft = (finSumFinEquiv.symm j).isLeft := by
    rcases hside with ⟨hi1, hj1⟩ | ⟨hi2, hj2⟩
    · have hiL : (finSumFinEquiv.symm i).isLeft = true :=
        (finSumFinEquiv_symm_isLeft_iff i).mpr (by omega)
      have hjL : (finSumFinEquiv.symm j).isLeft = true :=
        (finSumFinEquiv_symm_isLeft_iff j).mpr (by omega)
      rw [hiL, hjL]
    · have hiF : (finSumFinEquiv.symm i).isLeft = false :=
        Bool.eq_false_iff.mpr fun h ↦ absurd ((finSumFinEquiv_symm_isLeft_iff i).mp h) (by omega)
      have hjF : (finSumFinEquiv.symm j).isLeft = false :=
        Bool.eq_false_iff.mpr fun h ↦ absurd ((finSumFinEquiv_symm_isLeft_iff j).mp h) (by omega)
      rw [hiF, hjF]
  exact adjMatrix_completeBridgeGraph_inv_apply_same_side hm hn R hmn hi_br.1 hi_br.2 hj_br.1
    hj_br.2 (finSumFinEquiv.symm.injective.ne hij) hsame

/-- Cross-side non-bridge entries of the `Fin (m + n)`-reindexed inverse equal
`-1 / (m + n - 3)`. -/
theorem adjMatrix_completeBridgeGraph_reindex_inv_apply_cross_side {m n : ℕ} (hm : 1 ≤ m)
    (hn : 1 ≤ n) (R : Type*) [Field R] (hmn : ((m : R) + n - 3) ≠ 0) {i j : Fin (m + n)}
    (hside : (i.1 < m - 1 ∧ m < j.1) ∨ (m < i.1 ∧ j.1 < m - 1)) :
    (Matrix.reindex finSumFinEquiv finSumFinEquiv
        ((completeBridgeGraph m n hm hn).adjMatrix R))⁻¹ i j = -1 / ((m : R) + n - 3) := by
  rw [Matrix.inv_reindex, Matrix.reindex_apply, Matrix.submatrix_apply]
  have hi_br := finSumFinEquiv_symm_ne_bridges_of_lt_or_gt hm hn
    (hside.elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.1))
  have hj_br := finSumFinEquiv_symm_ne_bridges_of_lt_or_gt hm hn
    (hside.elim (fun h ↦ Or.inr h.2) (fun h ↦ Or.inl h.2))
  have hdiff : (finSumFinEquiv.symm i).isLeft ≠ (finSumFinEquiv.symm j).isLeft := by
    rcases hside with ⟨hi1, hj2⟩ | ⟨hi2, hj1⟩
    · have hiL : (finSumFinEquiv.symm i).isLeft = true :=
        (finSumFinEquiv_symm_isLeft_iff i).mpr (by omega)
      have hjF : (finSumFinEquiv.symm j).isLeft = false :=
        Bool.eq_false_iff.mpr fun h ↦ absurd ((finSumFinEquiv_symm_isLeft_iff j).mp h) (by omega)
      rw [hiL, hjF]
      decide
    · have hiF : (finSumFinEquiv.symm i).isLeft = false :=
        Bool.eq_false_iff.mpr fun h ↦ absurd ((finSumFinEquiv_symm_isLeft_iff i).mp h) (by omega)
      have hjL : (finSumFinEquiv.symm j).isLeft = true :=
        (finSumFinEquiv_symm_isLeft_iff j).mpr (by omega)
      rw [hiF, hjL]
      decide
  exact adjMatrix_completeBridgeGraph_inv_apply_cross_side hm hn R hmn hi_br.1 hi_br.2 hj_br.1
    hj_br.2 hdiff

private lemma real_add_sub_three_ne_zero {m n : ℕ} (hmn : m + n ≠ 3) :
    ((m : ℝ) + n - 3) ≠ 0 := by
  intro h
  apply hmn
  have hnat : ((m + n : ℕ) : ℝ) = 3 := by push_cast; linarith
  exact_mod_cast hnat

/-- Real specialization of `adjMatrix_completeBridgeGraph_inv_apply_diag` under `m + n ≠ 3`. -/
theorem adjMatrix_completeBridgeGraph_inv_apply_diag_real {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hmn : m + n ≠ 3) {x : Fin m ⊕ Fin n}
    (hxL : x ≠ .inl ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩) (hxR : x ≠ .inr ⟨0, hn⟩) :
    ((completeBridgeGraph m n hm hn).adjMatrix ℝ)⁻¹ x x =
      -(((m : ℝ) + n - 4) / ((m : ℝ) + n - 3)) :=
  adjMatrix_completeBridgeGraph_inv_apply_diag hm hn ℝ (real_add_sub_three_ne_zero hmn) hxL hxR

/-- Real specialization of `adjMatrix_completeBridgeGraph_inv_apply_same_side` under
`m + n ≠ 3`. -/
theorem adjMatrix_completeBridgeGraph_inv_apply_same_side_real {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hmn : m + n ≠ 3) {x y : Fin m ⊕ Fin n}
    (hxL : x ≠ .inl ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩) (hxR : x ≠ .inr ⟨0, hn⟩)
    (hyL : y ≠ .inl ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩) (hyR : y ≠ .inr ⟨0, hn⟩)
    (hxy : x ≠ y) (hside : x.isLeft = y.isLeft) :
    ((completeBridgeGraph m n hm hn).adjMatrix ℝ)⁻¹ x y = 1 / ((m : ℝ) + n - 3) :=
  adjMatrix_completeBridgeGraph_inv_apply_same_side hm hn ℝ (real_add_sub_three_ne_zero hmn)
    hxL hxR hyL hyR hxy hside

/-- Real specialization of `adjMatrix_completeBridgeGraph_inv_apply_cross_side` under
`m + n ≠ 3`. -/
theorem adjMatrix_completeBridgeGraph_inv_apply_cross_side_real {m n : ℕ} (hm : 1 ≤ m)
    (hn : 1 ≤ n) (hmn : m + n ≠ 3) {x y : Fin m ⊕ Fin n}
    (hxL : x ≠ .inl ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩) (hxR : x ≠ .inr ⟨0, hn⟩)
    (hyL : y ≠ .inl ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩) (hyR : y ≠ .inr ⟨0, hn⟩)
    (hside : x.isLeft ≠ y.isLeft) :
    ((completeBridgeGraph m n hm hn).adjMatrix ℝ)⁻¹ x y = -1 / ((m : ℝ) + n - 3) :=
  adjMatrix_completeBridgeGraph_inv_apply_cross_side hm hn ℝ (real_add_sub_three_ne_zero hmn)
    hxL hxR hyL hyR hside

/-- Real specialization of `adjMatrix_completeBridgeGraph_reindex_inv_apply_diag` under
`m + n ≠ 3`. -/
theorem adjMatrix_completeBridgeGraph_reindex_inv_apply_diag_real {m n : ℕ} (hm : 1 ≤ m)
    (hn : 1 ≤ n) (hmn : m + n ≠ 3) {i : Fin (m + n)} (hi : i.1 < m - 1 ∨ m < i.1) :
    (Matrix.reindex finSumFinEquiv finSumFinEquiv
        ((completeBridgeGraph m n hm hn).adjMatrix ℝ))⁻¹ i i =
      -(((m : ℝ) + n - 4) / ((m : ℝ) + n - 3)) :=
  adjMatrix_completeBridgeGraph_reindex_inv_apply_diag hm hn ℝ (real_add_sub_three_ne_zero hmn) hi

/-- Real specialization of `adjMatrix_completeBridgeGraph_reindex_inv_apply_same_side` under
`m + n ≠ 3`. -/
theorem adjMatrix_completeBridgeGraph_reindex_inv_apply_same_side_real {m n : ℕ} (hm : 1 ≤ m)
    (hn : 1 ≤ n) (hmn : m + n ≠ 3) {i j : Fin (m + n)} (hij : i ≠ j)
    (hside : (i.1 < m - 1 ∧ j.1 < m - 1) ∨ (m < i.1 ∧ m < j.1)) :
    (Matrix.reindex finSumFinEquiv finSumFinEquiv
        ((completeBridgeGraph m n hm hn).adjMatrix ℝ))⁻¹ i j = 1 / ((m : ℝ) + n - 3) :=
  adjMatrix_completeBridgeGraph_reindex_inv_apply_same_side hm hn ℝ
    (real_add_sub_three_ne_zero hmn) hij hside

/-- Real specialization of `adjMatrix_completeBridgeGraph_reindex_inv_apply_cross_side` under
`m + n ≠ 3`. -/
theorem adjMatrix_completeBridgeGraph_reindex_inv_apply_cross_side_real {m n : ℕ} (hm : 1 ≤ m)
    (hn : 1 ≤ n) (hmn : m + n ≠ 3) {i j : Fin (m + n)}
    (hside : (i.1 < m - 1 ∧ m < j.1) ∨ (m < i.1 ∧ j.1 < m - 1)) :
    (Matrix.reindex finSumFinEquiv finSumFinEquiv
        ((completeBridgeGraph m n hm hn).adjMatrix ℝ))⁻¹ i j = -1 / ((m : ℝ) + n - 3) :=
  adjMatrix_completeBridgeGraph_reindex_inv_apply_cross_side hm hn ℝ
    (real_add_sub_three_ne_zero hmn) hside

end BridgeInverse

/-! ### 3. Determinant of Suspension Graphs `S(m,n)` -/

section SuspensionDeterminant

private lemma suspensionVec_quadForm_completeBridgeInv {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (∑ x : Fin m ⊕ Fin n, ∑ y : Fin m ⊕ Fin n,
        suspensionVec m n hm hn ℚ x *
          (completeBridgeInv m n hm hn ℚ x y * suspensionVec m n hm hn ℚ y)) =
      (((m : ℚ) - 1) ^ 2 - 2 * ((m : ℚ) - 1) * ((n : ℚ) - 1) + ((n : ℚ) - 1) ^ 2) /
          ((m : ℚ) + n - 3) -
        (((m : ℚ) - 1) + ((n : ℚ) - 1)) := by
  let bL : Fin m := ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩
  let bR : Fin n := ⟨0, hn⟩
  have hsumL (g : Fin m → ℚ) :
      (∑ i : Fin m, suspensionVec m n hm hn ℚ (.inl i) * g i) =
        ∑ i ∈ Finset.univ.erase bL, g i := by
    have hite : (∑ i : Fin m, suspensionVec m n hm hn ℚ (.inl i) * g i) =
        ∑ i : Fin m, if i ≠ bL then g i else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [suspensionVec_inl]
      by_cases hi : i = bL <;> simp [hi, bL]
    rw [hite, ← Finset.sum_filter, Finset.filter_ne']
  have hsumR (g : Fin n → ℚ) :
      (∑ i : Fin n, suspensionVec m n hm hn ℚ (.inr i) * g i) =
        ∑ i ∈ Finset.univ.erase bR, g i := by
    have hite : (∑ i : Fin n, suspensionVec m n hm hn ℚ (.inr i) * g i) =
        ∑ i : Fin n, if i ≠ bR then g i else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [suspensionVec_inr]
      by_cases hi : i = bR <;> simp [hi, bR]
    rw [hite, ← Finset.sum_filter, Finset.filter_ne']
  have hsum_inl := sum_completeBridgeInv_inl_of_forall_ne hm hn ℚ (Finset.univ.erase bL)
    fun j hj ↦ (Finset.mem_erase.mp hj).1
  have hsum_inr := sum_completeBridgeInv_inr_of_forall_ne hm hn ℚ (Finset.univ.erase bR)
    fun j hj ↦ (Finset.mem_erase.mp hj).1
  have hcardL : ((Finset.univ.erase bL).card : ℚ) = (m : ℚ) - 1 := by
    rw [card_finset_univ_erase_fin, Nat.cast_sub hm, Nat.cast_one]
  have hcardR : ((Finset.univ.erase bR).card : ℚ) = (n : ℚ) - 1 := by
    rw [card_finset_univ_erase_fin, Nat.cast_sub hn, Nat.cast_one]
  have hinnerL (i : Fin m) (hi : i ≠ bL) :
      (∑ y : Fin m ⊕ Fin n,
          completeBridgeInv m n hm hn ℚ (.inl i) y * suspensionVec m n hm hn ℚ y) =
        ((m : ℚ) - 1) / ((m : ℚ) + n - 3) - 1 - ((n : ℚ) - 1) / ((m : ℚ) + n - 3) := by
    rw [Fintype.sum_sum_type]
    have hL1 : (∑ j : Fin m, completeBridgeInv m n hm hn ℚ (.inl i) (.inl j) *
          suspensionVec m n hm hn ℚ (.inl j)) =
        ((m : ℚ) - 1) * (1 / ((m : ℚ) + n - 3)) - 1 := by
      have hcomm : (∑ j : Fin m, completeBridgeInv m n hm hn ℚ (.inl i) (.inl j) *
            suspensionVec m n hm hn ℚ (.inl j)) =
          ∑ j ∈ Finset.univ.erase bL, completeBridgeInv m n hm hn ℚ (.inl j) (.inl i) := by
        rw [← hsumL]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hsym := congrFun (congrFun (completeBridgeInv_transpose (hm := hm) (hn := hn) ℚ)
          (.inl j)) (.inl i)
        simp only [Matrix.transpose_apply] at hsym
        rw [hsym, mul_comm]
      have hmem : i ∈ Finset.univ.erase bL := Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩
      rw [hcomm, hsum_inl.1 i hi, hcardL]
      simp [hmem]
    have hR1 : (∑ j : Fin n, completeBridgeInv m n hm hn ℚ (.inl i) (.inr j) *
          suspensionVec m n hm hn ℚ (.inr j)) =
        ((n : ℚ) - 1) * (-1 / ((m : ℚ) + n - 3)) := by
      have hcomm : (∑ j : Fin n, completeBridgeInv m n hm hn ℚ (.inl i) (.inr j) *
            suspensionVec m n hm hn ℚ (.inr j)) =
          ∑ j ∈ Finset.univ.erase bR, completeBridgeInv m n hm hn ℚ (.inr j) (.inl i) := by
        rw [← hsumR]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hsym := congrFun (congrFun (completeBridgeInv_transpose (hm := hm) (hn := hn) ℚ)
          (.inr j)) (.inl i)
        simp only [Matrix.transpose_apply] at hsym
        rw [hsym, mul_comm]
      rw [hcomm, hsum_inr.1 i hi, hcardR]
    rw [hL1, hR1]
    ring
  have hinnerR (i : Fin n) (hi : i ≠ bR) :
      (∑ y : Fin m ⊕ Fin n,
          completeBridgeInv m n hm hn ℚ (.inr i) y * suspensionVec m n hm hn ℚ y) =
        ((n : ℚ) - 1) / ((m : ℚ) + n - 3) - 1 - ((m : ℚ) - 1) / ((m : ℚ) + n - 3) := by
    rw [Fintype.sum_sum_type]
    have hL1 : (∑ j : Fin m, completeBridgeInv m n hm hn ℚ (.inr i) (.inl j) *
          suspensionVec m n hm hn ℚ (.inl j)) =
        ((m : ℚ) - 1) * (-1 / ((m : ℚ) + n - 3)) := by
      have hcomm : (∑ j : Fin m, completeBridgeInv m n hm hn ℚ (.inr i) (.inl j) *
            suspensionVec m n hm hn ℚ (.inl j)) =
          ∑ j ∈ Finset.univ.erase bL, completeBridgeInv m n hm hn ℚ (.inl j) (.inr i) := by
        rw [← hsumL]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hsym := congrFun (congrFun (completeBridgeInv_transpose (hm := hm) (hn := hn) ℚ)
          (.inl j)) (.inr i)
        simp only [Matrix.transpose_apply] at hsym
        rw [hsym, mul_comm]
      rw [hcomm, hsum_inl.2.2.2 i hi, hcardL]
    have hR1 : (∑ j : Fin n, completeBridgeInv m n hm hn ℚ (.inr i) (.inr j) *
          suspensionVec m n hm hn ℚ (.inr j)) =
        ((n : ℚ) - 1) * (1 / ((m : ℚ) + n - 3)) - 1 := by
      have hcomm : (∑ j : Fin n, completeBridgeInv m n hm hn ℚ (.inr i) (.inr j) *
            suspensionVec m n hm hn ℚ (.inr j)) =
          ∑ j ∈ Finset.univ.erase bR, completeBridgeInv m n hm hn ℚ (.inr j) (.inr i) := by
        rw [← hsumR]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hsym := congrFun (congrFun (completeBridgeInv_transpose (hm := hm) (hn := hn) ℚ)
          (.inr j)) (.inr i)
        simp only [Matrix.transpose_apply] at hsym
        rw [hsym, mul_comm]
      have hmem : i ∈ Finset.univ.erase bR := Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩
      rw [hcomm, hsum_inr.2.2.2 i hi, hcardR]
      simp [hmem]
    rw [hL1, hR1]
    ring
  simp_rw [← Finset.mul_sum]
  rw [Fintype.sum_sum_type, hsumL, hsumR]
  have hL_tot :
      (∑ i ∈ Finset.univ.erase bL, ∑ y : Fin m ⊕ Fin n,
          completeBridgeInv m n hm hn ℚ (.inl i) y * suspensionVec m n hm hn ℚ y) =
        ((m : ℚ) - 1) *
          (((m : ℚ) - 1) / ((m : ℚ) + n - 3) - 1 - ((n : ℚ) - 1) / ((m : ℚ) + n - 3)) := by
    rw [Finset.sum_congr rfl fun i hi ↦ hinnerL i (Finset.mem_erase.mp hi).1,
      Finset.sum_const, nsmul_eq_mul, hcardL]
  have hR_tot :
      (∑ i ∈ Finset.univ.erase bR, ∑ y : Fin m ⊕ Fin n,
          completeBridgeInv m n hm hn ℚ (.inr i) y * suspensionVec m n hm hn ℚ y) =
        ((n : ℚ) - 1) *
          (((n : ℚ) - 1) / ((m : ℚ) + n - 3) - 1 - ((m : ℚ) - 1) / ((m : ℚ) + n - 3)) := by
    rw [Finset.sum_congr rfl fun i hi ↦ hinnerR i (Finset.mem_erase.mp hi).1,
      Finset.sum_const, nsmul_eq_mul, hcardR]
  rw [hL_tot, hR_tot]
  ring

private lemma det_adjMatrix_suspensionGraph_rat_of_add_ne_three {m n : ℕ} (hm : 1 ≤ m)
    (hn : 1 ≤ n) (hmn : m + n ≠ 3) :
    ((suspensionGraph m n hm hn).adjMatrix ℚ).det =
      (-1 : ℚ) ^ (m + n) * (4 * (m : ℚ) * n - 5 * ((m : ℚ) + n) + 6) := by
  have hmnQ : ((m : ℚ) + n - 3) ≠ 0 := by
    intro h
    apply hmn
    have hnat : ((m + n : ℕ) : ℚ) = 3 := by push_cast; linarith
    exact_mod_cast hnat
  let v := suspensionVec m n hm hn ℚ
  let A := (completeBridgeGraph m n hm hn).adjMatrix ℚ
  let G := completeBridgeInv m n hm hn ℚ
  have hmul : A * G = 1 := adjMatrix_completeBridgeGraph_mul_completeBridgeInv hm hn ℚ hmnQ
  have hB : A * G * Matrix.replicateCol Unit v = Matrix.replicateCol Unit v := by
    rw [hmul, Matrix.one_mul]
  rw [adjMatrix_suspensionGraph_fromBlocks, Matrix.det_fromBlocks_of_mul_eq_right _ _ hB]
  have hschur :
      (0 - Matrix.replicateRow Unit v * G * Matrix.replicateCol Unit v).det =
        -(∑ x : Fin m ⊕ Fin n, ∑ y : Fin m ⊕ Fin n, v x * (G x y * v y)) := by
    rw [Matrix.det_unique]
    simp only [Matrix.sub_apply, Matrix.zero_apply, zero_sub, Matrix.mul_apply,
      Matrix.replicateRow_apply, Matrix.replicateCol_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    ring
  rw [hschur, suspensionVec_quadForm_completeBridgeInv hm hn]
  change A.det * _ = _
  rw [show A = (completeBridgeGraph m n hm hn).adjMatrix ℚ from rfl,
    det_adjMatrix_completeBridgeGraph hm hn ℚ]
  have hpow : (-1 : ℚ) ^ (m + n) = (-1 : ℚ) ^ (m + n - 1) * (-1 : ℚ) := by
    rw [← pow_succ, show m + n - 1 + 1 = m + n by omega]
  rw [hpow]
  field_simp [hmnQ]
  ring

private lemma det_adjMatrix_suspensionGraph_two_one :
    ((suspensionGraph 2 1 (by decide) (by decide)).adjMatrix ℤ).det = 1 := by
  let e : (Fin 2 ⊕ Fin 1) ⊕ Unit ≃ Fin 4 :=
    { toFun
        | .inl (.inl 0) => 0
        | .inl (.inl 1) => 1
        | .inl (.inr 0) => 2
        | .inr () => 3
      invFun
        | 0 => .inl (.inl 0)
        | 1 => .inl (.inl 1)
        | 2 => .inl (.inr 0)
        | 3 => .inr ()
      left_inv := by
        rintro ((i | i) | ⟨⟩)
        · fin_cases i <;> rfl
        · fin_cases i; rfl
        · rfl
      right_inv := by
        intro i
        fin_cases i <;> rfl }
  rw [← Matrix.det_reindex_self e]
  decide

private lemma det_adjMatrix_suspensionGraph_one_two :
    ((suspensionGraph 1 2 (by decide) (by decide)).adjMatrix ℤ).det = 1 := by
  let e : (Fin 1 ⊕ Fin 2) ⊕ Unit ≃ Fin 4 :=
    { toFun
        | .inl (.inl 0) => 0
        | .inl (.inr 0) => 1
        | .inl (.inr 1) => 2
        | .inr () => 3
      invFun
        | 0 => .inl (.inl 0)
        | 1 => .inl (.inr 0)
        | 2 => .inl (.inr 1)
        | 3 => .inr ()
      left_inv := by
        rintro ((i | i) | ⟨⟩)
        · fin_cases i; rfl
        · fin_cases i <;> rfl
        · rfl
      right_inv := by
        intro i
        fin_cases i <;> rfl }
  rw [← Matrix.det_reindex_self e]
  decide

private lemma det_adjMatrix_suspensionGraph_int {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ((suspensionGraph m n hm hn).adjMatrix ℤ).det =
      (-1 : ℤ) ^ (m + n) * (4 * (m : ℤ) * n - 5 * ((m : ℤ) + n) + 6) := by
  by_cases hmn : m + n = 3
  · have hcases : (m = 2 ∧ n = 1) ∨ (m = 1 ∧ n = 2) := by omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [det_adjMatrix_suspensionGraph_two_one]
    · simp [det_adjMatrix_suspensionGraph_one_two]
  · have hQ := det_adjMatrix_suspensionGraph_rat_of_add_ne_three hm hn hmn
    have hmap : ((suspensionGraph m n hm hn).adjMatrix ℚ).det =
        (((suspensionGraph m n hm hn).adjMatrix ℤ).det : ℚ) :=
      (map_det_adjMatrix _ (Int.castRingHom ℚ)).symm
    rw [hmap] at hQ
    exact Int.cast_injective (hQ.trans (by push_cast; rfl))

/-- Over any commutative ring `R`, the adjacency matrix of the suspension graph
`suspensionGraph m n hm hn` has determinant `(-1) ^ (m + n) * (4 * m * n - 5 * (m + n) + 6)`. -/
theorem det_adjMatrix_suspensionGraph {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (R : Type*) [CommRing R] :
    ((suspensionGraph m n hm hn).adjMatrix R).det =
      (-1 : R) ^ (m + n) * (4 * (m : R) * n - 5 * ((m : R) + n) + 6) := by
  have hZ := congrArg (Int.castRingHom R) (det_adjMatrix_suspensionGraph_int hm hn)
  rw [map_det_adjMatrix] at hZ
  simpa using hZ

end SuspensionDeterminant

/-! ### 4. Section 2 Concrete Examples (`B_{4,3}`, `S(4,3)`) and Printed-Matrix Analysis -/

section Section2Examples

/-- Determinant of the adjacency matrix of `S(4,3)` over `ℤ`: `det A(S(4,3)) = -19`. -/
theorem det_adjMatrix_suspensionGraph_four_three :
    ((suspensionGraph 4 3 (by decide) (by decide)).adjMatrix ℤ).det = -19 := by
  rw [det_adjMatrix_suspensionGraph (by decide) (by decide) ℤ]
  norm_num

/-- Explicit `7 × 7` rational inverse matrix of `A(B_{4,3})` (`printedBridgeFourThreeInvMatrix`). -/
def printedBridgeFourThreeInvMatrix : Matrix (Fin 7) (Fin 7) ℚ :=
  Matrix.of fun i j ↦ match i.1 with
    | 0 => ![-3 / 4, 1 / 4, 1 / 4, 1 / 2, 1 / 4, -1 / 4, -1 / 4] j
    | 1 => ![1 / 4, -3 / 4, 1 / 4, 1 / 2, 1 / 4, -1 / 4, -1 / 4] j
    | 2 => ![1 / 4, 1 / 4, -3 / 4, 1 / 2, 1 / 4, -1 / 4, -1 / 4] j
    | 3 => ![1 / 2, 1 / 2, 1 / 2, -1, -1 / 2, 1 / 2, 1 / 2] j
    | 4 => ![1 / 4, 1 / 4, 1 / 4, -1 / 2, -3 / 4, 3 / 4, 3 / 4] j
    | 5 => ![-1 / 4, -1 / 4, -1 / 4, 1 / 2, 3 / 4, -3 / 4, 1 / 4] j
    | _ => ![-1 / 4, -1 / 4, -1 / 4, 1 / 2, 3 / 4, 1 / 4, -3 / 4] j

/-- Definitional expansion of `printedBridgeFourThreeInvMatrix`. -/
theorem printedBridgeFourThreeInvMatrix_def :
    printedBridgeFourThreeInvMatrix =
      Matrix.of fun i j ↦ match i.1 with
        | 0 => ![-3 / 4, 1 / 4, 1 / 4, 1 / 2, 1 / 4, -1 / 4, -1 / 4] j
        | 1 => ![1 / 4, -3 / 4, 1 / 4, 1 / 2, 1 / 4, -1 / 4, -1 / 4] j
        | 2 => ![1 / 4, 1 / 4, -3 / 4, 1 / 2, 1 / 4, -1 / 4, -1 / 4] j
        | 3 => ![1 / 2, 1 / 2, 1 / 2, -1, -1 / 2, 1 / 2, 1 / 2] j
        | 4 => ![1 / 4, 1 / 4, 1 / 4, -1 / 2, -3 / 4, 3 / 4, 3 / 4] j
        | 5 => ![-1 / 4, -1 / 4, -1 / 4, 1 / 2, 3 / 4, -3 / 4, 1 / 4] j
        | _ => ![-1 / 4, -1 / 4, -1 / 4, 1 / 2, 3 / 4, 1 / 4, -3 / 4] j :=
  rfl

/-- All `49` entries of the `Fin 7`-reindexed inverse of `A(B_{4,3})` over `ℚ` coincide with
`printedBridgeFourThreeInvMatrix`. -/
theorem reindex_inv_adjMatrix_completeBridgeGraph_four_three :
    Matrix.reindex finSumFinEquiv finSumFinEquiv
        (((completeBridgeGraph 4 3 (by decide) (by decide)).adjMatrix ℚ)⁻¹) =
      printedBridgeFourThreeInvMatrix := by
  rw [inv_adjMatrix_completeBridgeGraph_eq (by decide) (by decide) ℚ (by norm_num)]
  ext i j
  obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  rcases x with u | u <;> rcases y with v | v <;> fin_cases u <;> fin_cases v <;>
    norm_num [completeBridgeInv_def, printedBridgeFourThreeInvMatrix_def]

/-- Entrywise agreement of `(Matrix.reindex finSumFinEquiv finSumFinEquiv ((completeBridgeGraph 4 3
_ _).adjMatrix ℚ))⁻¹` with `printedBridgeFourThreeInvMatrix`. -/
theorem adjMatrix_completeBridgeGraph_four_three_inv_apply (i j : Fin 7) :
    (Matrix.reindex finSumFinEquiv finSumFinEquiv
        ((completeBridgeGraph 4 3 (by decide) (by decide)).adjMatrix ℚ))⁻¹ i j =
      printedBridgeFourThreeInvMatrix i j := by
  rw [Matrix.inv_reindex, reindex_inv_adjMatrix_completeBridgeGraph_four_three]

/-- Exact `8 × 8` matrix display for `A(S(4,3))`, where entries `(3, 4)` and `(4, 3)` (1-based
`(4, 5)` and `(5, 4)`) are `0`. -/
def printedSuspensionFourThreeMatrix : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of fun i j ↦ match i.1 with
    | 0 => ![0, 1, 1, 1, 0, 0, 0, 1] j
    | 1 => ![1, 0, 1, 1, 0, 0, 0, 1] j
    | 2 => ![1, 1, 0, 1, 0, 0, 0, 1] j
    | 3 => ![1, 1, 1, 0, 0, 0, 0, 0] j
    | 4 => ![0, 0, 0, 0, 0, 1, 1, 0] j
    | 5 => ![0, 0, 0, 0, 1, 0, 1, 1] j
    | 6 => ![0, 0, 0, 0, 1, 1, 0, 1] j
    | _ => ![1, 1, 1, 0, 0, 1, 1, 0] j

/-- Definitional expansion of `printedSuspensionFourThreeMatrix`. -/
theorem printedSuspensionFourThreeMatrix_def :
    printedSuspensionFourThreeMatrix =
      Matrix.of fun i j ↦ match i.1 with
        | 0 => ![0, 1, 1, 1, 0, 0, 0, 1] j
        | 1 => ![1, 0, 1, 1, 0, 0, 0, 1] j
        | 2 => ![1, 1, 0, 1, 0, 0, 0, 1] j
        | 3 => ![1, 1, 1, 0, 0, 0, 0, 0] j
        | 4 => ![0, 0, 0, 0, 0, 1, 1, 0] j
        | 5 => ![0, 0, 0, 0, 1, 0, 1, 1] j
        | 6 => ![0, 0, 0, 0, 1, 1, 0, 1] j
        | _ => ![1, 1, 1, 0, 0, 1, 1, 0] j :=
  rfl

/-- The printed `8 × 8` matrix `printedSuspensionFourThreeMatrix` is singular (`det = 0`), because
row 8 equals the sum of rows 4 and 5. -/
theorem det_printedSuspensionFourThreeMatrix_eq_zero :
    printedSuspensionFourThreeMatrix.det = 0 := by
  let v : Fin 8 → ℤ := ![0, 0, 0, 1, 1, 0, 0, -1]
  have hv : printedSuspensionFourThreeMatrix *ᵥ v = 0 := by
    ext i
    fin_cases i <;> decide
  have hv7 : v 7 ∈ nonZeroDivisors ℤ := by simp [v]
  exact Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors hv hv7

/-- The printed `8 × 8` matrix for `A(S(4,3))` has determinant `0 ≠ -19`. -/
theorem printedSuspensionFourThreeMatrix_det_ne_adjMatrix_suspensionGraph :
    printedSuspensionFourThreeMatrix.det ≠
      ((suspensionGraph 4 3 (by decide) (by decide)).adjMatrix ℤ).det := by
  rw [det_printedSuspensionFourThreeMatrix_eq_zero, det_adjMatrix_suspensionGraph_four_three]
  norm_num

/-- Entrywise comparison showing that `printedSuspensionFourThreeMatrix` agrees with the reindexed
adjacency matrix of `suspensionGraph 4 3` at every entry except `(3, 4)` and `(4, 3)`. -/
theorem printedSuspensionFourThreeMatrix_eq_ite_adjMatrix_suspensionGraph :
    let eUnit : Unit ≃ Fin 1 :=
      { toFun := fun _ ↦ 0
        invFun := fun _ ↦ ()
        left_inv := fun _ ↦ rfl
        right_inv := fun x ↦ (Fin.eq_zero x).symm }
    let e : (Fin 4 ⊕ Fin 3) ⊕ Unit ≃ Fin 8 :=
      (Equiv.sumCongr (finSumFinEquiv (m := 4) (n := 3)) eUnit).trans
        (finSumFinEquiv (m := 7) (n := 1))
    ∀ i j : Fin 8,
      printedSuspensionFourThreeMatrix i j =
        if (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3) then 0
        else
          Matrix.reindex e e ((suspensionGraph 4 3 (by decide) (by decide)).adjMatrix ℤ) i j := by
  intro eUnit e i j
  fin_cases i <;> fin_cases j <;> decide

end Section2Examples

end Papers.arxiv_2011_08938
