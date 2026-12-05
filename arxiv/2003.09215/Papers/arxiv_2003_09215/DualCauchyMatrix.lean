module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Rui Xiong, "Schur Polynomials through Lindström Gessel Viennot Lemma", arXiv:2003.09215 (v1),
https://arxiv.org/abs/2003.09215v1. Original paper copyright (c) 2020 Rui Xiong, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_2003_09215.DualCauchyGraph
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.Localization.FractionRing
import TauCeti.GroupTheory.Perm.Inversion

/-!
# Dual Cauchy Matrix `(*)` and Determinant Factorization (`arXiv:2003.09215`)

Formalization of the `(n + m) × (n + m)` matrix `(*)` in Section 5 (*Dual Cauchy identity*,
lines 290–297) of Rui Xiong, *Schur Polynomials through Lindström Gessel Viennot Lemma*
(`arXiv:2003.09215v1`, `SchurPolynomialsThroughLGVLemma.tex`),
identifying the cutoff LGV matrix on `dualCauchyCutoffDigraph n m` with `(dualCauchyStarMatrix)ᵀ`
and evaluating `(-1)^(m * n) * det(dualCauchyStarMatrix x y)`.

## Main declarations

* `dualCauchyStarMatrix`, `dualCauchyStarMatrix_def`: the `(n + m) × (n + m)` matrix `(*)` with
  columns `(x_j^{m + n - 1 - i})` (`1 ≤ j ≤ n`) and `((-y_j)^i)` (`1 ≤ j ≤ m`).
* `dualCauchyCutoffPathWeightSum_eq_starMatrix_transpose`: entrywise equality between the dual
  Cauchy LGV matrix and `(dualCauchyStarMatrix x y)ᵀ`.
* `det_dualCauchyStarMatrix`: evaluation of `(-1)^(m * n) * (dualCauchyStarMatrix x y).det` as
  `(∏_{i < j} (x_i - x_j)) * (∏_{i < j} (y_i - y_j)) * (∏_{i, j} (1 + x_i * y_j))`.

## Formalization Notes

* In `SchurPolynomialsThroughLGVLemma.tex` (`arXiv:2003.09215v1`),
  line 293 writes `(-y_n)^{m+n-1}` instead of `(-y_1)^{m+n-1}` in the bottom-right entry of `(*)`,
  and lines 290–296 omit the sign factor `(-1)^{m n}` on `\det(*)`.
-/

@[expose] public section

namespace Papers.arxiv_2003_09215

open Finset

section DualCauchyMatrix

/-- The `(n + m) × (n + m)` matrix `(*)` on lines 290–294 of `arXiv:2003.09215v1`, whose first
`n` columns are `(x_j^{m + n - 1 - i})_{0 ≤ i < n + m}` and whose last `m` columns are
`((-y_j)^i)_{0 ≤ i < n + m}`. -/
def dualCauchyStarMatrix {R : Type*} [Ring R] {n m : ℕ} (x : Fin n → R) (y : Fin m → R) :
    Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) R :=
  Matrix.of fun r c ↦
    let idx : ℕ := (finSumFinEquiv r : ℕ)
    match c with
    | .inl i => x i ^ (m + n - 1 - idx)
    | .inr j => (-y j) ^ idx

theorem dualCauchyStarMatrix_def {R : Type*} [Ring R] {n m : ℕ} (x : Fin n → R) (y : Fin m → R) :
    dualCauchyStarMatrix x y =
      Matrix.of fun r c ↦
        let idx : ℕ := (finSumFinEquiv r : ℕ)
        match c with
        | .inl i => x i ^ (m + n - 1 - idx)
        | .inr j => (-y j) ^ idx := rfl

/-- Entrywise identification of the dual Cauchy LGV matrix with `(dualCauchyStarMatrix x' y')ᵀ`. -/
theorem dualCauchyCutoffPathWeightSum_eq_starMatrix_transpose {R : Type*} [CommRing R]
    {n m : ℕ} (x y : ℤ → R)
    (hx : ∀ k : ℤ, (n : ℤ) + 1 ≤ k → x k = 0)
    (hy : ∀ k : ℤ, (m : ℤ) + 1 ≤ k → y k = 0) :
    (Matrix.of fun c r : Fin n ⊕ Fin m ↦
      dualCauchyCutoffPathWeightSum n m x y (dcCutoffSource n m c) (dcCutoffTarget n m r)) =
      (dualCauchyStarMatrix (fun i : Fin n ↦ x ((i : ℤ) + 1))
        (fun j : Fin m ↦ y ((j : ℤ) + 1))).transpose := by
  classical
  have hQ := Digraph.isAcyclic_iff_quiverIsAcyclic.mp (isAcyclic_dualCauchyCutoffDigraph n m)
  ext c r
  simp only [Matrix.of_apply, Matrix.transpose_apply, dualCauchyStarMatrix_def,
    dualCauchyCutoffPathWeightSum_def, TauCeti.totalPathWeight_def,
    ← Finset.sum_coe_sort (TauCeti.arrowWalkFinset hQ _ _)]
  have hr_lt : (finSumFinEquiv r : ℕ) < n + m := (finSumFinEquiv r).isLt
  cases c with
  | inl i =>
    have hu : (dcCutoffSource n m (.inl i)).1.2 ≤ n := by
      have := i.isLt; rw [dcCutoffSource_coe, dcSource_inl]; omega
    have hv : (dcCutoffTarget n m r).1.2 = (n : ℤ) + 1 := rfl
    let e := dcLowerWalkEquiv hu hv
    have _ := @Fintype.ofFinite _ (TauCeti.finite_arrowWalk_of_isAcyclic hQ
      (dcCutoffSource n m (.inl i)) (dcCutoffTarget n m r))
    have _ := @Fintype.ofFinite _ (finite_latticeWalk
      (dcCutoffSource n m (.inl i)).1 ((dcCutoffTarget n m r).1.1, (n : ℤ)))
    let eFin : ↥(TauCeti.arrowWalkFinset hQ (dcCutoffSource n m (.inl i))
        (dcCutoffTarget n m r)) ≃
        TauCeti.ArrowWalk latticeDigraph.AdjHom
          (dcCutoffSource n m (.inl i)).1 ((dcCutoffTarget n m r).1.1, (n : ℤ)) :=
      ⟨fun p ↦ e p.1, fun q ↦ ⟨e.symm q, TauCeti.mem_arrowWalkFinset hQ _⟩,
        fun p ↦ Subtype.ext (e.symm_apply_apply p.1), fun q ↦ e.apply_symm_apply q⟩
    rw [Fintype.sum_equiv eFin _ (fun q ↦ latticeWalkWeight (mainWeight x) q) fun p ↦ by
        exact (pathWeight_dcLowerWalkEquiv x y hu hv p.1).symm,
      ← finsum_eq_sum_of_fintype, ← latticePathWeightSum_eq_finsum]
    have hi_le : (1 : ℤ) ≤ (i : ℤ) + 1 ∧ (i : ℤ) + 1 ≤ n := by have := i.isLt; omega
    have hpt1 : (dcCutoffSource n m (.inl i)).1 = (1, (i : ℤ) + 1) := rfl
    have hpt2 : ((dcCutoffTarget n m r).1.1, (n : ℤ)) =
        (((m + n - 1 - (finSumFinEquiv r : ℕ) : ℕ) : ℤ) + 1, (n : ℤ)) := by
      rw [dcCutoffTarget_coe, dcTarget_def]
      ext <;> [omega; rfl]
    rw [hpt1, hpt2, latticePathWeightSum_mainWeight_one_t_nat_eq_pow x _ hi_le.2 hx]
  | inr j =>
    have hu : (n : ℤ) + 2 ≤ (dcCutoffSource n m (.inr j)).1.2 := by
      have := j.isLt; rw [dcCutoffSource_coe, dcSource_inr]; omega
    have hv : (dcCutoffTarget n m r).1.2 = (n : ℤ) + 1 := rfl
    let e := dcUpperWalkEquiv hu hv
    have _ := @Fintype.ofFinite _ (TauCeti.finite_arrowWalk_of_isAcyclic hQ
      (dcCutoffSource n m (.inr j)) (dcCutoffTarget n m r))
    have _ := @Fintype.ofFinite _ (finite_latticeWalk
      (reflUpper n m (dcCutoffSource n m (.inr j)).1)
      (reflUpper n m ((dcCutoffTarget n m r).1.1, (n : ℤ) + 2)))
    let eFin : ↥(TauCeti.arrowWalkFinset hQ (dcCutoffSource n m (.inr j))
        (dcCutoffTarget n m r)) ≃
        TauCeti.ArrowWalk latticeDigraph.AdjHom
          (reflUpper n m (dcCutoffSource n m (.inr j)).1)
          (reflUpper n m ((dcCutoffTarget n m r).1.1, (n : ℤ) + 2)) :=
      ⟨fun p ↦ e p.1, fun q ↦ ⟨e.symm q, TauCeti.mem_arrowWalkFinset hQ _⟩,
        fun p ↦ Subtype.ext (e.symm_apply_apply p.1), fun q ↦ e.apply_symm_apply q⟩
    rw [Fintype.sum_equiv eFin _ (fun q ↦ latticeWalkWeight (mainWeight (-y)) q) fun p ↦ by
        exact (pathWeight_dcUpperWalkEquiv x y hu hv p.1).symm,
      ← finsum_eq_sum_of_fintype, ← latticePathWeightSum_eq_finsum]
    have hj_le : (j : ℤ) + 1 ≤ (m : ℤ) := by have := j.isLt; omega
    have hpt1 : reflUpper n m (dcCutoffSource n m (.inr j)).1 = (1, (j : ℤ) + 1) := by
      rw [dcCutoffSource_coe, dcSource_inr, reflUpper_apply]; ext <;> omega
    have hpt2 : reflUpper n m ((dcCutoffTarget n m r).1.1, (n : ℤ) + 2) =
        (((finSumFinEquiv r : ℕ) : ℤ) + 1, (m : ℤ)) := by
      rw [dcCutoffTarget_coe, dcTarget_def, reflUpper_apply]; ext <;> omega
    have hny : ∀ k : ℤ, (m : ℤ) + 1 ≤ k → (-y) k = 0 := fun k hk ↦ by
      simp [hy k hk]
    rw [hpt1, hpt2, latticePathWeightSum_mainWeight_one_t_nat_eq_pow (-y) _ hj_le hny]
    simp

private lemma det_vandermonde_sum_fin {R : Type*} [CommRing R] {n m : ℕ}
    (u : Fin n → R) (v : Fin m → R) :
    (Matrix.vandermonde fun idx : Fin (n + m) ↦
        match finSumFinEquiv.symm idx with
        | .inl i => u i
        | .inr j => v j).det =
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (u j - u i)) *
        (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (v j - v i)) *
        (∏ i : Fin n, ∏ j : Fin m, (v j - u i)) := by
  rw [Matrix.det_vandermonde, ← Equiv.prod_comp finSumFinEquiv, Fintype.prod_sum_type]
  have h1 : ∀ i : Fin n,
      ∏ b ∈ Finset.Ioi (finSumFinEquiv (.inl i : Fin n ⊕ Fin m)),
        ((match finSumFinEquiv.symm b with | .inl k => u k | .inr l => v l) - u i) =
      (∏ j ∈ Finset.Ioi i, (u j - u i)) * (∏ l : Fin m, (v l - u i)) := by
    intro i
    have hsplit : Finset.Ioi (finSumFinEquiv (.inl i : Fin n ⊕ Fin m)) =
        (Finset.Ioi i).map ⟨fun k ↦ finSumFinEquiv (.inl k),
          finSumFinEquiv.injective.comp Sum.inl_injective⟩ ∪
        (Finset.univ : Finset (Fin m)).map ⟨fun l ↦ finSumFinEquiv (.inr l),
          finSumFinEquiv.injective.comp Sum.inr_injective⟩ := by
      ext b
      obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective b
      cases s with
      | inl k =>
        simp only [Finset.mem_Ioi, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk,
          Fin.lt_def, finSumFinEquiv_apply_left, Fin.val_castAdd, Finset.mem_univ, true_and]
        refine ⟨fun h ↦ .inl ⟨k, h, rfl⟩, ?_⟩
        rintro (⟨k', hk', h⟩ | ⟨l', h⟩)
        · have hk : k' = k := Fin.ext (by have := congrArg Fin.val h; simpa using this)
          subst hk; exact hk'
        · exfalso; have := congrArg Fin.val h; simp at this; omega
      | inr l =>
        simp only [Finset.mem_Ioi, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk,
          Fin.lt_def, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.val_castAdd,
          Fin.val_natAdd, Finset.mem_univ, true_and]
        exact ⟨fun _ ↦ .inr ⟨l, rfl⟩, fun _ ↦ by omega⟩
    rw [hsplit, Finset.prod_union, Finset.prod_map, Finset.prod_map]
    · simp only [Function.Embedding.coeFn_mk, Equiv.symm_apply_apply]
    · rw [Finset.disjoint_left]
      intro b hb1 hb2
      rcases Finset.mem_map.mp hb1 with ⟨k, _, rfl⟩
      rcases Finset.mem_map.mp hb2 with ⟨l, _, h⟩
      have := congrArg Fin.val h; simp at this; omega
  have h2 : ∀ j : Fin m,
      ∏ b ∈ Finset.Ioi (finSumFinEquiv (.inr j : Fin n ⊕ Fin m)),
        ((match finSumFinEquiv.symm b with | .inl k => u k | .inr l => v l) - v j) =
      ∏ l ∈ Finset.Ioi j, (v l - v j) := by
    intro j
    have hsplit : Finset.Ioi (finSumFinEquiv (.inr j : Fin n ⊕ Fin m)) =
        (Finset.Ioi j).map ⟨fun l ↦ finSumFinEquiv (.inr l),
          finSumFinEquiv.injective.comp Sum.inr_injective⟩ := by
      ext b
      obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective b
      cases s with
      | inl k =>
        simp only [Finset.mem_Ioi, Finset.mem_map, Function.Embedding.coeFn_mk, Fin.lt_def,
          finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.val_castAdd, Fin.val_natAdd]
        refine ⟨fun h ↦ by omega, ?_⟩
        rintro ⟨l, _, h⟩
        have := congrArg Fin.val h; simp at this; omega
      | inr l =>
        simp only [Finset.mem_Ioi, Finset.mem_map, Function.Embedding.coeFn_mk, Fin.lt_def,
          finSumFinEquiv_apply_right, Fin.val_natAdd]
        refine ⟨fun h ↦ ⟨l, by omega, rfl⟩, ?_⟩
        rintro ⟨l', hl', h⟩
        have hl : l' = l := Fin.ext (by have := congrArg Fin.val h; simp at this; omega)
        subst hl; exact Nat.add_lt_add_left hl' n
    rw [hsplit, Finset.prod_map]
    simp only [Function.Embedding.coeFn_mk, Equiv.symm_apply_apply]
  simp_rw [Equiv.symm_apply_apply, h1, h2, Finset.prod_mul_distrib]
  ring

/-- Sum of `(Finset.Ioi i).card` over `i : Fin k` equals `k.choose 2`. -/
theorem sum_card_Ioi_fin_dual (k : ℕ) :
    ∑ i : Fin k, (Finset.Ioi i).card = k.choose 2 := by
  simp_rw [Fin.card_Ioi]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_succ, Nat.choose_succ_succ, Nat.choose_one_right]
    simp only [Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero, Fin.val_succ,
      show ∀ j : Fin k, k - ((j : ℕ) + 1) = k - 1 - (j : ℕ) from fun _ ↦ by omega]
    rw [ih, add_comm]

/-- Reversing pair differences in the Vandermonde product contributes `(-1)^(k.choose 2)`. -/
theorem prod_Ioi_neg_swap_dual {R : Type*} [CommRing R] {k : ℕ} (w : Fin k → R) :
    ∏ i : Fin k, ∏ j ∈ Finset.Ioi i, (w j - w i) =
      (-1 : R) ^ k.choose 2 * ∏ i : Fin k, ∏ j ∈ Finset.Ioi i, (w i - w j) := by
  have hneg :
      ∏ i : Fin k, ∏ j ∈ Finset.Ioi i, (w j - w i) =
        ∏ i : Fin k, ∏ j ∈ Finset.Ioi i, ((-1 : R) * (w i - w j)) :=
    Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ by ring
  rw [hneg]
  simp_rw [Finset.prod_mul_distrib, Finset.prod_const]
  rw [Finset.prod_pow_eq_pow_sum _ _ (-1 : R), sum_card_Ioi_fin_dual]

private lemma prod_Ioi_inv_mul_inv {K : Type*} [Field K] {m : ℕ} (v : Fin m → K) :
    (∏ i : Fin m, (v i)⁻¹ ^ (Finset.Ioi i).card) *
        (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (v j)⁻¹) =
      ∏ i : Fin m, (v i)⁻¹ ^ (m - 1) := by
  rw [show ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (v j)⁻¹ =
      ∏ j : Fin m, ∏ _ ∈ Finset.Iio j, (v j)⁻¹ by
    rw [Finset.prod_sigma', Finset.prod_sigma']
    exact Finset.prod_bij (fun p _ ↦ ⟨p.2, p.1⟩) (fun p hp ↦ by simpa using hp)
      (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at h; exact Sigma.ext h.2 (heq_of_eq h.1))
      (fun q hq ↦ ⟨⟨q.2, q.1⟩, by simpa using hq, rfl⟩) (fun _ _ ↦ rfl),
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Finset.prod_const, ← pow_add]
  congr 1
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun _ h1 h2 ↦
      not_lt_of_gt (Finset.mem_Ioi.mp h1) (Finset.mem_Iio.mp h2)),
    show Finset.Ioi i ∪ Finset.Iio i = Finset.univ.erase i by
      ext k; simp only [Finset.mem_union, Finset.mem_Ioi, Finset.mem_Iio, Finset.mem_erase,
        Finset.mem_univ, and_true]
      exact ⟨fun h ↦ h.elim (·.ne') (·.ne), fun h ↦ (lt_or_gt_of_ne h).symm⟩,
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]

/-- **Determinant of the `(n + m) × (n + m)` matrix `(*)` (`lines 290–297`)**:
`(-1)^(m * n) * det(dualCauchyStarMatrix x y)` equals
`(∏_{i < j} (x_i - x_j)) * (∏_{i < j} (y_i - y_j)) * (∏_{i, j} (1 + x_i * y_j))`. -/
theorem det_dualCauchyStarMatrix {R : Type*} [CommRing R] {n m : ℕ}
    (x : Fin n → R) (y : Fin m → R) :
    (-1 : R) ^ (m * n) * (dualCauchyStarMatrix x y).det =
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x i - x j)) *
        (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (y i - y j)) *
        (∏ i : Fin n, ∏ j : Fin m, (1 + x i * y j)) := by
  let P := MvPolynomial (Fin n ⊕ Fin m) ℤ
  let K := FractionRing P
  let ι : P →+* K := algebraMap P K
  let X_x : Fin n → P := fun i ↦ MvPolynomial.X (Sum.inl i)
  let X_y : Fin m → P := fun j ↦ MvPolynomial.X (Sum.inr j)
  let U : Fin n → K := fun i ↦ ι (X_x i)
  let V : Fin m → K := fun j ↦ ι (X_y j)
  have hV : ∀ j : Fin m, V j ≠ 0 := fun j ↦
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero (MvPolynomial.X_ne_zero (Sum.inr j)))
  have hK : (-1 : K) ^ (m * n) * (dualCauchyStarMatrix U V).det =
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (U i - U j)) *
        (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (V i - V j)) *
        (∏ i : Fin n, ∏ j : Fin m, (1 + U i * V j)) := by
    let z : Fin (n + m) → K := fun idx ↦
      match finSumFinEquiv.symm idx with
      | .inl i => U i
      | .inr j => -(V j)⁻¹
    let W : Matrix (Fin (n + m)) (Fin (n + m)) K := Matrix.vandermonde z
    let D : Matrix (Fin (n + m)) (Fin (n + m)) K :=
      Matrix.diagonal fun idx ↦
        match finSumFinEquiv.symm idx with
        | .inl _ => 1
        | .inr j => (-V j) ^ (m + n - 1)
    have hsub_mat :
        (dualCauchyStarMatrix U V).transpose =
          (D * W).submatrix finSumFinEquiv (finSumFinEquiv.trans Fin.revPerm) := by
      ext c r
      have hr : (finSumFinEquiv r : ℕ) < n + m := (finSumFinEquiv r).isLt
      simp only [Matrix.transpose_apply, dualCauchyStarMatrix_def, Matrix.of_apply,
        Matrix.submatrix_apply, Equiv.trans_apply]
      rw [Matrix.mul_apply]
      simp only [D, Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte, W, Matrix.vandermonde_apply, z, Equiv.symm_apply_apply,
        Fin.revPerm_apply, Fin.val_rev]
      cases c with
      | inl i => dsimp only; simp only [one_mul]; congr 1; omega
      | inr j =>
        dsimp only
        have hnz : (-V j) ≠ 0 := neg_ne_zero.mpr (hV j)
        have hle : n + m - ((finSumFinEquiv r : ℕ) + 1) ≤ m + n - 1 := by omega
        rw [neg_inv, inv_pow, ← pow_sub₀ (-V j) hnz hle]
        congr 1; omega
    have hdet_eq : (dualCauchyStarMatrix U V).det =
        (-1 : K) ^ (n + m).choose 2 * (D.det * W.det) := by
      have hre : (D * W).submatrix finSumFinEquiv (finSumFinEquiv.trans Fin.revPerm) =
          ((D * W).submatrix id Fin.revPerm).submatrix finSumFinEquiv finSumFinEquiv := by
        ext a b; rfl
      rw [← Matrix.det_transpose, hsub_mat, hre, Matrix.det_submatrix_equiv_self,
        Matrix.det_permute', Matrix.det_mul, Fin.sign_revPerm,
        Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, Int.cast_pow, Int.cast_neg,
        Int.cast_one]
    have hdetD : D.det = (-1 : K) ^ (m * (m + n - 1)) * ∏ j : Fin m, V j ^ (m + n - 1) := by
      rw [Matrix.det_diagonal, ← Equiv.prod_comp finSumFinEquiv, Fintype.prod_sum_type]
      simp_rw [Equiv.symm_apply_apply, Finset.prod_const_one, one_mul,
        show ∀ j : Fin m, (-V j) ^ (m + n - 1) = (-1 : K) ^ (m + n - 1) * V j ^ (m + n - 1)
          from fun j ↦ by rw [← neg_one_mul (V j), mul_pow],
        Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_mul']
    have hdetW : W.det =
        (∏ i : Fin n, ∏ k ∈ Finset.Ioi i, (U k - U i)) *
          (∏ j : Fin m, ∏ l ∈ Finset.Ioi j, (-(V l)⁻¹ - -(V j)⁻¹)) *
          (∏ i : Fin n, ∏ j : Fin m, (-(V j)⁻¹ - U i)) :=
      det_vandermonde_sum_fin U (fun j ↦ -(V j)⁻¹)
    have hV_diff : ∏ j : Fin m, ∏ l ∈ Finset.Ioi j, (-(V l)⁻¹ - -(V j)⁻¹) =
        (-1 : K) ^ m.choose 2 * (∏ j : Fin m, (V j)⁻¹ ^ (m - 1)) *
          ∏ j : Fin m, ∏ l ∈ Finset.Ioi j, (V j - V l) := by
      have hfactor : ∏ j : Fin m, ∏ l ∈ Finset.Ioi j, (-(V l)⁻¹ - -(V j)⁻¹) =
          ∏ j : Fin m, ∏ l ∈ Finset.Ioi j,
            ((-1 : K) * ((V j)⁻¹ * (V l)⁻¹) * (V j - V l)) := by
        refine Finset.prod_congr rfl fun j _ ↦ Finset.prod_congr rfl fun l _ ↦ ?_
        have := hV j; have := hV l; field_simp; ring
      rw [hfactor]
      simp_rw [Finset.prod_mul_distrib, Finset.prod_const]
      rw [Finset.prod_pow_eq_pow_sum _ _ (-1 : K), sum_card_Ioi_fin_dual, prod_Ioi_inv_mul_inv]
    have hUV_cross : ∏ i : Fin n, ∏ j : Fin m, (-(V j)⁻¹ - U i) =
        (-1 : K) ^ (n * m) * (∏ j : Fin m, (V j)⁻¹ ^ n) *
          ∏ i : Fin n, ∏ j : Fin m, (1 + U i * V j) := by
      have hfactor : ∏ i : Fin n, ∏ j : Fin m, (-(V j)⁻¹ - U i) =
          ∏ i : Fin n, ∏ j : Fin m, ((-1 : K) * (V j)⁻¹ * (1 + U i * V j)) := by
        refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
        have := hV j; field_simp; ring
      rw [hfactor]
      simp_rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [← pow_mul, ← Finset.prod_pow]
      ring
    have hV_cancel : (∏ j : Fin m, V j ^ (m + n - 1)) * (∏ j : Fin m, (V j)⁻¹ ^ (m - 1)) *
        (∏ j : Fin m, (V j)⁻¹ ^ n) = 1 := by
      cases m with
      | zero => simp
      | succ m' =>
        simp_rw [← Finset.prod_mul_distrib]
        refine Finset.prod_eq_one fun j _ ↦ ?_
        have hexp : m' + 1 - 1 + n = m' + 1 + n - 1 := by omega
        rw [mul_assoc, ← pow_add, hexp, ← mul_pow, mul_inv_cancel₀ (hV j), one_pow]
    have hpow_even : Even (m * n + (n + m).choose 2 + m * (m + n - 1) +
        n.choose 2 + m.choose 2 + n * m) := by
      have hchoose : ∀ a b : ℕ, (a + b).choose 2 = a.choose 2 + b.choose 2 + a * b := by
        intro a b
        induction b with
        | zero => simp
        | succ b ih =>
          rw [← add_assoc, Nat.choose_succ_succ, Nat.choose_one_right,
            Nat.choose_succ_succ b 1, Nat.choose_one_right, ih]
          ring
      rw [hchoose n m]
      rcases m with _ | m'
      · refine ⟨n.choose 2, ?_⟩
        simp
      · rcases Nat.even_mul_pred_self (m' + 1) with ⟨t, ht⟩
        have hsub : m' + 1 + n - 1 = m' + n := by omega
        have hm' : (m' + 1) * (m' + n) = (t + t) + (m' + 1) * n := by
          have : (m' + 1) * m' = t + t := by simpa using ht
          calc (m' + 1) * (m' + n) = (m' + 1) * m' + (m' + 1) * n := by ring
            _ = (t + t) + (m' + 1) * n := by rw [this]
        rw [hsub, hm']
        refine ⟨(m' + 1) * n + n.choose 2 + (m' + 1).choose 2 + t + n * (m' + 1), ?_⟩
        ring
    have hneg_one : (-1 : K) ^ (m * n + (n + m).choose 2 + m * (m + n - 1) +
        n.choose 2 + m.choose 2 + n * m) = 1 := hpow_even.neg_one_pow
    rw [hdet_eq, hdetD, hdetW, prod_Ioi_neg_swap_dual U, hV_diff, hUV_cross]
    calc (-1 : K) ^ (m * n) * ((-1 : K) ^ (n + m).choose 2 *
            (((-1 : K) ^ (m * (m + n - 1)) * ∏ j : Fin m, V j ^ (m + n - 1)) *
            (((-1 : K) ^ n.choose 2 * ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (U i - U j)) *
              ((-1 : K) ^ m.choose 2 * (∏ j : Fin m, (V j)⁻¹ ^ (m - 1)) *
                ∏ j : Fin m, ∏ l ∈ Finset.Ioi j, (V j - V l)) *
              ((-1 : K) ^ (n * m) * (∏ j : Fin m, (V j)⁻¹ ^ n) *
                ∏ i : Fin n, ∏ j : Fin m, (1 + U i * V j)))))
        = (-1 : K) ^ (m * n + (n + m).choose 2 + m * (m + n - 1) +
              n.choose 2 + m.choose 2 + n * m) *
            ((∏ j : Fin m, V j ^ (m + n - 1)) * (∏ j : Fin m, (V j)⁻¹ ^ (m - 1)) *
              (∏ j : Fin m, (V j)⁻¹ ^ n)) *
            ((∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (U i - U j)) *
              (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (V i - V j)) *
              (∏ i : Fin n, ∏ j : Fin m, (1 + U i * V j))) := by
            simp only [pow_add, Nat.mul_comm n m]; ring
      _ = _ := by rw [hneg_one, hV_cancel, one_mul, one_mul]
  have hP : (-1 : P) ^ (m * n) * (dualCauchyStarMatrix X_x X_y).det =
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (X_x i - X_x j)) *
        (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (X_y i - X_y j)) *
        (∏ i : Fin n, ∏ j : Fin m, (1 + X_x i * X_y j)) := by
    apply IsFractionRing.injective P K
    rw [map_mul, map_pow, map_neg, map_one, RingHom.map_det, map_mul, map_mul,
      map_prod, map_prod, map_prod]
    convert hK using 2
    · congr 1
      ext r c
      cases c <;> simp [dualCauchyStarMatrix_def, U, V, X_x, X_y, ι]
    · congr 1
      · simp only [map_prod, map_sub, U, X_x, ι]
      · simp only [map_prod, map_sub, V, X_y, ι]
    · simp only [map_prod, map_add, map_one, map_mul, U, V, X_x, X_y, ι]
  have hev := congrArg (MvPolynomial.aeval (Sum.elim x y)) hP
  simp only [map_mul, map_pow, map_neg, map_one, AlgHom.map_det, map_prod, map_sub,
    map_add, X_x, X_y, MvPolynomial.aeval_X, Sum.elim_inl, Sum.elim_inr] at hev
  convert hev using 2
  congr 1
  ext r c
  cases c <;> simp [dualCauchyStarMatrix_def]

end DualCauchyMatrix

end Papers.arxiv_2003_09215
