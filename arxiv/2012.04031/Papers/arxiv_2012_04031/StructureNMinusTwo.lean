module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grigoriy Blekherman, Santanu S. Dey, Kevin
   Shu, Shengding Sun, "Hyperbolic Relaxation of $k$-Locally Positive Semidefinite Matrices",
   arXiv:2012.04031, https://arxiv.org/abs/2012.04031, DOI: https://doi.org/10.1137/20m1387407.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_04031.ExtremalMatrix

import PaperLib.LinearAlgebra.Matrix.CofactorMinor
import PaperLib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Section 7.1–7.2: Schur Complements and Structure Theorem for $k = n - 2$

Formalizes Section 7.1 and Section 7.2 of *Hyperbolic Relaxation of $k$-Locally Positive
Semidefinite Matrices* (`arXiv:2012.04031`) under standard Lean axioms: diagonal positivity of NLS
matrices, single-entry Schur-complement preservation of PSD-ness, nonsingularity, and principal
submatrices, the 64-case base check for $(n, k) = (4, 2)$, Lemma `lem:3cond` (`lem_three_cond`),
and Theorem `thm:kn-2` (`thm_kn_2`) for all $n \ge 4$.

## Main declarations

- `row_eq_zero_of_posSemidef_diag_eq_zero`, `diag_pos_of_isNLS`: zero-diagonal PSD row vanishing
  and strict diagonal positivity of $(n, k)$-NLS matrices ($2 \le k \le n$).
- `finSuccAboveSumEquiv`, `submatrix_finSuccAboveSumEquiv`, `posSemidef_iff_schurComp_posSemidef`,
  `det_eq_mul_det_schurComp`, `isUnit_det_iff_schurComp`, `submatrixSchurEmb`,
  `schurComp_submatrix`, `isKLocallyPosSemidef_iff_forall_schurComp`,
  `isNLS_iff_forall_schurComp`: single-entry Schur-complement calculus.
- `signUnitMat4`, `isNLS_four_two_congr`, `isNLS_four_two_signs`: 64-case $(4, 2)$ base check.
- `lem_three_cond`, `thm_kn_2`: Lemma `lem:3cond` and Theorem `thm:kn-2` ($n \ge 4$).

## Source correspondence

- Section 7.1 (`revision.tex`, L903–917): `posSemidef_iff_schurComp_posSemidef`,
  `det_eq_mul_det_schurComp`, `isUnit_det_iff_schurComp`, `schurComp_submatrix`,
  `isKLocallyPosSemidef_iff_forall_schurComp`, `isNLS_iff_forall_schurComp`.
- Section 7.2 (`revision.tex`, L922–976): `diag_pos_of_isNLS`, `isNLS_four_two_congr`,
  `isNLS_four_two_signs`, `lem_three_cond`, `thm_kn_2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2012_04031

open Matrix Finset

/-! ### 1. Principal Minor Helpers and Diagonal Positivity of NLS Matrices -/

/-- A `1 × 1` principal minor equals the corresponding diagonal entry. -/
theorem principalMinor_singleton {ι R : Type*} [DecidableEq ι] [CommRing R]
    (A : Matrix ι ι R) (i : ι) :
    A.principalMinor {i} = A i i := by
  rw [Matrix.principalMinor_def]
  let e : Fin 1 ≃ ↥({i} : Finset ι) :=
    { toFun := fun _ ↦ ⟨i, Finset.mem_singleton_self i⟩
      invFun := fun _ ↦ 0
      left_inv := fun k ↦ (Fin.eq_zero k).symm
      right_inv := fun x ↦ Subtype.ext (Finset.mem_singleton.mp x.2).symm }
  rw [← Matrix.det_submatrix_equiv_self e (A.submatrix Subtype.val Subtype.val),
    Matrix.det_fin_one]; rfl

/-- A `2 × 2` principal minor on distinct indices `{i, j}`. -/
theorem principalMinor_pair {ι R : Type*} [DecidableEq ι] [CommRing R]
    (A : Matrix ι ι R) {i j : ι} (hij : i ≠ j) :
    A.principalMinor {i, j} = A i i * A j j - A i j * A j i := by
  rw [Matrix.principalMinor_def]
  let e : Fin 2 ≃ ↥({i, j} : Finset ι) :=
    { toFun := fun k ↦ if k = 0 then ⟨i, Finset.mem_insert_self i _⟩
        else ⟨j, Finset.mem_insert_of_mem (Finset.mem_singleton_self j)⟩
      invFun := fun x ↦ if x.1 = i then 0 else 1
      left_inv := fun k ↦ by fin_cases k <;> simp [hij.symm]
      right_inv := fun x ↦ by
        rcases Finset.mem_insert.mp x.2 with h | h
        · exact Subtype.ext (by simp [h])
        · exact Subtype.ext (by simp [Finset.mem_singleton.mp h, hij.symm]) }
  rw [← Matrix.det_submatrix_equiv_self e (A.submatrix Subtype.val Subtype.val),
    Matrix.det_fin_two]
  simp [e, Matrix.submatrix_apply]

/-- A `3 × 3` principal minor on three pairwise distinct indices `{a, b, c}`. -/
theorem principalMinor_triple {ι R : Type*} [DecidableEq ι] [CommRing R]
    (A : Matrix ι ι R) {a b c : ι} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    A.principalMinor {a, b, c} =
      !![A a a, A a b, A a c; A b a, A b b, A b c; A c a, A c b, A c c].det := by
  rw [Matrix.principalMinor_def]
  let e : Fin 3 ≃ ↥({a, b, c} : Finset ι) :=
    { toFun := fun k ↦
        if k = 0 then ⟨a, Finset.mem_insert_self a _⟩
        else if k = 1 then ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self b _)⟩
        else ⟨c, Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self c))⟩
      invFun := fun x ↦ if x.1 = a then 0 else if x.1 = b then 1 else 2
      left_inv := fun k ↦ by fin_cases k <;> simp [hab.symm, hac.symm, hbc.symm]
      right_inv := fun x ↦ by
        rcases Finset.mem_insert.mp x.2 with ha | hbc'
        · exact Subtype.ext (by simp [ha])
        · rcases Finset.mem_insert.mp hbc' with hb | hc
          · exact Subtype.ext (by simp [hb, hab.symm])
          · exact Subtype.ext (by simp [Finset.mem_singleton.mp hc, hac.symm, hbc.symm]) }
  rw [← Matrix.det_submatrix_equiv_self e (A.submatrix Subtype.val Subtype.val)]
  congr 1; ext p q; fin_cases p <;> fin_cases q <;> rfl

/-- The complementary `(n × n)` principal minor on `{i}ᶜ` equals
`(A.submatrix i.succAbove i.succAbove).det`. -/
theorem principalMinor_compl_singleton {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (i : Fin (n + 1)) :
    A.principalMinor ({i}ᶜ : Finset (Fin (n + 1))) =
      (A.submatrix i.succAbove i.succAbove).det := by
  have hcompl : ({i}ᶜ : Finset (Fin (n + 1))) = Finset.univ.map i.succAboveEmb := by
    ext x
    simp only [Finset.mem_compl, Finset.mem_singleton, Finset.mem_map, Finset.mem_univ,
      Fin.coe_succAboveEmb, true_and]
    exact ⟨Fin.exists_succAbove_eq, fun ⟨a, ha⟩ ↦ ha ▸ Fin.succAbove_ne i a⟩
  rw [hcompl, ← Matrix.principalMinor_submatrix, Matrix.principalMinor_def]
  let e : Fin n ≃ ↥(Finset.univ : Finset (Fin n)) :=
    ⟨fun k ↦ ⟨k, Finset.mem_univ k⟩, fun x ↦ x.1, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [← Matrix.det_submatrix_equiv_self e]; rfl

/-- If a real PSD matrix has a zero diagonal entry at `i`, its entire `i`-th row vanishes. -/
theorem row_eq_zero_of_posSemidef_diag_eq_zero {ι : Type*} [Finite ι]
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) {i : ι} (hii : A i i = 0) (j : ι) :
    A i j = 0 := by
  have := Fintype.ofFinite ι
  classical
  have hq : star (Pi.single i (1 : ℝ)) ⬝ᵥ A *ᵥ Pi.single i (1 : ℝ) = 0 := by
    simpa [dotProduct_single, mulVec_single] using hii
  have hji : A j i = 0 := by
    simpa [mulVec_single] using congrFun (hA.dotProduct_mulVec_zero_iff.mp hq) j
  rw [← hA.isHermitian.apply i j, star_trivial, hji]

/-- Every invertible matrix in $\mathcal{S}^{n,k}$ ($2 \le k \le n$) has strictly positive
diagonal entries. -/
theorem diag_pos_of_isKLocallyPosSemidef_of_isUnit_det {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : isKLocallyPosSemidef k M) (hdet : IsUnit M.det)
    (i : Fin n) : 0 < M i i := by
  have hnn : 0 ≤ M i i := (isKLocallyPosSemidef_one_iff.mp (hM.mono (by omega : 1 ≤ k) hkn)).2 i
  refine lt_of_le_of_ne hnn (Ne.symm fun hii ↦ ?_)
  have hrow : ∀ j : Fin n, M i j = 0 := fun j ↦ by
    rcases eq_or_ne j i with rfl | hji
    · exact hii
    · let t : Finset (Fin n) := {i, j}
      have ht_card : t.card = 2 := Finset.card_pair hji.symm
      obtain ⟨u, hu_sub, hu_card⟩ := Finset.exists_subset_card_eq
        (show k - 2 ≤ (tᶜ : Finset (Fin n)).card by
          rw [Finset.card_compl, Fintype.card_fin, ht_card]; omega)
      have hdisj : Disjoint t u :=
        Finset.disjoint_left.mpr fun x hx hxu ↦ (Finset.mem_compl.mp (hu_sub hxu)) hx
      have hs_card : (t ∪ u).card = k := by
        rw [Finset.card_union_of_disjoint hdisj, ht_card, hu_card]; omega
      exact row_eq_zero_of_posSemidef_diag_eq_zero (hM.submatrix_posSemidef hs_card)
        (i := ⟨i, Finset.mem_union_left u (Finset.mem_insert_self i {j})⟩) hii
        ⟨j, Finset.mem_union_left u (Finset.mem_insert_of_mem (Finset.mem_singleton_self j))⟩
  exact hdet.ne_zero (Matrix.det_eq_zero_of_row_eq_zero i hrow)

/-- Every $(n, k)$-NLS matrix ($2 \le k \le n$) has strictly positive diagonal entries. -/
theorem diag_pos_of_isNLS {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsNLS k M) (i : Fin n) : 0 < M i i := by
  rw [isNLS_def, isLocallySingular_def] at hM
  exact diag_pos_of_isKLocallyPosSemidef_of_isUnit_det hk hkn hM.1.1 hM.2 i

/-! ### 2. Single-Entry Schur Complements -/

/-- Equivalence decomposing `Fin (n + 1)` into pivot index `i` (`Sum.inl 0`) and the remaining
`n` indices (`Sum.inr a ↦ i.succAbove a`). -/
def finSuccAboveSumEquiv {n : ℕ} (i : Fin (n + 1)) : Fin 1 ⊕ Fin n ≃ Fin (n + 1) :=
  let eOpt : Fin 1 ⊕ Fin n ≃ Option (Fin n) :=
    { toFun := Sum.elim (fun _ ↦ none) some
      invFun := fun o ↦ o.elim (Sum.inl 0) Sum.inr
      left_inv := fun x ↦ by cases x with | inl a => simp [Fin.eq_zero a] | inr => rfl
      right_inv := fun o ↦ by cases o <;> rfl }
  eOpt.trans (finSuccEquiv' i).symm

@[simp]
theorem finSuccAboveSumEquiv_apply_inl {n : ℕ} (i : Fin (n + 1)) (a : Fin 1) :
    finSuccAboveSumEquiv i (Sum.inl a) = i := by simp [finSuccAboveSumEquiv]

@[simp]
theorem finSuccAboveSumEquiv_apply_inr {n : ℕ} (i : Fin (n + 1)) (a : Fin n) :
    finSuccAboveSumEquiv i (Sum.inr a) = i.succAbove a := by simp [finSuccAboveSumEquiv]

/-- Block form of `M` after permuting index `i` to the `(1, 1)` position. -/
theorem submatrix_finSuccAboveSumEquiv {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (i : Fin (n + 1)) :
    M.submatrix (finSuccAboveSumEquiv i) (finSuccAboveSumEquiv i) =
      Matrix.fromBlocks (Matrix.diagonal fun _ : Fin 1 ↦ M i i)
        (Matrix.of fun _ (b : Fin n) ↦ M i (i.succAbove b))
        (Matrix.of fun (a : Fin n) _ ↦ M (i.succAbove a) i)
        (M.submatrix i.succAbove i.succAbove) := by
  ext (a | a) (b | b) <;> first | simp [Subsingleton.elim a b] | simp

private theorem block_schur_eq_schurComp {n : ℕ} {β : Type*} [Finite β]
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {i : Fin (n + 1)} (hii : M i i ≠ 0)
    (f : β → Fin n) :
    (M.submatrix i.succAbove i.succAbove).submatrix f f -
      (Matrix.of fun a (_ : Fin 1) ↦ M (i.succAbove (f a)) i) *
        (Matrix.diagonal fun _ : Fin 1 ↦ M i i)⁻¹ *
        (Matrix.of fun (_ : Fin 1) b ↦ M i (i.succAbove (f b))) =
      (schurComp M i).submatrix f f := by
  have := Fintype.ofFinite β
  classical
  have hAinv : (Matrix.diagonal fun _ : Fin 1 ↦ M i i)⁻¹ =
      Matrix.diagonal (fun _ : Fin 1 ↦ (M i i)⁻¹) := Matrix.inv_eq_right_inv (by
    ext x y; fin_cases x; fin_cases y; simp [Matrix.mul_apply, hii])
  rw [hAinv]; ext a b
  simp only [Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_unique, Fin.default_eq_zero,
    Matrix.submatrix_apply, Matrix.of_apply, Matrix.diagonal_apply_eq, schurComp_apply]
  ring

/-- A symmetric matrix with `M i i > 0` is PSD iff its single-entry Schur complement
`schurComp M i` is PSD. -/
theorem posSemidef_iff_schurComp_posSemidef {n : ℕ} {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hM : M.IsHermitian) {i : Fin (n + 1)} (hii : 0 < M i i) :
    M.PosSemidef ↔ (schurComp M i).PosSemidef := by
  rw [← Matrix.posSemidef_submatrix_equiv (finSuccAboveSumEquiv i),
    submatrix_finSuccAboveSumEquiv]
  let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal (fun _ ↦ M i i)
  let B : Matrix (Fin 1) (Fin n) ℝ := Matrix.of fun _ b ↦ M i (i.succAbove b)
  let D : Matrix (Fin n) (Fin n) ℝ := M.submatrix i.succAbove i.succAbove
  have hC_eq : (Matrix.of fun (a : Fin n) (_ : Fin 1) ↦ M (i.succAbove a) i) = Bᴴ := by
    ext a b; fin_cases b; simpa [B] using hM.apply i (i.succAbove a)
  have hA_pd : A.PosDef := Matrix.posDef_diagonal_iff.mpr fun _ ↦ hii
  let _ : Invertible A := hA_pd.isUnit.invertible
  have hschur : D - (Matrix.of fun (a : Fin n) (_ : Fin 1) ↦ M (i.succAbove a) i) * A⁻¹ * B =
      schurComp M i := by
    simpa [D, A, B] using block_schur_eq_schurComp (M := M) (i := i) hii.ne' id
  rw [hC_eq, Matrix.PosDef.fromBlocks₁₁ B D hA_pd, ← hC_eq, hschur]

/-- Determinant factorization `M.det = M i i * (schurComp M i).det` when `M i i ≠ 0`. -/
theorem det_eq_mul_det_schurComp {n : ℕ} {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {i : Fin (n + 1)} (hii : M i i ≠ 0) :
    M.det = M i i * (schurComp M i).det := by
  rw [← Matrix.det_submatrix_equiv_self (finSuccAboveSumEquiv i) M,
    submatrix_finSuccAboveSumEquiv]
  let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal (fun _ ↦ M i i)
  let B : Matrix (Fin 1) (Fin n) ℝ := Matrix.of fun _ b ↦ M i (i.succAbove b)
  let C : Matrix (Fin n) (Fin 1) ℝ := Matrix.of fun a _ ↦ M (i.succAbove a) i
  let D : Matrix (Fin n) (Fin n) ℝ := M.submatrix i.succAbove i.succAbove
  have hA_det : IsUnit A.det := by simpa [A] using IsUnit.mk0 (M i i) hii
  let _ : Invertible A := ((Matrix.isUnit_iff_isUnit_det A).mpr hA_det).invertible
  rw [Matrix.det_fromBlocks₁₁ A B C D, invOf_eq_nonsing_inv, show A.det = M i i by simp [A]]
  congr 2; simpa [D, C, A, B] using block_schur_eq_schurComp (M := M) (i := i) hii id

/-- Nonsingularity is preserved by single-entry Schur complement when `M i i ≠ 0`. -/
theorem isUnit_det_iff_schurComp {n : ℕ} {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {i : Fin (n + 1)} (hii : M i i ≠ 0) :
    IsUnit M.det ↔ IsUnit (schurComp M i).det := by
  rw [det_eq_mul_det_schurComp hii, IsUnit.mul_iff]; simp [hii]

/-- Induced `Fin m ↪ Fin n` embedding from `e : Fin (m + 1) ↪ Fin (n + 1)` away from pivot
`j : Fin (m + 1)`. -/
def submatrixSchurEmb {m n : ℕ} (e : Fin (m + 1) ↪ Fin (n + 1)) (j : Fin (m + 1)) :
    Fin m ↪ Fin n where
  toFun k := (finSuccAboveEquiv (e j)).symm ⟨e (j.succAbove k), e.injective.ne (j.succAbove_ne k)⟩
  inj' a b hab := by
    have h1 := congrArg (finSuccAboveEquiv (e j)) hab
    simp only [Equiv.apply_symm_apply, Subtype.mk.injEq] at h1
    exact Fin.succAbove_right_injective (e.injective h1)

@[simp]
theorem succAbove_submatrixSchurEmb {m n : ℕ} (e : Fin (m + 1) ↪ Fin (n + 1))
    (j : Fin (m + 1)) (k : Fin m) :
    (e j).succAbove (submatrixSchurEmb e j k) = e (j.succAbove k) := by
  have h := congrArg Subtype.val ((finSuccAboveEquiv (e j)).apply_symm_apply
    ⟨e (j.succAbove k), e.injective.ne (j.succAbove_ne k)⟩)
  rwa [finSuccAboveEquiv_apply] at h

/-- Image of `submatrixSchurEmb e j` under `(e j).succAboveEmb` is the range of `e` with `e j`
removed. -/
theorem map_succAbove_submatrixSchurEmb {m n : ℕ} (e : Fin (m + 1) ↪ Fin (n + 1))
    (j : Fin (m + 1)) :
    ((Finset.univ : Finset (Fin m)).map (submatrixSchurEmb e j)).map (e j).succAboveEmb =
      (Finset.univ.map e).erase (e j) := by
  ext x
  simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_erase, Fin.coe_succAboveEmb]
  constructor
  · rintro ⟨a, ⟨k, rfl⟩, rfl⟩
    rw [succAbove_submatrixSchurEmb]
    exact ⟨e.injective.ne (j.succAbove_ne k), j.succAbove k, rfl⟩
  · rintro ⟨hx, a, rfl⟩
    obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq (fun h ↦ hx (congrArg e h))
    exact ⟨submatrixSchurEmb e j k, ⟨k, rfl⟩,
      (succAbove_submatrixSchurEmb e j k).trans (congrArg e hk)⟩

/-- Single-entry Schur complement commutes with principal submatrix embeddings. -/
theorem schurComp_submatrix {m n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (e : Fin (m + 1) ↪ Fin (n + 1)) (j : Fin (m + 1)) :
    (schurComp M (e j)).submatrix (submatrixSchurEmb e j) (submatrixSchurEmb e j) =
      schurComp (M.submatrix e e) j := by
  ext a b; simp only [Matrix.submatrix_apply, schurComp_apply, succAbove_submatrixSchurEmb]

private theorem card_insert_map_succAbove {n : ℕ} (i : Fin (n + 1)) (t : Finset (Fin n)) :
    (insert i (t.map i.succAboveEmb)).card = t.card + 1 := by
  have hi_not : i ∉ t.map i.succAboveEmb := by
    simp only [Finset.mem_map, Fin.coe_succAboveEmb, not_exists, not_and]
    exact fun a _ ha ↦ Fin.succAbove_ne i a ha
  rw [Finset.card_insert_of_notMem hi_not, Finset.card_map]

private theorem exists_preimage_succAbove_of_mem {n : ℕ} {s : Finset (Fin (n + 1))}
    {i : Fin (n + 1)} (hi : i ∈ s) :
    ∃ t : Finset (Fin n), s = insert i (t.map i.succAboveEmb) ∧ t.card + 1 = s.card := by
  refine ⟨(s.erase i).preimage i.succAbove i.succAbove_right_injective.injOn, ?_, ?_⟩
  · ext x
    simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_preimage, Finset.mem_erase,
      Fin.coe_succAboveEmb]
    constructor
    · intro hx
      rcases eq_or_ne x i with rfl | hxi
      · exact Or.inl rfl
      · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hxi; exact Or.inr ⟨a, ⟨hxi, hx⟩, rfl⟩
    · rintro (rfl | ⟨a, ⟨_, ha⟩, rfl⟩) <;> [exact hi; exact ha]
  · have hmap : ((s.erase i).preimage i.succAbove i.succAbove_right_injective.injOn).map
        i.succAboveEmb = s.erase i := by
      ext x
      simp only [Finset.mem_map, Finset.mem_preimage, Finset.mem_erase, Fin.coe_succAboveEmb]
      exact ⟨fun ⟨_, ha, h⟩ ↦ h ▸ ha, fun hx ↦ by
        obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hx.1; exact ⟨a, hx, rfl⟩⟩
    rw [← Finset.card_map i.succAboveEmb, hmap, Finset.card_erase_of_mem hi]
    have hpos : 0 < s.card := Finset.card_pos.mpr ⟨i, hi⟩; omega

private noncomputable def equivSumInsertSuccAbove {n : ℕ} (i : Fin (n + 1))
    (t : Finset (Fin n)) :
    Fin 1 ⊕ ↥t ≃ ↥(insert i (t.map i.succAboveEmb)) :=
  Equiv.ofBijective
    (Sum.elim (fun _ ↦ ⟨i, Finset.mem_insert_self i _⟩) fun a ↦
      ⟨i.succAbove a.1, Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨a.1, a.2, rfl⟩)⟩)
    ⟨fun x y hxy ↦ by
      rcases x with a | a <;> rcases y with b | b
      · simp [Fin.eq_zero a, Fin.eq_zero b]
      · exact absurd (congrArg Subtype.val hxy).symm (Fin.succAbove_ne i b.1)
      · exact absurd (congrArg Subtype.val hxy) (Fin.succAbove_ne i a.1)
      · exact congrArg Sum.inr (Subtype.ext (Fin.succAbove_right_injective
          (congrArg Subtype.val hxy))),
     fun y ↦ by
      rcases Finset.mem_insert.mp y.2 with hy | hy
      · exact ⟨Sum.inl 0, Subtype.ext hy.symm⟩
      · obtain ⟨a, ha, hay⟩ := Finset.mem_map.mp hy
        exact ⟨Sum.inr ⟨a, ha⟩, Subtype.ext hay⟩⟩

private theorem equivSumInsertSuccAbove_apply {n : ℕ} (i : Fin (n + 1)) (t : Finset (Fin n))
    (x : Fin 1 ⊕ ↥t) :
    (equivSumInsertSuccAbove i t x).1 =
      Sum.elim (fun _ ↦ i) (fun a : ↥t ↦ i.succAbove a.1) x := by
  rcases x with _ | a <;> rfl

/-- Principal minor of `M` on `insert i (t.map i.succAboveEmb)` factors via `schurComp M i`
when `M i i ≠ 0`. -/
theorem principalMinor_insert_succAbove {n : ℕ} {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {i : Fin (n + 1)} (hii : M i i ≠ 0) (t : Finset (Fin n)) :
    M.principalMinor (insert i (t.map i.succAboveEmb)) =
      M i i * (schurComp M i).principalMinor t := by
  let ψ := equivSumInsertSuccAbove i t
  rw [Matrix.principalMinor_def, Matrix.principalMinor_def,
    ← Matrix.det_submatrix_equiv_self ψ (M.submatrix Subtype.val Subtype.val)]
  let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal (fun _ ↦ M i i)
  let B : Matrix (Fin 1) ↥t ℝ := Matrix.of fun _ b ↦ M i (i.succAbove b.1)
  let C : Matrix ↥t (Fin 1) ℝ := Matrix.of fun a _ ↦ M (i.succAbove a.1) i
  let D : Matrix ↥t ↥t ℝ :=
    (M.submatrix i.succAbove i.succAbove).submatrix Subtype.val Subtype.val
  have hblk :
      (M.submatrix Subtype.val Subtype.val).submatrix ψ ψ = Matrix.fromBlocks A B C D := by
    ext (a | a) (b | b) <;>
      first | simp [ψ, equivSumInsertSuccAbove_apply, A, Subsingleton.elim a b]
            | simp [ψ, equivSumInsertSuccAbove_apply, B, C, D]
  have hA_det : IsUnit A.det := by simpa [A] using IsUnit.mk0 (M i i) hii
  let _ : Invertible A := ((Matrix.isUnit_iff_isUnit_det A).mpr hA_det).invertible
  rw [hblk, Matrix.det_fromBlocks₁₁ A B C D, invOf_eq_nonsing_inv,
    show A.det = M i i by simp [A],
    block_schur_eq_schurComp (M := M) (i := i) hii (Subtype.val : ↥t → Fin n)]

/-- PSD-ness of the principal submatrix `M|_{insert i (t.map i.succAboveEmb)}` is equivalent to
PSD-ness of `(schurComp M i)|_t` when `M.IsHermitian` and `0 < M i i`. -/
theorem submatrix_insert_succAbove_posSemidef_iff {n : ℕ}
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hM : M.IsHermitian) {i : Fin (n + 1)}
    (hii : 0 < M i i) (t : Finset (Fin n)) :
    (M.submatrix (Subtype.val : ↥(insert i (t.map i.succAboveEmb)) → Fin (n + 1))
        Subtype.val).PosSemidef ↔
      ((schurComp M i).submatrix (Subtype.val : ↥t → Fin n) Subtype.val).PosSemidef := by
  let ψ := equivSumInsertSuccAbove i t
  rw [← Matrix.posSemidef_submatrix_equiv ψ]
  let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal (fun _ ↦ M i i)
  let B : Matrix (Fin 1) ↥t ℝ := Matrix.of fun _ b ↦ M i (i.succAbove b.1)
  let D : Matrix ↥t ↥t ℝ :=
    (M.submatrix i.succAbove i.succAbove).submatrix Subtype.val Subtype.val
  have hC_eq : (Matrix.of fun (a : ↥t) (_ : Fin 1) ↦ M (i.succAbove a.1) i) = Bᴴ := by
    ext a b; fin_cases b; simpa [B] using hM.apply i (i.succAbove a.1)
  have hblk :
      (M.submatrix Subtype.val Subtype.val).submatrix ψ ψ = Matrix.fromBlocks A B Bᴴ D := by
    ext (a | a) (b | b)
    · simp [ψ, equivSumInsertSuccAbove_apply, A, Subsingleton.elim a b]
    · simp [ψ, equivSumInsertSuccAbove_apply, B]
    · simpa [ψ, equivSumInsertSuccAbove_apply, B] using hM.apply i (i.succAbove a.1)
    · simp [ψ, equivSumInsertSuccAbove_apply, D]
  have hA_pd : A.PosDef := Matrix.posDef_diagonal_iff.mpr fun _ ↦ hii
  let _ : Invertible A := hA_pd.isUnit.invertible
  rw [hblk, Matrix.PosDef.fromBlocks₁₁ B D hA_pd, ← hC_eq,
    block_schur_eq_schurComp (M := M) (i := i) hii.ne' (Subtype.val : ↥t → Fin n)]

/-- Characterization of $\mathcal{S}^{n+1,k}$ via Schur complements when all diagonal entries are
strictly positive ($k \ge 2$). -/
theorem isKLocallyPosSemidef_iff_forall_schurComp {n k : ℕ} (hk : 2 ≤ k)
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hM : M.IsHermitian)
    (hdiag : ∀ i : Fin (n + 1), 0 < M i i) :
    isKLocallyPosSemidef k M ↔
      ∀ i : Fin (n + 1), isKLocallyPosSemidef (k - 1) (schurComp M i) := by
  constructor
  · intro hMk i
    rw [isKLocallyPosSemidef_def]
    refine ⟨isHermitian_schurComp hM i, fun t ht ↦ ?_⟩
    have hs_card : (insert i (t.map i.succAboveEmb)).card = k := by
      rw [card_insert_map_succAbove, ht]; omega
    exact (submatrix_insert_succAbove_posSemidef_iff hM (hdiag i) t).mp
      (hMk.submatrix_posSemidef hs_card)
  · intro hS
    rw [isKLocallyPosSemidef_def]
    refine ⟨hM, fun s hs ↦ ?_⟩
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
    obtain ⟨t, rfl, ht⟩ := exists_preimage_succAbove_of_mem hi
    exact (submatrix_insert_succAbove_posSemidef_iff hM (hdiag i) t).mpr
      ((hS i).submatrix_posSemidef (by omega : t.card = k - 1))

/-- Characterization of $(n + 1, k)$-NLS matrices with positive diagonal entries via Schur
complements ($k \ge 2$). -/
theorem isNLS_iff_forall_schurComp_of_diag_pos {n k : ℕ} (hk : 2 ≤ k)
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hM : M.IsHermitian)
    (hdiag : ∀ i : Fin (n + 1), 0 < M i i) :
    IsNLS k M ↔ ∀ i : Fin (n + 1), IsNLS (k - 1) (schurComp M i) := by
  constructor
  · intro hMk i
    rw [isNLS_def, isLocallySingular_def] at hMk ⊢
    refine ⟨⟨(isKLocallyPosSemidef_iff_forall_schurComp hk hM hdiag).mp hMk.1.1 i,
      fun t ht ↦ ?_⟩, (isUnit_det_iff_schurComp (hdiag i).ne').mp hMk.2⟩
    have hs_card : (insert i (t.map i.succAboveEmb)).card = k := by
      rw [card_insert_map_succAbove, ht]; omega
    have hmin := hMk.1.2 _ hs_card
    rw [principalMinor_insert_succAbove (hdiag i).ne' t] at hmin
    exact (mul_eq_zero.mp hmin).resolve_left (hdiag i).ne'
  · intro hS
    rw [isNLS_def, isLocallySingular_def]
    have hS' : ∀ i : Fin (n + 1),
        (isKLocallyPosSemidef (k - 1) (schurComp M i) ∧
          ∀ s : Finset (Fin n), s.card = k - 1 → (schurComp M i).principalMinor s = 0) ∧
        IsUnit (schurComp M i).det := fun i ↦ by
      have hi := hS i; rwa [isNLS_def, isLocallySingular_def] at hi
    refine ⟨⟨(isKLocallyPosSemidef_iff_forall_schurComp hk hM hdiag).mpr fun i ↦ (hS' i).1.1,
      fun s hs ↦ ?_⟩, (isUnit_det_iff_schurComp (hdiag 0).ne').mpr (hS' 0).2⟩
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
    obtain ⟨t, rfl, ht⟩ := exists_preimage_succAbove_of_mem hi
    rw [principalMinor_insert_succAbove (hdiag i).ne' t, (hS' i).1.2 t (by omega), mul_zero]

/-- An $(n + 1, k)$-matrix ($2 \le k \le n + 1$) is NLS if and only if it is symmetric, has
strictly positive diagonal entries, and every single-entry Schur complement is $(n, k - 1)$-NLS.
-/
theorem isNLS_iff_forall_schurComp {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n + 1)
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} :
    IsNLS k M ↔
      M.IsHermitian ∧ (∀ i : Fin (n + 1), 0 < M i i) ∧
        ∀ i : Fin (n + 1), IsNLS (k - 1) (schurComp M i) := by
  constructor
  · intro hM
    have hdiag := diag_pos_of_isNLS hk hkn hM
    rw [isNLS_def, isLocallySingular_def] at hM
    have hH := hM.1.1.isHermitian
    rw [← isLocallySingular_def, ← isNLS_def] at hM
    exact ⟨hH, hdiag, (isNLS_iff_forall_schurComp_of_diag_pos hk hH hdiag).mp hM⟩
  · rintro ⟨hH, hdiag, hS⟩
    exact (isNLS_iff_forall_schurComp_of_diag_pos hk hH hdiag).mpr hS

/-- Any single-entry Schur complement preserves the NLS property ($2 \le k \le n + 1$). -/
theorem IsNLS.schurComp {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n + 1)
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hM : IsNLS k M) (i : Fin (n + 1)) :
    IsNLS (k - 1) (schurComp M i) :=
  ((isNLS_iff_forall_schurComp hk hkn).mp hM).2.2 i

/-! ### 3. The 64-Case Base Check for $(n, k) = (4, 2)$ -/

/-- Sign encoding sending `true ↦ 1` and `false ↦ -1` in `ℤ`. -/
def signInt (b : Bool) : ℤ := if b then 1 else -1

/-- Unit-diagonal symmetric `4 × 4` sign matrix over `ℤ` with `±1` off-diagonal entries. -/
def signUnitMat4 (b01 b02 b03 b12 b13 b23 : Bool) : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of ![![1, signInt b01, signInt b02, signInt b03],
    ![signInt b01, 1, signInt b12, signInt b13],
    ![signInt b02, signInt b12, 1, signInt b23], ![signInt b03, signInt b13, signInt b23, 1]]

theorem signUnitMat4_def (b01 b02 b03 b12 b13 b23 : Bool) :
    signUnitMat4 b01 b02 b03 b12 b13 b23 =
      Matrix.of ![![1, signInt b01, signInt b02, signInt b03],
        ![signInt b01, 1, signInt b12, signInt b13],
        ![signInt b02, signInt b12, 1, signInt b23],
        ![signInt b03, signInt b13, signInt b23, 1]] := (rfl)

private def signDet4 (x01 x02 x03 x12 x13 x23 : ℤ) : ℤ :=
  1 - x01 ^ 2 - x02 ^ 2 - x03 ^ 2 - x12 ^ 2 - x13 ^ 2 - x23 ^ 2
    + 2 * x01 * x02 * x12 + 2 * x01 * x03 * x13 + 2 * x02 * x03 * x23 + 2 * x12 * x13 * x23
    + x01 ^ 2 * x23 ^ 2 + x02 ^ 2 * x13 ^ 2 + x03 ^ 2 * x12 ^ 2
    - 2 * x01 * x02 * x13 * x23 - 2 * x01 * x03 * x12 * x23 - 2 * x02 * x03 * x12 * x13

private def signCof3 (a b c : ℤ) : ℤ := 1 - a ^ 2 - b ^ 2 - c ^ 2 + 2 * a * b * c

private theorem signUnitMat4_cases :
    ∀ b01 b02 b03 b12 b13 b23 : Bool,
      signDet4 (signInt b01) (signInt b02) (signInt b03)
        (signInt b12) (signInt b13) (signInt b23) ≠ 0 →
        signDet4 (signInt b01) (signInt b02) (signInt b03)
            (signInt b12) (signInt b13) (signInt b23) = -16 ∧
          signCof3 (signInt b12) (signInt b13) (signInt b23) = -4 ∧
          signCof3 (signInt b02) (signInt b03) (signInt b23) = -4 ∧
          signCof3 (signInt b01) (signInt b03) (signInt b13) = -4 ∧
          signCof3 (signInt b01) (signInt b02) (signInt b12) = -4 ∧
          ∀ i j : Fin 4,
            signInt (![true, !b01, !b02, !b03] i) *
              signUnitMat4 b01 b02 b03 b12 b13 b23 i j *
              signInt (![true, !b01, !b02, !b03] j) = if i = j then 1 else -1 := by decide

private theorem signUnitMat4_eq_unitDiagSymm4 (b01 b02 b03 b12 b13 b23 : Bool) :
    signUnitMat4 b01 b02 b03 b12 b13 b23 =
      Matrix.unitDiagSymm4 (signInt b01) (signInt b02) (signInt b03)
        (signInt b12) (signInt b13) (signInt b23) := rfl

/-- Every nonsingular `4 × 4` unit-diagonal `±1` matrix has determinant `-16`. -/
theorem signUnitMat4_det_eq_neg_sixteen_of_ne_zero {b01 b02 b03 b12 b13 b23 : Bool}
    (hdet : (signUnitMat4 b01 b02 b03 b12 b13 b23).det ≠ 0) :
    (signUnitMat4 b01 b02 b03 b12 b13 b23).det = -16 := by
  have h1 : (signUnitMat4 b01 b02 b03 b12 b13 b23).det =
      signDet4 (signInt b01) (signInt b02) (signInt b03)
        (signInt b12) (signInt b13) (signInt b23) := by
    rw [signUnitMat4_eq_unitDiagSymm4, Matrix.det_unitDiagSymm4]; rfl
  rw [h1] at hdet ⊢
  exact (signUnitMat4_cases b01 b02 b03 b12 b13 b23 hdet).1

/-- Every nonsingular `4 × 4` unit-diagonal `±1` matrix has all four `3 × 3` principal minors
equal to `-4`. -/
theorem signUnitMat4_principalMinor_compl_eq_neg_four_of_ne_zero
    {b01 b02 b03 b12 b13 b23 : Bool}
    (hdet : (signUnitMat4 b01 b02 b03 b12 b13 b23).det ≠ 0) (i : Fin 4) :
    (signUnitMat4 b01 b02 b03 b12 b13 b23).principalMinor ({i}ᶜ : Finset (Fin 4)) = -4 := by
  have hdet' : signDet4 (signInt b01) (signInt b02) (signInt b03)
      (signInt b12) (signInt b13) (signInt b23) ≠ 0 := by
    simpa [signUnitMat4_eq_unitDiagSymm4, Matrix.det_unitDiagSymm4, signDet4] using hdet
  have hc := signUnitMat4_cases b01 b02 b03 b12 b13 b23 hdet'
  rw [principalMinor_compl_singleton]
  have hcof : ((signUnitMat4 b01 b02 b03 b12 b13 b23).submatrix i.succAbove i.succAbove).det =
      (signUnitMat4 b01 b02 b03 b12 b13 b23).cofactor i i := by
    rw [Matrix.cofactor_eq_sign_mul_minor_det,
      show (-1 : ℤ) ^ ((i : ℕ) + (i : ℕ)) = 1 by rw [← two_mul, pow_mul]; simp, one_mul]
  rw [hcof, signUnitMat4_eq_unitDiagSymm4]
  rcases (by decide : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) i with
    rfl | rfl | rfl | rfl
  · exact (Matrix.cofactor_unitDiagSymm4_zero_zero ..).trans hc.2.1
  · exact (Matrix.cofactor_unitDiagSymm4_one_one ..).trans hc.2.2.1
  · exact (Matrix.cofactor_unitDiagSymm4_two_two ..).trans hc.2.2.2.1
  · exact (Matrix.cofactor_unitDiagSymm4_three_three ..).trans hc.2.2.2.2.1

/-- Every nonsingular `4 × 4` unit-diagonal `±1` matrix (cast to `ℝ`) is diagonally congruent to
$G(4, 2)$. -/
theorem signUnitMat4_isDiagonallyCongruent_genMat_of_ne_zero {b01 b02 b03 b12 b13 b23 : Bool}
    (hdet : (signUnitMat4 b01 b02 b03 b12 b13 b23).det ≠ 0) :
    IsDiagonallyCongruent
      ((signUnitMat4 b01 b02 b03 b12 b13 b23).map (Int.cast : ℤ → ℝ)) (genMat 4 2) := by
  have hdet' : signDet4 (signInt b01) (signInt b02) (signInt b03)
      (signInt b12) (signInt b13) (signInt b23) ≠ 0 := by
    simpa [signUnitMat4_eq_unitDiagSymm4, Matrix.det_unitDiagSymm4, signDet4] using hdet
  have hcong_int := (signUnitMat4_cases b01 b02 b03 b12 b13 b23 hdet').2.2.2.2.2
  let d : Fin 4 → ℝ := fun i ↦ ((signInt (![true, !b01, !b02, !b03] i) : ℤ) : ℝ)
  have hd : ∀ i : Fin 4, d i ≠ 0 := fun i ↦ by
    fin_cases i <;> simp only [d, signInt] <;> split_ifs <;> norm_num
  have hcong : Matrix.diagonal d *
      ((signUnitMat4 b01 b02 b03 b12 b13 b23).map (Int.cast : ℤ → ℝ)) * Matrix.diagonal d =
      genMat 4 2 := by
    ext i j; simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.map_apply, d]
    have hij := congrArg (Int.cast : ℤ → ℝ) (hcong_int i j); push_cast at hij
    rcases eq_or_ne i j with rfl | hne
    · simpa [genMat_apply_diag (by decide : 2 ≤ 2)] using hij
    · simp only [hne, ↓reduceIte] at hij
      rwa [genMat_apply_ne hne, show -(1 : ℝ) / ((2 : ℕ) - 1) = -1 by norm_num]
  exact ((isDiagonallyCongruent_def _ _).mpr ⟨d, hd, hcong.symm⟩).symm

private theorem det_map_intCast {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    (A.map (Int.cast : ℤ → ℝ)).det = ((A.det : ℤ) : ℝ) := by
  change (A.map (Int.castRingHom ℝ)).det = Int.castRingHom ℝ A.det
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]

private theorem isNLS_four_two_normalized (M : Matrix (Fin 4) (Fin 4) ℝ) (hM : IsNLS 2 M) :
    ∃ (d : Fin 4 → ℝ) (b01 b02 b03 b12 b13 b23 : Bool),
      (∀ i, d i ≠ 0) ∧
      Matrix.diagonal d * M * Matrix.diagonal d =
        (signUnitMat4 b01 b02 b03 b12 b13 b23).map (Int.cast : ℤ → ℝ) ∧
      (signUnitMat4 b01 b02 b03 b12 b13 b23).det ≠ 0 := by
  have hdiag := diag_pos_of_isNLS (by decide : 2 ≤ 2) (by decide : 2 ≤ 4) hM
  let d : Fin 4 → ℝ := fun i ↦ (Real.sqrt (M i i))⁻¹
  have hd : ∀ i, d i ≠ 0 := fun i ↦ inv_ne_zero (Real.sqrt_pos.mpr (hdiag i)).ne'
  let T : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal d * M * Matrix.diagonal d
  have hT_nls := ((isDiagonallyCongruent_def _ _).mpr ⟨d, hd, rfl⟩).isNLS_iff.mpr hM
  rw [isNLS_def, isLocallySingular_def] at hT_nls
  have hT_symm : T.IsSymm := isHermitian_iff_isSymm.mp hT_nls.1.1.isHermitian
  have hT_diag : ∀ i : Fin 4, T i i = 1 := fun i ↦ by
    have hsq := Real.sq_sqrt (hdiag i).le
    simp only [T, Matrix.mul_diagonal, Matrix.diagonal_mul, d]
    field_simp [(Real.sqrt_pos.mpr (hdiag i)).ne']; exact hsq.symm
  have hT_off : ∀ i j : Fin 4, i ≠ j → T i j = 1 ∨ T i j = -1 := fun i j hij ↦ by
    have hmin := hT_nls.1.2 {i, j} (Finset.card_pair hij)
    rw [principalMinor_pair T hij, hT_diag i, hT_diag j, hT_symm.apply i j] at hmin
    exact sq_eq_one_iff.mp (by linarith)
  have hval : ∀ {i j : Fin 4}, i ≠ j → T i j = (signInt (decide (T i j = 1)) : ℝ) :=
    fun {i j} hij ↦ by rcases hT_off i j hij with h | h <;> simp [h, signInt]
  have hT_eq : T = (signUnitMat4 (decide (T 0 1 = 1)) (decide (T 0 2 = 1))
      (decide (T 0 3 = 1)) (decide (T 1 2 = 1)) (decide (T 1 3 = 1))
      (decide (T 2 3 = 1))).map (Int.cast : ℤ → ℝ) := by
    rw [Matrix.eq_unitDiagSymm4_of_isSymm hT_symm hT_diag, signUnitMat4_eq_unitDiagSymm4,
      Matrix.unitDiagSymm4_map _ _ _ _ _ _ (Int.cast : ℤ → ℝ) Int.cast_one]
    congr 1 <;> exact hval (by decide)
  have hdet_ne : (signUnitMat4 (decide (T 0 1 = 1)) (decide (T 0 2 = 1))
      (decide (T 0 3 = 1)) (decide (T 1 2 = 1)) (decide (T 1 3 = 1))
      (decide (T 2 3 = 1))).det ≠ 0 := fun h0 ↦ hT_nls.2.ne_zero (by
    rw [show Matrix.diagonal d * M * Matrix.diagonal d = T from rfl, hT_eq, det_map_intCast, h0,
      Int.cast_zero])
  exact ⟨d, _, _, _, _, _, _, hd, hT_eq, hdet_ne⟩

/-- Base case $(n, k) = (4, 2)$ of the structure theorem: every $(4, 2)$-NLS matrix is diagonally
congruent to $G(4, 2)$. -/
theorem isNLS_four_two_congr {M : Matrix (Fin 4) (Fin 4) ℝ} (hM : IsNLS 2 M) :
    IsDiagonallyCongruent M (genMat 4 2) := by
  obtain ⟨d, b01, b02, b03, b12, b13, b23, hd, hT_eq, hdet_ne⟩ := isNLS_four_two_normalized M hM
  exact (IsDiagonallyCongruent.symm
    ((isDiagonallyCongruent_def _ _).mpr ⟨d, hd, hT_eq.symm⟩)).trans
    (signUnitMat4_isDiagonallyCongruent_genMat_of_ne_zero hdet_ne)

/-- Base case $(n, k) = (4, 2)$ of `lem:3cond`: negative determinant, negative $3 \times 3$
principal minors, and positive $1 \times 1$ principal minors. -/
theorem isNLS_four_two_signs {M : Matrix (Fin 4) (Fin 4) ℝ} (hM : IsNLS 2 M) :
    M.det < 0 ∧
      (∀ s : Finset (Fin 4), s.card = 3 → M.principalMinor s < 0) ∧
      (∀ s : Finset (Fin 4), s.card = 1 → 0 < M.principalMinor s) := by
  obtain ⟨d, b01, b02, b03, b12, b13, b23, hd, hT_eq, hdet_ne⟩ := isNLS_four_two_normalized M hM
  have hT_det : (Matrix.diagonal d * M * Matrix.diagonal d).det = -16 := by
    rw [hT_eq, det_map_intCast, signUnitMat4_det_eq_neg_sixteen_of_ne_zero hdet_ne]; norm_num
  have hM_det : M.det < 0 := by
    have hprod : 0 < (∏ i : Fin 4, d i) * (∏ i : Fin 4, d i) :=
      mul_self_pos.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hd i)
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal] at hT_det; nlinarith
  refine ⟨hM_det, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp
      (show sᶜ.card = 1 by rw [Finset.card_compl, Fintype.card_fin, hs])
    have hs_eq : s = ({i}ᶜ : Finset (Fin 4)) := by rw [← hi, compl_compl]
    have hT_min : (Matrix.diagonal d * M * Matrix.diagonal d).principalMinor s = -4 := by
      rw [hT_eq, hs_eq]
      change (((signUnitMat4 b01 b02 b03 b12 b13 b23).map (Int.castRingHom ℝ)).principalMinor
        {i}ᶜ) = -4
      rw [Matrix.principalMinor_map,
        signUnitMat4_principalMinor_compl_eq_neg_four_of_ne_zero hdet_ne i]; norm_num
    rw [IsDiagonallyCongruent.principalMinor_eq rfl s] at hT_min
    have hprod : 0 < ∏ j ∈ s, d j ^ 2 := Finset.prod_pos fun j _ ↦ sq_pos_of_ne_zero (hd j)
    nlinarith
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hs; rw [principalMinor_singleton]
    exact diag_pos_of_isNLS (by decide : 2 ≤ 2) (by decide : 2 ≤ 4) hM i

/-! ### 4. Lemma `lem:3cond` and Structure Theorem for $k = n - 2$ (`thm:kn-2`) -/

/-- **Lemma `lem:3cond`**: Every $(n, n - 2)$-NLS matrix ($n \ge 4$) satisfies $\det M < 0$,
strictly negative $(n - 1) \times (n - 1)$ principal minors, and strictly positive
$(n - 3) \times (n - 3)$ principal minors. -/
theorem lem_three_cond {n : ℕ} (hn : 4 ≤ n) {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsNLS (n - 2) M) :
    M.det < 0 ∧
      (∀ s : Finset (Fin n), s.card = n - 1 → M.principalMinor s < 0) ∧
      (∀ s : Finset (Fin n), s.card = n - 3 → 0 < M.principalMinor s) := by
  induction n, hn using Nat.le_induction with
  | base => exact isNLS_four_two_signs hM
  | succ m hm ih =>
    have hdiag := diag_pos_of_isNLS (by omega : 2 ≤ (m + 1) - 2)
      (by omega : (m + 1) - 2 ≤ m + 1) hM
    have hschur : ∀ i : Fin (m + 1), IsNLS (m - 2) (schurComp M i) := fun i ↦ by
      have h := hM.schurComp (by omega : 2 ≤ (m + 1) - 2) (by omega : (m + 1) - 2 ≤ m + 1) i
      rwa [show (m + 1) - 2 - 1 = m - 2 by omega] at h
    refine ⟨?_, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
    · rw [det_eq_mul_det_schurComp (hdiag 0).ne']
      exact mul_neg_of_pos_of_neg (hdiag 0) (ih (hschur 0)).1
    · obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
      obtain ⟨t, rfl, ht⟩ := exists_preimage_succAbove_of_mem hi
      rw [principalMinor_insert_succAbove (hdiag i).ne' t]
      exact mul_neg_of_pos_of_neg (hdiag i) ((ih (hschur i)).2.1 t (by omega))
    · obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
      obtain ⟨t, rfl, ht⟩ := exists_preimage_succAbove_of_mem hi
      rw [principalMinor_insert_succAbove (hdiag i).ne' t]
      exact mul_pos (hdiag i) ((ih (hschur i)).2.2 t (by omega))

/-- **Theorem `thm:kn-2`**: For $n \ge 4$, every $(n, n - 2)$-NLS matrix is diagonally congruent
to $G(n, n - 2)$. -/
theorem thm_kn_2 {n : ℕ} (hn : 4 ≤ n) {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsNLS (n - 2) M) :
    IsDiagonallyCongruent M (genMat n (n - 2)) := by
  have hM_copy := hM; rw [isNLS_def, isLocallySingular_def] at hM_copy
  obtain ⟨⟨hM_k, hM_min⟩, hM_unit⟩ := hM_copy
  have hM_herm : M.IsHermitian := hM_k.isHermitian
  obtain ⟨hdet_neg, hmin_n1, hmin_n3⟩ := lem_three_cond hn hM
  let N : Matrix (Fin n) (Fin n) ℝ := M⁻¹
  have hN_symm : N.IsSymm := isHermitian_iff_isSymm.mp hM_herm.inv
  have hN_diag : ∀ i : Fin n, 0 < N i i := fun i ↦ by
    have hj := jacobi_complementary_minors hM_unit ({i}ᶜ : Finset (Fin n))
    rw [compl_compl, principalMinor_singleton] at hj
    have hneg := hmin_n1 ({i}ᶜ) (by simp [Finset.card_compl]); nlinarith
  have hN_two : ∀ s : Finset (Fin n), s.card = 2 → N.principalMinor s = 0 := fun s hs ↦ by
    have hj := jacobi_complementary_minors hM_unit sᶜ
    rw [compl_compl, hM_min sᶜ (by rw [Finset.card_compl, Fintype.card_fin, hs])] at hj
    exact (mul_eq_zero.mp hj.symm).resolve_left hdet_neg.ne
  have hN_three : ∀ s : Finset (Fin n), s.card = 3 → N.principalMinor s < 0 := fun s hs ↦ by
    have hj := jacobi_complementary_minors hM_unit sᶜ; rw [compl_compl] at hj
    have hpos := hmin_n3 sᶜ (by rw [Finset.card_compl, Fintype.card_fin, hs]); nlinarith
  have hN_sq : ∀ {i j : Fin n}, i ≠ j → N i j ^ 2 = N i i * N j j := fun {i j} hij ↦ by
    have h0 := hN_two {i, j} (Finset.card_pair hij)
    rw [principalMinor_pair N hij, hN_symm.apply i j] at h0; linarith
  have hN_off_ne : ∀ {i j : Fin n}, i ≠ j → N i j ≠ 0 := fun {i j} hij h0 ↦ by
    have hsq := hN_sq hij; rw [h0, zero_pow two_ne_zero] at hsq
    exact (mul_pos (hN_diag i) (hN_diag j)).ne' hsq.symm
  let i0 : Fin n := ⟨0, by omega⟩
  let d : Fin n → ℝ := fun i ↦ if i = i0 then -(Real.sqrt (N i0 i0))⁻¹
    else (if 0 < N i0 i then (1 : ℝ) else -1) / Real.sqrt (N i i)
  have hd : ∀ i : Fin n, d i ≠ 0 := fun i ↦ by
    by_cases hi : i = i0 <;> simp only [d, hi, ↓reduceIte]
    · exact neg_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr (hN_diag i0)).ne')
    · exact div_ne_zero (by split_ifs <;> norm_num) (Real.sqrt_pos.mpr (hN_diag i)).ne'
  let T : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal d * N * Matrix.diagonal d
  have hT_cong : IsDiagonallyCongruent T N := (isDiagonallyCongruent_def _ _).mpr ⟨d, hd, rfl⟩
  have hT_symm : T.IsSymm := isHermitian_iff_isSymm.mp (hT_cong.isHermitian hM_herm.inv)
  have hT_diag : ∀ i : Fin n, T i i = 1 := fun i ↦ by
    have hsq := Real.sq_sqrt (hN_diag i).le
    have hsr := (Real.sqrt_pos.mpr (hN_diag i)).ne'
    simp only [T, Matrix.mul_diagonal, Matrix.diagonal_mul, d]
    by_cases hi : i = i0
    · subst hi; simp only [↓reduceIte]; field_simp [hsr]; exact hsq.symm
    · simp only [hi, ↓reduceIte]; split_ifs <;> field_simp [hsr] <;> nlinarith [hsq]
  have hT_i0 : ∀ i : Fin n, i ≠ i0 → T i0 i = -1 := fun i hii0 ↦ by
    have hs0 := (Real.sqrt_pos.mpr (hN_diag i0)).ne'
    have hsi := (Real.sqrt_pos.mpr (hN_diag i)).ne'
    have habs : |N i0 i| = Real.sqrt (N i0 i0) * Real.sqrt (N i i) := by
      rw [← Real.sqrt_sq_eq_abs, hN_sq hii0.symm, Real.sqrt_mul (hN_diag i0).le]
    simp only [T, Matrix.mul_diagonal, Matrix.diagonal_mul, d, ↓reduceIte, hii0]
    split_ifs with hpos
    · rw [← abs_of_pos hpos, habs]; field_simp [hs0, hsi]
    · have hneg : N i0 i < 0 := lt_of_le_of_ne (not_lt.mp hpos) (hN_off_ne hii0.symm)
      rw [show N i0 i = -(Real.sqrt (N i0 i0) * Real.sqrt (N i i)) by
        linarith [abs_of_neg hneg]]
      field_simp [hs0, hsi]
  have hT_off : ∀ {i j : Fin n}, i ≠ j → T i j = 1 ∨ T i j = -1 := fun {i j} hij ↦ by
    have hmin : T.principalMinor {i, j} = 0 := by
      rw [IsDiagonallyCongruent.principalMinor_eq rfl {i, j},
        hN_two {i, j} (Finset.card_pair hij), mul_zero]
    rw [principalMinor_pair T hij, hT_diag i, hT_diag j, hT_symm.apply i j] at hmin
    exact sq_eq_one_iff.mp (by linarith)
  have hT_gen : T = genMat n 2 := by
    ext i j
    rcases eq_or_ne i j with rfl | hij
    · rw [hT_diag i, genMat_apply_diag (by decide : 2 ≤ 2) i]
    · rw [genMat_apply_ne hij, show -(1 : ℝ) / ((2 : ℕ) - 1) = -1 by norm_num]
      by_cases hi : i = i0
      · subst hi; exact hT_i0 j hij.symm
      · by_cases hj : j = i0
        · subst hj; rw [hT_symm.apply i0 i]; exact hT_i0 i hi
        · have hmin_neg : T.principalMinor {i0, i, j} < 0 := by
            have hprod : 0 < ∏ k ∈ ({i0, i, j} : Finset (Fin n)), d k ^ 2 :=
              Finset.prod_pos fun k _ ↦ sq_pos_of_ne_zero (hd k)
            have hcard : ({i0, i, j} : Finset (Fin n)).card = 3 := by
              rw [Finset.card_insert_of_notMem, Finset.card_pair hij]
              simp [Ne.symm hi, Ne.symm hj]
            rw [IsDiagonallyCongruent.principalMinor_eq rfl {i0, i, j}]
            exact mul_neg_of_pos_of_neg hprod (hN_three _ hcard)
          rw [principalMinor_triple T (Ne.symm hi) (Ne.symm hj) hij, hT_diag i0, hT_diag i,
            hT_diag j, hT_i0 i hi, hT_i0 j hj, hT_symm.apply i0 i, hT_i0 i hi,
            hT_symm.apply i0 j, hT_i0 j hj, hT_symm.apply i j,
            Matrix.det_fin_three] at hmin_neg
          rcases hT_off hij with h1 | h1
          · exfalso; rw [h1] at hmin_neg; norm_num at hmin_neg
          · exact h1
  have _ : Invertible M := ((Matrix.isUnit_iff_isUnit_det M).mpr hM_unit).invertible
  have hN_unit : IsUnit N.det := by
    rw [show N = M⁻¹ from rfl, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact IsUnit.mk0 _ (inv_ne_zero hM_unit.ne_zero)
  exact ((show IsDiagonallyCongruent M (genMat n 2)⁻¹ by
    rw [← Matrix.inv_inv_of_invertible M]; exact (hT_gen ▸ hT_cong.symm).inv hN_unit)).trans
    (isDiagonallyCongruent_genMat_two_inv hn)

end Papers.arxiv_2012_04031
