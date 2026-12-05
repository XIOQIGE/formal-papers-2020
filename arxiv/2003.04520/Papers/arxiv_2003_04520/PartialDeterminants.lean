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

public import Papers.arxiv_2003_04520.FiedlerMarkham

import PaperLib.Analysis.Matrix.LogMajorization

/-!
# Partial Determinants, Choi's Inequalities, and Sector-Matrix Extensions

Formalization of the second part of Section 3 of Yongtao Li, *Extensions of some matrix
inequalities related to trace and partial traces* (`arXiv:2003.04520v2`,
`main.tex`, lines 595–697), covering Choi's partial determinants
$\mathrm{det}_1, \mathrm{det}_2$, their block-swap duality and positive semidefiniteness, Choi's
trace–determinant and Fiedler–Markham-type inequalities, Li's sector-matrix partial-determinant
extensions via entrywise norms, and concrete `Fin 2 × Fin 2` witnesses on `pptWitness` and
`sectorWitness`.

## Main declarations

* `Papers.arxiv_2003_04520.partialDetRight`, `partialDetLeft`, `entryAbs`,
  `partialDetLeft_eq_partialDetRight_blockSwap`, `partialDetRight_eq_partialDetLeft_blockSwap`:
  first and second partial determinants, entrywise norm matrix, and block-swap duality.
* `Papers.arxiv_2003_04520.posSemidef_partialDetRight`, `posSemidef_partialDetLeft`,
  `trace_partialDetRight_le_det_partialTraceLeft`, `trace_partialDetLeft_le_det_partialTraceRight`,
  `det_le_trace_partialDetRight_div_pow`, `det_le_trace_partialDetLeft_div_pow`: positive
  semidefiniteness of partial determinants and Choi's trace–determinant and partial-determinant
  inequalities.
* `IsSectorMatrix.cos_pow_mul_norm_det_le_trace_entryAbs_partialDetRight_div_pow`,
  `IsSectorMatrix.cos_pow_mul_norm_det_le_trace_entryAbs_partialDetLeft_div_pow` (in
  `Papers.arxiv_2003_04520`): sector-matrix extensions of Choi's partial-determinant
  inequalities.
* `Papers.arxiv_2003_04520.pptWitness_section3_properties`,
  `sectorWitness_section3_properties`: concrete `Fin 2 × Fin 2` positive-semidefinite and
  non-Hermitian sector-matrix witnesses.

## Source correspondence

Corresponds to `main.tex`, Section 3 (,
lines 595–697):
* Partial determinants & positivity (lines 616–629): `partialDetRight`, `partialDetLeft`,
  `partialDetLeft_eq_partialDetRight_blockSwap`, `partialDetRight_eq_partialDetLeft_blockSwap`,
  `posSemidef_partialDetRight`, `posSemidef_partialDetLeft`,
  `trace_partialDetRight_le_det_partialTraceLeft`,
  `trace_partialDetLeft_le_det_partialTraceRight`.
*  (, , lines 633–643):
  `det_le_trace_partialDetLeft_div_pow`, `det_le_trace_partialDetRight_div_pow`.
*  (, , lines 645–696): `entryAbs`,
  `IsSectorMatrix.cos_pow_mul_norm_det_le_trace_entryAbs_partialDetLeft_div_pow`,
  `IsSectorMatrix.cos_pow_mul_norm_det_le_trace_entryAbs_partialDetRight_div_pow`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2003_04520

open Matrix
open scoped ComplexOrder Kronecker

/-! ### 1. Partial determinants, Choi's inequalities, and sector-matrix extensions -/

section PartialDeterminants

/-- The second partial determinant $\mathrm{det}_2 H = [\det H_{i,j}]_{i,j}$ of a block matrix
`H : Matrix (m × k) (m × k) R`. -/
@[expose] def partialDetRight {R m k : Type*} [CommRing R] [Fintype k] [DecidableEq k]
    (H : Matrix (m × k) (m × k) R) : Matrix m m R :=
  Matrix.of fun i j ↦ (blockMatrix H i j).det
/-- Definitional expansion of `partialDetRight`. -/
theorem partialDetRight_def {R m k : Type*} [CommRing R] [Fintype k] [DecidableEq k]
    (H : Matrix (m × k) (m × k) R) :
    partialDetRight H = Matrix.of fun i j ↦ (blockMatrix H i j).det := rfl
/-- Entrywise evaluation of `partialDetRight`. -/
@[simp, grind =] theorem partialDetRight_apply {R m k : Type*} [CommRing R] [Fintype k]
    [DecidableEq k] (H : Matrix (m × k) (m × k) R) (i j : m) :
    partialDetRight H i j = (blockMatrix H i j).det := rfl

/-- The first partial determinant $\mathrm{det}_1 H = [\det G_{l,r}]_{l,r}$ of a block matrix
`H : Matrix (m × k) (m × k) R`, where `G_{l,r} = H.submatrix (·, l) (·, r)`. -/
@[expose] def partialDetLeft {R m k : Type*} [CommRing R] [Fintype m] [DecidableEq m]
    (H : Matrix (m × k) (m × k) R) : Matrix k k R :=
  Matrix.of fun l r ↦ (H.submatrix (·, l) (·, r)).det
/-- Definitional expansion of `partialDetLeft`. -/
theorem partialDetLeft_def {R m k : Type*} [CommRing R] [Fintype m] [DecidableEq m]
    (H : Matrix (m × k) (m × k) R) :
    partialDetLeft H = Matrix.of fun l r ↦ (H.submatrix (·, l) (·, r)).det := rfl
/-- Entrywise evaluation of `partialDetLeft`. -/
@[simp, grind =] theorem partialDetLeft_apply {R m k : Type*} [CommRing R] [Fintype m]
    [DecidableEq m] (H : Matrix (m × k) (m × k) R) (l r : k) :
    partialDetLeft H l r = (H.submatrix (·, l) (·, r)).det := rfl

/-- The entrywise norm matrix `|A|` with entries `‖A i j‖`. -/
@[expose] def entryAbs {α m n : Type*} [Norm α] (A : Matrix m n α) : Matrix m n ℝ :=
  Matrix.of fun i j ↦ ‖A i j‖
/-- Definitional expansion of `entryAbs`. -/
theorem entryAbs_def {α m n : Type*} [Norm α] (A : Matrix m n α) :
    entryAbs A = Matrix.of fun i j ↦ ‖A i j‖ := rfl
/-- Entrywise evaluation of `entryAbs`. -/
@[simp, grind =] theorem entryAbs_apply {α m n : Type*} [Norm α] (A : Matrix m n α)
    (i : m) (j : n) : entryAbs A i j = ‖A i j‖ := rfl

/-- The first partial determinant of `H` equals the second partial determinant of `blockSwap H`. -/
theorem partialDetLeft_eq_partialDetRight_blockSwap {R m k : Type*} [CommRing R] [Fintype m]
    [DecidableEq m] (H : Matrix (m × k) (m × k) R) :
    partialDetLeft H = partialDetRight (blockSwap H) := rfl
/-- The second partial determinant of `H` equals the first partial determinant of `blockSwap H`. -/
theorem partialDetRight_eq_partialDetLeft_blockSwap {R m k : Type*} [CommRing R] [Fintype k]
    [DecidableEq k] (H : Matrix (m × k) (m × k) R) :
    partialDetRight H = partialDetLeft (blockSwap H) := rfl

private def blockOrderEmb (n d : ℕ) (i : Fin n) : Fin d ↪o Fin (n * d) where
  toFun a := finProdFinEquiv (i, a)
  inj' a b hab := (Prod.mk.inj (finProdFinEquiv.injective hab)).2
  map_rel_iff' {a b} := by
    change (finProdFinEquiv (i, a) : ℕ) ≤ (finProdFinEquiv (i, b) : ℕ) ↔ (a : ℕ) ≤ (b : ℕ)
    simp [finProdFinEquiv]

@[simp] private lemma blockOrderEmb_apply (n d : ℕ) (i : Fin n) (a : Fin d) :
    blockOrderEmb n d i a = finProdFinEquiv (i, a) := rfl

private lemma partialDetRight_fin_posSemidef {𝕜 : Type*} [RCLike 𝕜] {n d : ℕ}
    {H : Matrix (Fin n × Fin d) (Fin n × Fin d) 𝕜} (hH : H.PosSemidef) :
    (partialDetRight H).PosSemidef := by
  let M : Matrix (Fin (n * d)) (Fin (n * d)) 𝕜 :=
    H.submatrix finProdFinEquiv.symm finProdFinEquiv.symm
  have hM_psd : (compoundMatrix d M).PosSemidef :=
    (hH.submatrix finProdFinEquiv.symm).compoundMatrix_posSemidef d
  have hsub : (compoundMatrix d M).submatrix (blockOrderEmb n d) (blockOrderEmb n d) =
      partialDetRight H := by
    ext i j; simp only [submatrix_apply, compoundMatrix_apply, partialDetRight_apply]
    congr 1; ext a b; simp [M]
  rw [← hsub]; exact hM_psd.submatrix (blockOrderEmb n d)

/-- The second partial determinant `partialDetRight H` of a positive semidefinite block matrix is
positive semidefinite. -/
theorem posSemidef_partialDetRight {𝕜 m k : Type*} [RCLike 𝕜] [Finite m] [Fintype k]
    [DecidableEq k] {H : Matrix (m × k) (m × k) 𝕜} (hH : H.PosSemidef) :
    (partialDetRight H).PosSemidef := by
  let _ := Fintype.ofFinite m
  let e₁ := (Fintype.equivFin m).symm; let e₂ := (Fintype.equivFin k).symm
  have hfin := partialDetRight_fin_posSemidef (hH.submatrix (e₁.prodCongr e₂))
  have heq : partialDetRight (H.submatrix (e₁.prodCongr e₂) (e₁.prodCongr e₂)) =
      (partialDetRight H).submatrix e₁ e₁ := by
    ext i j; simp only [partialDetRight_apply, submatrix_apply]
    exact det_submatrix_equiv_self e₂ (blockMatrix H (e₁ i) (e₁ j))
  exact (posSemidef_submatrix_equiv e₁).mp (heq ▸ hfin)

/-- The first partial determinant `partialDetLeft H` of a positive semidefinite block matrix is
positive semidefinite. -/
theorem posSemidef_partialDetLeft {𝕜 m k : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]
    [Finite k] {H : Matrix (m × k) (m × k) 𝕜} (hH : H.PosSemidef) :
    (partialDetLeft H).PosSemidef := by
  rw [partialDetLeft_eq_partialDetRight_blockSwap]
  exact posSemidef_partialDetRight ((posSemidef_blockSwap H).mpr hH)

private lemma prod_le_sum_div_card_pow {m : Type*} [Fintype m] [Nonempty m] (f : m → ℝ)
    (hf : ∀ i, 0 ≤ f i) : ∏ i : m, f i ≤ ((∑ i : m, f i) / Fintype.card m) ^ Fintype.card m := by
  have hm : (Fintype.card m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hw : ∑ _i : m, (Fintype.card m : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hm]
  have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ
    (fun _ : m ↦ (Fintype.card m : ℝ)⁻¹) f (fun _ _ ↦ by positivity) hw fun i _ ↦ hf i
  rw [← Finset.mul_sum, inv_mul_eq_div,
    Real.finsetProd_rpow Finset.univ f fun i _ ↦ hf i] at hamgm
  have hprod_nn : 0 ≤ ∏ i : m, f i := Finset.prod_nonneg fun i _ ↦ hf i
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hprod_nn _) hamgm (Fintype.card m)
  rwa [Real.rpow_inv_natCast_pow hprod_nn Fintype.card_ne_zero] at hpow

/-- Choi's trace–determinant inequality for the second partial determinant and left partial trace:
for positive semidefinite `H : Matrix (m × k) (m × k) ℂ` with `Nonempty k`,
`(partialDetRight H).trace.re ≤ H.partialTraceLeft.det.re`. -/
theorem trace_partialDetRight_le_det_partialTraceLeft {m k : Type*} [Fintype m]
    [Fintype k] [DecidableEq k] [Nonempty k] {H : Matrix (m × k) (m × k) ℂ} (hH : H.PosSemidef) :
    (partialDetRight H).trace.re ≤ H.partialTraceLeft.det.re := by
  have htr : (partialDetRight H).trace.re = ∑ i : m, (blockMatrix H i i).det.re := by simp [trace]
  rw [htr, partialTraceLeft_eq_sum_blockMatrix]
  exact sum_det_le_det_sum fun i : m ↦ hH.submatrix (i, ·)

/-- Choi's trace–determinant inequality for the first partial determinant and right partial trace:
for positive semidefinite `H : Matrix (m × k) (m × k) ℂ` with `Nonempty m`,
`(partialDetLeft H).trace.re ≤ H.partialTraceRight.det.re`. -/
theorem trace_partialDetLeft_le_det_partialTraceRight {m k : Type*} [Fintype m]
    [DecidableEq m] [Nonempty m] [Fintype k] {H : Matrix (m × k) (m × k) ℂ} (hH : H.PosSemidef) :
    (partialDetLeft H).trace.re ≤ H.partialTraceRight.det.re := by
  have hswap := trace_partialDetRight_le_det_partialTraceLeft ((posSemidef_blockSwap H).mpr hH)
  rwa [← partialDetLeft_eq_partialDetRight_blockSwap,
    ← partialTraceRight_eq_partialTraceLeft_blockSwap] at hswap

/-- Choi's partial-determinant analogue of Lin's inequality: for positive semidefinite
`H : Matrix (m × k) (m × k) ℂ` with `Nonempty m`,
`H.det.re ≤ ((partialDetRight H).trace.re / Fintype.card m) ^ Fintype.card m`. -/
theorem det_le_trace_partialDetRight_div_pow {m k : Type*} [Fintype m] [DecidableEq m]
    [Nonempty m] [Fintype k] [DecidableEq k] {H : Matrix (m × k) (m × k) ℂ}
    (hH : H.PosSemidef) :
    H.det.re ≤ ((partialDetRight H).trace.re / Fintype.card m) ^ Fintype.card m := by
  have htr : (partialDetRight H).trace.re = ∑ i : m, (blockMatrix H i i).det.re := by simp [trace]
  rw [htr]
  exact (re_det_le_prod_blockMatrix hH).trans (prod_le_sum_div_card_pow
    (fun i : m ↦ (blockMatrix H i i).det.re) fun i ↦
      (Complex.le_def.mp (hH.submatrix (i, ·)).det_nonneg).1)

/-- Choi's partial-determinant analogue of the Fiedler–Markham inequality: for positive
semidefinite `H : Matrix (m × k) (m × k) ℂ` with `Nonempty k`,
`H.det.re ≤ ((partialDetLeft H).trace.re / Fintype.card k) ^ Fintype.card k`. -/
theorem det_le_trace_partialDetLeft_div_pow {m k : Type*} [Fintype m] [DecidableEq m]
    [Fintype k] [DecidableEq k] [Nonempty k] {H : Matrix (m × k) (m × k) ℂ}
    (hH : H.PosSemidef) :
    H.det.re ≤ ((partialDetLeft H).trace.re / Fintype.card k) ^ Fintype.card k := by
  have hswap := det_le_trace_partialDetRight_div_pow ((posSemidef_blockSwap H).mpr hH)
  rwa [det_blockSwap, ← partialDetLeft_eq_partialDetRight_blockSwap] at hswap

/-- Sector-matrix second-partial-determinant bound: for any sector matrix
`H : Matrix (m × k) (m × k) ℂ` of angle `0 ≤ α < π / 2` with `Nonempty m`,
`Real.cos α ^ (Fintype.card m * Fintype.card k) * ‖H.det‖ ≤
  ((entryAbs (partialDetRight H)).trace / Fintype.card m) ^ Fintype.card m`. -/
theorem IsSectorMatrix.cos_pow_mul_norm_det_le_trace_entryAbs_partialDetRight_div_pow
    {m k : Type*} [Fintype m] [DecidableEq m] [Nonempty m] [Fintype k] [DecidableEq k]
    {H : Matrix (m × k) (m × k) ℂ} {α : ℝ} (hα : 0 ≤ α ∧ α < Real.pi / 2)
    (hH : IsSectorMatrix H α) :
    Real.cos α ^ (Fintype.card m * Fintype.card k) * ‖H.det‖ ≤
      ((entryAbs (partialDetRight H)).trace / Fintype.card m) ^ Fintype.card m := by
  have hlin : Real.cos α ^ (Fintype.card m * Fintype.card k) * ‖H.det‖ ≤
      H.hermitianPart.det.re := by simpa [Fintype.card_prod] using hH.cos_pow_mul_norm_det_le hα
  have hfis : H.hermitianPart.det.re ≤ ∏ i : m, (blockMatrix H.hermitianPart i i).det.re :=
    re_det_le_prod_blockMatrix hH.posDef_hermitianPart.posSemidef
  have host : ∏ i : m, (blockMatrix H.hermitianPart i i).det.re ≤
      ∏ i : m, ‖(blockMatrix H i i).det‖ := by
    refine Finset.prod_le_prod₀ (fun i _ ↦ (Complex.le_def.mp
      (hH.posDef_hermitianPart.posSemidef.submatrix (i, ·)).det_nonneg).1) fun i _ ↦ ?_
    have hsec : IsSectorMatrix (blockMatrix H i i) α :=
      hH.submatrix_inj fun _ _ h ↦ (Prod.mk.inj h).2
    have hblk_herm : blockMatrix H.hermitianPart i i = (blockMatrix H i i).hermitianPart := by
      ext a b; simp [hermitianPart_apply, blockMatrix_apply]
    exact hblk_herm ▸ det_hermitianPart_le_norm_det hsec.posDef_hermitianPart
  have htr : (entryAbs (partialDetRight H)).trace = ∑ i : m, ‖(blockMatrix H i i).det‖ := by
    simp [trace]
  exact htr ▸ hlin.trans (hfis.trans (host.trans (prod_le_sum_div_card_pow
    (fun i : m ↦ ‖(blockMatrix H i i).det‖) fun _ ↦ norm_nonneg _)))

/-- Sector-matrix first-partial-determinant bound: for any sector matrix
`H : Matrix (m × k) (m × k) ℂ` of angle `0 ≤ α < π / 2` with `Nonempty k`,
`Real.cos α ^ (Fintype.card m * Fintype.card k) * ‖H.det‖ ≤
  ((entryAbs (partialDetLeft H)).trace / Fintype.card k) ^ Fintype.card k`. -/
theorem IsSectorMatrix.cos_pow_mul_norm_det_le_trace_entryAbs_partialDetLeft_div_pow
    {m k : Type*} [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k] [Nonempty k]
    {H : Matrix (m × k) (m × k) ℂ} {α : ℝ} (hα : 0 ≤ α ∧ α < Real.pi / 2)
    (hH : IsSectorMatrix H α) :
    Real.cos α ^ (Fintype.card m * Fintype.card k) * ‖H.det‖ ≤
      ((entryAbs (partialDetLeft H)).trace / Fintype.card k) ^ Fintype.card k := by
  have hswap :=
    hH.blockSwap.cos_pow_mul_norm_det_le_trace_entryAbs_partialDetRight_div_pow hα
  rwa [mul_comm (Fintype.card k) (Fintype.card m), det_blockSwap,
    ← partialDetLeft_eq_partialDetRight_blockSwap] at hswap

end PartialDeterminants

/-! ### 2. Concrete `Fin 2 × Fin 2` witnesses on `pptWitness` and `sectorWitness` -/

section Witnesses

private lemma pptWitness_det_eval :
    pptWitness.det = 3 ∧ pptWitness.partialTraceLeft.det = 9 ∧
      pptWitness.partialTraceRight.det = 9 := by
  have htr : ∀ M ∈ ({pptWitness.partialTraceLeft, pptWitness.partialTraceRight} :
      Finset (Matrix (Fin 2) (Fin 2) ℂ)), M = Matrix.diagonal fun _ : Fin 2 ↦ (3 : ℂ) := by
    rintro M hM; rcases (by simpa using hM : M = _ ∨ M = _) with rfl | rfl <;>
      (ext i j; fin_cases i <;> fin_cases j <;>
        simp [pptWitness_def, Fin.sum_univ_two] <;> norm_num)
  refine ⟨?_,
    by rw [htr pptWitness.partialTraceLeft (by simp), det_diagonal, Fin.prod_univ_two]; norm_num,
    by rw [htr pptWitness.partialTraceRight (by simp), det_diagonal, Fin.prod_univ_two]; norm_num⟩
  let e : Fin 2 ⊕ Fin 2 ≃ Fin 2 × Fin 2 := ⟨Sum.elim (0, ·) (1, ·),
    fun p ↦ if p.1 = 0 then Sum.inl p.2 else Sum.inr p.2,
    fun x ↦ by cases x <;> simp, fun ⟨a, b⟩ ↦ by fin_cases a <;> rfl⟩
  let A := blockMatrix pptWitness 0 0; let Ainv : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![1 / 2, 1]
  have hA : A = diagonal ![2, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, pptWitness_def]; norm_num
  have hmul : ∀ X Y, (X = A ∧ Y = Ainv) ∨ (X = Ainv ∧ Y = A) → X * Y = 1 := by
    rintro _ _ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
      (rw [hA, diagonal_mul_diagonal]; ext i j; fin_cases i <;> fin_cases j <;> simp)
  let _ : Invertible A := ⟨Ainv, hmul _ _ (.inr ⟨rfl, rfl⟩), hmul _ _ (.inl ⟨rfl, rfl⟩)⟩
  have hblk : pptWitness.submatrix e e = fromBlocks A (blockMatrix pptWitness 0 1)
      (blockMatrix pptWitness 1 0) (blockMatrix pptWitness 1 1) := by ext (i | i) (j | j) <;> rfl
  have hschur : blockMatrix pptWitness 1 1 -
      blockMatrix pptWitness 1 0 * ⅟A * blockMatrix pptWitness 0 1 = diagonal ![1, 3 / 2] := by
    change blockMatrix pptWitness 1 1 -
      blockMatrix pptWitness 1 0 * Ainv * blockMatrix pptWitness 0 1 = diagonal ![1, 3 / 2]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Ainv, pptWitness_def, Matrix.mul_apply]; norm_num
  rw [← det_submatrix_equiv_self e pptWitness, hblk, det_fromBlocks₁₁, hschur, hA,
    det_diagonal, det_diagonal, Fin.prod_univ_two, Fin.prod_univ_two]; norm_num

/-- Concrete non-diagonal `Fin 2 × Fin 2` witness on `pptWitness`, verifying the Fan–Ky,
strengthened and classical Fiedler–Markham and Lin inequalities, partial-determinant positivity,
Choi trace–determinant and partial-determinant bounds, and generalized Pauli averaging, with strict
separation `3 < 81 / 16` and `4 < 81 / 16`. -/
theorem pptWitness_section3_properties :
    pptWitness.PosSemidef ∧ pptWitness (0, 0) (1, 1) ≠ 0 ∧
      (partialDetRight pptWitness).PosSemidef ∧ (partialDetLeft pptWitness).PosSemidef ∧
      pptWitness.det.re < (pptWitness.partialTraceLeft.det.re / (2 : ℝ) ^ 2) ^ 2 ∧
      pptWitness.det.re ≤ (pptWitness.partialTraceRight.det.re / 2) ^ 2 ∧
      pptWitness.det.re ≤ (pptWitness.partialTraceLeft.det.re / 2) ^ 2 ∧
      (partialDetRight pptWitness).trace.re ≤ pptWitness.partialTraceLeft.det.re ∧
      (partialDetLeft pptWitness).trace.re ≤ pptWitness.partialTraceRight.det.re ∧
      pptWitness.det.re ≤ ((partialDetLeft pptWitness).trace.re / 2) ^ 2 ∧
      pptWitness.det.re ≤ ((partialDetRight pptWitness).trace.re / 2) ^ 2 ∧
      (∏ i : Fin 2, (blockMatrix pptWitness i i).det.re) <
        ((2 : ℝ)⁻¹ • ∑ i : Fin 2, blockMatrix pptWitness i i).det.re ^ 2 ∧
      ((2 : ℂ)⁻¹) • ∑ l : Fin 2, ∑ j : Fin 2,
          (((pauliShift 2 ^ (l : ℕ) * pauliClock 2 ^ (j : ℕ)) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
            pptWitness *
            ((pauliShift 2 ^ (l : ℕ) * pauliClock 2 ^ (j : ℕ)) ⊗ₖ
              (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ) =
        (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ pptWitness.partialTraceLeft := by
  have hpsd := isPPT_pptWitness.posSemidef
  obtain ⟨hdet, htr1_det, -⟩ := pptWitness_det_eval
  have hblk (i : Fin 2) : (blockMatrix pptWitness i i).det.re = 2 := by
    fin_cases i <;> (rw [det_fin_two]; simp [pptWitness_def]; norm_num)
  have hmean : ((2 : ℝ)⁻¹ • ∑ i : Fin 2, blockMatrix pptWitness i i).det.re = 9 / 4 := by
    have hsmul : ((2 : ℝ)⁻¹ • pptWitness.partialTraceLeft) =
        ((2 : ℂ)⁻¹) • pptWitness.partialTraceLeft := by ext i j; simp [Complex.real_smul]; ring
    rw [← partialTraceLeft_eq_sum_blockMatrix, hsmul, det_smul, Fintype.card_fin, htr1_det]
    norm_num
  refine ⟨hpsd, pptWitness_apply_ne_zero, posSemidef_partialDetRight hpsd,
    posSemidef_partialDetLeft hpsd, ?_, ?_, ?_,
    trace_partialDetRight_le_det_partialTraceLeft hpsd,
    trace_partialDetLeft_le_det_partialTraceRight hpsd, ?_, ?_, ?_, ?_⟩
  · rw [hdet, htr1_det]; norm_num
  · simpa using fiedler_markham hpsd
  · simpa using lin_partialTraceLeft_det hpsd
  · simpa using det_le_trace_partialDetLeft_div_pow hpsd
  · simpa using det_le_trace_partialDetRight_div_pow hpsd
  · rw [Fin.prod_univ_two, hblk 0, hblk 1, hmean]; norm_num
  · simpa using average_pauli_conj_partialTraceLeft pptWitness

/-- Concrete non-Hermitian `Fin 2 × Fin 2` witness on `sectorWitness` at angle `π / 4`, verifying
non-Hermiticity, positive determinant norm, generalized Pauli averaging, Li's and Kuai's
sector-matrix partial-trace determinant bounds, and the sector-matrix partial-determinant bounds for
both `partialDetLeft` and `partialDetRight`. -/
theorem sectorWitness_section3_properties :
    sectorWitness ≠ sectorWitnessᴴ ∧ IsSectorMatrix sectorWitness (Real.pi / 4) ∧
      0 < ‖sectorWitness.det‖ ∧
      Real.cos (Real.pi / 4) ^ (2 * 2) * ‖sectorWitness.det‖ ≤
        (‖sectorWitness.partialTraceLeft.det‖ / (2 : ℝ) ^ 2) ^ 2 ∧
      Real.cos (Real.pi / 4) ^ (2 * 2) * ‖sectorWitness.det‖ ≤
        (‖sectorWitness.partialTraceRight.det‖ / (2 : ℝ) ^ 2) ^ 2 ∧
      Real.cos (Real.pi / 4) ^ ((3 * 2 - 2) * 2) * ‖sectorWitness.det‖ ≤
        (‖sectorWitness.partialTraceLeft.det‖ / 2) ^ 2 ∧
      Real.cos (Real.pi / 4) ^ (2 * 2) * ‖sectorWitness.det‖ ≤
        ((entryAbs (partialDetLeft sectorWitness)).trace / 2) ^ 2 ∧
      Real.cos (Real.pi / 4) ^ (2 * 2) * ‖sectorWitness.det‖ ≤
        ((entryAbs (partialDetRight sectorWitness)).trace / 2) ^ 2 ∧
      ((2 : ℂ)⁻¹) • ∑ l : Fin 2, ∑ j : Fin 2,
          (((pauliShift 2 ^ (l : ℕ) * pauliClock 2 ^ (j : ℕ)) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
            sectorWitness *
            ((pauliShift 2 ^ (l : ℕ) * pauliClock 2 ^ (j : ℕ)) ⊗ₖ
              (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ) =
        (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ sectorWitness.partialTraceLeft := by
  have hα : (0 : ℝ) ≤ Real.pi / 4 ∧ Real.pi / 4 < Real.pi / 2 :=
    ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hsw := isSectorMatrix_sectorWitness
  have hdet_pos : 0 < ‖sectorWitness.det‖ := by
    have hpd := hsw.posDef_hermitianPart
    have hpos_herm : 0 < sectorWitness.hermitianPart.det.re := by
      rw [hpd.isHermitian.det_eq_prod_eigenvalues]
      simpa [← Complex.ofReal_prod] using Finset.prod_pos fun i _ ↦ hpd.eigenvalues_pos i
    exact hpos_herm.trans_le (det_hermitianPart_le_norm_det hpd)
  refine ⟨sectorWitness_ne_conjTranspose, hsw, hdet_pos, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using hsw.cos_pow_mul_norm_det_le_partialTraceLeft hα
  · simpa using hsw.kuai_partialTraceRight_det_bound hα
  · simpa using hsw.kuai_partialTraceLeft_det_bound hα
  · simpa using hsw.cos_pow_mul_norm_det_le_trace_entryAbs_partialDetLeft_div_pow hα
  · simpa using hsw.cos_pow_mul_norm_det_le_trace_entryAbs_partialDetRight_div_pow hα
  · simpa using average_pauli_conj_partialTraceLeft sectorWitness

end Witnesses

end Papers.arxiv_2003_04520
