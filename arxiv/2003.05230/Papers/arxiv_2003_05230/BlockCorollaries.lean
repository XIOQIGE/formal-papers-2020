/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yang Huang, Yongtao Li, Lihua Feng,
   Weijun Liu, "Inequalities for generalized matrix function and inner product",
   arXiv:2003.05230 (v2), https://arxiv.org/abs/2003.05230 (Journal of Mathematical Inequalities
   16(1), 143-156, 2022, DOI: 10.7153/jmi-2022-16-11). Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2003_05230.PartialMatrixFunctions

import TauCeti.Analysis.Matrix.PosSemidef.Basic

/-!
# Block Superadditivity, Two-Term Corollaries, and Classical Specializations

This module formalizes the Section 2 Remark specializations (`main.tex:419-440`), Lin–Sra block
determinantal superadditivity (Eq. (7)), and the classical scalar matrix-inequality
specializations in Section 1 (Eqs. (1)–(4)) of Yang Huang, Yongtao Li, Lihua Feng, and Weijun
Liu, *Inequalities for generalized matrix function and inner product* (`arXiv:2003.05230v2`,
2022), together with additional supporting two-term block Loewner inequalities:

1. **Lin–Sra block determinantal superadditivity (Eq. (7), `main.tex:266-268`, Remark
   `main.tex:439`)**:
   - `secondPartialDet_add_ge`: $\det_2(A + B) \ge \det_2(A) + \det_2(B)$ for positive
     semidefinite block matrices $A, B \in \mathbb{M}_m(\mathbb{M}_n)$ (`1 ≤ n`).
2. **Section 2 Remark two-term block determinantal inequality (`main.tex:436`) & supporting
   two-term block Loewner inequalities**:
   - `secondPartialFun_two_ineq_det` (Section 2 Remark, $\Gamma = \det$, second partial function),
     `firstPartialFun_two_ineq_det` (supporting, $\Gamma = \det$, first partial function).
   - Supporting two-term block inequalities for $\Gamma \in \{\mathrm{tr}, \mathrm{per},
     \mathrm{d}_\chi^G, p_r, e_r, s_r\}$: `secondPartialFun_two_ineq_*`,
     `firstPartialFun_two_ineq_*`.
3. **Scalar specializations at $m = 1$ (Section 1, Eqs. (1)–(4); Section 2 Remark,
   `main.tex:424-432`) & strictness witness**:
   - `genMatrixFun_triple_four_ge` (Chang–Paksoy–Zhang, Eq. (4)),
     `genMatrixFun_triple_two_ge` (Paksoy–Turkmen–Zhang, Eq. (3)),
     `genMatrixFun_add_ge` (Merris, Eq. (2)),
     `det_triple_four_ge`, `det_triple_two_ge` (Section 2 Remark),
     `det_add_ge` (Minkowski–Loewner, Eq. (1)),
     and `partialDet_strict_witness_fin_two`.

## Main declarations

* `Papers.arxiv_2003_05230.secondPartialDet_add_ge`
* `Papers.arxiv_2003_05230.secondPartialFun_two_ineq_trace`
* `Papers.arxiv_2003_05230.firstPartialFun_two_ineq_trace`
* `Papers.arxiv_2003_05230.secondPartialFun_two_ineq_det`
* `Papers.arxiv_2003_05230.firstPartialFun_two_ineq_det`
* `Papers.arxiv_2003_05230.secondPartialFun_two_ineq_permanent`
* `Papers.arxiv_2003_05230.firstPartialFun_two_ineq_permanent`
* `Papers.arxiv_2003_05230.secondPartialFun_two_ineq_genMatrixFun`
* `Papers.arxiv_2003_05230.firstPartialFun_two_ineq_genMatrixFun`
* `Papers.arxiv_2003_05230.secondPartialFun_two_ineq_powerSumTrace`
* `Papers.arxiv_2003_05230.firstPartialFun_two_ineq_powerSumTrace`
* `Papers.arxiv_2003_05230.secondPartialFun_two_ineq_elemSymmTrace`
* `Papers.arxiv_2003_05230.firstPartialFun_two_ineq_elemSymmTrace`
* `Papers.arxiv_2003_05230.secondPartialFun_two_ineq_completeSymmTrace`
* `Papers.arxiv_2003_05230.firstPartialFun_two_ineq_completeSymmTrace`
* `Papers.arxiv_2003_05230.genMatrixFun_triple_four_ge`
* `Papers.arxiv_2003_05230.genMatrixFun_triple_two_ge`
* `Papers.arxiv_2003_05230.genMatrixFun_add_ge`
* `Papers.arxiv_2003_05230.det_triple_four_ge`
* `Papers.arxiv_2003_05230.det_triple_two_ge`
* `Papers.arxiv_2003_05230.det_add_ge`
* `Papers.arxiv_2003_05230.partialDet_strict_witness_fin_two`

## Source correspondence

* `arXiv:2003.05230v2` (`main.tex`), Section 1 (lines 95–140) & Section 2 (lines 264–275,
  419–440):
  - Eq. (7) (lines 266–268) & Section 2 Remark (line 439) -> `secondPartialDet_add_ge`
  - Section 2 Remark (lines 424–440) -> `det_triple_four_ge`, `det_triple_two_ge`,
    `secondPartialFun_two_ineq_det` (plus supporting two-term block corollaries for
    $\det_1, \mathrm{tr}, \mathrm{per}, \mathrm{d}_\chi^G, p_r, e_r, s_r$)
  - Eq. (4) (lines 125–131) -> `genMatrixFun_triple_four_ge`
  - Eq. (3) (lines 113–117) -> `genMatrixFun_triple_two_ge`
  - Eq. (2) (lines 103–106) -> `genMatrixFun_add_ge`
  - Eq. (1) (lines 97–99) -> `det_add_ge`
-/

public section

noncomputable section

open Finset Matrix
open scoped BigOperators Kronecker MatrixOrder ComplexOrder

namespace Papers.arxiv_2003_05230

/-! ### Section 2 Remark, Supporting Two-Term Corollaries, and Section 1 Specializations -/

section Corollary36AndSpecializations

private lemma posSemidef_reindex {α β : Type*} (e : α ≃ β) {M : Matrix α α ℂ} :
    (M.reindex e e).PosSemidef ↔ M.PosSemidef := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hsub : M = (M.reindex e e).submatrix e e := by
      ext i j; simp [Matrix.reindex_apply]
    rw [hsub]
    exact h.submatrix e
  · have hsub : M.reindex e e = M.submatrix e.symm e.symm := by
      ext i j; simp [Matrix.reindex_apply]
    rw [hsub]
    exact h.submatrix e.symm

private lemma loewner_two_of_three_and_pos {ι : Type*}
    {XABC XA XB XC XAB XAC XBC : Matrix ι ι ℂ}
    (h3 : XAB + XAC + XBC ≤ XABC + XA + XB + XC)
    (hAB : XA + XB ≤ XAB) :
    XAC + XBC ≤ XABC + XC := by
  rw [Matrix.le_iff] at h3 hAB ⊢
  have hid : XABC + XC - (XAC + XBC) =
      (XABC + XA + XB + XC - (XAB + XAC + XBC)) + (XAB - (XA + XB)) := by
    abel
  rw [hid]
  exact h3.add hAB

private lemma secondPartialFun_add_of_quadratic {m n r : ℕ} {ι : Type*} [Fintype ι]
    (hr : 1 ≤ r) (W : ι → (Fin r → Fin n) → ℂ)
    {A B : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    let Γ := fun X : Matrix (Fin n) (Fin n) ℂ ↦
      ∑ α : ι, star (W α) ⬝ᵥ (tensorPower r X *ᵥ W α)
    secondPartialFun Γ A + secondPartialFun Γ B ≤ secondPartialFun Γ (A + B) := by
  intro Γ
  rw [Matrix.le_iff]
  let e : Fin m × Fin n ≃ Fin (m * n) := finProdFinEquiv
  let Δe := tensorPower r (A.reindex e e + B.reindex e e) -
    (tensorPower r (A.reindex e e) + tensorPower r (B.reindex e e))
  have hΔe : Δe.PosSemidef :=
    Matrix.le_iff.mp (tensorPower_superadd
      ((posSemidef_reindex e).mpr hA) ((posSemidef_reindex e).mpr hB) hr)
  have hblk : (secondPartialMatrixFun (tensorPower r) (A + B) -
      (secondPartialMatrixFun (tensorPower r) A +
        secondPartialMatrixFun (tensorPower r) B)).PosSemidef := by
    have heq : secondPartialMatrixFun (tensorPower r) (A + B) -
        (secondPartialMatrixFun (tensorPower r) A +
          secondPartialMatrixFun (tensorPower r) B) =
        Δe.submatrix
          (fun p k ↦ e (blockTensorPowerEmbed hr p k))
          (fun p k ↦ e (blockTensorPowerEmbed hr p k)) := by
      ext ⟨i, v⟩ ⟨j, u⟩
      simp [Δe, secondPartialMatrixFun_apply, blockTensorPowerEmbed_apply, tensorPower_apply,
        blockEntry_apply, Matrix.reindex_apply]
    rw [heq]
    exact hΔe.submatrix _
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.add_apply,
      secondPartialFun_apply, Γ]
    have hherm : ∀ X : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ, X.PosSemidef →
        ∀ α : ι, star (star (W α) ⬝ᵥ (tensorPower r (blockEntry X j i) *ᵥ W α)) =
          star (W α) ⬝ᵥ (tensorPower r (blockEntry X i j) *ᵥ W α) := by
      intro X hX α
      have hconj : (tensorPower r (blockEntry X j i))ᴴ = tensorPower r (blockEntry X i j) := by
        ext v u
        simp only [Matrix.conjTranspose_apply, tensorPower_apply, blockEntry_apply, star_prod]
        exact Finset.prod_congr rfl fun k _ ↦ hX.isHermitian.apply (i, v k) (j, u k)
      have hinner : star (star (W α) ⬝ᵥ (tensorPower r (blockEntry X j i) *ᵥ W α)) =
          star (W α) ⬝ᵥ ((tensorPower r (blockEntry X j i))ᴴ *ᵥ W α) := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.conjTranspose_apply,
          Finset.mul_sum, star_sum, star_mul', star_star]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
        ring
      rw [hinner, hconj]
    simp only [star_sub, star_add, star_sum, hherm _ (hA.add hB), hherm _ hA, hherm _ hB]
  · have hsum_eq : star x ⬝ᵥ
        ((secondPartialFun Γ (A + B) - (secondPartialFun Γ A + secondPartialFun Γ B)) *ᵥ x) =
        ∑ α : ι,
          let z : Fin m × (Fin r → Fin n) → ℂ := fun p ↦ x p.1 * W α p.2
          star z ⬝ᵥ ((secondPartialMatrixFun (tensorPower r) (A + B) -
            (secondPartialMatrixFun (tensorPower r) A +
              secondPartialMatrixFun (tensorPower r) B)) *ᵥ z) := by
      have hquad_X : ∀ X : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ,
          star x ⬝ᵥ (secondPartialFun Γ X *ᵥ x) =
            ∑ α : ι,
              let z : Fin m × (Fin r → Fin n) → ℂ := fun p ↦ x p.1 * W α p.2
              star z ⬝ᵥ (secondPartialMatrixFun (tensorPower r) X *ᵥ z) := by
        intro X
        dsimp only [Γ]
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, secondPartialFun_apply,
          secondPartialMatrixFun_apply, Finset.mul_sum, Finset.sum_mul,
          Fintype.sum_prod_type, star_mul']
        conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun j _ ↦
          Finset.sum_congr rfl fun u _ ↦ ?_
        ring
      simp only [Matrix.sub_mulVec, Matrix.add_mulVec, dotProduct_sub, dotProduct_add,
        Finset.sum_sub_distrib, Finset.sum_add_distrib, hquad_X]
    rw [hsum_eq]
    refine Finset.sum_nonneg fun α _ ↦ ?_
    exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp hblk).2
      (fun p : Fin m × (Fin r → Fin n) ↦ x p.1 * W α p.2)

/-- **Lin–Sra block determinantal superadditivity (Section 2, Eq. (7) and Remark,
`main.tex:439`)**: $\det_2(A + B) \ge \det_2(A) + \det_2(B)$ for positive semidefinite block
matrices $A, B \in \mathbb{M}_m(\mathbb{M}_n)$ (`1 ≤ n`). -/
theorem secondPartialDet_add_ge {m n : ℕ} (hn : 1 ≤ n)
    {A B : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    secondPartialFun Matrix.det A + secondPartialFun Matrix.det B ≤
      secondPartialFun Matrix.det (A + B) := by
  have heq : ∀ X : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ,
      secondPartialFun Matrix.det X =
        secondPartialFun (fun Y : Matrix (Fin n) (Fin n) ℂ ↦
          ∑ I : Fin n ↪o Fin n,
            star (fun v : Fin n → Fin n ↦ antisymmIsoEmbed n n v I) ⬝ᵥ
              (tensorPower n Y *ᵥ fun v : Fin n → Fin n ↦ antisymmIsoEmbed n n v I)) X := by
    intro X; ext i j
    simp only [secondPartialFun_apply, ← elemSymmTrace_self]
    exact elemSymmTrace_eq_quadratic n (blockEntry X i j)
  rw [heq A, heq B, heq (A + B)]
  exact secondPartialFun_add_of_quadratic hn (fun I v ↦ antisymmIsoEmbed n n v I) hA hB

private lemma blockEntry_add {m n : ℕ}
    (X Y : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) (i j : Fin m) :
    blockEntry (X + Y) i j = blockEntry X i j + blockEntry Y i j := by
  ext r s; simp [blockEntry_apply, Matrix.add_apply]

/-- Supporting two-term block Loewner inequality ($\Gamma = \mathrm{tr}$, second partial
function): $\mathrm{tr}_2(A + C) + \mathrm{tr}_2(B + C) \le \mathrm{tr}_2(A + B + C) +
\mathrm{tr}_2(C)$ (holding with equality). -/
theorem secondPartialFun_two_ineq_trace {m n : ℕ}
    (A B C : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) :
    secondPartialFun Matrix.trace (A + C) + secondPartialFun Matrix.trace (B + C) ≤
      secondPartialFun Matrix.trace (A + B + C) + secondPartialFun Matrix.trace C := by
  refine le_of_eq ?_
  ext i j
  simp only [Matrix.add_apply, secondPartialFun_apply, blockEntry_add, Matrix.trace_add]
  ring

/-- Supporting two-term block Loewner inequality ($\Gamma = \mathrm{tr}$, first partial
function): $\mathrm{tr}_1(A + C) + \mathrm{tr}_1(B + C) \le \mathrm{tr}_1(A + B + C) +
\mathrm{tr}_1(C)$. -/
theorem firstPartialFun_two_ineq_trace {m n : ℕ}
    (A B C : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) :
    firstPartialFun Matrix.trace (A + C) + firstPartialFun Matrix.trace (B + C) ≤
      firstPartialFun Matrix.trace (A + B + C) + firstPartialFun Matrix.trace C := by
  simp only [firstPartialFun_eq_secondPartialFun_blockTranspose, blockTranspose_add]
  exact secondPartialFun_two_ineq_trace _ _ _

/-- **Section 2 Remark (`main.tex:436`, $\Gamma = \det$, second partial function)**:
$\det_2(A + C) + \det_2(B + C) \le \det_2(A + B + C) + \det_2(C)$. -/
theorem secondPartialFun_two_ineq_det {m n : ℕ}
    {A B C : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hC : C.PosSemidef) :
    secondPartialFun Matrix.det (A + C) + secondPartialFun Matrix.det (B + C) ≤
      secondPartialFun Matrix.det (A + B + C) + secondPartialFun Matrix.det C := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h1 : ∀ X : Matrix (Fin m × Fin 0) (Fin m × Fin 0) ℂ,
        secondPartialFun Matrix.det X = Matrix.of fun _ _ : Fin m ↦ (1 : ℂ) := by
      intro X; ext i j; simp [secondPartialFun_apply]
    simp_rw [h1]
    exact le_rfl
  · exact loewner_two_of_three_and_pos
      (secondPartialFun_three_ineq_det hA hB hC) (secondPartialDet_add_ge hn hA hB)

/-- Supporting two-term block Loewner inequality ($\Gamma = \det$, first partial function):
$\det_1(A + C) + \det_1(B + C) \le \det_1(A + B + C) + \det_1(C)$. -/
theorem firstPartialFun_two_ineq_det {m n : ℕ}
    {A B C : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hC : C.PosSemidef) :
    firstPartialFun Matrix.det (A + C) + firstPartialFun Matrix.det (B + C) ≤
      firstPartialFun Matrix.det (A + B + C) + firstPartialFun Matrix.det C := by
  simp only [firstPartialFun_eq_secondPartialFun_blockTranspose, blockTranspose_add]
  exact secondPartialFun_two_ineq_det
    (posSemidef_blockTranspose_iff.mpr hA) (posSemidef_blockTranspose_iff.mpr hB)
    (posSemidef_blockTranspose_iff.mpr hC)

/-- Supporting two-term block Loewner inequality ($\Gamma = \mathrm{d}_\chi^G$, second partial
function): $(\mathrm{d}_\chi^G)_2(A + C) + (\mathrm{d}_\chi^G)_2(B + C) \le
(\mathrm{d}_\chi^G)_2(A + B + C) + (\mathrm{d}_\chi^G)_2(C)$. -/
theorem secondPartialFun_two_ineq_genMatrixFun {m n : ℕ}
    (G : Subgroup (Equiv.Perm (Fin n))) [Fintype G]
    {W : Type*} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (ρ : Representation ℂ G W) [Representation.IsIrreducible ρ]
    {A B C : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hC : C.PosSemidef) :
    secondPartialFun (genMatrixFun G (fun σ ↦ ρ.character σ)) (A + C) +
        secondPartialFun (genMatrixFun G (fun σ ↦ ρ.character σ)) (B + C) ≤
      secondPartialFun (genMatrixFun G (fun σ ↦ ρ.character σ)) (A + B + C) +
        secondPartialFun (genMatrixFun G (fun σ ↦ ρ.character σ)) C := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have huniv : (Finset.univ : Finset G) = {1} :=
      Finset.eq_singleton_iff_unique_mem.mpr
        ⟨Finset.mem_univ 1, fun g _ ↦ Subtype.ext (Equiv.ext fun x ↦ x.elim0)⟩
    have h1 : ∀ X : Matrix (Fin m × Fin 0) (Fin m × Fin 0) ℂ,
        secondPartialFun (genMatrixFun G (fun σ ↦ ρ.character σ)) X =
          (Module.finrank ℂ W : ℂ) • (Matrix.of fun _ _ : Fin m ↦ (1 : ℂ)) := by
      intro X; ext i j
      simp only [secondPartialFun_apply, genMatrixFun_def, huniv, Finset.sum_singleton,
        ρ.char_one, Finset.univ_eq_empty, Finset.prod_empty, mul_one,
        Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    simp_rw [h1]
    exact le_rfl
  · let eStar := symmetrizerVec G (Module.finrank ℂ W) (fun σ ↦ ρ.character σ)
    let c : ℂ := (Fintype.card G : ℂ) / (Module.finrank ℂ W : ℂ)
    have hc : 0 ≤ c := by
      rw [Complex.nonneg_iff]
      refine ⟨?_, ?_⟩
      · simp only [c, ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_re]
        positivity
      · simp only [c, ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_im]
    have hq := secondPartialFun_add_of_quadratic hn (fun _ : Unit ↦ eStar)
      hA.transpose hB.transpose
    have hrewrite : ∀ X : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ,
        secondPartialFun (genMatrixFun G (fun σ ↦ ρ.character σ)) X =
          c • (secondPartialFun (fun Y : Matrix (Fin n) (Fin n) ℂ ↦
            ∑ _ : Unit, star eStar ⬝ᵥ (tensorPower n Y *ᵥ eStar)) Xᵀ)ᵀ := by
      intro X; ext i j
      have hblkT : (blockEntry Xᵀ j i)ᵀ = blockEntry X i j := by
        ext r s; simp [blockEntry_apply, Matrix.transpose_apply]
      simp only [secondPartialFun_apply, Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul,
        Finset.univ_unique, Finset.sum_singleton, c, eStar]
      have hms := genMatrixFun_transpose_eq G ρ (blockEntry Xᵀ j i)
      rwa [hblkT] at hms
    have hAB : secondPartialFun (genMatrixFun G (fun σ ↦ ρ.character σ)) A +
        secondPartialFun (genMatrixFun G (fun σ ↦ ρ.character σ)) B ≤
        secondPartialFun (genMatrixFun G (fun σ ↦ ρ.character σ)) (A + B) := by
      rw [hrewrite A, hrewrite B, hrewrite (A + B), Matrix.le_iff]
      rw [Matrix.le_iff] at hq
      set Γ := fun Y : Matrix (Fin n) (Fin n) ℂ ↦
        ∑ _ : Unit, star eStar ⬝ᵥ (tensorPower n Y *ᵥ eStar)
      have hid : c • (secondPartialFun Γ (A + B)ᵀ)ᵀ -
          (c • (secondPartialFun Γ Aᵀ)ᵀ + c • (secondPartialFun Γ Bᵀ)ᵀ) =
          c • ((secondPartialFun Γ (Aᵀ + Bᵀ) -
            (secondPartialFun Γ Aᵀ + secondPartialFun Γ Bᵀ))ᵀ) := by
        ext i j; simp [Matrix.transpose_add]; ring
      rw [hid]
      exact hq.transpose.smul hc
    exact loewner_two_of_three_and_pos
      (secondPartialFun_three_ineq_genMatrixFun G ρ hA hB hC) hAB

/-- Supporting two-term block Loewner inequality ($\Gamma = \mathrm{d}_\chi^G$, first partial
function). -/
theorem firstPartialFun_two_ineq_genMatrixFun {m n : ℕ}
    (G : Subgroup (Equiv.Perm (Fin m))) [Fintype G]
    {W : Type*} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (ρ : Representation ℂ G W) [Representation.IsIrreducible ρ]
    {A B C : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hC : C.PosSemidef) :
    firstPartialFun (genMatrixFun G (fun σ ↦ ρ.character σ)) (A + C) +
        firstPartialFun (genMatrixFun G (fun σ ↦ ρ.character σ)) (B + C) ≤
      firstPartialFun (genMatrixFun G (fun σ ↦ ρ.character σ)) (A + B + C) +
        firstPartialFun (genMatrixFun G (fun σ ↦ ρ.character σ)) C := by
  simp only [firstPartialFun_eq_secondPartialFun_blockTranspose, blockTranspose_add]
  exact secondPartialFun_two_ineq_genMatrixFun G ρ
    (posSemidef_blockTranspose_iff.mpr hA) (posSemidef_blockTranspose_iff.mpr hB)
    (posSemidef_blockTranspose_iff.mpr hC)

private lemma isIrreducible_trivial_blk (G : Type*) [Group G] :
    Representation.IsIrreducible (Representation.trivial ℂ G ℂ) where
  exists_pair_ne := ⟨⊥, ⊤, fun h ↦ by
    have h1 : (1 : ℂ) ∈ (⊤ : Subrepresentation (Representation.trivial ℂ G ℂ)) := trivial
    rw [← h] at h1
    exact one_ne_zero h1⟩
  eq_bot_or_eq_top U := by
    by_cases hU : U = ⊥
    · exact Or.inl hU
    · refine Or.inr (le_antisymm le_top fun y _ ↦ ?_)
      have hne : ∃ x ∈ U, x ≠ (0 : ℂ) := by
        by_contra hall
        push Not at hall
        apply hU
        exact le_antisymm (fun x hx ↦ hall x hx) bot_le
      obtain ⟨x, hxU, hx0⟩ := hne
      have hsmul : (y / x) • x ∈ U.toSubmodule := U.toSubmodule.smul_mem (y / x) hxU
      rw [smul_eq_mul, div_mul_cancel₀ y hx0] at hsmul
      exact hsmul

/-- Supporting two-term block Loewner inequality ($\Gamma = \mathrm{per}$, second partial
function): $\mathrm{per}_2(A + C) + \mathrm{per}_2(B + C) \le
\mathrm{per}_2(A + B + C) + \mathrm{per}_2(C)$. -/
theorem secondPartialFun_two_ineq_permanent {m n : ℕ}
    {A B C : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hC : C.PosSemidef) :
    secondPartialFun Matrix.permanent (A + C) + secondPartialFun Matrix.permanent (B + C) ≤
      secondPartialFun Matrix.permanent (A + B + C) + secondPartialFun Matrix.permanent C := by
  let G := (⊤ : Subgroup (Equiv.Perm (Fin n)))
  let : Fintype G := Subtype.fintype (fun _ ↦ True)
  let ρ := Representation.trivial ℂ G ℂ
  have hirr : Representation.IsIrreducible ρ := isIrreducible_trivial_blk G
  have heq : ∀ X : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ,
      secondPartialFun Matrix.permanent X =
        secondPartialFun (genMatrixFun G (fun σ ↦ ρ.character σ)) X := by
    intro X; ext i j
    have hchar : (fun σ : G ↦ ρ.character σ) = fun _ ↦ (1 : ℂ) := by
      ext σ
      have h1 : (Representation.trivial ℂ G ℂ) σ = 1 := rfl
      rw [Representation.character, h1, LinearMap.trace_one, Module.finrank_self, Nat.cast_one]
    simp only [secondPartialFun_apply, hchar]
    exact (genMatrixFun_top_one (blockEntry X i j)).symm
  simp_rw [heq]
  exact secondPartialFun_two_ineq_genMatrixFun G ρ hA hB hC

/-- Supporting two-term block Loewner inequality ($\Gamma = \mathrm{per}$, first partial
function): $\mathrm{per}_1(A + C) + \mathrm{per}_1(B + C) \le
\mathrm{per}_1(A + B + C) + \mathrm{per}_1(C)$. -/
theorem firstPartialFun_two_ineq_permanent {m n : ℕ}
    {A B C : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hC : C.PosSemidef) :
    firstPartialFun Matrix.permanent (A + C) + firstPartialFun Matrix.permanent (B + C) ≤
      firstPartialFun Matrix.permanent (A + B + C) + firstPartialFun Matrix.permanent C := by
  simp only [firstPartialFun_eq_secondPartialFun_blockTranspose, blockTranspose_add]
  exact secondPartialFun_two_ineq_permanent
    (posSemidef_blockTranspose_iff.mpr hA) (posSemidef_blockTranspose_iff.mpr hB)
    (posSemidef_blockTranspose_iff.mpr hC)

/-- Supporting two-term block Loewner inequality ($\Gamma = p_r$, second partial function):
$(p_r)_2(A + C) + (p_r)_2(B + C) \le (p_r)_2(A + B + C) + (p_r)_2(C)$ (`1 ≤ r`). -/
theorem secondPartialFun_two_ineq_powerSumTrace {m n r : ℕ} (hr : 1 ≤ r)
    {A B C : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hC : C.PosSemidef) :
    secondPartialFun (powerSumTrace r) (A + C) + secondPartialFun (powerSumTrace r) (B + C) ≤
      secondPartialFun (powerSumTrace r) (A + B + C) + secondPartialFun (powerSumTrace r) C := by
  have hAB : secondPartialFun (powerSumTrace r) A + secondPartialFun (powerSumTrace r) B ≤
      secondPartialFun (powerSumTrace r) (A + B) := by
    have heq : ∀ X : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ,
        secondPartialFun (powerSumTrace r) X =
          secondPartialFun (fun Y : Matrix (Fin n) (Fin n) ℂ ↦
            ∑ v : Fin r → Fin n,
              star (Pi.single v (1 : ℂ)) ⬝ᵥ (tensorPower r Y *ᵥ Pi.single v 1)) X := by
      intro X; ext i j
      simp only [secondPartialFun_apply]
      exact powerSumTrace_eq_quadratic r (blockEntry X i j)
    rw [heq A, heq B, heq (A + B)]
    exact secondPartialFun_add_of_quadratic hr (fun v ↦ Pi.single v 1) hA hB
  exact loewner_two_of_three_and_pos
    (secondPartialFun_three_ineq_powerSumTrace hr hA hB hC) hAB

/-- Supporting two-term block Loewner inequality ($\Gamma = p_r$, first partial function):
$(p_r)_1(A + C) + (p_r)_1(B + C) \le (p_r)_1(A + B + C) + (p_r)_1(C)$ (`1 ≤ r`). -/
theorem firstPartialFun_two_ineq_powerSumTrace {m n r : ℕ} (hr : 1 ≤ r)
    {A B C : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hC : C.PosSemidef) :
    firstPartialFun (powerSumTrace r) (A + C) + firstPartialFun (powerSumTrace r) (B + C) ≤
      firstPartialFun (powerSumTrace r) (A + B + C) + firstPartialFun (powerSumTrace r) C := by
  simp only [firstPartialFun_eq_secondPartialFun_blockTranspose, blockTranspose_add]
  exact secondPartialFun_two_ineq_powerSumTrace hr
    (posSemidef_blockTranspose_iff.mpr hA) (posSemidef_blockTranspose_iff.mpr hB)
    (posSemidef_blockTranspose_iff.mpr hC)

/-- Supporting two-term block Loewner inequality ($\Gamma = e_r$, second partial function):
$(e_r)_2(A + C) + (e_r)_2(B + C) \le (e_r)_2(A + B + C) + (e_r)_2(C)$ (`1 ≤ r`). -/
theorem secondPartialFun_two_ineq_elemSymmTrace {m n r : ℕ} (hr : 1 ≤ r)
    {A B C : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hC : C.PosSemidef) :
    secondPartialFun (elemSymmTrace r) (A + C) + secondPartialFun (elemSymmTrace r) (B + C) ≤
      secondPartialFun (elemSymmTrace r) (A + B + C) + secondPartialFun (elemSymmTrace r) C := by
  have hAB : secondPartialFun (elemSymmTrace r) A + secondPartialFun (elemSymmTrace r) B ≤
      secondPartialFun (elemSymmTrace r) (A + B) := by
    have heq : ∀ X : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ,
        secondPartialFun (elemSymmTrace r) X =
          secondPartialFun (fun Y : Matrix (Fin n) (Fin n) ℂ ↦
            ∑ I : Fin r ↪o Fin n,
              star (fun v : Fin r → Fin n ↦ antisymmIsoEmbed r n v I) ⬝ᵥ
                (tensorPower r Y *ᵥ fun v : Fin r → Fin n ↦ antisymmIsoEmbed r n v I)) X := by
      intro X; ext i j
      simp only [secondPartialFun_apply]
      exact elemSymmTrace_eq_quadratic r (blockEntry X i j)
    rw [heq A, heq B, heq (A + B)]
    exact secondPartialFun_add_of_quadratic hr (fun I v ↦ antisymmIsoEmbed r n v I) hA hB
  exact loewner_two_of_three_and_pos
    (secondPartialFun_three_ineq_elemSymmTrace hr hA hB hC) hAB

/-- Supporting two-term block Loewner inequality ($\Gamma = e_r$, first partial function):
$(e_r)_1(A + C) + (e_r)_1(B + C) \le (e_r)_1(A + B + C) + (e_r)_1(C)$ (`1 ≤ r`). -/
theorem firstPartialFun_two_ineq_elemSymmTrace {m n r : ℕ} (hr : 1 ≤ r)
    {A B C : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hC : C.PosSemidef) :
    firstPartialFun (elemSymmTrace r) (A + C) + firstPartialFun (elemSymmTrace r) (B + C) ≤
      firstPartialFun (elemSymmTrace r) (A + B + C) + firstPartialFun (elemSymmTrace r) C := by
  simp only [firstPartialFun_eq_secondPartialFun_blockTranspose, blockTranspose_add]
  exact secondPartialFun_two_ineq_elemSymmTrace hr
    (posSemidef_blockTranspose_iff.mpr hA) (posSemidef_blockTranspose_iff.mpr hB)
    (posSemidef_blockTranspose_iff.mpr hC)

/-- Supporting two-term block Loewner inequality ($\Gamma = s_r$, second partial function):
$(s_r)_2(A + C) + (s_r)_2(B + C) \le (s_r)_2(A + B + C) + (s_r)_2(C)$ (`1 ≤ r`). -/
theorem secondPartialFun_two_ineq_completeSymmTrace {m n r : ℕ} (hr : 1 ≤ r)
    {A B C : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hC : C.PosSemidef) :
    secondPartialFun (completeSymmTrace r) (A + C) +
        secondPartialFun (completeSymmTrace r) (B + C) ≤
      secondPartialFun (completeSymmTrace r) (A + B + C) +
        secondPartialFun (completeSymmTrace r) C := by
  have hAB : secondPartialFun (completeSymmTrace r) A + secondPartialFun (completeSymmTrace r) B ≤
      secondPartialFun (completeSymmTrace r) (A + B) := by
    have heq : ∀ X : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ,
        secondPartialFun (completeSymmTrace r) X =
          secondPartialFun (fun Y : Matrix (Fin n) (Fin n) ℂ ↦
            ∑ s : Sym (Fin n) r,
              star (fun v : Fin r → Fin n ↦ symmIsoEmbed r n v s) ⬝ᵥ
                (tensorPower r Y *ᵥ fun v : Fin r → Fin n ↦ symmIsoEmbed r n v s)) X := by
      intro X; ext i j
      simp only [secondPartialFun_apply]
      exact completeSymmTrace_eq_quadratic r (blockEntry X i j)
    rw [heq A, heq B, heq (A + B)]
    exact secondPartialFun_add_of_quadratic hr (fun s v ↦ symmIsoEmbed r n v s) hA hB
  exact loewner_two_of_three_and_pos
    (secondPartialFun_three_ineq_completeSymmTrace hr hA hB hC) hAB

/-- Supporting two-term block Loewner inequality ($\Gamma = s_r$, first partial function):
$(s_r)_1(A + C) + (s_r)_1(B + C) \le (s_r)_1(A + B + C) + (s_r)_1(C)$ (`1 ≤ r`). -/
theorem firstPartialFun_two_ineq_completeSymmTrace {m n r : ℕ} (hr : 1 ≤ r)
    {A B C : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hC : C.PosSemidef) :
    firstPartialFun (completeSymmTrace r) (A + C) +
        firstPartialFun (completeSymmTrace r) (B + C) ≤
      firstPartialFun (completeSymmTrace r) (A + B + C) +
        firstPartialFun (completeSymmTrace r) C := by
  simp only [firstPartialFun_eq_secondPartialFun_blockTranspose, blockTranspose_add]
  exact secondPartialFun_two_ineq_completeSymmTrace hr
    (posSemidef_blockTranspose_iff.mpr hA) (posSemidef_blockTranspose_iff.mpr hB)
    (posSemidef_blockTranspose_iff.mpr hC)

private lemma blockEntry_uniqueProd_zero {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) :
    blockEntry (X.reindex (Equiv.uniqueProd (Fin n) (Fin 1)).symm
      (Equiv.uniqueProd (Fin n) (Fin 1)).symm) 0 0 = X := by
  ext r s; simp [Equiv.uniqueProd, blockEntry_apply, Matrix.reindex_apply]

private lemma finOne_entry_le {L R : Matrix (Fin 1) (Fin 1) ℂ} (hLR : L ≤ R) :
    L 0 0 ≤ R 0 0 := by
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec] at hLR
  have h00 := hLR.2 (fun _ : Fin 1 ↦ 1)
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.univ_unique,
    Fin.default_eq_zero, Finset.sum_singleton, star_one, one_mul, mul_one,
    Matrix.sub_apply] at h00
  exact sub_nonneg.mp h00

/-- **Chang–Paksoy–Zhang generalized matrix function inequality (Section 1, Eq. (4))**:
for positive semidefinite $n \times n$ matrices $A, B, C$,
$\mathrm{d}_\chi^G(A+B) + \mathrm{d}_\chi^G(A+C) + \mathrm{d}_\chi^G(B+C) \le
\mathrm{d}_\chi^G(A+B+C) + \mathrm{d}_\chi^G(A) + \mathrm{d}_\chi^G(B) + \mathrm{d}_\chi^G(C)$. -/
theorem genMatrixFun_triple_four_ge {n : ℕ}
    (G : Subgroup (Equiv.Perm (Fin n))) [Fintype G]
    {W : Type*} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (ρ : Representation ℂ G W) [Representation.IsIrreducible ρ]
    {A B C : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hC : C.PosSemidef) :
    genMatrixFun G (fun σ ↦ ρ.character σ) (A + B) +
        genMatrixFun G (fun σ ↦ ρ.character σ) (A + C) +
        genMatrixFun G (fun σ ↦ ρ.character σ) (B + C) ≤
      genMatrixFun G (fun σ ↦ ρ.character σ) (A + B + C) +
        genMatrixFun G (fun σ ↦ ρ.character σ) A +
        genMatrixFun G (fun σ ↦ ρ.character σ) B +
        genMatrixFun G (fun σ ↦ ρ.character σ) C := by
  let e : (Fin 1 × Fin n) ≃ Fin n := Equiv.uniqueProd (Fin n) (Fin 1)
  have hAr := (posSemidef_reindex e.symm).mpr hA
  have hBr := (posSemidef_reindex e.symm).mpr hB
  have hCr := (posSemidef_reindex e.symm).mpr hC
  simpa only [e, Matrix.add_apply, secondPartialFun_apply, blockEntry_add,
    blockEntry_uniqueProd_zero] using
    finOne_entry_le (secondPartialFun_three_ineq_genMatrixFun G ρ hAr hBr hCr)

/-- **Paksoy–Turkmen–Zhang generalized matrix function inequality (Section 1, Eq. (3))**:
$\mathrm{d}_\chi^G(A + C) + \mathrm{d}_\chi^G(B + C) \le
\mathrm{d}_\chi^G(A + B + C) + \mathrm{d}_\chi^G(C)$. -/
theorem genMatrixFun_triple_two_ge {n : ℕ}
    (G : Subgroup (Equiv.Perm (Fin n))) [Fintype G]
    {W : Type*} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (ρ : Representation ℂ G W) [Representation.IsIrreducible ρ]
    {A B C : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hC : C.PosSemidef) :
    genMatrixFun G (fun σ ↦ ρ.character σ) (A + C) +
        genMatrixFun G (fun σ ↦ ρ.character σ) (B + C) ≤
      genMatrixFun G (fun σ ↦ ρ.character σ) (A + B + C) +
        genMatrixFun G (fun σ ↦ ρ.character σ) C := by
  let e : (Fin 1 × Fin n) ≃ Fin n := Equiv.uniqueProd (Fin n) (Fin 1)
  simpa only [e, Matrix.add_apply, secondPartialFun_apply, blockEntry_add,
    blockEntry_uniqueProd_zero] using
    finOne_entry_le (secondPartialFun_two_ineq_genMatrixFun G ρ
      ((posSemidef_reindex e.symm).mpr hA) ((posSemidef_reindex e.symm).mpr hB)
      ((posSemidef_reindex e.symm).mpr hC))

/-- **Merris superadditivity of generalized matrix functions (Section 1, Eq. (2))**:
$\mathrm{d}_\chi^G(A + B) \ge \mathrm{d}_\chi^G(A) + \mathrm{d}_\chi^G(B)$ (`1 ≤ n`). -/
theorem genMatrixFun_add_ge {n : ℕ} (hn : 1 ≤ n)
    (G : Subgroup (Equiv.Perm (Fin n))) [Fintype G]
    {W : Type*} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (ρ : Representation ℂ G W) [Representation.IsIrreducible ρ]
    {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    genMatrixFun G (fun σ ↦ ρ.character σ) A + genMatrixFun G (fun σ ↦ ρ.character σ) B ≤
      genMatrixFun G (fun σ ↦ ρ.character σ) (A + B) := by
  have h0 : genMatrixFun G (fun σ ↦ ρ.character σ) (0 : Matrix (Fin n) (Fin n) ℂ) = 0 := by
    simp only [genMatrixFun_def, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun σ _ ↦ ?_
    rw [Finset.prod_eq_zero (Finset.mem_univ ⟨0, hn⟩) rfl, mul_zero]
  have h := genMatrixFun_triple_two_ge G ρ hA hB Matrix.PosSemidef.zero
  simpa only [add_zero, h0] using h

/-- **Four-term determinantal triple inequality (Section 2 Remark, `main.tex:425-427`)**:
$\det(A+B) + \det(A+C) + \det(B+C) \le \det(A+B+C) + \det A + \det B + \det C$. -/
theorem det_triple_four_ge {n : ℕ} {A B C : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hC : C.PosSemidef) :
    (A + B).det + (A + C).det + (B + C).det ≤
      (A + B + C).det + A.det + B.det + C.det := by
  let e : (Fin 1 × Fin n) ≃ Fin n := Equiv.uniqueProd (Fin n) (Fin 1)
  have hAr := (posSemidef_reindex e.symm).mpr hA
  have hBr := (posSemidef_reindex e.symm).mpr hB
  have hCr := (posSemidef_reindex e.symm).mpr hC
  simpa only [e, Matrix.add_apply, secondPartialFun_apply, blockEntry_add,
    blockEntry_uniqueProd_zero] using
    finOne_entry_le (secondPartialFun_three_ineq_det hAr hBr hCr)

/-- **Two-term determinantal triple inequality (Section 2 Remark, `main.tex:429`)**:
$\det(A + C) + \det(B + C) \le \det(A + B + C) + \det C$. -/
theorem det_triple_two_ge {n : ℕ} {A B C : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hC : C.PosSemidef) :
    (A + C).det + (B + C).det ≤ (A + B + C).det + C.det := by
  let e : (Fin 1 × Fin n) ≃ Fin n := Equiv.uniqueProd (Fin n) (Fin 1)
  simpa only [e, Matrix.add_apply, secondPartialFun_apply, blockEntry_add,
    blockEntry_uniqueProd_zero] using
    finOne_entry_le (secondPartialFun_two_ineq_det
      ((posSemidef_reindex e.symm).mpr hA) ((posSemidef_reindex e.symm).mpr hB)
      ((posSemidef_reindex e.symm).mpr hC))

/-- **Minkowski–Loewner determinant superadditivity (Section 1, Eq. (1))**:
$\det(A + B) \ge \det(A) + \det(B)$ (`1 ≤ n`). -/
theorem det_add_ge {n : ℕ} (hn : 1 ≤ n) {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    A.det + B.det ≤ (A + B).det := by
  let e : (Fin 1 × Fin n) ≃ Fin n := Equiv.uniqueProd (Fin n) (Fin 1)
  simpa only [e, Matrix.add_apply, secondPartialFun_apply, blockEntry_add,
    blockEntry_uniqueProd_zero] using
    finOne_entry_le (secondPartialDet_add_ge hn
      ((posSemidef_reindex e.symm).mpr hA) ((posSemidef_reindex e.symm).mpr hB))

/-- Non-vacuity and strictness witness in $\mathbb{M}_2(\mathbb{M}_2)$: for the non-diagonal
rank-one positive semidefinite block matrices $A = v v^*$ and $B = w w^*$ with $v = (1, 0, 1, 0)$
and $w = (0, 1, 0, 1)$, $\det_2(A) = \det_2(B) = 0$ while $\det_2(A + B) = J_2 > 0$. -/
theorem partialDet_strict_witness_fin_two :
    let v : Fin 2 × Fin 2 → ℂ := fun p ↦ if p = (0, 0) ∨ p = (1, 0) then 1 else 0
    let w : Fin 2 × Fin 2 → ℂ := fun p ↦ if p = (0, 1) ∨ p = (1, 1) then 1 else 0
    let A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
      Matrix.of fun p q ↦ star (v p) * v q
    let B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
      Matrix.of fun p q ↦ star (w p) * w q
    A.PosSemidef ∧ B.PosSemidef ∧
      secondPartialFun Matrix.det A = 0 ∧
      secondPartialFun Matrix.det B = 0 ∧
      secondPartialFun Matrix.det (A + B) = Matrix.of (fun _ _ ↦ 1) ∧
      secondPartialFun Matrix.det A + secondPartialFun Matrix.det B <
        secondPartialFun Matrix.det (A + B) := by
  intro v w A B
  have hA : A.PosSemidef := TauCeti.posSemidef_rankOne v
  have hB : B.PosSemidef := TauCeti.posSemidef_rankOne w
  have hdA : secondPartialFun Matrix.det A = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [secondPartialFun_apply, Matrix.det_fin_two, blockEntry_apply, A, v]
  have hdB : secondPartialFun Matrix.det B = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [secondPartialFun_apply, Matrix.det_fin_two, blockEntry_apply, B, w]
  have hdAB : secondPartialFun Matrix.det (A + B) = Matrix.of (fun _ _ ↦ 1) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [secondPartialFun_apply, Matrix.det_fin_two, blockEntry_apply, A, B, v, w]
  refine ⟨hA, hB, hdA, hdB, hdAB, ?_⟩
  rw [hdA, hdB, hdAB, zero_add, lt_iff_le_and_ne]
  refine ⟨Matrix.nonneg_iff_posSemidef.mpr TauCeti.posSemidef_const_one, ?_⟩
  intro h01
  have h00 := congrFun (congrFun h01 0) 0
  simp at h00

end Corollary36AndSpecializations

end Papers.arxiv_2003_05230
