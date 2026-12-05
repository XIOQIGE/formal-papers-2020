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

public import PaperLib.Analysis.Matrix.LogMajorization
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.RepresentationTheory.Character
public import TauCeti.Data.Sym.Basic
public import TauCeti.LinearAlgebra.Matrix.Kronecker.Power

import PaperLib.LinearAlgebra.Determinant.Compound
import TauCeti.RepresentationTheory.CharacterTable.Values

/-!
# Tensor Powers, Compound and Symmetric Powers, and Symmetrizers (`arXiv:2003.05230v2`, Section 1)

This module formalizes the tensor-power constructions, generalized matrix functions (immanants),
and symmetrizers of Section 1 ("Introduction") of Yang Huang, Yongtao Li, Lihua Feng, and Weijun
Liu, *Inequalities for generalized matrix function and inner product* (`arXiv:2003.05230v2`, 2022),
together with additional supporting compound/symmetric power and eigenvalue-functional
constructions built on canonical `Mathlib`, `TauCeti`, and `PaperLib` matrix carriers:

1. **Kronecker powers and supporting antisymmetric / symmetric powers**:
   - `tensorPower`: the `r`-fold Kronecker power `A.kroneckerPower (Fin r)`.
   - `antisymmPower` (supporting): the `r`-th compound matrix `Matrix.compoundMatrix r A`,
     identified with the isometric compression
     `(antisymmIsoEmbed r n)ᴴ * tensorPower r A * antisymmIsoEmbed r n`.
   - `symmPower` (supporting): the `r`-th symmetric tensor power
     `(symmIsoEmbed r n)ᴴ * tensorPower r A * symmIsoEmbed r n`.
2. **Supporting eigenvalue symmetric functionals**:
   - `powerSumTrace r A = (A.trace) ^ r`, `elemSymmTrace r A = (antisymmPower r A).trace`, and
     `completeSymmTrace r A = (symmPower r A).trace`, with `elemSymmTrace 1 A = A.trace`,
     `completeSymmTrace 1 A = A.trace`, and `elemSymmTrace n A = A.det`.
3. **Symmetrizers and generalized matrix functions (Section 1, Eqs. (5)–(6))**:
   - `genMatrixFun G χ A`: the immanant $\mathrm{d}_\chi^G(A) = \sum_{\sigma \in G} \chi(\sigma)
     \prod_{i=1}^n A_{i, \sigma(i)}$ for a subgroup `G ≤ Equiv.Perm (Fin n)` and function
     `χ : G → R`, recovering `A.det`, `A.permanent`, and the diagonal product $\prod_i A_{ii}$.
   - `symmetrizerVec G deg χ`: the symmetrized tensor $e^* = S(e_1 \otimes \cdots \otimes e_n)$
     and the Merris–Schur quadratic-form identity `genMatrixFun_transpose_eq`.

## Main declarations

* `Papers.arxiv_2003_05230.tensorPower`, `Papers.arxiv_2003_05230.antisymmPower`,
  `Papers.arxiv_2003_05230.symmPower`
* `Papers.arxiv_2003_05230.antisymmIsoEmbed`, `Papers.arxiv_2003_05230.antisymmPower_eq_conj`,
  `Papers.arxiv_2003_05230.symmIsoEmbed`, `Papers.arxiv_2003_05230.symmPower_eq_conj`,
  `Papers.arxiv_2003_05230.symmIsoEmbed_conjTranspose_mul_self`,
  `Papers.arxiv_2003_05230.symmProj_commute_tensorPower`,
  `Papers.arxiv_2003_05230.symmPower_diagonal`,
  `Papers.arxiv_2003_05230.symmPower_conjTranspose`
* `Papers.arxiv_2003_05230.powerSumTrace`, `Papers.arxiv_2003_05230.elemSymmTrace`,
  `Papers.arxiv_2003_05230.completeSymmTrace`,
  `Papers.arxiv_2003_05230.elemSymmTrace_one`, `Papers.arxiv_2003_05230.completeSymmTrace_one`,
  `Papers.arxiv_2003_05230.elemSymmTrace_self`
* `Papers.arxiv_2003_05230.genMatrixFun`, `Papers.arxiv_2003_05230.genMatrixFun_top_sign`,
  `Papers.arxiv_2003_05230.genMatrixFun_top_one`,
  `Papers.arxiv_2003_05230.genMatrixFun_bot_one`,
  `Papers.arxiv_2003_05230.symmetrizerVec`, `Papers.arxiv_2003_05230.genMatrixFun_transpose_eq`

## Source correspondence

* `arXiv:2003.05230v2` (`main.tex`), Section 1 (lines 76–195):
  - Generalized matrix function $\mathrm{d}_\chi^G(A)$ (lines 78–92) -> `genMatrixFun`,
    `genMatrixFun_top_sign`, `genMatrixFun_top_one`, `genMatrixFun_bot_one`
  - Kronecker tensor powers (lines 143–175) -> `tensorPower`
  - Symmetrizer (Eq. (5), lines 165–168) and Merris–Schur identity (Eq. (6), lines 181–183) ->
    `symmetrizerVec`, `genMatrixFun_transpose_eq`
  - Additional supporting constructions -> `antisymmPower`, `symmPower`, `powerSumTrace`,
    `elemSymmTrace`, `completeSymmTrace`
-/

public section

noncomputable section

open Finset Matrix
open scoped BigOperators Kronecker MatrixOrder ComplexOrder

namespace Papers.arxiv_2003_05230

/-! ### Kronecker powers, antisymmetric powers, and symmetric powers -/

section TensorPowerDefs

/-- The `r`-fold Kronecker power $\otimes^r A$ of a matrix `A : Matrix m n R`, indexed by
`(Fin r → m) × (Fin r → n)`. -/
def tensorPower {m n R : Type*} [CommMonoid R] (r : ℕ) (A : Matrix m n R) :
    Matrix (Fin r → m) (Fin r → n) R :=
  A.kroneckerPower (Fin r)

/-- Definitional equation for `tensorPower`. -/
theorem tensorPower_def {m n R : Type*} [CommMonoid R] (r : ℕ) (A : Matrix m n R) :
    tensorPower r A = A.kroneckerPower (Fin r) := by
  unfold tensorPower; rfl

/-- Entrywise evaluation of `tensorPower`. -/
@[simp, grind =]
theorem tensorPower_apply {m n R : Type*} [CommMonoid R] (r : ℕ) (A : Matrix m n R)
    (v : Fin r → m) (u : Fin r → n) :
    tensorPower r A v u = ∏ i : Fin r, A (v i) (u i) := by
  rw [tensorPower_def, Matrix.kroneckerPower_apply]

/-- The `r`-th antisymmetric tensor power (compound matrix) $\wedge^r A$ of an `n × n` matrix `A`.
-/
def antisymmPower {n : ℕ} {R : Type*} [CommRing R] (r : ℕ) (A : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin r ↪o Fin n) (Fin r ↪o Fin n) R :=
  Matrix.compoundMatrix r A

/-- Definitional equation for `antisymmPower`. -/
theorem antisymmPower_def {n : ℕ} {R : Type*} [CommRing R] (r : ℕ)
    (A : Matrix (Fin n) (Fin n) R) :
    antisymmPower r A = Matrix.compoundMatrix r A := by
  unfold antisymmPower; rfl

/-- Entrywise evaluation of `antisymmPower` as the `r × r` minor determinant
`(A.submatrix I J).det`. -/
@[simp, grind =]
theorem antisymmPower_apply {n : ℕ} {R : Type*} [CommRing R] (r : ℕ)
    (A : Matrix (Fin n) (Fin n) R) (I J : Fin r ↪o Fin n) :
    antisymmPower r A I J = (A.submatrix I J).det := by
  rw [antisymmPower_def, Matrix.compoundMatrix_apply]

private lemma symFiber_pos (r n : ℕ) (s : Sym (Fin n) r) :
    0 < Fintype.card {v : Fin r → Fin n // Sym.ofFn v = s} := by
  obtain ⟨v, hv⟩ := Sym.ofFn_surjective (α := Fin n) (n := r) s
  exact Fintype.card_pos_iff.mpr ⟨⟨v, hv⟩⟩

/-- Isometric embedding matrix from symmetric multi-indices `Sym (Fin n) r` into tensor
multi-indices `Fin r → Fin n`. -/
def symmIsoEmbed (r n : ℕ) : Matrix (Fin r → Fin n) (Sym (Fin n) r) ℂ :=
  Matrix.of fun v s ↦
    if Sym.ofFn v = s then
      ((Real.sqrt (Fintype.card {w : Fin r → Fin n // Sym.ofFn w = s}) : ℝ) : ℂ)⁻¹
    else 0

/-- Definitional equation for `symmIsoEmbed`. -/
theorem symmIsoEmbed_def (r n : ℕ) :
    symmIsoEmbed r n = Matrix.of fun v s ↦
      if Sym.ofFn v = s then
        ((Real.sqrt (Fintype.card {w : Fin r → Fin n // Sym.ofFn w = s}) : ℝ) : ℂ)⁻¹
      else 0 := by
  unfold symmIsoEmbed; rfl

/-- Entrywise evaluation of `symmIsoEmbed`. -/
@[simp, grind =]
theorem symmIsoEmbed_apply (r n : ℕ) (v : Fin r → Fin n) (s : Sym (Fin n) r) :
    symmIsoEmbed r n v s =
      if Sym.ofFn v = s then
        ((Real.sqrt (Fintype.card {w : Fin r → Fin n // Sym.ofFn w = s}) : ℝ) : ℂ)⁻¹
      else 0 := by
  rw [symmIsoEmbed_def, Matrix.of_apply]

/-- The `r`-th symmetric tensor power $\vee^r A$ of an `n × n` complex matrix `A`, represented in
the orthonormal symmetric tensor basis indexed by `Sym (Fin n) r`. -/
def symmPower {n : ℕ} (r : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Sym (Fin n) r) (Sym (Fin n) r) ℂ :=
  (symmIsoEmbed r n)ᴴ * tensorPower r A * symmIsoEmbed r n

/-- Definitional equation for `symmPower`. -/
theorem symmPower_def {n : ℕ} (r : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    symmPower r A = (symmIsoEmbed r n)ᴴ * tensorPower r A * symmIsoEmbed r n := by
  unfold symmPower; rfl

end TensorPowerDefs

/-! ### Isometric subspace compressions for $\wedge^r$ and $\vee^r$ -/

section Compressions

/-- The unique permutation `σ : Equiv.Perm (Fin r)` such that `v = I ∘ σ` whenever
`Set.range v = Set.range I`. -/
def antisymmPermOfRange {r n : ℕ} (v : Fin r → Fin n) (I : Fin r ↪o Fin n)
    (h : Set.range v = Set.range I) : Equiv.Perm (Fin r) :=
  let f : Fin r → Fin r :=
    fun k ↦ (Equiv.ofInjective I I.injective).symm ⟨v k, h ▸ Set.mem_range_self k⟩
  have hf_surj : Function.Surjective f := by
    intro a
    obtain ⟨k, hk⟩ := h.symm ▸ Set.mem_range_self a
    refine ⟨k, I.injective ?_⟩
    have h1 : I (f k) = v k :=
      Equiv.apply_ofInjective_symm I.injective ⟨v k, h ▸ Set.mem_range_self k⟩
    exact h1.trans hk
  have hf_inj : Function.Injective f := Finite.injective_iff_surjective.mpr hf_surj
  Equiv.ofBijective f ⟨hf_inj, hf_surj⟩

private lemma antisymmPermOfRange_apply {r n : ℕ} (v : Fin r → Fin n) (I : Fin r ↪o Fin n)
    (h : Set.range v = Set.range I) (k : Fin r) :
    I (antisymmPermOfRange v I h k) = v k :=
  Equiv.apply_ofInjective_symm I.injective ⟨v k, h ▸ Set.mem_range_self k⟩

private lemma antisymmPermOfRange_comp {r n : ℕ} (I : Fin r ↪o Fin n) (σ : Equiv.Perm (Fin r))
    (h : Set.range (I ∘ σ) = Set.range I) :
    antisymmPermOfRange (I ∘ σ) I h = σ :=
  Equiv.Perm.ext fun k ↦ I.injective (antisymmPermOfRange_apply (I ∘ σ) I h k)

/-- Isometric embedding matrix from increasing `r`-tuples `Fin r ↪o Fin n` into tensor
multi-indices `Fin r → Fin n` via normalized antisymmetrization. -/
def antisymmIsoEmbed (r n : ℕ) : Matrix (Fin r → Fin n) (Fin r ↪o Fin n) ℂ :=
  Matrix.of fun (v : Fin r → Fin n) (I : Fin r ↪o Fin n) ↦
    if h : Set.range v = Set.range (I : Fin r → Fin n) then
      ((Equiv.Perm.sign (antisymmPermOfRange v I h) : ℤ) : ℂ) /
        ((Real.sqrt (r.factorial) : ℝ) : ℂ)
    else 0

/-- Definitional equation for `antisymmIsoEmbed`. -/
theorem antisymmIsoEmbed_def (r n : ℕ) :
    antisymmIsoEmbed r n = Matrix.of fun (v : Fin r → Fin n) (I : Fin r ↪o Fin n) ↦
      if h : Set.range v = Set.range (I : Fin r → Fin n) then
        ((Equiv.Perm.sign (antisymmPermOfRange v I h) : ℤ) : ℂ) /
          ((Real.sqrt (r.factorial) : ℝ) : ℂ)
      else 0 := by
  unfold antisymmIsoEmbed; rfl

/-- Entrywise evaluation of `antisymmIsoEmbed`. -/
@[simp, grind =]
theorem antisymmIsoEmbed_apply (r n : ℕ) (v : Fin r → Fin n) (I : Fin r ↪o Fin n) :
    antisymmIsoEmbed r n v I =
      if h : Set.range v = Set.range (I : Fin r → Fin n) then
        ((Equiv.Perm.sign (antisymmPermOfRange v I h) : ℤ) : ℂ) /
          ((Real.sqrt (r.factorial) : ℝ) : ℂ)
      else 0 := by
  rw [antisymmIsoEmbed_def, Matrix.of_apply]

/-- `antisymmPower r A` equals the isometric compression
`(antisymmIsoEmbed r n)ᴴ * tensorPower r A * antisymmIsoEmbed r n`. -/
theorem antisymmPower_eq_conj {n : ℕ} (r : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    antisymmPower r A = (antisymmIsoEmbed r n)ᴴ * tensorPower r A * antisymmIsoEmbed r n := by
  ext I J
  rw [antisymmPower_apply, Matrix.det_apply']
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, antisymmIsoEmbed_apply,
    tensorPower_apply]
  have hfac_sq : (((Real.sqrt (r.factorial) : ℝ) : ℂ)) * ((Real.sqrt (r.factorial) : ℝ) : ℂ) =
      (r.factorial : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
  have hsumI : ∀ u : Fin r → Fin n,
      (∑ v : Fin r → Fin n,
        star (if h : Set.range v = Set.range I then
          ((Equiv.Perm.sign (antisymmPermOfRange v I h) : ℤ) : ℂ) /
            ((Real.sqrt (r.factorial) : ℝ) : ℂ) else 0) *
        ∏ k : Fin r, A (v k) (u k)) =
      ∑ σ : Equiv.Perm (Fin r),
        (((Equiv.Perm.sign σ : ℤ) : ℂ) / ((Real.sqrt (r.factorial) : ℝ) : ℂ)) *
        ∏ k : Fin r, A (I (σ k)) (u k) := by
    intro u
    rw [← Finset.sum_subset (Finset.subset_univ
      (Finset.univ.image (fun σ : Equiv.Perm (Fin r) ↦ I ∘ σ)))]
    · rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun σ _ ↦ ?_
        have hr : Set.range (I ∘ σ) = Set.range I := by
          rw [Set.range_comp, σ.range_eq_univ, Set.image_univ]
        rw [dite_eq_left hr, antisymmPermOfRange_comp I σ hr]
        simp [RCLike.star_def]
      · intro σ₁ _ σ₂ _ h12
        exact Equiv.Perm.ext fun k ↦ I.injective (congrFun h12 k)
    · intro v _ hv
      have hnr : ¬ Set.range v = Set.range I := by
        intro hr
        apply hv
        refine Finset.mem_image.mpr ⟨antisymmPermOfRange v I hr, Finset.mem_univ _, ?_⟩
        exact funext fun k ↦ antisymmPermOfRange_apply v I hr k
      simp only [hnr, ↓reduceDIte, star_zero, zero_mul]
  conv_rhs =>
    arg 2
    ext x
    rw [hsumI, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hsumJ : ∀ σ : Equiv.Perm (Fin r),
      (∑ u : Fin r → Fin n,
        (((Equiv.Perm.sign σ : ℤ) : ℂ) / ((Real.sqrt (r.factorial) : ℝ) : ℂ)) *
          (∏ k : Fin r, A (I (σ k)) (u k)) *
        (if h : Set.range u = Set.range J then
          ((Equiv.Perm.sign (antisymmPermOfRange u J h) : ℤ) : ℂ) /
            ((Real.sqrt (r.factorial) : ℝ) : ℂ) else 0)) =
      ∑ τ : Equiv.Perm (Fin r),
        (((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) / (r.factorial : ℂ)) *
        ∏ k : Fin r, A (I (σ k)) (J (τ k)) := by
    intro σ
    rw [← Finset.sum_subset (Finset.subset_univ
      (Finset.univ.image (fun τ : Equiv.Perm (Fin r) ↦ J ∘ τ)))]
    · rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun τ _ ↦ ?_
        have hr : Set.range (J ∘ τ) = Set.range J := by
          rw [Set.range_comp, τ.range_eq_univ, Set.image_univ]
        rw [dite_eq_left hr, antisymmPermOfRange_comp J τ hr]
        dsimp only [Function.comp_apply]
        calc
          _ = (((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ)) /
              (((Real.sqrt (r.factorial) : ℝ) : ℂ) * ((Real.sqrt (r.factorial) : ℝ) : ℂ)) *
              ∏ k : Fin r, A (I (σ k)) (J (τ k)) := by ring
          _ = _ := by rw [hfac_sq]
      · intro τ₁ _ τ₂ _ h12
        exact Equiv.Perm.ext fun k ↦ J.injective (congrFun h12 k)
    · intro u _ hu
      have hnr : ¬ Set.range u = Set.range J := by
        intro hr
        apply hu
        refine Finset.mem_image.mpr ⟨antisymmPermOfRange u J hr, Finset.mem_univ _, ?_⟩
        exact funext fun k ↦ antisymmPermOfRange_apply u J hr k
      simp only [hnr, ↓reduceDIte, mul_zero]
  simp_rw [hsumJ]
  have hinner : ∀ σ : Equiv.Perm (Fin r),
      (∑ τ : Equiv.Perm (Fin r),
        (((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) / (r.factorial : ℂ)) *
        ∏ k : Fin r, A (I (σ k)) (J (τ k))) =
      (1 / (r.factorial : ℂ)) * ∑ ρ : Equiv.Perm (Fin r),
        ((Equiv.Perm.sign ρ : ℤ) : ℂ) * ∏ i : Fin r, A (I i) (J (ρ i)) := by
    intro σ
    rw [Finset.mul_sum]
    refine Eq.trans ?_ (Equiv.sum_comp (Equiv.mulRight σ⁻¹) (fun ρ ↦
      (1 / (r.factorial : ℂ)) * (((Equiv.Perm.sign ρ : ℤ) : ℂ) *
        ∏ i : Fin r, A (I i) (J (ρ i)))))
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    simp only [Equiv.coe_mulRight, Equiv.Perm.sign_mul, Equiv.Perm.sign_inv, Units.val_mul,
      Int.cast_mul]
    have hprod : ∏ i : Fin r, A (I i) (J ((τ * σ⁻¹) i)) = ∏ k : Fin r, A (I (σ k)) (J (τ k)) := by
      refine (Equiv.prod_comp σ (fun i ↦ A (I i) (J ((τ * σ⁻¹) i)))).symm.trans ?_
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      simp [Equiv.Perm.mul_apply]
    rw [hprod]
    have hsign_sq : (((Equiv.Perm.sign σ : ℤ) : ℂ)) * (((Equiv.Perm.sign σ : ℤ) : ℂ)) = 1 := by
      norm_cast
      exact congrArg Units.val (Int.units_mul_self (Equiv.Perm.sign σ))
    calc
      (((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) / (r.factorial : ℂ)) *
          ∏ k : Fin r, A (I (σ k)) (J (τ k)) =
        (1 / (r.factorial : ℂ)) *
          ((((Equiv.Perm.sign τ : ℤ) : ℂ) * ((Equiv.Perm.sign σ : ℤ) : ℂ)) *
          ∏ k : Fin r, A (I (σ k)) (J (τ k))) := by ring
      _ = _ := by
        rw [← mul_assoc (1 / (r.factorial : ℂ)), mul_comm (((Equiv.Perm.sign τ : ℤ) : ℂ))]
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have hcard_ne : (r.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  field_simp [hcard_ne]
  refine (Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin r)))
    (fun ρ ↦ ((Equiv.Perm.sign ρ : ℤ) : ℂ) *
      ∏ i : Fin r, A.submatrix I J (ρ i) i)).symm.trans ?_
  refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  simp only [Equiv.inv_apply, Equiv.Perm.sign_inv, Matrix.submatrix_apply]
  congr 1
  refine (Equiv.prod_comp ρ (fun i ↦ A (I (ρ⁻¹ i)) (J i))).symm.trans ?_
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp

/-- `symmPower r A` equals `(symmIsoEmbed r n)ᴴ * tensorPower r A * symmIsoEmbed r n`. -/
theorem symmPower_eq_conj {n : ℕ} (r : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    symmPower r A = (symmIsoEmbed r n)ᴴ * tensorPower r A * symmIsoEmbed r n :=
  symmPower_def r A

private def fiberPermEquiv {r n : ℕ} (v : Fin r → Fin n) :
    (Σ k : {k : Fin r → Fin n // Sym.ofFn k = Sym.ofFn v},
      {σ : Equiv.Perm (Fin r) // v ∘ σ = k.1}) ≃ Equiv.Perm (Fin r) where
  toFun p := p.2.1
  invFun σ := ⟨⟨v ∘ σ, Sym.ofFn_comp_perm σ v⟩, ⟨σ, rfl⟩⟩
  left_inv p := by
    rcases p with ⟨⟨k, hk⟩, ⟨σ, hσ⟩⟩
    dsimp at hσ
    subst k
    rfl
  right_inv _ := rfl

private lemma fiber_stab_card_eq {r n : ℕ} (v : Fin r → Fin n) :
    Fintype.card {w : Fin r → Fin n // Sym.ofFn w = Sym.ofFn v} *
      Fintype.card {σ : Equiv.Perm (Fin r) // v ∘ σ = v} = r.factorial := by
  have hfiber_card : ∀ k : {k : Fin r → Fin n // Sym.ofFn k = Sym.ofFn v},
      Fintype.card {σ : Equiv.Perm (Fin r) // v ∘ σ = k.1} =
        Fintype.card {σ : Equiv.Perm (Fin r) // v ∘ σ = v} := by
    rintro ⟨k, hk⟩
    obtain ⟨σ₀, hσ₀⟩ := Sym.ofFn_eq_ofFn_iff.mp hk.symm
    refine Fintype.card_congr
      { toFun := fun ⟨σ, hσ⟩ ↦ ⟨σ * σ₀⁻¹, funext fun i ↦ by
          have hσi : v (σ (σ₀⁻¹ i)) = k (σ₀⁻¹ i) := congrFun hσ (σ₀⁻¹ i)
          have hσ₀i : v (σ₀ (σ₀⁻¹ i)) = k (σ₀⁻¹ i) := congrFun hσ₀ (σ₀⁻¹ i)
          have hinv : σ₀ (σ₀⁻¹ i) = i := by
            rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
          rw [Function.comp_apply, Equiv.Perm.mul_apply, hσi, ← hσ₀i, hinv]⟩
        invFun := fun ⟨τ, hτ⟩ ↦ ⟨τ * σ₀, funext fun i ↦ by
          have hτi : v (τ (σ₀ i)) = v (σ₀ i) := congrFun hτ (σ₀ i)
          have hσ₀i : v (σ₀ i) = k i := congrFun hσ₀ i
          rw [Function.comp_apply, Equiv.Perm.mul_apply, hτi, hσ₀i]⟩
        left_inv := fun ⟨σ, _⟩ ↦ Subtype.ext (inv_mul_cancel_right σ σ₀)
        right_inv := fun ⟨τ, _⟩ ↦ Subtype.ext (mul_inv_cancel_right τ σ₀) }
  have htot := Fintype.card_congr (fiberPermEquiv v)
  rw [Fintype.card_sigma, Fintype.card_perm, Fintype.card_fin] at htot
  simp_rw [hfiber_card] at htot
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at htot
  exact htot

/-- `symmIsoEmbed r n` is an isometry: `(symmIsoEmbed r n)ᴴ * symmIsoEmbed r n = 1`. -/
theorem symmIsoEmbed_conjTranspose_mul_self (r n : ℕ) :
    (symmIsoEmbed r n)ᴴ * symmIsoEmbed r n = 1 := by
  ext s t
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, symmIsoEmbed_apply, Matrix.one_apply,
    RCLike.star_def]
  by_cases hst : s = t
  · subst hst
    simp only [↓reduceIte]
    have hsum : (∑ v : Fin r → Fin n,
        (starRingEnd ℂ) (if Sym.ofFn v = s then
          ((Real.sqrt (Fintype.card {w : Fin r → Fin n // Sym.ofFn w = s}) : ℝ) : ℂ)⁻¹ else 0) *
        (if Sym.ofFn v = s then
          ((Real.sqrt (Fintype.card {w : Fin r → Fin n // Sym.ofFn w = s}) : ℝ) : ℂ)⁻¹ else 0)) =
        ∑ _v ∈ Finset.univ.filter (fun v : Fin r → Fin n ↦ Sym.ofFn v = s),
          (((Real.sqrt (Fintype.card {w : Fin r → Fin n // Sym.ofFn w = s}) : ℝ) : ℂ)⁻¹ *
            ((Real.sqrt (Fintype.card {w : Fin r → Fin n // Sym.ofFn w = s}) : ℝ) : ℂ)⁻¹) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      split_ifs <;> simp
    rw [hsum, Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.univ.filter (fun v : Fin r → Fin n ↦ Sym.ofFn v = s)).card =
        Fintype.card {w : Fin r → Fin n // Sym.ofFn w = s} := by
      simp [Fintype.card_subtype]
    rw [hcard]
    have hpos : (0 : ℝ) < Fintype.card {w : Fin r → Fin n // Sym.ofFn w = s} :=
      Nat.cast_pos.mpr (symFiber_pos r n s)
    have hsq : ((Real.sqrt (Fintype.card {w : Fin r → Fin n // Sym.ofFn w = s}) : ℝ) : ℂ)⁻¹ *
        ((Real.sqrt (Fintype.card {w : Fin r → Fin n // Sym.ofFn w = s}) : ℝ) : ℂ)⁻¹ =
        ((Fintype.card {w : Fin r → Fin n // Sym.ofFn w = s} : ℝ) : ℂ)⁻¹ := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hpos.le]
    rw [hsq, Complex.ofReal_natCast,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (symFiber_pos r n s).ne')]
  · simp only [hst, ↓reduceIte]
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    by_cases hv : Sym.ofFn v = s
    · simp only [hv, hst, ↓reduceIte, mul_zero]
    · simp only [hv, ↓reduceIte, RingHom.map_zero, zero_mul]

/-- The orthogonal projector `symmIsoEmbed r n * (symmIsoEmbed r n)ᴴ` onto the symmetric tensor
subspace commutes with `tensorPower r A`. -/
theorem symmProj_commute_tensorPower {n : ℕ} (r : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    Commute (symmIsoEmbed r n * (symmIsoEmbed r n)ᴴ) (tensorPower r A) := by
  rw [Commute, SemiconjBy]
  have hentry : ∀ v w : Fin r → Fin n,
      (symmIsoEmbed r n * (symmIsoEmbed r n)ᴴ) v w =
        if Sym.ofFn v = Sym.ofFn w then
          ((Fintype.card {z : Fin r → Fin n // Sym.ofFn z = Sym.ofFn v} : ℝ) : ℂ)⁻¹
        else 0 := by
    intro v w
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, symmIsoEmbed_apply, RCLike.star_def]
    rw [Finset.sum_eq_single (Sym.ofFn v)]
    · by_cases hvw : Sym.ofFn v = Sym.ofFn w
      · simp only [hvw, ↓reduceIte, map_inv₀, Complex.conj_ofReal]
        rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
      · have hvw' : Sym.ofFn w ≠ Sym.ofFn v := Ne.symm hvw
        simp only [hvw, hvw', ↓reduceIte, RingHom.map_zero, mul_zero]
    · intro s _ hs
      simp only [Ne.symm hs, ↓reduceIte, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have havg : ∀ (v u : Fin r → Fin n) (M : Matrix (Fin n) (Fin n) ℂ),
      ((Fintype.card {z : Fin r → Fin n // Sym.ofFn z = Sym.ofFn v} : ℝ) : ℂ)⁻¹ *
        ∑ k : {k : Fin r → Fin n // Sym.ofFn k = Sym.ofFn v},
          ∏ i : Fin r, M (k.1 i) (u i) =
      (r.factorial : ℂ)⁻¹ * ∑ σ : Equiv.Perm (Fin r), ∏ i : Fin r, M (v (σ i)) (u i) := by
    intro v u M
    let stab := Fintype.card {σ : Equiv.Perm (Fin r) // v ∘ σ = v}
    have hstab_split : (∑ σ : Equiv.Perm (Fin r), ∏ i : Fin r, M (v (σ i)) (u i)) =
        (stab : ℂ) * ∑ k : {k : Fin r → Fin n // Sym.ofFn k = Sym.ofFn v},
          ∏ i : Fin r, M (k.1 i) (u i) := by
      have hfib : (∑ σ : Equiv.Perm (Fin r), ∏ i : Fin r, M (v (σ i)) (u i)) =
          ∑ k : {k : Fin r → Fin n // Sym.ofFn k = Sym.ofFn v},
            ∑ _σ : {σ : Equiv.Perm (Fin r) // v ∘ σ = k.1},
              ∏ i : Fin r, M (k.1 i) (u i) := by
        refine (Equiv.sum_comp (fiberPermEquiv v)
          (fun σ ↦ ∏ i : Fin r, M (v (σ i)) (u i))).symm.trans ?_
        rw [Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun σ _ ↦ ?_
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [← σ.2]; rfl
      rw [hfib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      congr 1
      obtain ⟨σ₀, hσ₀⟩ := Sym.ofFn_eq_ofFn_iff.mp k.2.symm
      have hcard_eq : Fintype.card {σ : Equiv.Perm (Fin r) // v ∘ σ = k.1} = stab :=
        Fintype.card_congr
          { toFun := fun ⟨σ, hσ⟩ ↦ ⟨σ * σ₀⁻¹, funext fun i ↦ by
              have hσi : v (σ (σ₀⁻¹ i)) = k.1 (σ₀⁻¹ i) := congrFun hσ (σ₀⁻¹ i)
              have hσ₀i : v (σ₀ (σ₀⁻¹ i)) = k.1 (σ₀⁻¹ i) := congrFun hσ₀ (σ₀⁻¹ i)
              have hinv : σ₀ (σ₀⁻¹ i) = i := by
                rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
              rw [Function.comp_apply, Equiv.Perm.mul_apply, hσi, ← hσ₀i, hinv]⟩
            invFun := fun ⟨τ, hτ⟩ ↦ ⟨τ * σ₀, funext fun i ↦ by
              have hτi : v (τ (σ₀ i)) = v (σ₀ i) := congrFun hτ (σ₀ i)
              have hσ₀i : v (σ₀ i) = k.1 i := congrFun hσ₀ i
              rw [Function.comp_apply, Equiv.Perm.mul_apply, hτi, hσ₀i]⟩
            left_inv := fun ⟨σ, _⟩ ↦ Subtype.ext (inv_mul_cancel_right σ σ₀)
            right_inv := fun ⟨τ, _⟩ ↦ Subtype.ext (mul_inv_cancel_right τ σ₀) }
      exact congrArg Nat.cast hcard_eq
    have hprod_card :
        ((Fintype.card {z : Fin r → Fin n // Sym.ofFn z = Sym.ofFn v} : ℝ) : ℂ) * (stab : ℂ) =
          (r.factorial : ℂ) := by
      rw [Complex.ofReal_natCast, ← Nat.cast_mul, fiber_stab_card_eq v]
    have hfib_ne :
        ((Fintype.card {z : Fin r → Fin n // Sym.ofFn z = Sym.ofFn v} : ℝ) : ℂ) ≠ 0 := by
      rw [Complex.ofReal_natCast]
      exact Nat.cast_ne_zero.mpr (symFiber_pos r n (Sym.ofFn v)).ne'
    have hfac_ne : (r.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
    rw [hstab_split]
    calc
      ((Fintype.card {z : Fin r → Fin n // Sym.ofFn z = Sym.ofFn v} : ℝ) : ℂ)⁻¹ *
          ∑ k : {k : Fin r → Fin n // Sym.ofFn k = Sym.ofFn v},
            ∏ i : Fin r, M (k.1 i) (u i) =
        (r.factorial : ℂ)⁻¹ *
          (((Fintype.card {z : Fin r → Fin n // Sym.ofFn z = Sym.ofFn v} : ℝ) : ℂ) * (stab : ℂ)) *
          (((Fintype.card {z : Fin r → Fin n // Sym.ofFn z = Sym.ofFn v} : ℝ) : ℂ)⁻¹ *
            ∑ k : {k : Fin r → Fin n // Sym.ofFn k = Sym.ofFn v},
              ∏ i : Fin r, M (k.1 i) (u i)) := by rw [hprod_card, inv_mul_cancel₀ hfac_ne, one_mul]
      _ = (((Fintype.card {z : Fin r → Fin n // Sym.ofFn z = Sym.ofFn v} : ℝ) : ℂ) *
            ((Fintype.card {z : Fin r → Fin n // Sym.ofFn z = Sym.ofFn v} : ℝ) : ℂ)⁻¹) *
          ((r.factorial : ℂ)⁻¹ * ((stab : ℂ) *
            ∑ k : {k : Fin r → Fin n // Sym.ofFn k = Sym.ofFn v},
              ∏ i : Fin r, M (k.1 i) (u i))) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hfib_ne, one_mul]
  ext v u
  simp only [Matrix.mul_apply, hentry, tensorPower_apply]
  have hsumL : (∑ k : Fin r → Fin n,
      (if Sym.ofFn v = Sym.ofFn k then
        ((Fintype.card {z : Fin r → Fin n // Sym.ofFn z = Sym.ofFn v} : ℝ) : ℂ)⁻¹ else 0) *
      ∏ i : Fin r, A (k i) (u i)) =
      ((Fintype.card {z : Fin r → Fin n // Sym.ofFn z = Sym.ofFn v} : ℝ) : ℂ)⁻¹ *
        ∑ k : {k : Fin r → Fin n // Sym.ofFn k = Sym.ofFn v},
          ∏ i : Fin r, A (k.1 i) (u i) := by
    simp_rw [ite_mul, zero_mul]
    rw [Finset.mul_sum, ← Finset.sum_filter]
    refine (Finset.sum_bij (fun (k : {k : Fin r → Fin n // Sym.ofFn k = Sym.ofFn v}) _ ↦ k.1)
      (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2.symm⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun k hk ↦ ⟨⟨k, (Finset.mem_filter.mp hk).2.symm⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)).symm
  have hsumR : (∑ k : Fin r → Fin n,
      (∏ i : Fin r, A (v i) (k i)) *
      (if Sym.ofFn k = Sym.ofFn u then
        ((Fintype.card {z : Fin r → Fin n // Sym.ofFn z = Sym.ofFn k} : ℝ) : ℂ)⁻¹ else 0)) =
      ((Fintype.card {z : Fin r → Fin n // Sym.ofFn z = Sym.ofFn u} : ℝ) : ℂ)⁻¹ *
        ∑ k : {k : Fin r → Fin n // Sym.ofFn k = Sym.ofFn u},
          ∏ i : Fin r, Aᵀ (k.1 i) (v i) := by
    simp_rw [mul_ite, mul_zero]
    rw [Finset.mul_sum, ← Finset.sum_filter]
    refine (Finset.sum_bij (fun (k : {k : Fin r → Fin n // Sym.ofFn k = Sym.ofFn u}) _ ↦ k.1)
      (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun k hk ↦ ⟨⟨k, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, rfl⟩)
      (fun k _ ↦ by simp [k.2, Matrix.transpose_apply, mul_comm])).symm
  rw [hsumL, hsumR, havg v u A, havg u v Aᵀ]
  congr 1
  refine (Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin r)))
    (fun σ ↦ ∏ i : Fin r, A (v (σ i)) (u i))).symm.trans ?_
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp only [Equiv.inv_apply, Matrix.transpose_apply]
  refine (Equiv.prod_comp σ (fun i ↦ A (v (σ⁻¹ i)) (u i))).symm.trans ?_
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp

/-- Symmetric tensor power of a diagonal matrix is diagonal with monomial eigenvalues. -/
theorem symmPower_diagonal {n : ℕ} (r : ℕ) (d : Fin n → ℂ) :
    symmPower r (Matrix.diagonal d) =
      Matrix.diagonal fun s : Sym (Fin n) r ↦ (s.val.map d).prod := by
  ext s t
  simp only [symmPower_def, Matrix.mul_apply, Matrix.conjTranspose_apply, symmIsoEmbed_apply,
    tensorPower_apply, Matrix.diagonal_apply, RCLike.star_def]
  have hterm : ∀ v u : Fin r → Fin n,
      (starRingEnd ℂ) (if Sym.ofFn v = s then
        ((Real.sqrt (Fintype.card {w : Fin r → Fin n // Sym.ofFn w = s}) : ℝ) : ℂ)⁻¹ else 0) *
      (∏ i : Fin r, if v i = u i then d (v i) else 0) *
      (if Sym.ofFn u = t then
        ((Real.sqrt (Fintype.card {w : Fin r → Fin n // Sym.ofFn w = t}) : ℝ) : ℂ)⁻¹ else 0) =
      if v = u ∧ Sym.ofFn v = s ∧ s = t then
        ((Fintype.card {w : Fin r → Fin n // Sym.ofFn w = s} : ℝ) : ℂ)⁻¹ * (s.val.map d).prod
      else 0 := by
    intro v u
    by_cases hvu : v = u
    · subst hvu
      have hprod : (∏ i : Fin r, if v i = v i then d (v i) else 0) =
          ((Sym.ofFn v).val.map d).prod := by
        simp [Sym.coe_ofFn, Multiset.map_coe, Multiset.prod_coe, List.prod_ofFn]
      rw [hprod]
      by_cases hvs : Sym.ofFn v = s
      · subst hvs
        by_cases hst : Sym.ofFn v = t
        · subst hst
          simp only [↓reduceIte, and_self, map_inv₀, Complex.conj_ofReal]
          have hsq :
              ((Real.sqrt (Fintype.card {w : Fin r → Fin n // Sym.ofFn w = Sym.ofFn v}) : ℝ) :
                  ℂ)⁻¹ *
              ((Real.sqrt (Fintype.card {w : Fin r → Fin n // Sym.ofFn w = Sym.ofFn v}) : ℝ) :
                  ℂ)⁻¹ =
              ((Fintype.card {w : Fin r → Fin n // Sym.ofFn w = Sym.ofFn v} : ℝ) : ℂ)⁻¹ := by
            rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
          rw [mul_right_comm, hsq]
        · simp only [hst, ↓reduceIte, mul_zero, and_false]
      · simp only [hvs, ↓reduceIte, RingHom.map_zero, zero_mul, false_and, true_and]
    · have hp0 : (∏ i : Fin r, if v i = u i then d (v i) else 0) = 0 := by
        obtain ⟨i, hi⟩ := Function.ne_iff.mp hvu
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
      rw [hp0, mul_zero, zero_mul, ite_eq_right (fun h ↦ hvu h.1)]
  refine Eq.trans (Finset.sum_congr rfl fun u _ ↦
    (Finset.sum_mul _ _ _).trans (Finset.sum_congr rfl fun v _ ↦ hterm v u)) ?_
  by_cases hst : s = t
  · subst hst
    have hsum : (∑ u : Fin r → Fin n, ∑ v : Fin r → Fin n,
        if v = u ∧ Sym.ofFn v = s ∧ s = s then
          ((Fintype.card {w : Fin r → Fin n // Sym.ofFn w = s} : ℝ) : ℂ)⁻¹ * (s.val.map d).prod
        else 0) =
        ∑ _u ∈ Finset.univ.filter (fun u : Fin r → Fin n ↦ Sym.ofFn u = s),
          (((Fintype.card {w : Fin r → Fin n // Sym.ofFn w = s} : ℝ) : ℂ)⁻¹ *
            (s.val.map d).prod) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.sum_eq_single u]
      · by_cases hus : Sym.ofFn u = s <;> simp [hus]
      · intro v _ hvu; simp [hvu]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum, Finset.sum_const, nsmul_eq_mul]
    simp only [↓reduceIte]
    have hcard : (Finset.univ.filter (fun u : Fin r → Fin n ↦ Sym.ofFn u = s)).card =
        Fintype.card {w : Fin r → Fin n // Sym.ofFn w = s} := by
      simp [Fintype.card_subtype]
    rw [hcard, ← mul_assoc, Complex.ofReal_natCast,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (symFiber_pos r n s).ne'), one_mul]
  · simp only [hst, and_false, ↓reduceIte, Finset.sum_const_zero]

/-- Symmetric tensor power commutes with conjugate transpose. -/
theorem symmPower_conjTranspose {n : ℕ} (r : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    (symmPower r A)ᴴ = symmPower r Aᴴ := by
  simp only [symmPower_def, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  congr 2
  ext v u
  simp [tensorPower_apply, star_prod]

end Compressions

/-! ### Eigenvalue symmetric functionals and generalized matrix functions -/

section FunctionalsAndImmanants

/-- The `r`-th power-sum trace functional $p_r(A) = (\mathrm{tr}\, A)^r$. -/
def powerSumTrace {n R : Type*} [Fintype n] [CommSemiring R] (r : ℕ) (A : Matrix n n R) : R :=
  (A.trace) ^ r

/-- Definitional equation for `powerSumTrace`. -/
theorem powerSumTrace_def {n R : Type*} [Fintype n] [CommSemiring R] (r : ℕ) (A : Matrix n n R) :
    powerSumTrace r A = (A.trace) ^ r := by
  unfold powerSumTrace; rfl

/-- The `r`-th elementary symmetric eigenvalue functional $e_r(A) = \mathrm{tr}(\wedge^r A)$. -/
def elemSymmTrace {n : ℕ} {R : Type*} [CommRing R] (r : ℕ) (A : Matrix (Fin n) (Fin n) R) : R :=
  (antisymmPower r A).trace

/-- Definitional equation for `elemSymmTrace`. -/
theorem elemSymmTrace_def {n : ℕ} {R : Type*} [CommRing R] (r : ℕ)
    (A : Matrix (Fin n) (Fin n) R) :
    elemSymmTrace r A = (antisymmPower r A).trace := by
  unfold elemSymmTrace; rfl

/-- The `r`-th complete homogeneous symmetric eigenvalue functional
$s_r(A) = \mathrm{tr}(\vee^r A)$. -/
def completeSymmTrace {n : ℕ} (r : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  (symmPower r A).trace

/-- Definitional equation for `completeSymmTrace`. -/
theorem completeSymmTrace_def {n : ℕ} (r : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    completeSymmTrace r A = (symmPower r A).trace := by
  unfold completeSymmTrace; rfl

/-- `elemSymmTrace 1 A` equals `A.trace`. -/
@[simp]
theorem elemSymmTrace_one {n : ℕ} {R : Type*} [CommRing R] (A : Matrix (Fin n) (Fin n) R) :
    elemSymmTrace 1 A = A.trace := by
  simp only [elemSymmTrace_def, Matrix.trace, Matrix.diag, antisymmPower_apply]
  let heq : (Fin 1 ↪o Fin n) ≃ Fin n :=
    { toFun := fun I ↦ I 0
      invFun := fun i ↦
        { toFun := fun _ ↦ i
          inj' := fun a b _ ↦ Subsingleton.elim a b
          map_rel_iff' := by intro a b; fin_cases a; fin_cases b; simp }
      left_inv := fun I ↦ by ext x; fin_cases x; rfl
      right_inv := fun _ ↦ rfl }
  refine (Finset.sum_congr rfl fun I _ ↦ ?_).trans (Equiv.sum_comp heq (fun i ↦ A i i))
  rw [Matrix.det_fin_one]
  rfl

/-- `elemSymmTrace n A` equals `A.det`. -/
@[simp]
theorem elemSymmTrace_self {n : ℕ} {R : Type*} [CommRing R] (A : Matrix (Fin n) (Fin n) R) :
    elemSymmTrace n A = A.det := by
  simp only [elemSymmTrace_def, Matrix.trace, Matrix.diag, antisymmPower_apply]
  let huniq : Unique (Fin n ↪o Fin n) :=
    { default := RelEmbedding.refl (· ≤ ·)
      uniq := fun I ↦ by
        ext k
        have hge : (k : ℕ) ≤ (I k : ℕ) := I.strictMono.id_le k
        have hle : ∀ d : ℕ, ∀ x : Fin n, n - 1 - x.1 = d → (I x).1 ≤ x.1 := by
          intro d
          induction d with
          | zero =>
            intro x hx
            have hxn : x.1 < n := x.2
            have hIxn : (I x).1 < n := (I x).2
            omega
          | succ d ih =>
            intro x hx
            have hxn : x.1 < n := x.2
            have hx_lt : x.1 + 1 < n := by omega
            let x' : Fin n := ⟨x.1 + 1, hx_lt⟩
            have hxx' : x < x' := Fin.lt_def.mpr (Nat.lt_succ_self x.1)
            have hlt : (I x).1 < (I x').1 := I.strictMono hxx'
            have hx' : n - 1 - x'.1 = d := by dsimp [x']; omega
            have ih' := ih x' hx'
            dsimp [x'] at hlt ih'
            omega
        have hk_le : (I k).1 ≤ k.1 := hle (n - 1 - k.1) k rfl
        exact Nat.le_antisymm hk_le hge }
  rw [Finset.univ_unique, Finset.sum_singleton]
  change (A.submatrix huniq.default huniq.default).det = A.det
  rfl

/-- `completeSymmTrace 1 A` equals `A.trace`. -/
@[simp]
theorem completeSymmTrace_one {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    completeSymmTrace 1 A = A.trace := by
  simp only [completeSymmTrace_def, symmPower_def, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.conjTranspose_apply, symmIsoEmbed_apply, tensorPower_apply, RCLike.star_def]
  have huniq_v : ∀ (i : Fin n) (v : Fin 1 → Fin n),
      Sym.ofFn v = Sym.ofFn (fun _ : Fin 1 ↦ i) ↔ v = fun _ ↦ i := by
    intro i v
    constructor
    · intro hv
      have hmem : v 0 ∈ Sym.ofFn (fun _ : Fin 1 ↦ i) :=
        hv ▸ Sym.mem_ofFn.mpr ⟨0, rfl⟩
      obtain ⟨k, hk⟩ := Sym.mem_ofFn.mp hmem
      fin_cases k
      exact funext fun x ↦ by fin_cases x; exact hk.symm
    · rintro rfl; rfl
  have hcard : ∀ i : Fin n,
      Fintype.card {w : Fin 1 → Fin n // Sym.ofFn w = Sym.ofFn (fun _ : Fin 1 ↦ i)} = 1 := by
    intro i
    refine Fintype.card_eq_one_iff.mpr ⟨⟨fun _ ↦ i, rfl⟩, fun ⟨v, hv⟩ ↦ ?_⟩
    exact Subtype.ext ((huniq_v i v).mp hv)
  let heq : Sym (Fin n) 1 ≃ Fin n :=
    { toFun := fun s ↦ (Sym.ofFn_surjective s).choose 0
      invFun := fun i ↦ Sym.ofFn (fun _ : Fin 1 ↦ i)
      left_inv := fun s ↦ by
        have hfun : (fun _ : Fin 1 ↦ (Sym.ofFn_surjective s).choose 0) =
            (Sym.ofFn_surjective s).choose :=
          funext fun x ↦ by fin_cases x; rfl
        exact (congrArg Sym.ofFn hfun).trans (Sym.ofFn_surjective s).choose_spec
      right_inv := fun i ↦ by
        have hs := (Sym.ofFn_surjective (Sym.ofFn (fun _ : Fin 1 ↦ i))).choose_spec
        exact congrFun ((huniq_v i _).mp hs) 0 }
  refine (Equiv.sum_comp (Equiv.symm heq) _).symm.trans ?_
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsymm_eq : (Equiv.symm heq) i = Sym.ofFn (fun _ : Fin 1 ↦ i) := rfl
  rw [hsymm_eq]
  simp only [huniq_v, Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton]
  rw [Finset.sum_eq_single (fun _ : Fin 1 ↦ i)]
  · rw [Finset.sum_eq_single (fun _ : Fin 1 ↦ i)]
    · simp
    · intro v _ hv; simp [hv]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro u _ hu; simp [hu]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The generalized matrix function (immanant) $\mathrm{d}_\chi^G(A) =
\sum_{\sigma \in G} \chi(\sigma) \prod_{i=1}^n A_{i, \sigma(i)}$ afforded by a subgroup `G` of
`Equiv.Perm (Fin n)` and a function `χ : G → R`. -/
def genMatrixFun {n : ℕ} {R : Type*} [CommRing R] (G : Subgroup (Equiv.Perm (Fin n))) [Fintype G]
    (χ : G → R) (A : Matrix (Fin n) (Fin n) R) : R :=
  ∑ σ : G, χ σ * ∏ i : Fin n, A i ((σ : Equiv.Perm (Fin n)) i)

/-- Definitional equation for `genMatrixFun`. -/
theorem genMatrixFun_def {n : ℕ} {R : Type*} [CommRing R] (G : Subgroup (Equiv.Perm (Fin n)))
    [Fintype G] (χ : G → R) (A : Matrix (Fin n) (Fin n) R) :
    genMatrixFun G χ A = ∑ σ : G, χ σ * ∏ i : Fin n, A i ((σ : Equiv.Perm (Fin n)) i) := by
  unfold genMatrixFun; rfl

private lemma sum_perm_row_eq_col {n : ℕ} {R : Type*} [CommRing R]
    (f : Equiv.Perm (Fin n) → R) (hf : ∀ σ, f σ⁻¹ = f σ) (A : Matrix (Fin n) (Fin n) R) :
    (∑ σ : Equiv.Perm (Fin n), f σ * ∏ i : Fin n, A i (σ i)) =
      ∑ σ : Equiv.Perm (Fin n), f σ * ∏ i : Fin n, A (σ i) i := by
  refine (Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin n)))
    (fun σ ↦ f σ * ∏ i : Fin n, A i (σ i))).symm.trans ?_
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp only [Equiv.inv_apply, hf σ]
  congr 1
  refine (Equiv.prod_comp σ (fun i ↦ A i (σ⁻¹ i))).symm.trans ?_
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp

/-- For `G = ⊤` and `χ = Equiv.Perm.sign`, `genMatrixFun` reduces to `A.det`. -/
theorem genMatrixFun_top_sign {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R)
    (instFin : Fintype (⊤ : Subgroup (Equiv.Perm (Fin n))) := Subtype.fintype (fun _ ↦ True)) :
    genMatrixFun (⊤ : Subgroup (Equiv.Perm (Fin n)))
      (fun σ ↦ (Equiv.Perm.sign (σ : Equiv.Perm (Fin n)) : R)) A = A.det := by
  rw [genMatrixFun_def, Matrix.det_apply']
  refine (Equiv.sum_comp (Equiv.subtypeUnivEquiv fun _ ↦ Subgroup.mem_top _)
    (fun σ : Equiv.Perm (Fin n) ↦
      (Equiv.Perm.sign σ : R) * ∏ i : Fin n, A i (σ i))).trans ?_
  rw [sum_perm_row_eq_col (fun σ : Equiv.Perm (Fin n) ↦ (Equiv.Perm.sign σ : R))
    (fun σ ↦ by simp) A]

/-- For `G = ⊤` and `χ = 1`, `genMatrixFun` reduces to `A.permanent`. -/
theorem genMatrixFun_top_one {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R)
    (instFin : Fintype (⊤ : Subgroup (Equiv.Perm (Fin n))) := Subtype.fintype (fun _ ↦ True)) :
    genMatrixFun (⊤ : Subgroup (Equiv.Perm (Fin n))) (fun _ ↦ (1 : R)) A = A.permanent := by
  rw [genMatrixFun_def, Matrix.permanent]
  refine (Equiv.sum_comp (Equiv.subtypeUnivEquiv fun _ ↦ Subgroup.mem_top _)
    (fun σ : Equiv.Perm (Fin n) ↦ (1 : R) * ∏ i : Fin n, A i (σ i))).trans ?_
  rw [sum_perm_row_eq_col (fun _ : Equiv.Perm (Fin n) ↦ (1 : R)) (fun _ ↦ rfl) A]
  simp only [one_mul]

/-- For the trivial subgroup `G = ⊥` and `χ = 1`, `genMatrixFun` reduces to the product of the
main diagonal entries of `A`. -/
theorem genMatrixFun_bot_one {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R)
    (instFin : Fintype (⊥ : Subgroup (Equiv.Perm (Fin n))) :=
      Fintype.ofSubsingleton (1 : (⊥ : Subgroup (Equiv.Perm (Fin n))))) :
    genMatrixFun (⊥ : Subgroup (Equiv.Perm (Fin n))) (fun _ ↦ (1 : R)) A =
      ∏ i : Fin n, A i i := by
  rw [genMatrixFun_def, Finset.univ_unique, Finset.sum_singleton]
  simp only [one_mul]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have h1 : ((default : (⊥ : Subgroup (Equiv.Perm (Fin n)))) : Equiv.Perm (Fin n)) = 1 := rfl
  rw [h1]
  rfl

/-- The decomposable symmetrized standard basis tensor
$e^* = \frac{\deg \chi}{|G|} \sum_{\sigma \in G} \chi(\sigma) e_{\sigma^{-1}(1)} \otimes \cdots
\otimes e_{\sigma^{-1}(n)}$ in coordinates on `Fin n → Fin n`. -/
def symmetrizerVec {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n))) [Fintype G]
    (deg : ℕ) (χ : G → ℂ) : (Fin n → Fin n) → ℂ :=
  fun v ↦ ((deg : ℂ) / (Fintype.card G : ℂ)) *
    ∑ σ : G, χ σ * if v = fun k : Fin n ↦ ((σ : Equiv.Perm (Fin n))⁻¹ k) then 1 else 0

/-- Definitional equation for `symmetrizerVec`. -/
theorem symmetrizerVec_def {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n))) [Fintype G]
    (deg : ℕ) (χ : G → ℂ) :
    symmetrizerVec G deg χ = fun v ↦ ((deg : ℂ) / (Fintype.card G : ℂ)) *
      ∑ σ : G, χ σ * if v = fun k : Fin n ↦ ((σ : Equiv.Perm (Fin n))⁻¹ k) then 1 else 0 := by
  unfold symmetrizerVec; rfl

private lemma irred_char_convolution {G : Type*} [Group G] [Fintype G] {W : Type*}
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : Representation ℂ G W) [Representation.IsIrreducible ρ] (τ : G) :
    (1 / (Fintype.card G : ℂ)) * ∑ g : G, ρ.character g⁻¹ * ρ.character (g * τ) =
      ρ.character τ / (Module.finrank ℂ W : ℂ) := by
  let T : W →ₗ[ℂ] W :=
    ((Fintype.card G : ℂ)⁻¹) • ∑ g : G, ρ.character g⁻¹ • ρ g
  have hT_comm : ∀ k : G, T ∘ₗ ρ k = ρ k ∘ₗ T := by
    intro k
    ext x
    simp only [T, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sum_apply, map_smul,
      map_sum]
    congr 1
    refine (Equiv.sum_comp (MulAut.conj k).toEquiv
      (fun g : G ↦ ρ.character g⁻¹ • ρ g (ρ k x))).symm.trans ?_
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    have hconj : ((MulAut.conj k).toEquiv g)⁻¹ = k * g⁻¹ * k⁻¹ := by
      simp [MulAut.conj_apply, mul_assoc]
    have hact : ρ ((MulAut.conj k).toEquiv g) (ρ k x) = ρ k (ρ g x) := by
      change ρ (k * g * k⁻¹) (ρ k x) = ρ k (ρ g x)
      rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp]
      have hinv : ρ k⁻¹ (ρ k x) = x := by
        rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one]
        rfl
      rw [hinv]
    rw [hconj, ρ.char_conj, hact, ← map_smul]
  let fT : Representation.IntertwiningMap ρ ρ := ⟨T, hT_comm⟩
  have hrefl : Nonempty (ρ.Equiv ρ) := ⟨Representation.Equiv.refl ρ⟩
  have hdim : Module.finrank ℂ (Representation.IntertwiningMap ρ ρ) = 1 := by
    have horth := ρ.char_orthonormal (σ := ρ)
    rw [ρ.card_inv_mul_sum_char_mul_char_eq_finrank (σ := ρ)] at horth
    simp only [hrefl, ↓reduceIte] at horth
    exact_mod_cast horth
  have hnt : Nontrivial W := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    have _ : Subsingleton (Representation.IntertwiningMap ρ ρ) :=
      ⟨fun a b ↦ Representation.IntertwiningMap.ext (LinearMap.ext fun w ↦ Subsingleton.elim _ _)⟩
    have h0 := Module.finrank_zero_of_subsingleton
      (R := ℂ) (M := Representation.IntertwiningMap ρ ρ)
    omega
  have hid_ne : (⟨LinearMap.id, fun _ ↦ rfl⟩ : Representation.IntertwiningMap ρ ρ) ≠ 0 := by
    intro h
    have h1 : (LinearMap.id : W →ₗ[ℂ] W) = 0 :=
      congrArg Representation.IntertwiningMap.toLinearMap h
    obtain ⟨w, hw⟩ := exists_ne (0 : W)
    exact hw (congrFun (congrArg DFunLike.coe h1) w)
  have hspan : Submodule.span ℂ ({⟨LinearMap.id, fun _ ↦ rfl⟩} :
      Set (Representation.IntertwiningMap ρ ρ)) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton hid_ne, hdim])
  have hfT_mem : fT ∈ Submodule.span ℂ ({⟨LinearMap.id, fun _ ↦ rfl⟩} :
      Set (Representation.IntertwiningMap ρ ρ)) := hspan ▸ Submodule.mem_top
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hfT_mem
  have hT_eq : T = c • LinearMap.id :=
    (congrArg Representation.IntertwiningMap.toLinearMap hc).symm
  have htr1 : LinearMap.trace ℂ W T = 1 := by
    simp only [T, map_smul, map_sum, smul_eq_mul]
    have horth := ρ.char_orthonormal (σ := ρ)
    rw [Nat.card_eq_fintype_card] at horth
    simp only [hrefl, ↓reduceIte] at horth
    rw [← horth]
    refine congrArg ((Fintype.card G : ℂ)⁻¹ * ·) (Finset.sum_congr rfl fun g _ ↦ ?_)
    rw [Representation.character, Representation.character, mul_comm]
  have htr2 : LinearMap.trace ℂ W T = c * (Module.finrank ℂ W : ℂ) := by
    rw [hT_eq, map_smul, LinearMap.trace_id, smul_eq_mul]
  have hc_eq : c = (Module.finrank ℂ W : ℂ)⁻¹ :=
    eq_inv_of_mul_eq_one_left (htr2.symm.trans htr1)
  have hT_tau : LinearMap.trace ℂ W (T ∘ₗ ρ τ) =
      ρ.character τ / (Module.finrank ℂ W : ℂ) := by
    rw [hT_eq, hc_eq, LinearMap.smul_comp, LinearMap.id_comp, map_smul, Representation.character,
      smul_eq_mul, div_eq_inv_mul]
  have hT_tau_sum : LinearMap.trace ℂ W (T ∘ₗ ρ τ) =
      (1 / (Fintype.card G : ℂ)) * ∑ g : G, ρ.character g⁻¹ * ρ.character (g * τ) := by
    have hcomp : T ∘ₗ ρ τ = ((Fintype.card G : ℂ)⁻¹) • ∑ g : G, ρ.character g⁻¹ • (ρ g ∘ₗ ρ τ) := by
      ext x
      simp [T, LinearMap.sum_apply]
    rw [hcomp, map_smul, map_sum, smul_eq_mul, one_div]
    congr 1
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    have hmul : ρ (g * τ) = ρ g ∘ₗ ρ τ := by
      ext v
      simp
    simp only [map_smul, smul_eq_mul, ← hmul, Representation.character]
  exact hT_tau_sum.symm.trans hT_tau

/-- **Merris–Schur symmetrizer identity (Section 1, Eq. (6))**: for a subgroup
`G ≤ Equiv.Perm (Fin n)` and a finite-dimensional irreducible complex representation `ρ` of `G` with
character `χ` and degree `deg χ = Module.finrank ℂ W`,
$$\mathrm{d}_\chi^G(A^T) = \frac{|G|}{\deg \chi} \langle (\otimes^n A) e^*, e^* \rangle.$$ -/
theorem genMatrixFun_transpose_eq {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n))) [Fintype G]
    {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : Representation ℂ G W) [Representation.IsIrreducible ρ]
    (A : Matrix (Fin n) (Fin n) ℂ) :
    genMatrixFun G (fun σ ↦ ρ.character σ) Aᵀ =
      ((Fintype.card G : ℂ) / (Module.finrank ℂ W : ℂ)) *
        (star (symmetrizerVec G (Module.finrank ℂ W) (fun σ ↦ ρ.character σ)) ⬝ᵥ
          (tensorPower n A *ᵥ symmetrizerVec G (Module.finrank ℂ W) (fun σ ↦ ρ.character σ))) := by
  let χ : G → ℂ := fun σ ↦ ρ.character σ
  let d : ℕ := Module.finrank ℂ W
  have hstar_char : ∀ τ : G, star (χ τ) = ρ.character τ⁻¹ := fun τ ↦ by
    simp [χ, RCLike.star_def,
      ρ.conj_char_eq_char_inv Fintype.card_ne_zero (pow_card_eq_one (x := τ))]
  have hquad : star (symmetrizerVec G d χ) ⬝ᵥ (tensorPower n A *ᵥ symmetrizerVec G d χ) =
      ((d : ℂ) / (Fintype.card G : ℂ)) * ((d : ℂ) / (Fintype.card G : ℂ)) *
        ∑ τ : G, ∑ σ : G,
          ρ.character τ⁻¹ * ρ.character σ *
            ∏ k : Fin n, A ((τ : Equiv.Perm (Fin n))⁻¹ k) ((σ : Equiv.Perm (Fin n))⁻¹ k) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, symmetrizerVec_def, tensorPower_apply,
      star_mul', star_div₀, RCLike.star_def, star_natCast, star_sum, apply_ite star, star_one,
      star_zero]
    have hterm : ∀ (u v : Fin n → Fin n),
        (((d : ℂ) / (Fintype.card G : ℂ)) *
          ∑ τ : G, (starRingEnd ℂ) (χ τ) *
            if v = fun k : Fin n ↦ (τ : Equiv.Perm (Fin n))⁻¹ k then 1 else 0) *
        ((∏ i : Fin n, A (v i) (u i)) *
          (((d : ℂ) / (Fintype.card G : ℂ)) *
            ∑ σ : G, χ σ *
              if u = fun k : Fin n ↦ (σ : Equiv.Perm (Fin n))⁻¹ k then 1 else 0)) =
        ((d : ℂ) / (Fintype.card G : ℂ)) * ((d : ℂ) / (Fintype.card G : ℂ)) *
          ∑ σ : G, ∑ τ : G,
            (if v = fun k : Fin n ↦ (τ : Equiv.Perm (Fin n))⁻¹ k then 1 else 0) *
              ((if u = fun k : Fin n ↦ (σ : Equiv.Perm (Fin n))⁻¹ k then 1 else 0) *
                ((starRingEnd ℂ) (χ τ) * χ σ * ∏ i : Fin n, A (v i) (u i))) := by
      intro u v
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun τ _ ↦ ?_
      ring
    refine Eq.trans (Finset.sum_congr rfl fun v _ ↦
      (Finset.mul_sum _ _ _).trans (Finset.sum_congr rfl fun u _ ↦ hterm u v)) ?_
    conv_lhs =>
      arg 2
      ext u
      rw [← Finset.mul_sum]
    rw [← Finset.mul_sum]
    refine congrArg (((d : ℂ) / (Fintype.card G : ℂ)) * ((d : ℂ) / (Fintype.card G : ℂ)) * ·) ?_
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2
      ext u
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2
      ext σ
      arg 2
      ext u
      rw [Finset.sum_comm]
    conv_lhs =>
      arg 2
      ext σ
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ _ ↦ Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Finset.sum_eq_single (fun k : Fin n ↦ (σ : Equiv.Perm (Fin n))⁻¹ k)]
    · simp only [↓reduceIte, one_mul]
      rw [Finset.sum_eq_single (fun k : Fin n ↦ (τ : Equiv.Perm (Fin n))⁻¹ k)]
      · simp only [↓reduceIte, one_mul, ← hstar_char τ, RCLike.star_def, χ]
      · intro v _ hv
        rw [ite_eq_right hv, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro u _ hu
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      rw [ite_eq_right hu, zero_mul, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hreindex : (∑ τ : G, ∑ σ : G,
      ρ.character τ⁻¹ * ρ.character σ *
        ∏ k : Fin n, A ((τ : Equiv.Perm (Fin n))⁻¹ k) ((σ : Equiv.Perm (Fin n))⁻¹ k)) =
      ∑ r : G, (∑ τ : G, ρ.character τ⁻¹ * ρ.character (τ * r)) *
        ∏ i : Fin n, Aᵀ i ((r : Equiv.Perm (Fin n)) i) := by
    have hinner : ∀ τ : G,
        (∑ σ : G, ρ.character τ⁻¹ * ρ.character σ *
          ∏ k : Fin n, A ((τ : Equiv.Perm (Fin n))⁻¹ k) ((σ : Equiv.Perm (Fin n))⁻¹ k)) =
        ∑ r : G, (ρ.character τ⁻¹ * ρ.character (τ * r)) *
          ∏ i : Fin n, Aᵀ i ((r : Equiv.Perm (Fin n)) i) := by
      intro τ
      refine (Equiv.sum_comp (Equiv.mulLeft τ) (fun σ : G ↦
        ρ.character τ⁻¹ * ρ.character σ *
          ∏ k : Fin n,
            A ((τ : Equiv.Perm (Fin n))⁻¹ k) ((σ : Equiv.Perm (Fin n))⁻¹ k))).symm.trans ?_
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp only [Equiv.coe_mulLeft]
      congr 1
      have hprod :
          ∏ k : Fin n,
            A ((τ : Equiv.Perm (Fin n))⁻¹ k) (((τ * r : G) : Equiv.Perm (Fin n))⁻¹ k) =
          ∏ i : Fin n, A i ((r : Equiv.Perm (Fin n))⁻¹ i) := by
        refine (Equiv.prod_comp (τ : Equiv.Perm (Fin n))
          (fun k ↦ A ((τ : Equiv.Perm (Fin n))⁻¹ k)
            (((τ * r : G) : Equiv.Perm (Fin n))⁻¹ k))).symm.trans ?_
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        simp [Subgroup.coe_mul, _root_.mul_inv_rev]
      rw [hprod]
      refine (Equiv.prod_comp (r : Equiv.Perm (Fin n))
        (fun i ↦ A i ((r : Equiv.Perm (Fin n))⁻¹ i))).symm.trans ?_
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp [Matrix.transpose_apply]
    simp_rw [hinner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_mul]
  rw [hquad, hreindex, Finset.mul_sum, Finset.mul_sum]
  have hconv : ∀ r : G,
      ∑ τ : G, ρ.character τ⁻¹ * ρ.character (τ * r) =
        (Fintype.card G : ℂ) * (ρ.character r / (d : ℂ)) := by
    intro r
    have h0 := irred_char_convolution ρ r
    have hcard_ne : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    calc
      ∑ τ : G, ρ.character τ⁻¹ * ρ.character (τ * r) =
          (Fintype.card G : ℂ) *
            ((1 / (Fintype.card G : ℂ)) * ∑ τ : G, ρ.character τ⁻¹ * ρ.character (τ * r)) := by
        field_simp [hcard_ne]
      _ = (Fintype.card G : ℂ) * (ρ.character r / (d : ℂ)) := by rw [h0]
  have hdim : Module.finrank ℂ (Representation.IntertwiningMap ρ ρ) = 1 := by
    have horth := ρ.char_orthonormal (σ := ρ)
    rw [ρ.card_inv_mul_sum_char_mul_char_eq_finrank (σ := ρ)] at horth
    have hrefl : Nonempty (ρ.Equiv ρ) := ⟨Representation.Equiv.refl ρ⟩
    simp only [hrefl, ↓reduceIte] at horth
    exact_mod_cast horth
  have hnt : Nontrivial W := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    have _ : Subsingleton (Representation.IntertwiningMap ρ ρ) :=
      ⟨fun a b ↦ Representation.IntertwiningMap.ext (LinearMap.ext fun w ↦ Subsingleton.elim _ _)⟩
    have h0 :=
      Module.finrank_zero_of_subsingleton (R := ℂ) (M := Representation.IntertwiningMap ρ ρ)
    omega
  have hcard_ne : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hdim_ne : (Module.finrank ℂ W : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  rw [genMatrixFun_def]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← mul_assoc, hconv r]
  dsimp only [d]
  field_simp [hcard_ne, hdim_ne]

end FunctionalsAndImmanants

end Papers.arxiv_2003_05230
