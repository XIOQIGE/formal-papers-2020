module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paola Ferrari, Isabella Furci, Stefano
   Serra-Capizzano, "Multilevel symmetrized Toeplitz structures and spectral distribution
   results for the related matrix-sequences", arXiv:2011.10835,
   https://arxiv.org/abs/2011.10835v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_10835.Symbols

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Multilevel Symmetrized Toeplitz Spectral Distribution Theorems

This module formalizes the main spectral distribution theorems of Section 3
and Theorem 2.7 of Paola Ferrari, Isabella Furci, and Stefano
Serra-Capizzano, *Multilevel symmetrized Toeplitz structures and spectral distribution results for
the related matrix-sequences* (`arXiv:2011.10835v1`).

## Main declarations

* **Hermitian dilation spectrum (`Papers.arxiv_2011_10835`)**:
  - `hermitianDilationBlock_eigenvalues_pm_singularValues`,
    `hermitianDilationFin_eigenvalues_pm_singularValues`.
* **Multilevel and unilevel symmetrized Toeplitz spectral distributions
  (`Papers.arxiv_2011_10835`)**:
  - `hasSymbolEigenvalueDist_antiIdentity_mul_multilevelToeplitz_of_isTrigPolyDeg`.
  - `hasSymbolEigenvalueDist_antiIdentity_mul_multilevelToeplitz` and
    `hasSymbolEigenvalueDist_antiIdentity_mul_multilevelToeplitz_of_isPeriodPi2`.
  - `hasSymbolEigenvalueDist_antiIdentity_mul_toeplitz1D` and
    `hasSymbolEigenvalueDist_antiIdentity_mul_toeplitz1D_of_periodic`.
  - `hasSymbolEigenvalueDist_antiIdentity_mul_multilevelToeplitz_phi` and
    `hasSymbolEigenvalueDist_antiIdentity_mul_toeplitz1D_phi`.

## Source correspondence

Corresponds to Theorem 2.7 (, lines 227–238) and Section 3
(, lines 267–473) of `multi_symm.tex`
(`arXiv:2011.10835v1`):

* Theorem 3.2: `hermitianDilationBlock_eigenvalues_pm_singularValues`
  and `hermitianDilationFin_eigenvalues_pm_singularValues`.
* Theorem 3.3:
  `hasSymbolEigenvalueDist_antiIdentity_mul_multilevelToeplitz_of_isTrigPolyDeg` (proved
  uniformly for both even and odd first dimension `n 0`).
* Theorem 3.4:
  `hasSymbolEigenvalueDist_antiIdentity_mul_multilevelToeplitz` and
  `hasSymbolEigenvalueDist_antiIdentity_mul_multilevelToeplitz_of_isPeriodPi2`.
* Theorem 2.7:
  `hasSymbolEigenvalueDist_antiIdentity_mul_toeplitz1D` and
  `hasSymbolEigenvalueDist_antiIdentity_mul_toeplitz1D_of_periodic`.
* Corollary 3.5:
  `hasSymbolEigenvalueDist_antiIdentity_mul_multilevelToeplitz_phi` (repaired on the
  two-orthant union `symmSplitBox k`) and
  `hasSymbolEigenvalueDist_antiIdentity_mul_toeplitz1D_phi` (on `[-2\pi, 2\pi]^1`).

## Formalization Notes

* In Theorem 3.3 (, line 312), the source gives the explicit Hankel–Toeplitz
  splitting only for even `n_1` and refers to the unilevel argument for odd `n_1`; here a single
  block decomposition with an explicit remainder block of width `(n 0 % 2) * ∏ j, n j.succ` proves
  the result uniformly for all parity cases.
* In Theorem 3.4 (, line 402), approximating `f` by trigonometric polynomials
  whose Fourier coefficients are real (`MeasureTheory.exists_trigPoly_realCoeffs_tendsto_L1`)
  ensures each `Y_n T_n[f_m]` is Hermitian so Theorem 3.3 and the Hermitian a.c.s. convergence
  theorem apply verbatim.
* In Corollary 3.5 (, lines 448–472), the stated domain `[-2\pi, 2\pi]^k` is
  refuted for `k ≥ 2` in `Papers/arxiv_2011_10835/Errata.lean`; the repaired corollary holds on
  `symmSplitBox k` (`[-2\pi, 0]^k ∪ [0, 2\pi]^k`) for every `k ≥ 1`, which agrees
  with `[-2\pi, 2\pi]^1` when `k = 1`.
-/

@[expose] public section

noncomputable section

open Complex Filter Matrix MeasureTheory Set Topology
open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2011_10835

section HermitianDilationSpectrum

private lemma multiset_map_univ_eq {α β : Type*} [Fintype α] (g : α → β) :
    ((Finset.univ : Finset α).val.bind fun i ↦ {g i}) = (Finset.univ : Finset α).val.map g := by
  induction (Finset.univ : Finset α).val using Multiset.induction_on with
  | empty => simp
  | cons a s ih => rw [Multiset.cons_bind, Multiset.map_cons, ih, Multiset.singleton_add]

/-- **Hermitian dilation spectrum (`Fin n ⊕ Fin n`)**: `hermitianDilationBlock A` is Hermitian, its
characteristic-polynomial root multiset consists of `±σ_j(A)`, and root sums against any
`F : ℂ → ℂ` equal `∑ j, (F (σ_j A) + F (-σ_j A))`. -/
theorem hermitianDilationBlock_eigenvalues_pm_singularValues {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) :
    (hermitianDilationBlock A).IsHermitian ∧
      (hermitianDilationBlock A).charpoly.roots =
        ((Finset.univ : Finset (Fin n)).val.map
            fun j : Fin n ↦ (A.toEuclideanLin.singularValues j.val : ℂ)) +
          ((Finset.univ : Finset (Fin n)).val.map
            fun j : Fin n ↦ -(A.toEuclideanLin.singularValues j.val : ℂ)) ∧
      ∀ F : ℂ → ℂ, ((hermitianDilationBlock A).charpoly.roots.map F).sum =
        ∑ j : Fin n,
          (F (A.toEuclideanLin.singularValues j.val : ℂ) +
            F (-(A.toEuclideanLin.singularValues j.val : ℂ))) := by
  refine ⟨isHermitian_hermitianDilationBlock A, ?_, fun F ↦ sum_roots_hermitianDilationBlock A F⟩
  let f1 : Fin n → Polynomial ℂ :=
    fun i ↦ Polynomial.X - Polynomial.C (A.toEuclideanLin.singularValues i.val : ℂ)
  let f2 : Fin n → Polynomial ℂ :=
    fun i ↦ Polynomial.X - Polynomial.C (-(A.toEuclideanLin.singularValues i.val : ℂ))
  have hp1 : ∏ i : Fin n, f1 i ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Polynomial.X_sub_C_ne_zero _
  have hp2 : ∏ i : Fin n, f2 i ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Polynomial.X_sub_C_ne_zero _
  rw [charpoly_hermitianDilationBlock, Polynomial.roots_mul (mul_ne_zero hp1 hp2),
    Polynomial.roots_prod f1 Finset.univ hp1, Polynomial.roots_prod f2 Finset.univ hp2]
  simp only [f1, f2, Polynomial.roots_X_sub_C, multiset_map_univ_eq]

/-- **Hermitian dilation spectrum (`Fin (2 * n)`)**: `hermitianDilationFin A` is Hermitian and its
real eigenvalue multiset equals the singular values of `A` together with their negatives. -/
theorem hermitianDilationFin_eigenvalues_pm_singularValues {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) :
    let hB : (hermitianDilationFin A).IsHermitian := isHermitian_hermitianDilationFin A
    (Finset.univ : Finset (Fin (2 * n))).val.map hB.eigenvalues =
      ((Finset.univ : Finset (Fin n)).val.map
          fun j : Fin n ↦ A.toEuclideanLin.singularValues j.val) +
        ((Finset.univ : Finset (Fin n)).val.map
          fun j : Fin n ↦ -A.toEuclideanLin.singularValues j.val) := by
  intro hB
  obtain ⟨_, hroots, _⟩ := hermitianDilationBlock_eigenvalues_pm_singularValues A
  have hchar : (hermitianDilationFin A).charpoly.roots =
      ((Finset.univ : Finset (Fin n)).val.map
          fun j : Fin n ↦ (A.toEuclideanLin.singularValues j.val : ℂ)) +
        ((Finset.univ : Finset (Fin n)).val.map
          fun j : Fin n ↦ -(A.toEuclideanLin.singularValues j.val : ℂ)) := by
    rw [charpoly_hermitianDilationFin, hroots]
  have heig : (hermitianDilationFin A).charpoly.roots =
      (Finset.univ : Finset (Fin (2 * n))).val.map
        fun j : Fin (2 * n) ↦ (hB.eigenvalues j : ℂ) := by
    simpa [Fintype.card_fin] using hB.roots_charpoly_eq_eigenvalues
  have hre := congrArg (Multiset.map Complex.re) (heig.symm.trans hchar)
  simpa only [Multiset.map_add, Multiset.map_map, Function.comp_def, Complex.ofReal_re,
    Complex.neg_re] using hre

end HermitianDilationSpectrum

section TrigPolyMain

private lemma antiIdentity_complex_mul_apply {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ)
    (h l : Fin m) :
    ((antiIdentity m).map Complex.ofReal * A) h l = A h.rev l := by
  rw [Matrix.mul_apply, Finset.sum_eq_single h.rev]
  · simp [antiIdentity_apply]
  · intro r _ hr
    simp [antiIdentity_apply, show h ≠ r.rev from fun heq ↦ hr (by rw [heq, Fin.rev_rev])]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private def symmSplitCoordInv (m : ℕ) (a : Fin m) :
    (Fin (m / 2) ⊕ Fin (m / 2)) ⊕ Fin (m % 2) :=
  if h1 : a.val < m / 2 then Sum.inl (Sum.inl ⟨a.val, h1⟩)
  else if h2 : a.val < m - m / 2 then Sum.inr ⟨a.val - m / 2, by omega⟩
  else Sum.inl (Sum.inr ⟨a.val - (m - m / 2), by omega⟩)

private def symmSplitCoordEquiv (m : ℕ) :
    (Fin (m / 2) ⊕ Fin (m / 2)) ⊕ Fin (m % 2) ≃ Fin m where
  toFun := fun x ↦ match x with
    | Sum.inl (Sum.inl u) => ⟨u.val, by omega⟩
    | Sum.inl (Sum.inr v) => ⟨(m - m / 2) + v.val, by omega⟩
    | Sum.inr w => ⟨m / 2 + w.val, by omega⟩
  invFun := symmSplitCoordInv m
  left_inv := fun x ↦ by
    rcases x with (u | v) | w <;> dsimp only [symmSplitCoordInv]
    · have := u.isLt
      split_ifs
      rfl
    · have := v.isLt
      split_ifs
      · omega
      · omega
      · exact congrArg (Sum.inl ∘ Sum.inr) (Fin.ext (by dsimp only; omega))
    · have := w.isLt
      split_ifs
      · omega
      · exact congrArg Sum.inr (Fin.ext (by dsimp only; omega))
      · omega
  right_inv := fun a ↦ by
    dsimp only [symmSplitCoordInv]
    split_ifs <;> ext <;> dsimp only <;> omega

private def nTilde {k' : ℕ} (n : Fin (k' + 1) → ℕ) : Fin (k' + 1) → ℕ :=
  Fin.cons (n 0 / 2) (fun j ↦ n j.succ)

private def consIdxEquiv {k' : ℕ} (m : Fin (k' + 1) → ℕ) :
    (∀ i : Fin (k' + 1), Fin (m i)) ≃ Fin (m 0) × (∀ j : Fin k', Fin (m j.succ)) where
  toFun a := (a 0, fun j ↦ a j.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv a := by ext i; cases i using Fin.cases <;> rfl
  right_inv _ := by ext <;> rfl

private def nTildeIdxEquiv {k' : ℕ} (n : Fin (k' + 1) → ℕ) :
    (∀ i : Fin (k' + 1), Fin (nTilde n i)) ≃
      Fin (n 0 / 2) × (∀ j : Fin k', Fin (n j.succ)) where
  toFun a := (a 0, fun j ↦ a j.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv a := by ext i; cases i using Fin.cases <;> rfl
  right_inv _ := by ext <;> rfl

private def symmSplitSumProdEquiv (α β γ : Type*) :
    ((α × γ) ⊕ (α × γ)) ⊕ (β × γ) ≃ ((α ⊕ α) ⊕ β) × γ where
  toFun x := match x with
    | Sum.inl (Sum.inl (u, v)) => (Sum.inl (Sum.inl u), v)
    | Sum.inl (Sum.inr (u, v)) => (Sum.inl (Sum.inr u), v)
    | Sum.inr (w, v) => (Sum.inr w, v)
  invFun p := match p with
    | (Sum.inl (Sum.inl u), v) => Sum.inl (Sum.inl (u, v))
    | (Sum.inl (Sum.inr u), v) => Sum.inl (Sum.inr (u, v))
    | (Sum.inr w, v) => Sum.inr (w, v)
  left_inv x := by rcases x with ((⟨_, _⟩ | ⟨_, _⟩) | ⟨_, _⟩) <;> rfl
  right_inv p := by rcases p with ⟨((_ | _) | _), _⟩ <;> rfl

private lemma symmSplitSumProdEquiv_inl_inl {α β γ : Type*} (u : α) (v : γ) :
    symmSplitSumProdEquiv α β γ (Sum.inl (Sum.inl (u, v))) = (Sum.inl (Sum.inl u), v) := rfl

private lemma symmSplitSumProdEquiv_inl_inr {α β γ : Type*} (u : α) (v : γ) :
    symmSplitSumProdEquiv α β γ (Sum.inl (Sum.inr (u, v))) = (Sum.inl (Sum.inr u), v) := rfl

private lemma symmSplitSumProdEquiv_inr {α β γ : Type*} (w : β) (v : γ) :
    symmSplitSumProdEquiv α β γ (Sum.inr (w, v)) = (Sum.inr w, v) := rfl

private def symmSplitFullEquiv {k' : ℕ} (n : Fin (k' + 1) → ℕ) :
    (Fin (∏ i, nTilde n i) ⊕ Fin (∏ i, nTilde n i)) ⊕
        Fin ((n 0 % 2) * ∏ j : Fin k', n j.succ) ≃
      Fin (∏ i, n i) :=
  let Idx' := ∀ j : Fin k', Fin (n j.succ)
  let e1 : (Fin (∏ i, nTilde n i) ⊕ Fin (∏ i, nTilde n i)) ⊕
      Fin ((n 0 % 2) * ∏ j : Fin k', n j.succ) ≃
      ((Fin (n 0 / 2) × Idx') ⊕ (Fin (n 0 / 2) × Idx')) ⊕ (Fin (n 0 % 2) × Idx') :=
    Equiv.sumCongr
      (Equiv.sumCongr
        ((multiIdxEquivFin (nTilde n)).symm.trans (nTildeIdxEquiv n))
        ((multiIdxEquivFin (nTilde n)).symm.trans (nTildeIdxEquiv n)))
      (finProdFinEquiv.symm.trans
        (Equiv.prodCongr (Equiv.refl _) (multiIdxEquivFin fun j ↦ n j.succ).symm))
  let e2 := symmSplitSumProdEquiv (Fin (n 0 / 2)) (Fin (n 0 % 2)) Idx'
  let e3 : ((Fin (n 0 / 2) ⊕ Fin (n 0 / 2)) ⊕ Fin (n 0 % 2)) × Idx' ≃ Fin (n 0) × Idx' :=
    Equiv.prodCongr (symmSplitCoordEquiv (n 0)) (Equiv.refl _)
  let e4 : Fin (n 0) × Idx' ≃ Fin (∏ i, n i) :=
    (consIdxEquiv n).symm.trans (multiIdxEquivFin n)
  ((e1.trans e2).trans e3).trans e4

private lemma symmSplitFullEquiv_symm_lt {k' : ℕ} (n : Fin (k' + 1) → ℕ)
    (a : ∀ i : Fin (k' + 1), Fin (n i)) (h : (a 0).val < n 0 / 2) :
    (symmSplitFullEquiv n).symm (multiIdxEquivFin n a) =
      Sum.inl (Sum.inl (multiIdxEquivFin (nTilde n)
        (Fin.cons ⟨(a 0).val, h⟩ (fun j ↦ a j.succ)))) := by
  rw [Equiv.symm_apply_eq]
  dsimp only [symmSplitFullEquiv]
  rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.trans_apply, Equiv.trans_apply,
    Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumCongr_apply, Sum.map_inl,
    Equiv.trans_apply, Equiv.symm_apply_apply]
  have hcons : nTildeIdxEquiv n (Fin.cons ⟨(a 0).val, h⟩ fun j ↦ a j.succ) =
      ((⟨(a 0).val, h⟩, fun j : Fin k' ↦ a j.succ) :
        Fin (n 0 / 2) × (∀ j : Fin k', Fin (n j.succ))) := rfl
  rw [hcons, symmSplitSumProdEquiv_inl_inl, Equiv.prodCongr_apply, Prod.map_apply,
    Equiv.coe_refl, id_eq]
  congr 1
  ext i
  cases i using Fin.cases with
  | zero => rfl
  | succ j => rfl

private lemma symmSplitFullEquiv_symm_ge {k' : ℕ} (n : Fin (k' + 1) → ℕ)
    (a : ∀ i : Fin (k' + 1), Fin (n i)) (h : n 0 - n 0 / 2 ≤ (a 0).val) :
    (symmSplitFullEquiv n).symm (multiIdxEquivFin n a) =
      Sum.inl (Sum.inr (multiIdxEquivFin (nTilde n)
        (Fin.cons ⟨(a 0).val - (n 0 - n 0 / 2), by simp only [nTilde, Fin.cons_zero]; omega⟩
          (fun j ↦ a j.succ)))) := by
  rw [Equiv.symm_apply_eq]
  dsimp only [symmSplitFullEquiv]
  rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.trans_apply, Equiv.trans_apply,
    Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumCongr_apply, Sum.map_inr,
    Equiv.trans_apply, Equiv.symm_apply_apply]
  have hlt : (a 0).val - (n 0 - n 0 / 2) < nTilde n 0 := by
    simp only [nTilde, Fin.cons_zero]; omega
  have hcons : nTildeIdxEquiv n
      (Fin.cons ⟨(a 0).val - (n 0 - n 0 / 2), hlt⟩ fun j ↦ a j.succ) =
      ((⟨(a 0).val - (n 0 - n 0 / 2), by omega⟩, fun j : Fin k' ↦ a j.succ) :
        Fin (n 0 / 2) × (∀ j : Fin k', Fin (n j.succ))) := rfl
  rw [hcons, symmSplitSumProdEquiv_inl_inr, Equiv.prodCongr_apply, Prod.map_apply,
    Equiv.coe_refl, id_eq]
  congr 1
  ext i
  cases i using Fin.cases with
  | zero =>
    change (a 0).val = (n 0 - n 0 / 2) + ((a 0).val - (n 0 - n 0 / 2))
    omega
  | succ j => rfl

private lemma symmSplitFullEquiv_symm_mid {k' : ℕ} (n : Fin (k' + 1) → ℕ)
    (a : ∀ i : Fin (k' + 1), Fin (n i))
    (h1 : n 0 / 2 ≤ (a 0).val) (h2 : (a 0).val < n 0 - n 0 / 2) :
    ∃ w : Fin ((n 0 % 2) * ∏ j : Fin k', n j.succ),
      (symmSplitFullEquiv n).symm (multiIdxEquivFin n a) = Sum.inr w := by
  refine ⟨finProdFinEquiv
      ((⟨(a 0).val - n 0 / 2, by omega⟩ : Fin (n 0 % 2)),
        multiIdxEquivFin (fun j ↦ n j.succ) (fun j ↦ a j.succ)),
    ?_⟩
  rw [Equiv.symm_apply_eq]
  dsimp only [symmSplitFullEquiv]
  have he1 : (finProdFinEquiv.symm.trans
      ((Equiv.refl (Fin (n 0 % 2))).prodCongr (multiIdxEquivFin fun j ↦ n j.succ).symm))
      (finProdFinEquiv ((⟨(a 0).val - n 0 / 2, by omega⟩ : Fin (n 0 % 2)),
        multiIdxEquivFin (fun j ↦ n j.succ) (fun j ↦ a j.succ))) =
      ((⟨(a 0).val - n 0 / 2, by omega⟩ : Fin (n 0 % 2)), fun j : Fin k' ↦ a j.succ) := by
    rw [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.prodCongr_apply, Prod.map_apply,
      Equiv.coe_refl, id_eq, Equiv.symm_apply_apply]
  rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.trans_apply, Equiv.trans_apply,
    Equiv.sumCongr_apply, Sum.map_inr, he1, symmSplitSumProdEquiv_inr, Equiv.prodCongr_apply,
    Prod.map_apply, Equiv.coe_refl, id_eq]
  congr 1
  ext i
  cases i using Fin.cases with
  | zero =>
    change (a 0).val = n 0 / 2 + ((a 0).val - n 0 / 2)
    omega
  | succ j => rfl

private noncomputable def symmDilationApproxBlock {k' : ℕ} (n : Fin (k' + 1) → ℕ)
    (f : (Fin (k' + 1) → ℝ) → ℂ) :
    Matrix
      ((Fin (∏ i, nTilde n i) ⊕ Fin (∏ i, nTilde n i)) ⊕
        Fin ((n 0 % 2) * ∏ j : Fin k', n j.succ))
      ((Fin (∏ i, nTilde n i) ⊕ Fin (∏ i, nTilde n i)) ⊕
        Fin ((n 0 % 2) * ∏ j : Fin k', n j.succ)) ℂ :=
  let Atilde : Matrix (Fin (∏ i, nTilde n i)) (Fin (∏ i, nTilde n i)) ℂ :=
    (antiIdentity (∏ i, nTilde n i)).map Complex.ofReal * multilevelToeplitz (nTilde n) f
  Matrix.fromBlocks (hermitianDilationBlock Atilde) 0 0 0

private noncomputable def symmDilationApprox {k' : ℕ} (n : Fin (k' + 1) → ℕ)
    (f : (Fin (k' + 1) → ℝ) → ℂ) :
    Matrix (Fin (∏ i, n i)) (Fin (∏ i, n i)) ℂ :=
  (symmDilationApproxBlock n f).submatrix
    (symmSplitFullEquiv n).symm (symmSplitFullEquiv n).symm

private lemma isHermitian_symmDilationApprox {k' : ℕ} (n : Fin (k' + 1) → ℕ)
    (f : (Fin (k' + 1) → ℝ) → ℂ) : (symmDilationApprox n f).IsHermitian := by
  rw [symmDilationApprox, isHermitian_submatrix_equiv]
  rw [symmDilationApproxBlock, IsHermitian]
  simp only [fromBlocks_conjTranspose, conjTranspose_zero,
    (isHermitian_hermitianDilationBlock _).eq]

private lemma sum_roots_symmDilationApprox {k' : ℕ} (n : Fin (k' + 1) → ℕ)
    (f : (Fin (k' + 1) → ℝ) → ℂ) (F : ℂ → ℂ) :
    ((symmDilationApprox n f).charpoly.roots.map F).sum =
      (∑ j : Fin (∏ i, nTilde n i),
        (F (((antiIdentity (∏ i, nTilde n i)).map Complex.ofReal *
            multilevelToeplitz (nTilde n) f).toEuclideanLin.singularValues j : ℂ) +
          F (-(((antiIdentity (∏ i, nTilde n i)).map Complex.ofReal *
            multilevelToeplitz (nTilde n) f).toEuclideanLin.singularValues j : ℂ)))) +
      ((n 0 % 2) * ∏ j : Fin k', n j.succ) • F 0 := by
  let Atilde : Matrix (Fin (∏ i, nTilde n i)) (Fin (∏ i, nTilde n i)) ℂ :=
    (antiIdentity (∏ i, nTilde n i)).map Complex.ofReal * multilevelToeplitz (nTilde n) f
  have hchar : (symmDilationApprox n f).charpoly =
      (hermitianDilationBlock Atilde).charpoly *
        Polynomial.X ^ ((n 0 % 2) * ∏ j : Fin k', n j.succ) := by
    have hre : symmDilationApprox n f =
        (symmDilationApproxBlock n f).reindex (symmSplitFullEquiv n) (symmSplitFullEquiv n) := rfl
    rw [hre, charpoly_reindex]
    dsimp only [symmDilationApproxBlock]
    rw [charpoly_fromBlocks_zero₂₁, charpoly_zero, Fintype.card_fin]
  have hp1 : (hermitianDilationBlock Atilde).charpoly ≠ 0 := by
    rw [charpoly_hermitianDilationBlock]
    exact mul_ne_zero
      (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _)
      (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _)
  have hp2 : (Polynomial.X : Polynomial ℂ) ^ ((n 0 % 2) * ∏ j : Fin k', n j.succ) ≠ 0 :=
    pow_ne_zero _ Polynomial.X_ne_zero
  rw [hchar, Polynomial.roots_mul (mul_ne_zero hp1 hp2), Multiset.map_add, Multiset.sum_add,
    sum_roots_hermitianDilationBlock, Polynomial.roots_X_pow, Multiset.map_nsmul,
    Multiset.sum_nsmul, Multiset.map_singleton, Multiset.sum_singleton]

private lemma nTilde_cons_rev_val {k' : ℕ} (n : Fin (k' + 1) → ℕ)
    (u : Fin (nTilde n 0)) (a' : ∀ j : Fin k', Fin (n j.succ)) :
    ((Fin.cons u a' : ∀ i, Fin (nTilde n i)) 0).rev.val = n 0 / 2 - (u.val + 1) := by
  rw [Fin.val_rev]; rfl

private lemma nTilde_cons_val {k' : ℕ} (n : Fin (k' + 1) → ℕ)
    (u : Fin (nTilde n 0)) (a' : ∀ j : Fin k', Fin (n j.succ)) :
    ((Fin.cons u a' : ∀ i, Fin (nTilde n i)) 0).val = u.val := rfl

private lemma symmDilationApprox_apply_lt_ge {k' : ℕ} (n : Fin (k' + 1) → ℕ)
    {f : (Fin (k' + 1) → ℝ) → ℂ} (a b : ∀ i : Fin (k' + 1), Fin (n i))
    (ha : (a 0).val < n 0 / 2) (hb : n 0 - n 0 / 2 ≤ (b 0).val) :
    symmDilationApprox n f (multiIdxEquivFin n a) (multiIdxEquivFin n b) =
      ((antiIdentity (∏ i, n i)).map Complex.ofReal * multilevelToeplitz n f)
        (multiIdxEquivFin n a) (multiIdxEquivFin n b) := by
  rw [symmDilationApprox, submatrix_apply, symmSplitFullEquiv_symm_lt n a ha,
    symmSplitFullEquiv_symm_ge n b hb]
  dsimp only [symmDilationApproxBlock]
  rw [fromBlocks_apply₁₁, hermitianDilationBlock_def, fromBlocks_apply₁₂,
    antiIdentity_complex_mul_apply, antiIdentity_complex_mul_apply, multiIdxEquivFin_rev,
    multiIdxEquivFin_rev, multilevelToeplitz_apply_multiIdxEquivFin,
    multilevelToeplitz_apply_multiIdxEquivFin]
  congr 1; ext i; cases i using Fin.cases with
  | zero =>
    rw [nTilde_cons_rev_val, nTilde_cons_val, Fin.val_rev]
    have ha' := (a 0).isLt; have hb' := (b 0).isLt
    change ((n 0 / 2 - ((a 0).val + 1) : ℕ) : ℤ) - ((b 0).val - (n 0 - n 0 / 2) : ℕ) =
      ((n 0 - ((a 0).val + 1) : ℕ) : ℤ) - (b 0).val
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega),
      Nat.cast_sub (by omega)]
    push_cast; ring
  | succ j => rfl

private lemma symmDilationApprox_apply_ge_lt {k' : ℕ} (n : Fin (k' + 1) → ℕ)
    {f : (Fin (k' + 1) → ℝ) → ℂ} (hf_real : HasRealFourierCoeffs f)
    (a b : ∀ i : Fin (k' + 1), Fin (n i))
    (ha : n 0 - n 0 / 2 ≤ (a 0).val) (hb : (b 0).val < n 0 / 2) :
    symmDilationApprox n f (multiIdxEquivFin n a) (multiIdxEquivFin n b) =
      ((antiIdentity (∏ i, n i)).map Complex.ofReal * multilevelToeplitz n f)
        (multiIdxEquivFin n a) (multiIdxEquivFin n b) := by
  have hAtilde_herm := isHermitian_antiIdentity_mul_multilevelToeplitz (nTilde n) hf_real
  rw [symmDilationApprox, submatrix_apply, symmSplitFullEquiv_symm_ge n a ha,
    symmSplitFullEquiv_symm_lt n b hb]
  dsimp only [symmDilationApproxBlock]
  rw [fromBlocks_apply₁₁, hermitianDilationBlock_def, fromBlocks_apply₂₁, hAtilde_herm.eq,
    antiIdentity_complex_mul_apply, antiIdentity_complex_mul_apply, multiIdxEquivFin_rev,
    multiIdxEquivFin_rev, multilevelToeplitz_apply_multiIdxEquivFin,
    multilevelToeplitz_apply_multiIdxEquivFin]
  congr 1; ext i; cases i using Fin.cases with
  | zero =>
    rw [nTilde_cons_rev_val, nTilde_cons_val, Fin.val_rev]
    have ha' := (a 0).isLt; have hb' := (b 0).isLt
    change ((n 0 / 2 - ((a 0).val - (n 0 - n 0 / 2) + 1) : ℕ) : ℤ) - (b 0).val =
      ((n 0 - ((a 0).val + 1) : ℕ) : ℤ) - (b 0).val
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast; ring
  | succ j => rfl

private lemma antiIdentity_mul_multilevelToeplitz_sub_symmDilationApprox_row_eq_zero {k' : ℕ}
    (n : Fin (k' + 1) → ℕ) {r : Fin (k' + 1) → ℕ} {f : (Fin (k' + 1) → ℝ) → ℂ}
    (hf : IsTrigPolyDeg r f) (hf_real : HasRealFourierCoeffs f)
    (a : ∀ i : Fin (k' + 1), Fin (n i))
    (hgood : (a 0).val + r 0 + 1 < n 0 / 2 ∨ n 0 - n 0 / 2 + r 0 ≤ (a 0).val) :
    (((antiIdentity (∏ i, n i)).map Complex.ofReal * multilevelToeplitz n f -
      symmDilationApprox n f).row (multiIdxEquivFin n a)) = 0 := by
  ext y
  obtain ⟨b, rfl⟩ := (multiIdxEquivFin n).surjective y
  rw [Matrix.row_apply, Matrix.sub_apply, Pi.zero_apply, sub_eq_zero]
  rcases hgood with ha_lt | ha_ge
  · have ha' : (a 0).val < n 0 / 2 := by omega
    by_cases hb : n 0 - n 0 / 2 ≤ (b 0).val
    · exact (symmDilationApprox_apply_lt_ge n a b ha' hb).symm
    · push Not at hb
      have hM0 : symmDilationApprox n f (multiIdxEquivFin n a) (multiIdxEquivFin n b) = 0 := by
        rw [symmDilationApprox, submatrix_apply, symmSplitFullEquiv_symm_lt n a ha']
        by_cases hb1 : (b 0).val < n 0 / 2
        · rw [symmSplitFullEquiv_symm_lt n b hb1]
          dsimp only [symmDilationApproxBlock]
          rw [fromBlocks_apply₁₁, hermitianDilationBlock_def, fromBlocks_apply₁₁]
          rfl
        · obtain ⟨w, hw⟩ := symmSplitFullEquiv_symm_mid n b (by omega) hb
          rw [hw]
          dsimp only [symmDilationApproxBlock]
          rw [fromBlocks_apply₁₂]
          rfl
      rw [hM0, antiIdentity_complex_mul_apply, multiIdxEquivFin_rev,
        multilevelToeplitz_apply_multiIdxEquivFin]
      refine hf.torusFourierCoeff_eq_zero ⟨0, ?_⟩
      have ha_isLt := (a 0).isLt
      rw [Fin.val_rev]
      have hgt : (r 0 : ℤ) < (((n 0 - (a 0).val.succ : ℕ) : ℤ) - ((b 0).val : ℤ)) := by omega
      exact lt_of_lt_of_le hgt (le_abs_self _)
  · have ha' : n 0 - n 0 / 2 ≤ (a 0).val := by omega
    by_cases hb : (b 0).val < n 0 / 2
    · exact (symmDilationApprox_apply_ge_lt n hf_real a b ha' hb).symm
    · push Not at hb
      have hM0 : symmDilationApprox n f (multiIdxEquivFin n a) (multiIdxEquivFin n b) = 0 := by
        rw [symmDilationApprox, submatrix_apply, symmSplitFullEquiv_symm_ge n a ha']
        by_cases hb2 : n 0 - n 0 / 2 ≤ (b 0).val
        · rw [symmSplitFullEquiv_symm_ge n b hb2]
          dsimp only [symmDilationApproxBlock]
          rw [fromBlocks_apply₁₁, hermitianDilationBlock_def, fromBlocks_apply₂₂]
          rfl
        · obtain ⟨w, hw⟩ := symmSplitFullEquiv_symm_mid n b hb (by omega)
          rw [hw]
          dsimp only [symmDilationApproxBlock]
          rw [fromBlocks_apply₁₂]
          rfl
      rw [hM0, antiIdentity_complex_mul_apply, multiIdxEquivFin_rev,
        multilevelToeplitz_apply_multiIdxEquivFin]
      refine hf.torusFourierCoeff_eq_zero ⟨0, ?_⟩
      have ha_isLt := (a 0).isLt
      rw [Fin.val_rev]
      have habs : (r 0 : ℤ) < -(((n 0 - (a 0).val.succ : ℕ) : ℤ) - ((b 0).val : ℤ)) := by omega
      exact lt_of_lt_of_le habs (neg_le_abs _)

private lemma rank_antiIdentity_mul_multilevelToeplitz_sub_symmDilationApprox_le {k' : ℕ}
    (n : Fin (k' + 1) → ℕ) {r : Fin (k' + 1) → ℕ} {f : (Fin (k' + 1) → ℝ) → ℂ}
    (hf : IsTrigPolyDeg r f) (hf_real : HasRealFourierCoeffs f) :
    ((antiIdentity (∏ i, n i)).map Complex.ofReal * multilevelToeplitz n f -
        symmDilationApprox n f).rank ≤
      (2 * r 0 + 2) * ∏ j : Fin k', n j.succ := by
  let badCoord : Finset (Fin (n 0)) := Finset.univ.filter fun u : Fin (n 0) ↦
    n 0 / 2 ≤ u.val + r 0 + 1 ∧ u.val < n 0 - n 0 / 2 + r 0
  have hbad_coord_card : badCoord.card ≤ 2 * r 0 + 2 := by
    have hinj : ∀ u ∈ badCoord, u.val + r 0 + 1 - n 0 / 2 ∈ Finset.range (2 * r 0 + 2) := by
      intro u hu
      have hmem := (Finset.mem_filter.mp hu).2
      rw [Finset.mem_range]; omega
    calc badCoord.card
        ≤ (Finset.range (2 * r 0 + 2)).card :=
          Finset.card_le_card_of_injOn (fun u ↦ u.val + r 0 + 1 - n 0 / 2) hinj
            fun u₁ hu₁ u₂ hu₂ heq ↦ by
              have h1 := (Finset.mem_filter.mp hu₁).2
              have h2 := (Finset.mem_filter.mp hu₂).2
              dsimp only at heq
              exact Fin.ext (by omega)
      _ = 2 * r 0 + 2 := Finset.card_range _
  let badRows : Finset (Fin (∏ i, n i)) :=
    Finset.univ.filter fun x ↦ ((multiIdxEquivFin n).symm x 0) ∈ badCoord
  have hsupp : Function.support
      ((antiIdentity (∏ i, n i)).map Complex.ofReal * multilevelToeplitz n f -
        symmDilationApprox n f).row ⊆ badRows := by
    intro x hx
    obtain ⟨a, rfl⟩ := (multiIdxEquivFin n).surjective x
    rw [Finset.mem_coe, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    simp only [Equiv.symm_apply_apply]
    by_contra hgood
    have hgood' : (a 0).val + r 0 + 1 < n 0 / 2 ∨ n 0 - n 0 / 2 + r 0 ≤ (a 0).val := by
      rcases lt_or_ge ((a 0).val + r 0 + 1) (n 0 / 2) with h1 | h1
      · exact Or.inl h1
      · rcases le_or_gt (n 0 - n 0 / 2 + r 0) (a 0).val with h2 | h2
        · exact Or.inr h2
        · exact absurd ⟨h1, h2⟩ hgood
    exact hx (antiIdentity_mul_multilevelToeplitz_sub_symmDilationApprox_row_eq_zero
      n hf hf_real a hgood')
  let e : Fin (∏ i, n i) ≃ Fin (n 0) × (∀ j : Fin k', Fin (n j.succ)) :=
    (multiIdxEquivFin n).symm.trans (consIdxEquiv n)
  let V : Finset (∀ j : Fin k', Fin (n j.succ)) := Finset.univ
  have hmap : badRows = (badCoord ×ˢ V).map e.symm.toEmbedding := by
    ext x
    constructor
    · intro hx
      refine Finset.mem_map.mpr ⟨e x, Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩, by simp⟩
      exact (Finset.mem_filter.mp hx).2
    · intro hx
      obtain ⟨⟨u, v⟩, huv, rfl⟩ := Finset.mem_map.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa [e, consIdxEquiv] using (Finset.mem_product.mp huv).1⟩
  have hV_card : V.card = ∏ j : Fin k', n j.succ := by
    simp [V, Fintype.card_pi, Fintype.card_fin]
  have hrank := Matrix.rank_le_card_of_support_subset _ badRows hsupp
  rw [hmap, Finset.card_map, Finset.card_product, hV_card] at hrank
  exact hrank.trans (Nat.mul_le_mul_right _ hbad_coord_card)

private lemma isApproxClassOfSeq_symmDilationApprox {k' : ℕ} {r : Fin (k' + 1) → ℕ}
    {f : (Fin (k' + 1) → ℝ) → ℂ} (hf : IsTrigPolyDeg r f) (hf_real : HasRealFourierCoeffs f) :
    IsApproxClassOfSeq (multiIndexAtTop (k' + 1)) (fun n ↦ ∏ i, n i)
      (fun _ n ↦ symmDilationApprox n f)
      (fun n ↦ (antiIdentity (∏ i, n i)).map Complex.ofReal * multilevelToeplitz n f) := by
  refine ⟨fun m ↦ 1 / ((m : ℝ) + 1), fun _ ↦ 0,
    tendsto_one_div_add_atTop_nhds_zero_nat, tendsto_const_nhds, fun m ↦ ?_⟩
  let N₀ : ℕ := max 1 ((2 * r 0 + 2) * (m + 1))
  refine eventually_multiIndexAtTop_iff.mpr ⟨N₀, fun n hn ↦ ?_⟩
  let E := (antiIdentity (∏ i, n i)).map Complex.ofReal * multilevelToeplitz n f -
    symmDilationApprox n f
  refine ⟨E, 0, by simp [E], ?_, by simp⟩
  have hrank : (E.rank : ℝ) ≤ ((2 * r 0 + 2 : ℕ) : ℝ) * (∏ j : Fin k', (n j.succ : ℝ)) := by
    exact_mod_cast rank_antiIdentity_mul_multilevelToeplitz_sub_symmDilationApprox_le n hf hf_real
  have hn0 : (2 * r 0 + 2) * (m + 1) ≤ n 0 := (le_max_right 1 _).trans (hn 0)
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have h2r_le : ((2 * r 0 + 2 : ℕ) : ℝ) ≤ (1 / ((m : ℝ) + 1)) * (n 0 : ℝ) := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hm_pos]
    exact_mod_cast hn0
  have hprod_nn : (0 : ℝ) ≤ ∏ j : Fin k', (n j.succ : ℝ) :=
    Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _
  calc (E.rank : ℝ)
      ≤ ((2 * r 0 + 2 : ℕ) : ℝ) * (∏ j : Fin k', (n j.succ : ℝ)) := hrank
    _ ≤ ((1 / ((m : ℝ) + 1)) * (n 0 : ℝ)) * (∏ j : Fin k', (n j.succ : ℝ)) :=
        mul_le_mul_of_nonneg_right h2r_le hprod_nn
    _ = (1 / ((m : ℝ) + 1)) * ((∏ i, n i : ℕ) : ℝ) := by
        rw [Fin.prod_univ_succ n]; push_cast; ring

private lemma tendsto_coord_multiIndexAtTop {k : ℕ} (i : Fin k) :
    Tendsto (fun n : Fin k → ℕ ↦ n i) (multiIndexAtTop k) atTop := by
  rw [multiIndexAtTop_def]
  exact Filter.tendsto_pi.mp (tendsto_id : Tendsto id (Filter.pi fun _ ↦ atTop) _) i

private lemma tendsto_nTilde_multiIndexAtTop {k' : ℕ} :
    Tendsto (nTilde (k' := k')) (multiIndexAtTop (k' + 1)) (multiIndexAtTop (k' + 1)) := by
  conv_rhs => rw [multiIndexAtTop_def]
  rw [Filter.tendsto_pi]
  intro i
  cases i using Fin.cases with
  | zero =>
    have hdiv : Tendsto (fun m : ℕ ↦ m / 2) atTop atTop :=
      Filter.tendsto_atTop.mpr fun b ↦ Filter.eventually_atTop.mpr ⟨2 * b, fun m hm ↦ by omega⟩
    exact hdiv.comp (tendsto_coord_multiIndexAtTop (0 : Fin (k' + 1)))
  | succ j =>
    exact tendsto_coord_multiIndexAtTop j.succ

private lemma hasSymbolEigenvalueDist_symmDilationApprox {k' : ℕ} {r : Fin (k' + 1) → ℕ}
    {f : (Fin (k' + 1) → ℝ) → ℂ} (hf : IsTrigPolyDeg r f) (hf_real : HasRealFourierCoeffs f) :
    HasSymbolEigenvalueDist (multiIndexAtTop (k' + 1)) (fun n ↦ ∏ i, n i)
      (fun n ↦ symmDilationApprox n f) (symmSplitBox (k' + 1)) (psiAbsSymbol f) := by
  intro F hFc hFs
  let G : ℝ → ℂ := fun t ↦ F (t : ℂ) + F (-(t : ℂ))
  have hGc : Continuous G :=
    (hFc.comp Complex.continuous_ofReal).add (hFc.comp Complex.continuous_ofReal.neg)
  have hGs : HasCompactSupport G := by
    obtain ⟨R, hR⟩ := hFs.isCompact.isBounded.subset_ball (0 : ℂ)
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ) R)
      fun t ht ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hlt
    push Not at hlt
    have ht1 : (t : ℂ) ∉ tsupport F := fun hm ↦ by
      have hm' := hR hm; rw [Metric.mem_ball, dist_zero_right, Complex.norm_real] at hm'; linarith
    have ht2 : -(t : ℂ) ∉ tsupport F := fun hm ↦ by
      have hm' := hR hm
      rw [Metric.mem_ball, dist_zero_right, norm_neg, Complex.norm_real] at hm'; linarith
    exact ht (by simp [G, image_eq_zero_of_notMem_tsupport ht1,
      image_eq_zero_of_notMem_tsupport ht2])
  have hsv := (hasSymbolSingularValueDist_antiIdentity_mul_multilevelToeplitz
    hf.integrableOn_symmPiBox hf_real).1 G hGc hGs
  have hsv_tilde : Tendsto
      (fun n : Fin (k' + 1) → ℕ ↦ (∏ i, nTilde n i : ℂ)⁻¹ *
        ∑ j : Fin (∏ i, nTilde n i), G (((antiIdentity (∏ i, nTilde n i)).map Complex.ofReal *
          multilevelToeplitz (nTilde n) f).toEuclideanLin.singularValues j))
      (multiIndexAtTop (k' + 1))
      (𝓝 (symbolIntegralFunctional (symmPiBox (k' + 1)) (fun x ↦ ‖f x‖) G)) := by
    simpa only [Function.comp_def, Nat.cast_prod] using hsv.comp tendsto_nTilde_multiIndexAtTop
  have hrem_zero : Tendsto (fun n : Fin (k' + 1) → ℕ ↦ ((n 0 % 2 : ℕ) : ℂ) / (n 0 : ℂ))
      (multiIndexAtTop (k' + 1)) (𝓝 0) := by
    have hnat : Tendsto (fun m : ℕ ↦ ((m % 2 : ℕ) : ℂ) / (m : ℂ)) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨M, hM⟩ := exists_nat_one_div_lt hε
      refine ⟨M + 1, fun m hm ↦ ?_⟩
      rw [dist_zero_right, norm_div, Complex.norm_natCast, Complex.norm_natCast]
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      have hmod : ((m % 2 : ℕ) : ℝ) ≤ 1 :=
        by exact_mod_cast (Nat.lt_succ_iff.mp (Nat.mod_lt m (by decide)))
      calc ((m % 2 : ℕ) : ℝ) / (m : ℝ) ≤ 1 / (m : ℝ) := div_le_div_of_nonneg_right hmod hm_pos.le
        _ ≤ 1 / ((M : ℝ) + 1) :=
            one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hm)
        _ < ε := hM
    exact hnat.comp (tendsto_coord_multiIndexAtTop (0 : Fin (k' + 1)))
  have hfrac_one : Tendsto (fun n : Fin (k' + 1) → ℕ ↦ (2 * (n 0 / 2 : ℕ) : ℂ) / (n 0 : ℂ))
      (multiIndexAtTop (k' + 1)) (𝓝 1) := by
    have hev : ∀ᶠ n in multiIndexAtTop (k' + 1),
        (2 * (n 0 / 2 : ℕ) : ℂ) / (n 0 : ℂ) = 1 - ((n 0 % 2 : ℕ) : ℂ) / (n 0 : ℂ) := by
      refine eventually_multiIndexAtTop_iff.mpr ⟨1, fun n hn ↦ ?_⟩
      have hn0 : (n 0 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hn 0; omega)
      have hdiv : 2 * (n 0 / 2) + n 0 % 2 = n 0 := by omega
      have hdiv_c : (2 * (n 0 / 2 : ℕ) : ℂ) + ((n 0 % 2 : ℕ) : ℂ) = (n 0 : ℂ) := by
        exact_mod_cast hdiv
      rw [eq_sub_iff_add_eq, ← add_div, hdiv_c, div_self hn0]
    have hsub : Tendsto (fun n : Fin (k' + 1) → ℕ ↦ 1 - ((n 0 % 2 : ℕ) : ℂ) / (n 0 : ℂ))
        (multiIndexAtTop (k' + 1)) (𝓝 (1 - 0)) := tendsto_const_nhds.sub hrem_zero
    rw [sub_zero] at hsub
    exact hsub.congr' (hev.mono fun _ h ↦ h.symm)
  have hlim_comb : Tendsto (fun n : Fin (k' + 1) → ℕ ↦
      ((2 * (n 0 / 2 : ℕ) : ℂ) / (n 0 : ℂ)) * ((1 / 2 : ℂ) * ((∏ i, nTilde n i : ℂ)⁻¹ *
        ∑ j : Fin (∏ i, nTilde n i), G (((antiIdentity (∏ i, nTilde n i)).map Complex.ofReal *
          multilevelToeplitz (nTilde n) f).toEuclideanLin.singularValues j))) +
      (((n 0 % 2 : ℕ) : ℂ) / (n 0 : ℂ)) * F 0)
      (multiIndexAtTop (k' + 1))
      (𝓝 (1 * ((1 / 2 : ℂ) * symbolIntegralFunctional (symmPiBox (k' + 1)) (fun x ↦ ‖f x‖) G) +
        0 * F 0)) :=
    (hfrac_one.mul (tendsto_const_nhds.mul hsv_tilde)).add (hrem_zero.mul tendsto_const_nhds)
  have htarget : 1 * ((1 / 2 : ℂ) * symbolIntegralFunctional (symmPiBox (k' + 1))
        (fun x ↦ ‖f x‖) G) + 0 * F 0 =
      symbolIntegralFunctional (symmSplitBox (k' + 1)) (psiAbsSymbol f) F := by
    rw [one_mul, zero_mul, add_zero, symbolIntegralFunctional_apply, volume_real_symmPiBox,
      symbolIntegralFunctional_symmSplitBox_psiAbsSymbol (by omega) hf.integrableOn_symmPiBox
        hFc hFs]
    simp only [G]
    push_cast
    ring
  rw [htarget] at hlim_comb
  refine hlim_comb.congr' ?_
  refine eventually_multiIndexAtTop_iff.mpr ⟨2, fun n hn ↦ ?_⟩
  dsimp only
  rw [sum_roots_symmDilationApprox, mul_add]
  have hn0 : (n 0 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hn 0; omega)
  have hnu : ((n 0 / 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hn 0; omega)
  have hN' : (∏ j : Fin k', (n j.succ : ℂ)) ≠ 0 := by
    exact_mod_cast (Finset.prod_pos fun j _ ↦ by have := hn j.succ; omega).ne'
  have hN_eq : (∏ i, (n i : ℂ)) = (n 0 : ℂ) * ∏ j : Fin k', (n j.succ : ℂ) :=
    Fin.prod_univ_succ fun i ↦ (n i : ℂ)
  have hM_eq : (∏ i, (nTilde n i : ℂ)) = ((n 0 / 2 : ℕ) : ℂ) * ∏ j : Fin k', (n j.succ : ℂ) := by
    rw [Fin.prod_univ_succ fun i ↦ (nTilde n i : ℂ)]
    rfl
  simp only [Nat.cast_prod, nsmul_eq_mul, Nat.cast_mul, hN_eq, hM_eq, G]
  field_simp [hn0, hnu, hN']

/-- **Multilevel symmetrized Toeplitz eigenvalue distribution for trigonometric polynomials**: if
`1 ≤ k` and `f : (Fin k → ℝ) → ℂ` is a trigonometric polynomial of degree `r` with real Fourier
coefficients, then both `{Y_n T_n[f]}_n` and `{(realSymmetrizedToeplitz n f).map Complex.ofReal}_n`
have asymptotic eigenvalue symbol `psiAbsSymbol f` over `symmSplitBox k`
(`[-2\pi, 0]^k ∪ [0, 2\pi]^k`). -/
theorem hasSymbolEigenvalueDist_antiIdentity_mul_multilevelToeplitz_of_isTrigPolyDeg
    {k : ℕ} (hk : 1 ≤ k) {r : Fin k → ℕ} {f : (Fin k → ℝ) → ℂ} (hf : IsTrigPolyDeg r f)
    (hf_real : MeasureTheory.HasRealFourierCoeffs f) :
    HasSymbolEigenvalueDist (Filter.multiIndexAtTop k) (fun n ↦ ∏ i, n i)
        (fun n ↦ (antiIdentity (∏ i, n i)).map Complex.ofReal * multilevelToeplitz n f)
        (symmSplitBox k) (psiAbsSymbol f) ∧
      HasSymbolEigenvalueDist (Filter.multiIndexAtTop k) (fun n ↦ ∏ i, n i)
        (fun n ↦ (realSymmetrizedToeplitz n f).map Complex.ofReal)
        (symmSplitBox k) (psiAbsSymbol f) := by
  rcases k with _ | k'
  · exact absurd hk (Nat.not_succ_le_zero 0)
  · have : IsFiniteMeasure (volume.restrict (symmSplitBox (k' + 1))) :=
      ⟨by simpa using (symmSplitBox_pos_ne_top hk).2.lt_top⟩
    have hmeas : AEStronglyMeasurable (psiAbsSymbol f)
        (volume.restrict (symmSplitBox (k' + 1))) :=
      (integrableOn_psiAbsSymbol_symmSplitBox
        hf.integrableOn_symmPiBox).aestronglyMeasurable
    have hY : HasSymbolEigenvalueDist (Filter.multiIndexAtTop (k' + 1)) (fun n ↦ ∏ i, n i)
        (fun n ↦ (antiIdentity (∏ i, n i)).map Complex.ofReal * multilevelToeplitz n f)
        (symmSplitBox (k' + 1)) (psiAbsSymbol f) :=
      hasSymbolEigenvalueDist_multiIndex_of_isApproxClassOfSeq_hermitian hk
        (symmSplitBox_pos_ne_top hk).1 (symmSplitBox_pos_ne_top hk).2
        hmeas (fun _ ↦ hmeas)
        (tendstoInMeasure_of_tendsto_ae (fun _ ↦ hmeas)
          (Eventually.of_forall fun _ ↦ tendsto_const_nhds))
        (isApproxClassOfSeq_symmDilationApprox hf hf_real)
        (fun n ↦ isHermitian_antiIdentity_mul_multilevelToeplitz n hf_real)
        (fun _ n ↦ isHermitian_symmDilationApprox n f)
        (fun _ ↦ hasSymbolEigenvalueDist_symmDilationApprox hf hf_real)
    refine ⟨hY, ?_⟩
    have heq :
        (fun n : Fin (k' + 1) → ℕ ↦ (realSymmetrizedToeplitz n f).map Complex.ofReal) =
          fun n ↦ (antiIdentity (∏ i, n i)).map Complex.ofReal * multilevelToeplitz n f :=
      funext fun n ↦ map_ofReal_realSymmetrizedToeplitz n hf_real
    rwa [heq]

end TrigPolyMain

section L1AndUnilevelMain

private lemma tendstoInMeasure_symmSplitBox_of_tendsto_L1 {k : ℕ} (hk : 1 ≤ k)
    {f : (Fin k → ℝ) → ℂ} {p : ℕ → (Fin k → ℝ) → ℂ}
    (hf : IntegrableOn f (MeasureTheory.symmPiBox k) volume)
    (hp : ∀ m, IntegrableOn (p m) (MeasureTheory.symmPiBox k) volume)
    (htend : Tendsto (fun m ↦ ∫ θ in MeasureTheory.symmPiBox k, ‖f θ - p m θ‖) atTop (𝓝 0)) :
    TendstoInMeasure (volume.restrict (symmSplitBox k))
      (fun m ↦ psiAbsSymbol (p m)) atTop (psiAbsSymbol f) := by
  have : IsFiniteMeasure (volume.restrict (symmSplitBox k)) :=
    ⟨by simpa using (symmSplitBox_pos_ne_top hk).2.lt_top⟩
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using (htend.const_mul 2).div_const ε) (fun _ ↦ measureReal_nonneg) fun m ↦ ?_
  have hint_f : IntegrableOn (psiAbsSymbol f)
      (symmSplitBox k) volume :=
    integrableOn_psiAbsSymbol_symmSplitBox hf
  have hint_pm : IntegrableOn (psiAbsSymbol (p m))
      (symmSplitBox k) volume :=
    integrableOn_psiAbsSymbol_symmSplitBox (hp m)
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (μ := volume.restrict (symmSplitBox k))
    (f := fun θ ↦ ‖psiAbsSymbol f θ - psiAbsSymbol (p m) θ‖)
    (Eventually.of_forall fun _ ↦ norm_nonneg _) (hint_f.sub hint_pm).norm ε
  have hset : {θ | ε ≤ ‖psiAbsSymbol (p m) θ - psiAbsSymbol f θ‖} =
      {θ | ε ≤ ‖psiAbsSymbol f θ - psiAbsSymbol (p m) θ‖} := by
    ext θ; simp [norm_sub_rev]
  rw [hset]
  exact (le_div_iff₀' hε).mpr
    (hmarkov.trans (integral_symmSplitBox_norm_psiAbsSymbol_sub_le hk hf (hp m)))

/-- **Multilevel symmetrized Toeplitz eigenvalue distribution for `L¹` symbols**: if `1 ≤ k` and
`f ∈ L¹([-π, π]^k)` has real Fourier coefficients (`MeasureTheory.HasRealFourierCoeffs f`), then
both `{Y_n T_n[f]}_n` and `{(realSymmetrizedToeplitz n f).map Complex.ofReal}_n` have asymptotic
eigenvalue symbol `psiAbsSymbol f` over `symmSplitBox k`
(`[-2\pi, 0]^k ∪ [0, 2\pi]^k`). -/
theorem hasSymbolEigenvalueDist_antiIdentity_mul_multilevelToeplitz {k : ℕ} (hk : 1 ≤ k)
    {f : (Fin k → ℝ) → ℂ} (hf : IntegrableOn f (MeasureTheory.symmPiBox k) volume)
    (hf_real : MeasureTheory.HasRealFourierCoeffs f) :
    HasSymbolEigenvalueDist (Filter.multiIndexAtTop k) (fun n ↦ ∏ i, n i)
        (fun n ↦ (antiIdentity (∏ i, n i)).map Complex.ofReal * multilevelToeplitz n f)
        (symmSplitBox k) (psiAbsSymbol f) ∧
      HasSymbolEigenvalueDist (Filter.multiIndexAtTop k) (fun n ↦ ∏ i, n i)
        (fun n ↦ (realSymmetrizedToeplitz n f).map Complex.ofReal)
        (symmSplitBox k) (psiAbsSymbol f) := by
  obtain ⟨r, p, hp_prop, hp_tendsto⟩ :=
    MeasureTheory.exists_trigPoly_realCoeffs_tendsto_L1 hf hf_real
  have hacs : IsApproxClassOfSeq (Filter.multiIndexAtTop k) (fun n ↦ ∏ i, n i)
      (fun m n ↦ (antiIdentity (∏ i, n i)).map Complex.ofReal * multilevelToeplitz n (p m))
      (fun n ↦ (antiIdentity (∏ i, n i)).map Complex.ofReal * multilevelToeplitz n f) := by
    refine isApproxClassOfSeq_multiIndex_of_schattenNorm_one
      (ε := fun m ↦ (2 * Real.pi) ^ (-(k : ℤ)) * ∫ θ in MeasureTheory.symmPiBox k, ‖f θ - p m θ‖)
      (by simpa using hp_tendsto.const_mul ((2 * Real.pi) ^ (-(k : ℤ))))
      fun m ↦ ⟨fun _ ↦ 0, fun n _ ↦ ?_⟩
    let U : Matrix.unitaryGroup (Fin (∏ i, n i)) ℂ :=
      ⟨(antiIdentity (∏ i, n i)).map Complex.ofReal, antiIdentity_complex_mem_unitaryGroup _⟩
    have hsub : (antiIdentity (∏ i, n i)).map Complex.ofReal * multilevelToeplitz n f -
        (antiIdentity (∏ i, n i)).map Complex.ofReal * multilevelToeplitz n (p m) =
        (U : Matrix (Fin (∏ i, n i)) (Fin (∏ i, n i)) ℂ) * multilevelToeplitz n (f - p m) := by
      rw [← Matrix.mul_sub,
        ← multilevelToeplitz_sub n hf (hp_prop m).1.integrableOn_symmPiBox]
    rw [hsub, Matrix.schattenNorm_unitary_mul 1 U (multilevelToeplitz n (f - p m))]
    refine (schattenNorm_one_multilevelToeplitz_le n
      (hf.sub (hp_prop m).1.integrableOn_symmPiBox)).trans_eq ?_
    simp [zpow_natCast, div_eq_mul_inv]; ring
  have hY : HasSymbolEigenvalueDist (Filter.multiIndexAtTop k) (fun n ↦ ∏ i, n i)
      (fun n ↦ (antiIdentity (∏ i, n i)).map Complex.ofReal * multilevelToeplitz n f)
      (symmSplitBox k) (psiAbsSymbol f) :=
    hasSymbolEigenvalueDist_multiIndex_of_isApproxClassOfSeq_hermitian hk
      (symmSplitBox_pos_ne_top hk).1 (symmSplitBox_pos_ne_top hk).2
      (integrableOn_psiAbsSymbol_symmSplitBox hf).aestronglyMeasurable
      (fun m ↦ (integrableOn_psiAbsSymbol_symmSplitBox
        (hp_prop m).1.integrableOn_symmPiBox).aestronglyMeasurable)
      (tendstoInMeasure_symmSplitBox_of_tendsto_L1 hk hf
        (fun m ↦ (hp_prop m).1.integrableOn_symmPiBox) hp_tendsto)
      hacs
      (fun n ↦ isHermitian_antiIdentity_mul_multilevelToeplitz n hf_real)
      (fun m n ↦ isHermitian_antiIdentity_mul_multilevelToeplitz n (hp_prop m).2)
      fun m ↦ (hasSymbolEigenvalueDist_antiIdentity_mul_multilevelToeplitz_of_isTrigPolyDeg hk
        (hp_prop m).1 (hp_prop m).2).1
  refine ⟨hY, ?_⟩
  have heq :
      (fun n : Fin k → ℕ ↦ (realSymmetrizedToeplitz n f).map Complex.ofReal) =
        fun n ↦ (antiIdentity (∏ i, n i)).map Complex.ofReal * multilevelToeplitz n f :=
    funext fun n ↦ map_ofReal_realSymmetrizedToeplitz n hf_real
  rwa [heq]

/-- **Multilevel symmetrized Toeplitz eigenvalue distribution for `(2\pi)`-periodic `L¹` symbols**:
when `f ∈ L¹([-π, π]^k)` (`1 ≤ k`) has real Fourier coefficients and satisfies
`MeasureTheory.IsPeriodPi2 f`, `{Y_n T_n[f]}_n` and
`{(realSymmetrizedToeplitz n f).map Complex.ofReal}_n` have asymptotic eigenvalue symbol
`(psiMultilevel (fun x ↦ ‖f x‖) · : ℂ)` over `symmSplitBox k`. -/
theorem hasSymbolEigenvalueDist_antiIdentity_mul_multilevelToeplitz_of_isPeriodPi2
    {k : ℕ} (hk : 1 ≤ k) {f : (Fin k → ℝ) → ℂ}
    (hf : IntegrableOn f (MeasureTheory.symmPiBox k) volume)
    (hf_real : MeasureTheory.HasRealFourierCoeffs f) (hf_per : MeasureTheory.IsPeriodPi2 f) :
    HasSymbolEigenvalueDist (Filter.multiIndexAtTop k) (fun n ↦ ∏ i, n i)
        (fun n ↦ (antiIdentity (∏ i, n i)).map Complex.ofReal * multilevelToeplitz n f)
        (symmSplitBox k)
        (fun θ ↦ (psiMultilevel (fun x ↦ ‖f x‖) θ : ℂ)) ∧
      HasSymbolEigenvalueDist (Filter.multiIndexAtTop k) (fun n ↦ ∏ i, n i)
        (fun n ↦ (realSymmetrizedToeplitz n f).map Complex.ofReal)
        (symmSplitBox k)
        (fun θ ↦ (psiMultilevel (fun x ↦ ‖f x‖) θ : ℂ)) := by
  have heq : psiAbsSymbol f =
      fun θ ↦ (psiMultilevel (fun x ↦ ‖f x‖) θ : ℂ) :=
    funext (psiAbsSymbol_eq_of_isPeriodPi2 hf_per)
  simpa only [← heq] using hasSymbolEigenvalueDist_antiIdentity_mul_multilevelToeplitz hk hf hf_real

private lemma reindex_mul_self {α β R : Type*} [Fintype α] [Fintype β] [NonUnitalSemiring R]
    (e : α ≃ β) (A B : Matrix α α R) :
    (A * B).reindex e e = A.reindex e e * B.reindex e e := by
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
  exact (e.symm.sum_comp _).symm

/-- **Unilevel symmetrized Toeplitz eigenvalue distribution**: for any univariate
`f ∈ L¹([-π, π])` with real Fourier coefficients, `{Y_n T_n[f]}_n` has asymptotic eigenvalue
symbol `psiUnilevelSymbol f` over `[-2\pi, 2\pi]^1`. -/
theorem hasSymbolEigenvalueDist_antiIdentity_mul_toeplitz1D {f : ℝ → ℂ}
    (hf : IntegrableOn f (Set.Icc (-Real.pi) Real.pi) volume)
    (hf_real : ∀ m : ℤ, (MeasureTheory.fourierCoeff1D f m).im = 0) :
    HasSymbolEigenvalueDist atTop id
      (fun n ↦ (antiIdentity n).map Complex.ofReal * toeplitz1D n f)
      (Set.univ.pi fun _ : Fin 1 ↦ Set.Icc (-2 * Real.pi) (2 * Real.pi))
      (fun θ : Fin 1 → ℝ ↦ psiUnilevelSymbol f (θ 0)) := by
  let f₁ : (Fin 1 → ℝ) → ℂ := fun x ↦ f (x 0)
  let fs : ∀ _ : Fin 1, ℝ → ℂ := fun _ ↦ f
  have hf₁_eq : f₁ = MeasureTheory.tensorProdFun fs := by
    ext x; simp [f₁, fs, MeasureTheory.tensorProdFun_apply]
  have hf₁_int : IntegrableOn f₁ (MeasureTheory.symmPiBox 1) volume := by
    rw [hf₁_eq]
    exact MeasureTheory.integrableOn_tensorProdFun_symmPiBox fs fun _ ↦ hf
  have hf₁_real : MeasureTheory.HasRealFourierCoeffs f₁ := by
    rw [hf₁_eq]
    exact MeasureTheory.hasRealFourierCoeffs_tensorProdFun_of_forall fs fun _ m ↦ hf_real m
  have hmulti := (hasSymbolEigenvalueDist_antiIdentity_mul_multilevelToeplitz
    (k := 1) le_rfl hf₁_int hf₁_real).1
  let nVec : ℕ → Fin 1 → ℕ := fun n _ ↦ n
  have htend_nVec : Tendsto nVec atTop (Filter.multiIndexAtTop 1) := by
    rw [Filter.multiIndexAtTop_def, Filter.tendsto_pi]
    intro _
    exact tendsto_id
  have hchar (n : ℕ) :
      ((antiIdentity n).map Complex.ofReal * toeplitz1D n f).charpoly =
        ((antiIdentity (∏ i : Fin 1, nVec n i)).map Complex.ofReal *
          multilevelToeplitz (nVec n) f₁).charpoly := by
    let e : Fin (∏ i : Fin 1, nVec n i) ≃ Fin n := finCongr (Fin.prod_univ_one (nVec n))
    have hT : (multilevelToeplitz (nVec n) f₁).reindex e e = toeplitz1D n f := by
      rw [hf₁_eq, multilevelToeplitz_kronProd]
      exact kronProd_fin_one (fun i ↦ toeplitz1D (nVec n i) (fs i))
    have hY : ((antiIdentity (∏ i : Fin 1, nVec n i)).map Complex.ofReal).reindex e e =
        (antiIdentity n).map Complex.ofReal := by
      rw [← kronProd_antiIdentity_complex (nVec n)]
      exact kronProd_fin_one (fun i ↦ (antiIdentity (nVec n i)).map Complex.ofReal)
    rw [← hY, ← hT, ← reindex_mul_self, charpoly_reindex]
  intro F hFc hFs
  have hlim := ((hmulti.of_areEquidistributed
    (areEquidistributed_psiAbsSymbol_psiUnilevelSymbol f)) F hFc hFs).comp
    htend_nVec
  refine hlim.congr fun n ↦ ?_
  simp [id, hchar n, nVec]

/-- **Unilevel symmetrized Toeplitz eigenvalue distribution for `(2\pi)`-periodic `L¹` symbols**:
when `f ∈ L¹([-π, π])` is `(2\pi)`-periodic with real Fourier coefficients, `{Y_n T_n[f]}_n` has
asymptotic eigenvalue symbol `(psiUnilevel (fun t ↦ ‖f t‖) (θ 0) : ℂ)` over
`[-2\pi, 2\pi]^1`. -/
theorem hasSymbolEigenvalueDist_antiIdentity_mul_toeplitz1D_of_periodic {f : ℝ → ℂ}
    (hf : IntegrableOn f (Set.Icc (-Real.pi) Real.pi) volume)
    (hf_real : ∀ m : ℤ, (MeasureTheory.fourierCoeff1D f m).im = 0)
    (hf_per : Function.Periodic f (2 * Real.pi)) :
    HasSymbolEigenvalueDist atTop id
      (fun n ↦ (antiIdentity n).map Complex.ofReal * toeplitz1D n f)
      (Set.univ.pi fun _ : Fin 1 ↦ Set.Icc (-2 * Real.pi) (2 * Real.pi))
      (fun θ : Fin 1 → ℝ ↦ (psiUnilevel (fun t ↦ ‖f t‖) (θ 0) : ℂ)) := by
  have heq : (fun θ : Fin 1 → ℝ ↦ psiUnilevelSymbol f (θ 0)) =
      fun θ : Fin 1 → ℝ ↦ (psiUnilevel (fun t ↦ ‖f t‖) (θ 0) : ℂ) :=
    funext fun θ ↦ psiUnilevelSymbol_eq_of_periodic hf_per (θ 0)
  simpa only [← heq] using hasSymbolEigenvalueDist_antiIdentity_mul_toeplitz1D hf hf_real

/-- **Reflected-symbol multilevel eigenvalue distribution (`φ_{|f|}` on `symmSplitBox k`)**: for
`1 ≤ k` and `f ∈ L¹([-π, π]^k)` with real Fourier coefficients, `{Y_n T_n[f]}_n` and
`{(realSymmetrizedToeplitz n f).map Complex.ofReal}_n` have asymptotic eigenvalue symbol
`phiAbsSymbol f` over `symmSplitBox k` (`[-2\pi, 0]^k ∪ [0, 2\pi]^k`).
-/
theorem hasSymbolEigenvalueDist_antiIdentity_mul_multilevelToeplitz_phi {k : ℕ} (hk : 1 ≤ k)
    {f : (Fin k → ℝ) → ℂ} (hf : IntegrableOn f (MeasureTheory.symmPiBox k) volume)
    (hf_real : MeasureTheory.HasRealFourierCoeffs f) :
    HasSymbolEigenvalueDist (Filter.multiIndexAtTop k) (fun n ↦ ∏ i, n i)
        (fun n ↦ (antiIdentity (∏ i, n i)).map Complex.ofReal * multilevelToeplitz n f)
        (symmSplitBox k) (phiAbsSymbol f) ∧
      HasSymbolEigenvalueDist (Filter.multiIndexAtTop k) (fun n ↦ ∏ i, n i)
        (fun n ↦ (realSymmetrizedToeplitz n f).map Complex.ofReal)
        (symmSplitBox k) (phiAbsSymbol f) := by
  obtain ⟨hY, hR⟩ := hasSymbolEigenvalueDist_antiIdentity_mul_multilevelToeplitz hk hf hf_real
  have heq := areEquidistributed_psiAbsSymbol_phiAbsSymbol hk f
  exact ⟨hY.of_areEquidistributed heq, hR.of_areEquidistributed heq⟩

/-- **Unilevel specialization of the reflected-symbol eigenvalue distribution on
`[-2\pi, 2\pi]^1`**: for any `f ∈ L¹([-π, π])` with real Fourier coefficients, `{Y_n T_n[f]}_n`
has asymptotic eigenvalue symbol `phiAbsSymbol (fun x : Fin 1 → ℝ ↦ f (x 0))` over
`[-2\pi, 2\pi]^1`. -/
theorem hasSymbolEigenvalueDist_antiIdentity_mul_toeplitz1D_phi {f : ℝ → ℂ}
    (hf : IntegrableOn f (Set.Icc (-Real.pi) Real.pi) volume)
    (hf_real : ∀ m : ℤ, (MeasureTheory.fourierCoeff1D f m).im = 0) :
    HasSymbolEigenvalueDist atTop id
      (fun n ↦ (antiIdentity n).map Complex.ofReal * toeplitz1D n f)
      (Set.univ.pi fun _ : Fin 1 ↦ Set.Icc (-2 * Real.pi) (2 * Real.pi))
      (phiAbsSymbol fun x : Fin 1 → ℝ ↦ f (x 0)) := by
  let f₁ : (Fin 1 → ℝ) → ℂ := fun x ↦ f (x 0)
  have heq1 := (areEquidistributed_psiAbsSymbol_psiUnilevelSymbol f).symm
  have heq2 := areEquidistributed_psiAbsSymbol_phiAbsSymbol (k := 1) le_rfl f₁
  have h1 := (hasSymbolEigenvalueDist_antiIdentity_mul_toeplitz1D hf hf_real).of_areEquidistributed
    (heq1.trans heq2)
  rwa [← symmSplitBox_fin_one]

end L1AndUnilevelMain

end Papers.arxiv_2011_10835
