module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniele Avitabile, Stephen Coombes, Pedro
   M. Lima, "Numerical investigation of a neural field model including dendritic processing",
   arXiv:2003.12761, https://arxiv.org/abs/2003.12761. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2003_12761.Model
public import PaperLib.Analysis.Fourier.CyclicPlancherel
public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Efficient Pseudospectral and Tridiagonal IMEX Algorithms

Formalizes the product/circulant factorization and pseudospectral DFT evaluation of `quadOp`, the
Thomas bidiagonal $LU$ factorization of `imexMatrix`, the equivalence between matrix IMEX + DFT
(`algSmartStep`) and Kronecker-vectorized IMEX (`algNaiveStep`), the flop and memory complexity
estimates (including 2D $N^2$ scaling), and the compact-support active-index reduction.

## Main declarations

* `Papers.arxiv_2003_12761.circulantKernelVec`, `Papers.arxiv_2003_12761.dftFastQuadOp`,
  `Papers.arxiv_2003_12761.quadOp_eq_product_circulant`,
  `Papers.arxiv_2003_12761.quadOp_eq_dftFastQuadOp`.
* `Papers.arxiv_2003_12761.imexLowerBidiag`, `Papers.arxiv_2003_12761.imexUpperBidiag`,
  `Papers.arxiv_2003_12761.imexUpperBidiag_diag_pos`,
  `Papers.arxiv_2003_12761.imexLowerBidiag_mul_imexUpperBidiag`.
* `Papers.arxiv_2003_12761.kroneckerImexMatrix`, `Papers.arxiv_2003_12761.algSmartStep`,
  `Papers.arxiv_2003_12761.algNaiveStep`,
  `Papers.arxiv_2003_12761.algSmartStep_eq_algNaiveStep`,
  `Papers.arxiv_2003_12761.algSmartSeq_eq_algNaiveSeq`.
* `Papers.arxiv_2003_12761.algSmartInitFlops`, `Papers.arxiv_2003_12761.algNaiveInitFlops`,
  `Papers.arxiv_2003_12761.algSmartStepFlops`, `Papers.arxiv_2003_12761.algNaiveStepFlops`,
  `Papers.arxiv_2003_12761.algSmartMemory`, `Papers.arxiv_2003_12761.algNaiveMemory`,
  and `2D` variants.
* `Papers.arxiv_2003_12761.compactGaussianDelta`, `Papers.arxiv_2003_12761.activeIdxSet`,
  `Papers.arxiv_2003_12761.activeIdxSet'`,
  `Papers.arxiv_2003_12761.quadOp_compactDelta_eq_active_sum`.

## Source correspondence

From `manuscript.tex` (`arXiv:2003.12761v1`):
* Section 2.6, Eqs. (2.18)–(2.19), Algorithms 1–2, Tables 2.1–2.2, 2D $N^2$ scaling.
* Section 5, Eq. (5.1): active index sets and reduced operation counts.

## Formalization notes

* Section 2.6, Table 2.2: Algorithm 2 lists 4 vectors of length `n_ξ`, 3 of length `n_x`, and 7 of
  length `n_ξ n_x` (sum `algNaiveMemoryRowSum`), while the Total row reports
  `7 n_x n_ξ + 2 n_ξ + 2 n_x` (`algNaiveMemory_lt_algNaiveMemoryRowSum`).
* Section 5: the active-sum expansion following Eq. (5.1) prints `j' ∈ ℕ_{n_ξ}` on the outer sum
  instead of `j' ∈ ℕ_{n_x}`.
-/

@[expose] public section

namespace Papers.arxiv_2003_12761

open scoped BigOperators Kronecker Matrix ZMod

/-! ### 1. Product/Circulant Factorization and Pseudospectral DFT Formula -/

private lemma even_abs_eq {w : ℝ → ℝ} (heven : ∀ u : ℝ, w (-u) = w u) (u : ℝ) : w |u| = w u := by
  rcases abs_choice u with h | h <;> rw [h]; exact heven u

private def zmodEquivFin (n_x : ℕ) [NeZero n_x] : ZMod n_x ≃ Fin n_x where
  toFun t := ⟨t.val, ZMod.val_lt t⟩
  invFun j := (j.1 : ZMod n_x)
  left_inv t := ZMod.natCast_zmod_val t
  right_inv j := Fin.ext (ZMod.val_natCast_of_lt j.isLt)

/-- Circulant kernel row vector `w_d = w(|d * h_x|)` indexed by `d : ZMod n_x`. -/
noncomputable def circulantKernelVec (w : ℝ → ℝ) (L_x : ℝ) (n_x : ℕ)
    (d : ZMod n_x) : ℝ := w |(d.val : ℝ) * stepX L_x n_x|

/-- Definitional unfolding of `circulantKernelVec`. -/
theorem circulantKernelVec_def (w : ℝ → ℝ) (L_x : ℝ) (n_x : ℕ) (d : ZMod n_x) :
    circulantKernelVec w L_x n_x d = w |(d.val : ℝ) * stepX L_x n_x| := rfl

/-- Pointwise evaluation of `circulantKernelVec`. -/
@[simp, grind =]
theorem circulantKernelVec_apply (w : ℝ → ℝ) (L_x : ℝ) (n_x : ℕ) (d : ZMod n_x) :
    circulantKernelVec w L_x n_x d = w |(d.val : ℝ) * stepX L_x n_x| := rfl

/-- For `2 * L_x`-periodic even `w`, `w |x_j - x_{j'}|` equals `circulantKernelVec` at `j - j'`. -/
theorem kernel_gridX_sub_eq_circulantKernelVec (w : ℝ → ℝ) (L_x : ℝ) (n_x : ℕ) [NeZero n_x]
    (hper : ∀ u : ℝ, w (u + 2 * L_x) = w u) (heven : ∀ u : ℝ, w (-u) = w u)
    (j j' : Fin n_x) :
    w |gridX L_x n_x j - gridX L_x n_x j'| =
      circulantKernelVec w L_x n_x ((j.1 : ZMod n_x) - (j'.1 : ZMod n_x)) := by
  have hgrid : gridX L_x n_x j - gridX L_x n_x j' = ((j.1 : ℝ) - j'.1) * stepX L_x n_x := by
    rw [gridX_def, gridX_def]; push_cast; ring
  rw [hgrid, circulantKernelVec_apply, even_abs_eq heven, even_abs_eq heven]
  by_cases hle : j'.1 ≤ j.1
  · rw [show ((j.1 : ZMod n_x) - (j'.1 : ZMod n_x)).val = j.1 - j'.1 by
      rw [← Nat.cast_sub hle, ZMod.val_natCast_of_lt (by have := j.isLt; omega)], Nat.cast_sub hle]
  · have hlt : j.1 + n_x - j'.1 < n_x := by omega
    have hle' : j'.1 ≤ j.1 + n_x := by have := j'.isLt; omega
    have hcast : ((j.1 + n_x - j'.1 : ℕ) : ZMod n_x) = (j.1 : ZMod n_x) - (j'.1 : ZMod n_x) := by
      rw [Nat.cast_sub hle', Nat.cast_add, ZMod.natCast_self, add_zero]
    have hval : ((j.1 : ZMod n_x) - (j'.1 : ZMod n_x)).val = j.1 + n_x - j'.1 := by
      rw [← hcast, ZMod.val_natCast_of_lt hlt]
    have hnx : (n_x : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n_x)
    have hperiod : (n_x : ℝ) * stepX L_x n_x = 2 * L_x := by rw [stepX_def]; field_simp [hnx]
    rw [hval, Nat.cast_sub hle', Nat.cast_add, show ((j.1 : ℝ) + n_x - j'.1) * stepX L_x n_x =
      ((j.1 : ℝ) - j'.1) * stepX L_x n_x + 2 * L_x by rw [← hperiod]; ring, hper]

/-- Product/circulant factorization of `quadOp` for periodic even `w`. -/
theorem quadOp_eq_product_circulant (w δ_ε S : ℝ → ℝ) (ξ₀ L_x L_ξ : ℝ) (n_ξ n_x : ℕ)
    [NeZero n_x] (hper : ∀ u : ℝ, w (u + 2 * L_x) = w u) (heven : ∀ u : ℝ, w (-u) = w u)
    (V : Matrix (Fin n_ξ) (Fin n_x) ℝ) (i : Fin n_ξ) (j : Fin n_x) :
    quadOp (axoDendriticKernel w δ_ε ξ₀) S L_x L_ξ n_ξ n_x V i j =
      δ_ε (gridXi L_ξ n_ξ i - ξ₀) * ∑ j' : Fin n_x,
        circulantKernelVec w L_x n_x ((j.1 : ZMod n_x) - (j'.1 : ZMod n_x)) * weightX L_x n_x j' *
          (∑ i' : Fin n_ξ, δ_ε (gridXi L_ξ n_ξ i') * weightXi L_ξ n_ξ i' * S (V i' j')) := by
  rw [quadOp_apply]
  simp_rw [axoDendriticKernel_apply, kernel_gridX_sub_eq_circulantKernelVec w L_x n_x hper heven]
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j' _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun i' _ ↦ by ring

/-- Complexified circulant kernel vector `wC : ZMod n_x → ℂ`. -/
noncomputable def circulantKernelComplex (w : ℝ → ℝ) (L_x : ℝ) (n_x : ℕ) :
    ZMod n_x → ℂ := fun t ↦ (circulantKernelVec w L_x n_x t : ℂ)

/-- Collapsed dendritic firing vector `((α' ⊙ σ)^T S(V))` on `ZMod n_x → ℂ`. -/
noncomputable def collapsedFiringComplex (δ_ε S : ℝ → ℝ) (L_ξ : ℝ) (n_ξ n_x : ℕ) [NeZero n_x]
    (V : Matrix (Fin n_ξ) (Fin n_x) ℝ) : ZMod n_x → ℂ := fun t ↦
  ((∑ i' : Fin n_ξ, δ_ε (gridXi L_ξ n_ξ i') * weightXi L_ξ n_ξ i' *
    S (V i' ⟨t.val, ZMod.val_lt t⟩)) : ℂ)

/-- Pseudospectral DFT quadrature operator `h_x α 𝓕⁻¹(𝓕(wC) ⊙ 𝓕(sC))`. -/
noncomputable def dftFastQuadOp (w δ_ε S : ℝ → ℝ) (ξ₀ L_x L_ξ : ℝ) (n_ξ n_x : ℕ) [NeZero n_x]
    (V : Matrix (Fin n_ξ) (Fin n_x) ℝ) : Matrix (Fin n_ξ) (Fin n_x) ℝ :=
  Matrix.of fun i j ↦ δ_ε (gridXi L_ξ n_ξ i - ξ₀) * stepX L_x n_x *
    (ZMod.dft.symm (fun k ↦ ZMod.dft (circulantKernelComplex w L_x n_x) k *
      ZMod.dft (collapsedFiringComplex δ_ε S L_ξ n_ξ n_x V) k) (j.1 : ZMod n_x)).re

/-- Definitional unfolding of `dftFastQuadOp`. -/
theorem dftFastQuadOp_def (w δ_ε S : ℝ → ℝ) (ξ₀ L_x L_ξ : ℝ) (n_ξ n_x : ℕ) [NeZero n_x]
    (V : Matrix (Fin n_ξ) (Fin n_x) ℝ) :
    dftFastQuadOp w δ_ε S ξ₀ L_x L_ξ n_ξ n_x V = Matrix.of fun i j ↦
      δ_ε (gridXi L_ξ n_ξ i - ξ₀) * stepX L_x n_x *
        (ZMod.dft.symm (fun k ↦ ZMod.dft (circulantKernelComplex w L_x n_x) k *
          ZMod.dft (collapsedFiringComplex δ_ε S L_ξ n_ξ n_x V) k) (j.1 : ZMod n_x)).re := rfl

/-- Entry formula for `dftFastQuadOp`. -/
@[simp, grind =]
theorem dftFastQuadOp_apply (w δ_ε S : ℝ → ℝ) (ξ₀ L_x L_ξ : ℝ) (n_ξ n_x : ℕ) [NeZero n_x]
    (V : Matrix (Fin n_ξ) (Fin n_x) ℝ) (i : Fin n_ξ) (j : Fin n_x) :
    dftFastQuadOp w δ_ε S ξ₀ L_x L_ξ n_ξ n_x V i j =
      δ_ε (gridXi L_ξ n_ξ i - ξ₀) * stepX L_x n_x *
        (ZMod.dft.symm (fun k ↦ ZMod.dft (circulantKernelComplex w L_x n_x) k *
          ZMod.dft (collapsedFiringComplex δ_ε S L_ξ n_ξ n_x V) k) (j.1 : ZMod n_x)).re := rfl

/-- Pointwise pseudospectral DFT circular-convolution identity. -/
theorem quadOp_apply_eq_dftFastQuadOp (w δ_ε S : ℝ → ℝ) (ξ₀ L_x L_ξ : ℝ) (n_ξ n_x : ℕ)
    [NeZero n_x] (hper : ∀ u : ℝ, w (u + 2 * L_x) = w u) (heven : ∀ u : ℝ, w (-u) = w u)
    (V : Matrix (Fin n_ξ) (Fin n_x) ℝ) (i : Fin n_ξ) (j : Fin n_x) :
    quadOp (axoDendriticKernel w δ_ε ξ₀) S L_x L_ξ n_ξ n_x V i j =
      dftFastQuadOp w δ_ε S ξ₀ L_x L_ξ n_ξ n_x V i j := by
  let wC := circulantKernelComplex w L_x n_x
  let sC := collapsedFiringComplex δ_ε S L_ξ n_ξ n_x V
  have hconv : (fun k ↦ ZMod.dft wC k * ZMod.dft sC k) = ZMod.dft (ZMod.cyclicConv wC sC) :=
    funext fun k ↦ (ZMod.dft_cyclicConv_apply wC sC k).symm
  have hdft_re :
      (ZMod.dft.symm (fun k ↦ ZMod.dft wC k * ZMod.dft sC k) (j.1 : ZMod n_x)).re =
        ∑ j' : Fin n_x, circulantKernelVec w L_x n_x ((j.1 : ZMod n_x) - (j'.1 : ZMod n_x)) *
          (∑ i' : Fin n_ξ, δ_ε (gridXi L_ξ n_ξ i') * weightXi L_ξ n_ξ i' * S (V i' j')) := by
    rw [hconv, ZMod.dft.symm_apply_apply, ZMod.cyclicConv_comm, ZMod.cyclicConv_apply]
    have hcast : (∑ t : ZMod n_x, sC t * wC ((j.1 : ZMod n_x) - t)) =
        ((∑ t : ZMod n_x, (∑ i' : Fin n_ξ, δ_ε (gridXi L_ξ n_ξ i') * weightXi L_ξ n_ξ i' *
          S (V i' ⟨t.val, ZMod.val_lt t⟩)) *
          circulantKernelVec w L_x n_x ((j.1 : ZMod n_x) - t) : ℝ) : ℂ) := by
      push_cast; exact Finset.sum_congr rfl fun t _ ↦ by
        simp [sC, wC, circulantKernelComplex, collapsedFiringComplex]
    rw [hcast, Complex.ofReal_re]
    refine Fintype.sum_equiv (zmodEquivFin n_x) _ _ fun t ↦ ?_
    dsimp [zmodEquivFin]; rw [ZMod.natCast_zmod_val, mul_comm]
  rw [quadOp_eq_product_circulant w δ_ε S ξ₀ L_x L_ξ n_ξ n_x hper heven V i j, dftFastQuadOp_apply]
  change _ = δ_ε (gridXi L_ξ n_ξ i - ξ₀) * stepX L_x n_x *
    (ZMod.dft.symm (fun k ↦ ZMod.dft wC k * ZMod.dft sC k) (j.1 : ZMod n_x)).re
  rw [hdft_re, mul_assoc]; congr 1; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j' _ ↦ by rw [weightX_def]; ring

/-- Matrix-level pseudospectral DFT equivalence `quadOp = dftFastQuadOp`. -/
theorem quadOp_eq_dftFastQuadOp (w δ_ε S : ℝ → ℝ) (ξ₀ L_x L_ξ : ℝ) (n_ξ n_x : ℕ) [NeZero n_x]
    (hper : ∀ u : ℝ, w (u + 2 * L_x) = w u) (heven : ∀ u : ℝ, w (-u) = w u)
    (V : Matrix (Fin n_ξ) (Fin n_x) ℝ) :
    quadOp (axoDendriticKernel w δ_ε ξ₀) S L_x L_ξ n_ξ n_x V =
      dftFastQuadOp w δ_ε S ξ₀ L_x L_ξ n_ξ n_x V :=
  Matrix.ext fun i j ↦ quadOp_apply_eq_dftFastQuadOp w δ_ε S ξ₀ L_x L_ξ n_ξ n_x hper heven V i j

/-! ### 2. Tridiagonal Bidiagonal `LU` Factorization of `imexMatrix` -/

/-- Diffusive ratio `r = τ ν / h_ξ^2` appearing in `imexMatrix`. -/
noncomputable def imexRatio (ν τ L_ξ : ℝ) (n_ξ : ℕ) : ℝ := τ * ν * (stepXi L_ξ n_ξ ^ 2)⁻¹

/-- Main diagonal entry of `imexMatrix`. -/
noncomputable def imexDiag (γ ν τ L_ξ : ℝ) (n_ξ : ℕ) : ℝ :=
  if n_ξ ≤ 1 then 1 + γ * τ else (1 + γ * τ) + 2 * imexRatio ν τ L_ξ n_ξ

/-- Superdiagonal entry `c_k` of `imexMatrix` at `(k, k + 1)`. -/
noncomputable def imexSuper (ν τ L_ξ : ℝ) (n_ξ k : ℕ) : ℝ :=
  if n_ξ ≤ 1 then 0 else if k = 0 then -(2 * imexRatio ν τ L_ξ n_ξ) else -(imexRatio ν τ L_ξ n_ξ)

/-- Subdiagonal entry `a_k` of `imexMatrix` at `(k, k - 1)`. -/
noncomputable def imexSub (ν τ L_ξ : ℝ) (n_ξ k : ℕ) : ℝ :=
  if n_ξ ≤ 1 then 0
  else if k + 1 = n_ξ then -(2 * imexRatio ν τ L_ξ n_ξ) else -(imexRatio ν τ L_ξ n_ξ)

/-- Thomas algorithm upper diagonal pivot sequence `u_k` for `imexMatrix`. -/
noncomputable def imexUpperPivot (γ ν τ L_ξ : ℝ) (n_ξ : ℕ) : ℕ → ℝ
  | 0 => imexDiag γ ν τ L_ξ n_ξ
  | k + 1 => imexDiag γ ν τ L_ξ n_ξ -
      (imexSub ν τ L_ξ n_ξ (k + 1) / imexUpperPivot γ ν τ L_ξ n_ξ k) * imexSuper ν τ L_ξ n_ξ k

private lemma imexMatrix_eq_tridiag (γ ν τ L_ξ : ℝ) {n_ξ : ℕ} (hn2 : 2 ≤ n_ξ) (i j : Fin n_ξ) :
    imexMatrix γ ν τ L_ξ n_ξ i j =
      if i = j then imexDiag γ ν τ L_ξ n_ξ
      else if i.1 + 1 = j.1 then imexSuper ν τ L_ξ n_ξ i.1
      else if j.1 + 1 = i.1 then imexSub ν τ L_ξ n_ξ i.1 else 0 := by
  have hn1 : ¬ n_ξ ≤ 1 := by omega
  rw [imexMatrix_apply, neumannGhostDelta_apply, ite_eq_right hn1]
  by_cases hij : i = j
  · subst hij; simp [imexDiag, imexRatio, hn1]; ring
  · simp only [ite_eq_right hij]
    by_cases hsup : i.1 + 1 = j.1
    · rw [ite_eq_left hsup, imexSuper, ite_eq_right hn1]
      by_cases hi0 : i.1 = 0
      · have hj1 : j.1 = 1 := by omega
        simp [hi0, hj1, imexRatio]; ring
      · have hnl : ¬ (i.1 + 1 = n_ξ ∧ j.1 + 2 = n_ξ) := by have := j.isLt; omega
        rw [ite_eq_right (fun h ↦ hi0 h.1), ite_eq_right hnl, ite_eq_left (Or.inl hsup),
          ite_eq_right hi0, imexRatio]; ring
    · rw [ite_eq_right hsup]
      by_cases hsub : j.1 + 1 = i.1
      · rw [ite_eq_left hsub, imexSub, ite_eq_right hn1, ite_eq_right (fun h ↦ by omega)]
        by_cases hlast : i.1 + 1 = n_ξ
        · rw [ite_eq_left ⟨hlast, by omega⟩, ite_eq_left hlast, imexRatio]; ring
        · rw [ite_eq_right (fun h ↦ hlast h.1), ite_eq_left (Or.inr hsub), ite_eq_right hlast,
            imexRatio]; ring
      · rw [ite_eq_right hsub, ite_eq_right (fun h ↦ hsup (by omega)),
          ite_eq_right (fun h ↦ hsub (by omega)),
          ite_eq_right (fun h ↦ h.elim hsup hsub)]; ring

private lemma imexUpperPivot_bound (γ ν τ L_ξ : ℝ) (hγ : 0 < γ) (hν : 0 ≤ ν) (hτ : 0 ≤ τ)
    (hLξ : 0 < L_ξ) {n_ξ : ℕ} (hn2 : 2 ≤ n_ξ) : ∀ k : ℕ, k < n_ξ →
      (k + 1 < n_ξ → 1 + γ * τ + imexRatio ν τ L_ξ n_ξ ≤ imexUpperPivot γ ν τ L_ξ n_ξ k) ∧
        1 + γ * τ ≤ imexUpperPivot γ ν τ L_ξ n_ξ k := by
  have hr : 0 ≤ imexRatio ν τ L_ξ n_ξ :=
    mul_nonneg (mul_nonneg hτ hν) (inv_nonneg.mpr (pow_pos (stepXi_pos hLξ hn2) 2).le)
  have hd : 0 < 1 + γ * τ := by positivity
  have hn1 : ¬ n_ξ ≤ 1 := by omega
  intro k hk; induction k with
  | zero =>
    rw [imexUpperPivot, imexDiag, ite_eq_right hn1]; exact ⟨fun _ ↦ by linarith, by linarith⟩
  | succ m ih =>
    have hum := (ih (by omega)).1 hk
    have hum_pos : 0 < imexUpperPivot γ ν τ L_ξ n_ξ m := by linarith
    have hsup : -imexSuper ν τ L_ξ n_ξ m ≤ imexUpperPivot γ ν τ L_ξ n_ξ m ∧
        0 ≤ -imexSuper ν τ L_ξ n_ξ m := by
      rw [imexSuper, ite_eq_right hn1]; by_cases hm0 : m = 0
      · subst hm0; simp [imexUpperPivot, imexDiag, hn1]; constructor <;> linarith
      · simp [hm0]; constructor <;> linarith
    have hdiv : ∀ {M : ℝ}, -imexSub ν τ L_ξ n_ξ (m + 1) ≤ M → 0 ≤ M →
        (imexSub ν τ L_ξ n_ξ (m + 1) / imexUpperPivot γ ν τ L_ξ n_ξ m) *
          imexSuper ν τ L_ξ n_ξ m ≤ M := fun hM _ ↦ by
      have hneg : imexSub ν τ L_ξ n_ξ (m + 1) ≤ 0 := by
        rw [imexSub, ite_eq_right hn1]; split_ifs <;> linarith
      rw [div_mul_eq_mul_div, ← neg_mul_neg, div_le_iff₀ hum_pos]; nlinarith [hsup.1, hsup.2]
    rw [imexUpperPivot, imexDiag, ite_eq_right hn1]; refine ⟨fun hm2 ↦ ?_, ?_⟩
    · have hs : -imexSub ν τ L_ξ n_ξ (m + 1) ≤ imexRatio ν τ L_ξ n_ξ := by
        rw [imexSub, ite_eq_right hn1, ite_eq_right (by omega)]; linarith
      linarith [hdiv hs hr]
    · have hs : -imexSub ν τ L_ξ n_ξ (m + 1) ≤ 2 * imexRatio ν τ L_ξ n_ξ := by
        rw [imexSub, ite_eq_right hn1]; split_ifs <;> linarith
      linarith [hdiv hs (by linarith)]

private lemma imexUpperPivot_pos {γ ν τ L_ξ : ℝ} (hγ : 0 < γ) (hν : 0 ≤ ν) (hτ : 0 ≤ τ)
    (hLξ : 0 < L_ξ) {n_ξ k : ℕ} (hk : k < n_ξ) : 0 < imexUpperPivot γ ν τ L_ξ n_ξ k := by
  by_cases hn1 : n_ξ ≤ 1
  · have hk0 : k = 0 := by omega
    subst hk0; rw [imexUpperPivot, imexDiag, ite_eq_left hn1]; positivity
  · linarith [(imexUpperPivot_bound γ ν τ L_ξ hγ hν hτ hLξ (by omega) k hk).2,
      mul_nonneg hγ.le hτ]

/-- Unit lower bidiagonal Thomas factor `L` for `imexMatrix γ ν τ L_ξ n_ξ`. -/
noncomputable def imexLowerBidiag (γ ν τ L_ξ : ℝ) (n_ξ : ℕ) : Matrix (Fin n_ξ) (Fin n_ξ) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 else if j.1 + 1 = i.1 then
    imexSub ν τ L_ξ n_ξ i.1 / imexUpperPivot γ ν τ L_ξ n_ξ j.1 else 0

/-- Entry formula for `imexLowerBidiag`. -/
@[simp, grind =]
theorem imexLowerBidiag_apply (γ ν τ L_ξ : ℝ) (n_ξ : ℕ) (i j : Fin n_ξ) :
    imexLowerBidiag γ ν τ L_ξ n_ξ i j = if i = j then 1 else if j.1 + 1 = i.1 then
      imexSub ν τ L_ξ n_ξ i.1 / imexUpperPivot γ ν τ L_ξ n_ξ j.1 else 0 := rfl

/-- Upper bidiagonal Thomas factor `U` for `imexMatrix γ ν τ L_ξ n_ξ`. -/
noncomputable def imexUpperBidiag (γ ν τ L_ξ : ℝ) (n_ξ : ℕ) : Matrix (Fin n_ξ) (Fin n_ξ) ℝ :=
  Matrix.of fun i j ↦ if i = j then imexUpperPivot γ ν τ L_ξ n_ξ i.1
    else if i.1 + 1 = j.1 then imexSuper ν τ L_ξ n_ξ i.1 else 0

/-- Entry formula for `imexUpperBidiag`. -/
@[simp, grind =]
theorem imexUpperBidiag_apply (γ ν τ L_ξ : ℝ) (n_ξ : ℕ) (i j : Fin n_ξ) :
    imexUpperBidiag γ ν τ L_ξ n_ξ i j = if i = j then imexUpperPivot γ ν τ L_ξ n_ξ i.1
      else if i.1 + 1 = j.1 then imexSuper ν τ L_ξ n_ξ i.1 else 0 := rfl

/-- Strict positivity of every diagonal pivot of `imexUpperBidiag`. -/
theorem imexUpperBidiag_diag_pos {γ ν τ L_ξ : ℝ} (hγ : 0 < γ) (hν : 0 ≤ ν) (hτ : 0 ≤ τ)
    (hLξ : 0 < L_ξ) (n_ξ : ℕ) (i : Fin n_ξ) :
    0 < imexUpperBidiag γ ν τ L_ξ n_ξ i i := by
  rw [imexUpperBidiag_apply, ite_eq_left rfl]; exact imexUpperPivot_pos hγ hν hτ hLξ i.isLt

/-- Exact bidiagonal `LU` factorization `imexLowerBidiag * imexUpperBidiag = imexMatrix`. -/
theorem imexLowerBidiag_mul_imexUpperBidiag {γ ν τ L_ξ : ℝ} (hγ : 0 < γ) (hν : 0 ≤ ν)
    (hτ : 0 ≤ τ) (hLξ : 0 < L_ξ) (n_ξ : ℕ) :
    imexLowerBidiag γ ν τ L_ξ n_ξ * imexUpperBidiag γ ν τ L_ξ n_ξ = imexMatrix γ ν τ L_ξ n_ξ := by
  ext i j; by_cases hn1 : n_ξ ≤ 1
  · have hni : n_ξ = 1 := by have := i.isLt; omega
    subst hni; fin_cases i; fin_cases j
    simp [Matrix.mul_apply, imexUpperPivot, imexDiag, imexMatrix_apply]
  · rw [Matrix.mul_apply, imexMatrix_eq_tridiag γ ν τ L_ξ (by omega) i j]
    by_cases hi0 : i.1 = 0
    · rw [Finset.sum_eq_single i
        (fun k _ hki ↦ by simp [hki.symm, show ¬ k.1 + 1 = i.1 by omega])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)]
      simp only [imexLowerBidiag_apply, ↓reduceIte, one_mul, imexUpperBidiag_apply]
      by_cases hij : i = j
      · subst hij; simp [hi0, imexUpperPivot]
      · rw [ite_eq_right hij, ite_eq_right hij]
        by_cases hsup : i.1 + 1 = j.1
        · simp [hsup]
        · rw [ite_eq_right hsup, ite_eq_right hsup, ite_eq_right (by omega : ¬ j.1 + 1 = i.1)]
    · let m : Fin n_ξ := ⟨i.1 - 1, by omega⟩
      have hm_ne : m ≠ i := Fin.ne_of_val_ne (by dsimp [m]; omega)
      have hm_succ : m.1 + 1 = i.1 := by dsimp [m]; omega
      have hpt : ∀ k : Fin n_ξ, imexLowerBidiag γ ν τ L_ξ n_ξ i k *
          imexUpperBidiag γ ν τ L_ξ n_ξ k j =
          (if k = m then (imexSub ν τ L_ξ n_ξ i.1 / imexUpperPivot γ ν τ L_ξ n_ξ m.1) *
            imexUpperBidiag γ ν τ L_ξ n_ξ k j else 0) +
            (if k = i then imexUpperBidiag γ ν τ L_ξ n_ξ k j else 0) := fun k ↦ by
        by_cases hkm : k = m
        · subst hkm; simp [hm_ne.symm, hm_succ, hm_ne]
        · by_cases hki : k = i
          · subst hki; simp [hm_ne.symm]
          · have hk1 : ¬ k.1 + 1 = i.1 := fun h ↦ hkm (Fin.ext (by dsimp [m]; omega))
            simp [Ne.symm hki, hk1, hkm, hki]
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      by_cases hij : i = j
      · subst hij
        rw [imexUpperBidiag_apply, ite_eq_right hm_ne, ite_eq_left hm_succ, imexUpperBidiag_apply,
          ite_eq_left rfl, ite_eq_left rfl, show i.1 = m.1 + 1 from hm_succ.symm, imexUpperPivot]
        ring
      · by_cases hsup : i.1 + 1 = j.1
        · simp [Fin.ne_of_val_ne (by dsimp [m]; omega : m.1 ≠ j.1),
            show ¬ (m.1 + 1 = j.1) by dsimp [m]; omega, hij, hsup]
        · by_cases hjm : j = m
          · subst hjm; simp [hij, hsup, hm_succ,
              div_mul_cancel₀ _ (imexUpperPivot_pos hγ hν hτ hLξ m.isLt).ne']
          · simp [Ne.symm hjm,
              show ¬ (m.1 + 1 = j.1) from
                fun h ↦ hij (Fin.ext (by dsimp [m] at h; omega)),
              hij, hsup, show ¬ (j.1 + 1 = i.1) from fun h ↦ hjm (Fin.ext (by dsimp [m]; omega))]

/-- The unit lower bidiagonal Thomas factor `imexLowerBidiag` is invertible. -/
theorem imexLowerBidiag_isUnit (γ ν τ L_ξ : ℝ) (n_ξ : ℕ) :
    IsUnit (imexLowerBidiag γ ν τ L_ξ n_ξ) := by
  have hlow : (imexLowerBidiag γ ν τ L_ξ n_ξ).IsLowerTriangular := fun i j hij ↦ by
    have hlt : i.1 < j.1 := hij
    rw [imexLowerBidiag_apply, ite_eq_right (Fin.ne_of_val_ne (by omega)), ite_eq_right (by omega)]
  have hdet : (imexLowerBidiag γ ν τ L_ξ n_ξ).det = 1 := by
    rw [Matrix.det_of_isLowerTriangular _ hlow]; exact Finset.prod_eq_one fun i _ ↦ by simp
  rw [Matrix.isUnit_iff_isUnit_det, hdet]; exact isUnit_one

/-- Invertibility of `imexUpperBidiag` for `0 < γ`, `0 ≤ ν`, `0 ≤ τ`, `0 < L_ξ`. -/
theorem imexUpperBidiag_isUnit {γ ν τ L_ξ : ℝ} (hγ : 0 < γ) (hν : 0 ≤ ν) (hτ : 0 ≤ τ)
    (hLξ : 0 < L_ξ) (n_ξ : ℕ) : IsUnit (imexUpperBidiag γ ν τ L_ξ n_ξ) := by
  have hup : (imexUpperBidiag γ ν τ L_ξ n_ξ).IsUpperTriangular := fun i j hij ↦ by
    have hlt : j.1 < i.1 := hij
    rw [imexUpperBidiag_apply, ite_eq_right (Fin.ne_of_val_ne (by omega)), ite_eq_right (by omega)]
  have hdet_pos : 0 < (imexUpperBidiag γ ν τ L_ξ n_ξ).det := by
    rw [Matrix.det_of_isUpperTriangular hup]
    exact Finset.prod_pos fun i _ ↦ imexUpperBidiag_diag_pos hγ hν hτ hLξ n_ξ i
  rw [Matrix.isUnit_iff_isUnit_det]; exact hdet_pos.ne'.isUnit

/-- Invertibility of `imexMatrix` for `0 < γ`, `0 ≤ ν`, `0 ≤ τ`, `0 < L_ξ`. -/
theorem imexMatrix_isUnit {γ ν τ L_ξ : ℝ} (hγ : 0 < γ) (hν : 0 ≤ ν) (hτ : 0 ≤ τ)
    (hLξ : 0 < L_ξ) (n_ξ : ℕ) : IsUnit (imexMatrix γ ν τ L_ξ n_ξ) := by
  rw [← imexLowerBidiag_mul_imexUpperBidiag hγ hν hτ hLξ n_ξ]
  exact (imexLowerBidiag_isUnit γ ν τ L_ξ n_ξ).mul (imexUpperBidiag_isUnit hγ hν hτ hLξ n_ξ)

/-! ### 3. Equivalence of Matrix Pseudospectral IMEX and Kronecker-Vectorized IMEX -/

/-- Block-diagonal Kronecker Laplacian `(I_{n_x} ⊗ D_{ξξ})` on column-major vectors. -/
noncomputable def kroneckerDiffXiXi (L_ξ : ℝ) (n_ξ n_x : ℕ) :
    Matrix (Fin (n_x * n_ξ)) (Fin (n_x * n_ξ)) ℝ :=
  Matrix.reindex
    ((Equiv.prodComm (Fin n_x) (Fin n_ξ)).trans (colMajorFinEquiv n_ξ n_x))
    ((Equiv.prodComm (Fin n_x) (Fin n_ξ)).trans (colMajorFinEquiv n_ξ n_x))
    ((1 : Matrix (Fin n_x) (Fin n_x) ℝ) ⊗ₖ diffXiXi L_ξ n_ξ)

/-- Block-entry evaluation of `kroneckerDiffXiXi` at column-major indices. -/
@[simp, grind =]
theorem kroneckerDiffXiXi_apply (L_ξ : ℝ) (n_ξ n_x : ℕ) (i i' : Fin n_ξ) (j j' : Fin n_x) :
    kroneckerDiffXiXi L_ξ n_ξ n_x
      (colMajorFinEquiv n_ξ n_x (i, j)) (colMajorFinEquiv n_ξ n_x (i', j')) =
      (if j = j' then 1 else 0) * diffXiXi L_ξ n_ξ i i' := by
  simp [kroneckerDiffXiXi, Matrix.reindex_apply, Matrix.one_apply]

/-- Vectorized IMEX linear system matrix `(1 + γ τ) I_{n_x n_ξ} - (τ ν) (I_{n_x} ⊗ D_{ξξ})`. -/
noncomputable def kroneckerImexMatrix (γ ν τ L_ξ : ℝ) (n_ξ n_x : ℕ) :
    Matrix (Fin (n_x * n_ξ)) (Fin (n_x * n_ξ)) ℝ :=
  (1 + γ * τ) • (1 : Matrix (Fin (n_x * n_ξ)) (Fin (n_x * n_ξ)) ℝ) -
    (τ * ν) • kroneckerDiffXiXi L_ξ n_ξ n_x

private lemma colMajorFinEquiv_eq_iff {n_ξ n_x : ℕ} (i i' : Fin n_ξ) (j j' : Fin n_x) :
    (colMajorFinEquiv n_ξ n_x (i, j) = colMajorFinEquiv n_ξ n_x (i', j')) ↔ (i = i' ∧ j = j') :=
  ⟨fun h ↦ let hp := (colMajorFinEquiv n_ξ n_x).injective h; ⟨congrArg Prod.fst hp,
    congrArg Prod.snd hp⟩, by rintro ⟨rfl, rfl⟩; rfl⟩

/-- Block-entry evaluation of `kroneckerImexMatrix` at column-major indices. -/
@[simp, grind =]
theorem kroneckerImexMatrix_apply (γ ν τ L_ξ : ℝ) (n_ξ n_x : ℕ)
    (i i' : Fin n_ξ) (j j' : Fin n_x) :
    kroneckerImexMatrix γ ν τ L_ξ n_ξ n_x
      (colMajorFinEquiv n_ξ n_x (i, j)) (colMajorFinEquiv n_ξ n_x (i', j')) =
      (if j = j' then 1 else 0) * imexMatrix γ ν τ L_ξ n_ξ i i' := by
  simp only [kroneckerImexMatrix, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    kroneckerDiffXiXi_apply, imexMatrix_apply, diffXiXi_apply, smul_eq_mul,
    colMajorFinEquiv_eq_iff]
  by_cases hjj : j = j' <;> by_cases hii : i = i' <;> simp [hjj, hii] <;> split_ifs <;> ring

/-- Relation `kroneckerImexMatrix = I - τ • kroneckerLinOp`. -/
theorem kroneckerImexMatrix_eq_one_sub_smul_kroneckerLinOp (γ ν τ L_ξ : ℝ) (n_ξ n_x : ℕ) :
    kroneckerImexMatrix γ ν τ L_ξ n_ξ n_x =
      (1 : Matrix (Fin (n_x * n_ξ)) (Fin (n_x * n_ξ)) ℝ) - τ • kroneckerLinOp γ ν L_ξ n_ξ n_x := by
  ext k₁ k₂
  obtain ⟨⟨i, j⟩, rfl⟩ := (colMajorFinEquiv n_ξ n_x).surjective k₁
  obtain ⟨⟨i', j'⟩, rfl⟩ := (colMajorFinEquiv n_ξ n_x).surjective k₂
  simp only [kroneckerImexMatrix_apply, Matrix.sub_apply, Matrix.smul_apply, kroneckerLinOp_apply,
    Matrix.one_apply, imexMatrix_apply, Matrix.add_apply, diffXiXi_apply, smul_eq_mul,
    colMajorFinEquiv_eq_iff]
  by_cases hjj : j = j' <;> by_cases hii : i = i' <;> simp [hjj, hii] <;> split_ifs <;> ring

/-- Column-major intertwining `kroneckerImexMatrix *ᵥ vecCols V = vecCols (imexMatrix * V)`. -/
theorem kroneckerImexMatrix_mulVec_vecCols (γ ν τ L_ξ : ℝ) (n_ξ n_x : ℕ)
    (V : Matrix (Fin n_ξ) (Fin n_x) ℝ) :
    kroneckerImexMatrix γ ν τ L_ξ n_ξ n_x *ᵥ vecCols V =
      vecCols (imexMatrix γ ν τ L_ξ n_ξ * V) := by
  ext k; obtain ⟨⟨i, j⟩, rfl⟩ := (colMajorFinEquiv n_ξ n_x).surjective k
  rw [vecCols_apply, Matrix.mulVec, dotProduct, ← (colMajorFinEquiv n_ξ n_x).sum_comp]
  have hterm : ∀ p : Fin n_ξ × Fin n_x,
      kroneckerImexMatrix γ ν τ L_ξ n_ξ n_x (colMajorFinEquiv n_ξ n_x (i, j))
        (colMajorFinEquiv n_ξ n_x p) * vecCols V (colMajorFinEquiv n_ξ n_x p) =
        if p.2 = j then imexMatrix γ ν τ L_ξ n_ξ i p.1 * V p.1 j else 0 := fun ⟨i', j'⟩ ↦ by
    rw [kroneckerImexMatrix_apply, vecCols_apply]
    by_cases hjj : j' = j
    · subst hjj; simp
    · simp [hjj, Ne.symm hjj]
  simp_rw [hterm, Fintype.sum_prod_type, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Matrix.mul_apply]

/-- Invertibility of `kroneckerImexMatrix` under `0 < γ`, `0 ≤ ν`, `0 ≤ τ`, `0 < L_ξ`. -/
theorem kroneckerImexMatrix_isUnit {γ ν τ L_ξ : ℝ} (hγ : 0 < γ) (hν : 0 ≤ ν) (hτ : 0 ≤ τ)
    (hLξ : 0 < L_ξ) (n_ξ n_x : ℕ) : IsUnit (kroneckerImexMatrix γ ν τ L_ξ n_ξ n_x) := by
  have hAdet : IsUnit (imexMatrix γ ν τ L_ξ n_ξ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (imexMatrix_isUnit hγ hν hτ hLξ n_ξ)
  rw [← Matrix.mulVec_injective_iff_isUnit]; intro u₁ u₂ hu
  have h1 : vecCols (imexMatrix γ ν τ L_ξ n_ξ * unvecCols u₁) =
      vecCols (imexMatrix γ ν τ L_ξ n_ξ * unvecCols u₂) := by
    rw [← kroneckerImexMatrix_mulVec_vecCols, ← kroneckerImexMatrix_mulVec_vecCols,
      vecCols_unvecCols, vecCols_unvecCols, hu]
  have h3 := congrArg ((imexMatrix γ ν τ L_ξ n_ξ)⁻¹ * ·) (vecCols_injective h1)
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hAdet, Matrix.one_mul,
    Matrix.one_mul] at h3
  have h4 := congrArg vecCols h3; rwa [vecCols_unvecCols, vecCols_unvecCols] at h4

/-- Single time step of the matrix pseudospectral IMEX scheme (bidiagonal `LU` and DFT). -/
noncomputable def algSmartStep (γ ν τ : ℝ) (w δ_ε S : ℝ → ℝ) (ξ₀ L_x L_ξ : ℝ) (n_ξ n_x : ℕ)
    [NeZero n_x] (G V : Matrix (Fin n_ξ) (Fin n_x) ℝ) : Matrix (Fin n_ξ) (Fin n_x) ℝ :=
  (imexUpperBidiag γ ν τ L_ξ n_ξ)⁻¹ * ((imexLowerBidiag γ ν τ L_ξ n_ξ)⁻¹ *
    (V + τ • (dftFastQuadOp w δ_ε S ξ₀ L_x L_ξ n_ξ n_x V + G)))

/-- Definitional unfolding of `algSmartStep`. -/
theorem algSmartStep_def (γ ν τ : ℝ) (w δ_ε S : ℝ → ℝ) (ξ₀ L_x L_ξ : ℝ) (n_ξ n_x : ℕ)
    [NeZero n_x] (G V : Matrix (Fin n_ξ) (Fin n_x) ℝ) :
    algSmartStep γ ν τ w δ_ε S ξ₀ L_x L_ξ n_ξ n_x G V =
      (imexUpperBidiag γ ν τ L_ξ n_ξ)⁻¹ * ((imexLowerBidiag γ ν τ L_ξ n_ξ)⁻¹ *
        (V + τ • (dftFastQuadOp w δ_ε S ξ₀ L_x L_ξ n_ξ n_x V + G))) := rfl

/-- Single time step of the vectorized Kronecker IMEX scheme with `quadOp`. -/
noncomputable def algNaiveStep (γ ν τ : ℝ) (w δ_ε S : ℝ → ℝ) (ξ₀ L_x L_ξ : ℝ) (n_ξ n_x : ℕ)
    (G U : Fin (n_x * n_ξ) → ℝ) : Fin (n_x * n_ξ) → ℝ :=
  (kroneckerImexMatrix γ ν τ L_ξ n_ξ n_x)⁻¹ *ᵥ
    (U + τ • (vecCols (quadOp (axoDendriticKernel w δ_ε ξ₀) S L_x L_ξ n_ξ n_x (unvecCols U)) +
      G))

/-- Definitional unfolding of `algNaiveStep`. -/
theorem algNaiveStep_def (γ ν τ : ℝ) (w δ_ε S : ℝ → ℝ) (ξ₀ L_x L_ξ : ℝ) (n_ξ n_x : ℕ)
    (G U : Fin (n_x * n_ξ) → ℝ) :
    algNaiveStep γ ν τ w δ_ε S ξ₀ L_x L_ξ n_ξ n_x G U =
      (kroneckerImexMatrix γ ν τ L_ξ n_ξ n_x)⁻¹ *ᵥ
        (U + τ • (vecCols (quadOp (axoDendriticKernel w δ_ε ξ₀) S L_x L_ξ n_ξ n_x
          (unvecCols U)) + G)) := rfl

private lemma vecCols_smul {n_ξ n_x : ℕ} (c : ℝ) (M : Matrix (Fin n_ξ) (Fin n_x) ℝ) :
    vecCols (c • M) = c • vecCols M := rfl

private lemma imexMatrix_mul_algSmartStep (γ ν τ : ℝ) (w δ_ε S : ℝ → ℝ) (ξ₀ L_x L_ξ : ℝ)
    (n_ξ n_x : ℕ) [NeZero n_x] (hγ : 0 < γ) (hν : 0 ≤ ν) (hτ : 0 ≤ τ) (hLξ : 0 < L_ξ)
    (hper : ∀ u : ℝ, w (u + 2 * L_x) = w u) (heven : ∀ u : ℝ, w (-u) = w u)
    (G V : Matrix (Fin n_ξ) (Fin n_x) ℝ) :
    imexMatrix γ ν τ L_ξ n_ξ * algSmartStep γ ν τ w δ_ε S ξ₀ L_x L_ξ n_ξ n_x G V =
      V + τ • (quadOp (axoDendriticKernel w δ_ε ξ₀) S L_x L_ξ n_ξ n_x V + G) := by
  have hLdet : IsUnit (imexLowerBidiag γ ν τ L_ξ n_ξ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (imexLowerBidiag_isUnit γ ν τ L_ξ n_ξ)
  have hUdet : IsUnit (imexUpperBidiag γ ν τ L_ξ n_ξ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (imexUpperBidiag_isUnit hγ hν hτ hLξ n_ξ)
  rw [algSmartStep, ← imexLowerBidiag_mul_imexUpperBidiag hγ hν hτ hLξ n_ξ, Matrix.mul_assoc,
    ← Matrix.mul_assoc (imexUpperBidiag γ ν τ L_ξ n_ξ), Matrix.mul_nonsing_inv _ hUdet,
    Matrix.one_mul, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hLdet, Matrix.one_mul,
    quadOp_eq_dftFastQuadOp w δ_ε S ξ₀ L_x L_ξ n_ξ n_x hper heven V]

/-- Exact single-step equivalence between matrix and vectorized IMEX under `vecCols`. -/
theorem algSmartStep_eq_algNaiveStep (γ ν τ : ℝ) (w δ_ε S : ℝ → ℝ) (ξ₀ L_x L_ξ : ℝ)
    (n_ξ n_x : ℕ) [NeZero n_x] (hγ : 0 < γ) (hν : 0 ≤ ν) (hτ : 0 ≤ τ) (hLξ : 0 < L_ξ)
    (hper : ∀ u : ℝ, w (u + 2 * L_x) = w u) (heven : ∀ u : ℝ, w (-u) = w u)
    (G V : Matrix (Fin n_ξ) (Fin n_x) ℝ) :
    vecCols (algSmartStep γ ν τ w δ_ε S ξ₀ L_x L_ξ n_ξ n_x G V) =
      algNaiveStep γ ν τ w δ_ε S ξ₀ L_x L_ξ n_ξ n_x (vecCols G) (vecCols V) := by
  have hKdet : IsUnit (kroneckerImexMatrix γ ν τ L_ξ n_ξ n_x).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (kroneckerImexMatrix_isUnit hγ hν hτ hLξ n_ξ n_x)
  have hvec := congrArg vecCols
    (imexMatrix_mul_algSmartStep γ ν τ w δ_ε S ξ₀ L_x L_ξ n_ξ n_x hγ hν hτ hLξ hper heven G V)
  rw [← kroneckerImexMatrix_mulVec_vecCols, vecCols_add, vecCols_smul, vecCols_add] at hvec
  have hinv := congrArg ((kroneckerImexMatrix γ ν τ L_ξ n_ξ n_x)⁻¹ *ᵥ ·) hvec
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hKdet, Matrix.one_mulVec] at hinv
  rw [hinv, algNaiveStep, unvecCols_vecCols]

/-- Sequence of iterates produced by `algSmartStep` starting from `V₀`. -/
noncomputable def algSmartSeq (γ ν τ : ℝ) (w δ_ε S : ℝ → ℝ) (ξ₀ L_x L_ξ : ℝ) (n_ξ n_x : ℕ)
    [NeZero n_x] (G : ℕ → Matrix (Fin n_ξ) (Fin n_x) ℝ) (V₀ : Matrix (Fin n_ξ) (Fin n_x) ℝ) :
    ℕ → Matrix (Fin n_ξ) (Fin n_x) ℝ
  | 0 => V₀
  | n + 1 => algSmartStep γ ν τ w δ_ε S ξ₀ L_x L_ξ n_ξ n_x (G n)
      (algSmartSeq γ ν τ w δ_ε S ξ₀ L_x L_ξ n_ξ n_x G V₀ n)

/-- Sequence of iterates produced by `algNaiveStep` starting from `U₀`. -/
noncomputable def algNaiveSeq (γ ν τ : ℝ) (w δ_ε S : ℝ → ℝ) (ξ₀ L_x L_ξ : ℝ) (n_ξ n_x : ℕ)
    (G : ℕ → Fin (n_x * n_ξ) → ℝ) (U₀ : Fin (n_x * n_ξ) → ℝ) : ℕ → Fin (n_x * n_ξ) → ℝ
  | 0 => U₀
  | n + 1 => algNaiveStep γ ν τ w δ_ε S ξ₀ L_x L_ξ n_ξ n_x (G n)
      (algNaiveSeq γ ν τ w δ_ε S ξ₀ L_x L_ξ n_ξ n_x G U₀ n)

/-- Exact trajectory equivalence between `algSmartSeq` and `algNaiveSeq` for all steps. -/
theorem algSmartSeq_eq_algNaiveSeq (γ ν τ : ℝ) (w δ_ε S : ℝ → ℝ) (ξ₀ L_x L_ξ : ℝ)
    (n_ξ n_x : ℕ) [NeZero n_x] (hγ : 0 < γ) (hν : 0 ≤ ν) (hτ : 0 ≤ τ) (hLξ : 0 < L_ξ)
    (hper : ∀ u : ℝ, w (u + 2 * L_x) = w u) (heven : ∀ u : ℝ, w (-u) = w u)
    (G : ℕ → Matrix (Fin n_ξ) (Fin n_x) ℝ) (V₀ : Matrix (Fin n_ξ) (Fin n_x) ℝ) (n : ℕ) :
    vecCols (algSmartSeq γ ν τ w δ_ε S ξ₀ L_x L_ξ n_ξ n_x G V₀ n) =
      algNaiveSeq γ ν τ w δ_ε S ξ₀ L_x L_ξ n_ξ n_x (fun k ↦ vecCols (G k)) (vecCols V₀) n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    change vecCols (algSmartStep _ _ _ _ _ _ _ _ _ _ _ (G m) _) =
      algNaiveStep _ _ _ _ _ _ _ _ _ _ _ (vecCols (G m)) _
    rw [algSmartStep_eq_algNaiveStep γ ν τ w δ_ε S ξ₀ L_x L_ξ n_ξ n_x hγ hν hτ hLξ hper heven, ih]

/-- The trajectory `algSmartSeq` satisfies `IsIMEXSequence`. -/
theorem algSmartSeq_isIMEXSequence (γ ν τ : ℝ) (w δ_ε S : ℝ → ℝ) (ξ₀ L_x L_ξ : ℝ)
    (n_ξ n_x : ℕ) [NeZero n_x] (hγ : 0 < γ) (hν : 0 ≤ ν) (hτ : 0 ≤ τ) (hLξ : 0 < L_ξ)
    (hper : ∀ u : ℝ, w (u + 2 * L_x) = w u) (heven : ∀ u : ℝ, w (-u) = w u)
    (G : ℕ → Matrix (Fin n_ξ) (Fin n_x) ℝ) (V₀ : Matrix (Fin n_ξ) (Fin n_x) ℝ) :
    IsIMEXSequence γ ν τ L_x L_ξ n_ξ n_x (axoDendriticKernel w δ_ε ξ₀) S G V₀
      (algSmartSeq γ ν τ w δ_ε S ξ₀ L_x L_ξ n_ξ n_x G V₀) := by
  rw [isIMEXSequence_iff]; refine ⟨rfl, fun n ↦ ?_⟩
  change imexMatrix γ ν τ L_ξ n_ξ *
    algSmartStep γ ν τ w δ_ε S ξ₀ L_x L_ξ n_ξ n_x (G n) _ = _
  rw [imexMatrix_mul_algSmartStep γ ν τ w δ_ε S ξ₀ L_x L_ξ n_ξ n_x hγ hν hτ hLξ hper heven,
    smul_add, add_assoc]

/-! ### 4. Flop and Memory Complexity and 2D Scaling -/

/-- Initialization flop count for the matrix pseudospectral IMEX scheme. -/
noncomputable def algSmartInitFlops (n_ξ n_x : ℕ) : ℝ :=
  ((n_ξ : ℝ) + n_x) + 2 * n_x + 2 * n_ξ + n_ξ + (2 * n_ξ - 1)

/-- Simplified initialization flop count `6 n_ξ + 3 n_x - 1` for matrix IMEX. -/
theorem algSmartInitFlops_eq (n_ξ n_x : ℕ) :
    algSmartInitFlops n_ξ n_x = 6 * (n_ξ : ℝ) + 3 * n_x - 1 := by rw [algSmartInitFlops]; ring

/-- Initialization flop count for the vectorized Kronecker IMEX scheme. -/
noncomputable def algNaiveInitFlops (n_ξ n_x : ℕ) : ℝ :=
  ((n_ξ : ℝ) + n_x) + n_x + 2 * n_ξ + (n_ξ + n_x) + (2 * n_ξ * n_x - 1)

/-- Simplified initialization flop count `2 n_ξ n_x + 4 n_ξ + 3 n_x - 1` for vectorized IMEX. -/
theorem algNaiveInitFlops_eq (n_ξ n_x : ℕ) :
    algNaiveInitFlops n_ξ n_x = 2 * (n_ξ : ℝ) * n_x + 4 * n_ξ + 3 * n_x - 1 := by
  rw [algNaiveInitFlops]; ring

/-- Per-step flop count for matrix pseudospectral IMEX with FFT constant `c_fft`. -/
noncomputable def algSmartStepFlops (c_fft : ℝ) (n_ξ n_x : ℕ) : ℝ :=
  (n_ξ : ℝ) * n_x + (n_ξ : ℝ) * n_x +
    (3 * n_ξ * n_x + c_fft * (n_x * Real.log n_x) + n_ξ - n_x) +
    (n_ξ * n_x + c_fft * (n_x * Real.log n_x) + 2 * n_x) + (5 * n_ξ * n_x - 4 * n_x)

/-- Simplified per-step flop count for matrix pseudospectral IMEX. -/
theorem algSmartStepFlops_eq (c_fft : ℝ) (n_ξ n_x : ℕ) :
    algSmartStepFlops c_fft n_ξ n_x =
      2 * c_fft * ((n_x : ℝ) * Real.log n_x) + 11 * n_ξ * n_x + n_ξ - 3 * n_x := by
  rw [algSmartStepFlops]; ring

/-- Per-step flop count for vectorized Kronecker IMEX. -/
noncomputable def algNaiveStepFlops (n_ξ n_x : ℕ) : ℝ :=
  (n_ξ : ℝ) * n_x + (n_ξ : ℝ) * n_x +
    (2 * (n_ξ : ℝ) ^ 2 * (n_x : ℝ) ^ 2 - (n_ξ : ℝ) ^ 2 * n_x) + (5 * n_ξ * n_x - 4)

/-- Simplified per-step flop count `2 n_ξ^2 n_x^2 - n_ξ^2 n_x + 7 n_ξ n_x - 4`. -/
theorem algNaiveStepFlops_eq (n_ξ n_x : ℕ) :
    algNaiveStepFlops n_ξ n_x =
      2 * (n_ξ : ℝ) ^ 2 * (n_x : ℝ) ^ 2 - (n_ξ : ℝ) ^ 2 * n_x + 7 * n_ξ * n_x - 4 := by
  rw [algNaiveStepFlops]; ring

/-- Floating-point storage `4 n_x n_ξ + 7 n_ξ + 3 n_x` for matrix IMEX. -/
def algSmartMemory (n_ξ n_x : ℕ) : ℕ := 4 * n_x * n_ξ + 7 * n_ξ + 3 * n_x

/-- Reported total floating-point storage `7 n_x n_ξ + 2 n_ξ + 2 n_x` for vectorized IMEX. -/
def algNaiveMemory (n_ξ n_x : ℕ) : ℕ := 7 * n_x * n_ξ + 2 * n_ξ + 2 * n_x

/-- Itemized array-count sum `7 n_x n_ξ + 4 n_ξ + 3 n_x` for vectorized IMEX. -/
def algNaiveMemoryRowSum (n_ξ n_x : ℕ) : ℕ := 7 * n_x * n_ξ + 4 * n_ξ + 3 * n_x

/-- Reported total `algNaiveMemory` is strictly smaller than `algNaiveMemoryRowSum`. -/
theorem algNaiveMemory_lt_algNaiveMemoryRowSum {n_ξ n_x : ℕ} (h : 1 ≤ n_ξ ∨ 1 ≤ n_x) :
    algNaiveMemory n_ξ n_x < algNaiveMemoryRowSum n_ξ n_x := by
  rw [algNaiveMemory, algNaiveMemoryRowSum]; omega

/-- Initialization flops comparison `algSmartInitFlops ≤ algNaiveInitFlops` for `1 ≤ n_x`. -/
theorem algSmartInitFlops_le_algNaiveInitFlops {n_ξ n_x : ℕ} (hnx : 1 ≤ n_x) :
    algSmartInitFlops n_ξ n_x ≤ algNaiveInitFlops n_ξ n_x := by
  rw [algSmartInitFlops_eq, algNaiveInitFlops_eq]
  have h1 : (1 : ℝ) ≤ n_x := by exact_mod_cast hnx
  have h2 : (0 : ℝ) ≤ n_ξ := Nat.cast_nonneg n_ξ; nlinarith

/-- Strict initialization flops advantage for `1 ≤ n_ξ` and `2 ≤ n_x`. -/
theorem algSmartInitFlops_lt_algNaiveInitFlops {n_ξ n_x : ℕ} (hnξ : 1 ≤ n_ξ) (hnx : 2 ≤ n_x) :
    algSmartInitFlops n_ξ n_x < algNaiveInitFlops n_ξ n_x := by
  rw [algSmartInitFlops_eq, algNaiveInitFlops_eq]
  have h1 : (1 : ℝ) ≤ n_ξ := (by exact_mod_cast hnξ)
  have h2 : (2 : ℝ) ≤ n_x := (by exact_mod_cast hnx)
  nlinarith

/-- Per-step flops comparison when `c_fft ≤ 1` for `2 ≤ n_ξ` and `2 ≤ n_x`. -/
theorem algSmartStepFlops_lt_algNaiveStepFlops_of_le_one {c_fft : ℝ} (hc_le : c_fft ≤ 1)
    {n_ξ n_x : ℕ} (hnξ : 2 ≤ n_ξ) (hnx : 2 ≤ n_x) :
    algSmartStepFlops c_fft n_ξ n_x < algNaiveStepFlops n_ξ n_x := by
  rw [algSmartStepFlops_eq, algNaiveStepFlops_eq]
  have hx : (2 : ℝ) ≤ n_x := by exact_mod_cast hnx
  have hξ : (2 : ℝ) ≤ n_ξ := by exact_mod_cast hnξ
  have hlog : Real.log (n_x : ℝ) ≤ (n_x : ℝ) - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg n_x))
    (by norm_num : (0 : ℝ) ≤ 2)
  have hmul := mul_le_mul_of_nonneg_right hc_le
    (mul_nonneg (Nat.cast_nonneg n_x) (Real.log_nonneg (show (1 : ℝ) ≤ n_x by linarith)))
  have ha : 0 ≤ (n_ξ : ℝ) - 2 := by linarith
  have hb : 0 ≤ (n_x : ℝ) - 2 := by linarith
  have hpos : 0 < (2 * (n_ξ : ℝ) ^ 2 * (n_x : ℝ) ^ 2 - (n_ξ : ℝ) ^ 2 * n_x + 7 * n_ξ * n_x - 4) -
      (2 * (n_x : ℝ) * ((n_x : ℝ) - 1) + 11 * n_ξ * n_x + n_ξ - 3 * n_x) := by
    rw [show (2 * (n_ξ : ℝ) ^ 2 * (n_x : ℝ) ^ 2 - (n_ξ : ℝ) ^ 2 * n_x + 7 * n_ξ * n_x - 4) -
        (2 * (n_x : ℝ) * ((n_x : ℝ) - 1) + 11 * n_ξ * n_x + n_ξ - 3 * n_x) =
        4 + 2 * ((n_ξ : ℝ) - 2) ^ 2 * ((n_x : ℝ) - 2) ^ 2 +
          8 * ((n_ξ : ℝ) - 2) * ((n_x : ℝ) - 2) ^ 2 + 7 * ((n_ξ : ℝ) - 2) ^ 2 * ((n_x : ℝ) - 2) +
          24 * ((n_ξ : ℝ) - 2) * ((n_x : ℝ) - 2) + 6 * ((n_x : ℝ) - 2) ^ 2 +
          17 * ((n_x : ℝ) - 2) + 6 * ((n_ξ : ℝ) - 2) ^ 2 + 15 * ((n_ξ : ℝ) - 2) by ring]
    positivity
  linarith

/-- Asymptotic per-step dominance for any FFT constant `c_fft > 0`. -/
theorem algSmartStepFlops_lt_algNaiveStepFlops_eventually {c_fft : ℝ} (hc : 0 < c_fft)
    {n_ξ : ℕ} (hnξ : 2 ≤ n_ξ) : ∃ N₀ : ℕ, ∀ n_x : ℕ, N₀ ≤ n_x →
      algSmartStepFlops c_fft n_ξ n_x < algNaiveStepFlops n_ξ n_x := by
  refine ⟨Nat.ceil (c_fft ^ 2) + 4, fun n_x hnx ↦ ?_⟩
  rw [algSmartStepFlops_eq, algNaiveStepFlops_eq]
  have hx4 : (4 : ℝ) ≤ n_x := by exact_mod_cast (by omega : 4 ≤ n_x)
  have hξ2 : (2 : ℝ) ≤ n_ξ := by exact_mod_cast hnξ
  let s : ℝ := Real.sqrt n_x
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs_sq : s ^ 2 = (n_x : ℝ) := Real.sq_sqrt (by linarith)
  have hcs : c_fft ≤ s := Real.le_sqrt_of_sq_le
    ((Nat.le_ceil (c_fft ^ 2)).trans (by exact_mod_cast (by omega : Nat.ceil _ ≤ n_x)))
  have hlog : Real.log (n_x : ℝ) ≤ 2 * s := by
    have h1 := Real.log_le_sub_one_of_pos hs_pos
    have h2 : Real.log (n_x : ℝ) = 2 * Real.log s := by rw [← hs_sq, Real.log_pow]; ring
    linarith
  have hn_sq : (4 : ℝ) ≤ (n_ξ : ℝ) ^ 2 := by nlinarith
  have h1 := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ 2 * c_fft * (n_x : ℝ))
  have h2 := mul_le_mul_of_nonneg_left hcs (by positivity : (0 : ℝ) ≤ 4 * (n_x : ℝ) * s)
  have h3 : 4 * (n_x : ℝ) * s ^ 2 ≤ (n_ξ : ℝ) ^ 2 * (n_x : ℝ) ^ 2 := by
    calc 4 * (n_x : ℝ) * s ^ 2 = 4 * (n_x : ℝ) ^ 2 := by rw [hs_sq]; ring
      _ ≤ (n_ξ : ℝ) ^ 2 * (n_x : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hn_sq (sq_nonneg _)
  have ha : 0 ≤ (n_ξ : ℝ) - 2 := by linarith
  have hb : 0 ≤ (n_x : ℝ) - 4 := by linarith
  have hpos : 0 < (n_ξ : ℝ) ^ 2 * (n_x : ℝ) ^ 2 - (n_ξ : ℝ) ^ 2 * n_x -
      4 * n_ξ * n_x - n_ξ + 3 * n_x - 4 := by
    rw [show (n_ξ : ℝ) ^ 2 * (n_x : ℝ) ^ 2 - (n_ξ : ℝ) ^ 2 * n_x -
        4 * n_ξ * n_x - n_ξ + 3 * n_x - 4 =
        22 + ((n_ξ : ℝ) - 2) ^ 2 * ((n_x : ℝ) - 4) ^ 2 +
          4 * ((n_ξ : ℝ) - 2) * ((n_x : ℝ) - 4) ^ 2 + 7 * ((n_ξ : ℝ) - 2) ^ 2 * ((n_x : ℝ) - 4) +
          24 * ((n_ξ : ℝ) - 2) * ((n_x : ℝ) - 4) + 4 * ((n_x : ℝ) - 4) ^ 2 +
          23 * ((n_x : ℝ) - 4) + 12 * ((n_ξ : ℝ) - 2) ^ 2 + 31 * ((n_ξ : ℝ) - 2) by ring]
    positivity
  linarith

/-- Memory comparison against `algNaiveMemory` for `2 ≤ n_ξ` and `2 ≤ n_x`. -/
theorem algSmartMemory_le_algNaiveMemory {n_ξ n_x : ℕ} (hnξ : 2 ≤ n_ξ) (hnx : 2 ≤ n_x) :
    algSmartMemory n_ξ n_x ≤ algNaiveMemory n_ξ n_x := by
  rw [algSmartMemory, algNaiveMemory]; nlinarith

/-- Strict memory advantage against `algNaiveMemory` for `2 ≤ n_ξ` and `3 ≤ n_x`. -/
theorem algSmartMemory_lt_algNaiveMemory {n_ξ n_x : ℕ} (hnξ : 2 ≤ n_ξ) (hnx : 3 ≤ n_x) :
    algSmartMemory n_ξ n_x < algNaiveMemory n_ξ n_x := by
  rw [algSmartMemory, algNaiveMemory]; nlinarith

/-- Memory comparison against `algNaiveMemoryRowSum` for `1 ≤ n_x`. -/
theorem algSmartMemory_le_algNaiveMemoryRowSum {n_ξ n_x : ℕ} (hnx : 1 ≤ n_x) :
    algSmartMemory n_ξ n_x ≤ algNaiveMemoryRowSum n_ξ n_x := by
  rw [algSmartMemory, algNaiveMemoryRowSum]; nlinarith

/-- 2D somatic grid (`n_x = N^2`) initialization flops for matrix IMEX. -/
noncomputable def algSmartInitFlops2D (n_ξ N : ℕ) : ℝ := algSmartInitFlops n_ξ (N ^ 2)

/-- 2D somatic grid (`n_x = N^2`) initialization flops for vectorized IMEX. -/
noncomputable def algNaiveInitFlops2D (n_ξ N : ℕ) : ℝ := algNaiveInitFlops n_ξ (N ^ 2)

/-- 2D somatic grid (`n_x = N^2`) per-step flops for matrix IMEX. -/
noncomputable def algSmartStepFlops2D (c_fft : ℝ) (n_ξ N : ℕ) : ℝ :=
  algSmartStepFlops c_fft n_ξ (N ^ 2)

/-- 2D somatic grid (`n_x = N^2`) per-step flops for vectorized IMEX. -/
noncomputable def algNaiveStepFlops2D (n_ξ N : ℕ) : ℝ := algNaiveStepFlops n_ξ (N ^ 2)

/-- 2D somatic grid (`n_x = N^2`) memory storage for matrix IMEX. -/
def algSmartMemory2D (n_ξ N : ℕ) : ℕ := algSmartMemory n_ξ (N ^ 2)

/-- 2D somatic grid (`n_x = N^2`) memory storage for vectorized IMEX. -/
def algNaiveMemory2D (n_ξ N : ℕ) : ℕ := algNaiveMemory n_ξ (N ^ 2)

/-- Simplified 2D initialization flop formula for matrix IMEX. -/
theorem algSmartInitFlops2D_eq (n_ξ N : ℕ) :
    algSmartInitFlops2D n_ξ N = 6 * (n_ξ : ℝ) + 3 * (N : ℝ) ^ 2 - 1 := by
  rw [algSmartInitFlops2D, algSmartInitFlops_eq]; push_cast; ring

/-- Simplified 2D initialization flop formula for vectorized IMEX. -/
theorem algNaiveInitFlops2D_eq (n_ξ N : ℕ) :
    algNaiveInitFlops2D n_ξ N = 2 * (n_ξ : ℝ) * (N : ℝ) ^ 2 + 4 * n_ξ + 3 * (N : ℝ) ^ 2 - 1 := by
  rw [algNaiveInitFlops2D, algNaiveInitFlops_eq]; push_cast; ring

/-- Simplified 2D per-step flop formula for matrix IMEX. -/
theorem algSmartStepFlops2D_eq (c_fft : ℝ) (n_ξ N : ℕ) : algSmartStepFlops2D c_fft n_ξ N =
    4 * c_fft * ((N : ℝ) ^ 2 * Real.log N) + 11 * n_ξ * (N : ℝ) ^ 2 + n_ξ - 3 * (N : ℝ) ^ 2 := by
  rw [algSmartStepFlops2D, algSmartStepFlops_eq]; push_cast; rw [Real.log_pow]; ring

/-- Simplified 2D per-step quartic flop formula `O(n_ξ^2 N^4)` for vectorized IMEX. -/
theorem algNaiveStepFlops2D_eq (n_ξ N : ℕ) : algNaiveStepFlops2D n_ξ N =
    2 * (n_ξ : ℝ) ^ 2 * (N : ℝ) ^ 4 - (n_ξ : ℝ) ^ 2 * (N : ℝ) ^ 2 +
      7 * n_ξ * (N : ℝ) ^ 2 - 4 := by
  rw [algNaiveStepFlops2D, algNaiveStepFlops_eq]; push_cast; ring

/-- Strict 2D initialization flop advantage for `1 ≤ n_ξ` and `2 ≤ N`. -/
theorem algSmartInitFlops2D_lt_algNaiveInitFlops2D {n_ξ N : ℕ} (hnξ : 1 ≤ n_ξ) (hN : 2 ≤ N) :
    algSmartInitFlops2D n_ξ N < algNaiveInitFlops2D n_ξ N :=
  algSmartInitFlops_lt_algNaiveInitFlops hnξ (by nlinarith)

/-- Strict 2D per-step flop advantage for `c_fft ≤ 1`, `2 ≤ n_ξ`, and `2 ≤ N`. -/
theorem algSmartStepFlops2D_lt_algNaiveStepFlops2D_of_le_one {c_fft : ℝ} (hc_le : c_fft ≤ 1)
    {n_ξ N : ℕ} (hnξ : 2 ≤ n_ξ) (hN : 2 ≤ N) :
    algSmartStepFlops2D c_fft n_ξ N < algNaiveStepFlops2D n_ξ N :=
  algSmartStepFlops_lt_algNaiveStepFlops_of_le_one hc_le hnξ (by nlinarith)

/-- Strict 2D memory advantage for `2 ≤ n_ξ` and `2 ≤ N`. -/
theorem algSmartMemory2D_lt_algNaiveMemory2D {n_ξ N : ℕ} (hnξ : 2 ≤ n_ξ) (hN : 2 ≤ N) :
    algSmartMemory2D n_ξ N < algNaiveMemory2D n_ξ N :=
  algSmartMemory_lt_algNaiveMemory hnξ (by nlinarith)

/-! ### 5. Compactly Supported Synaptic Profile Localization -/

/-- Compactly supported truncated Gaussian profile `κ exp(-ξ^2 / ε^2) 1_{(-ε, ε)}(ξ)`. -/
noncomputable def compactGaussianDelta (κ ε ξ : ℝ) : ℝ :=
  if -ε < ξ ∧ ξ < ε then κ * Real.exp (-(ξ ^ 2 / ε ^ 2)) else 0

/-- Definitional unfolding of `compactGaussianDelta`. -/
theorem compactGaussianDelta_def (κ ε ξ : ℝ) : compactGaussianDelta κ ε ξ =
    if -ε < ξ ∧ ξ < ε then κ * Real.exp (-(ξ ^ 2 / ε ^ 2)) else 0 := rfl

/-- Evaluation of `compactGaussianDelta` inside `(-ε, ε)`. -/
@[simp]
theorem compactGaussianDelta_of_mem {κ ε ξ : ℝ} (h : ξ ∈ Set.Ioo (-ε) ε) :
    compactGaussianDelta κ ε ξ = κ * Real.exp (-(ξ ^ 2 / ε ^ 2)) :=
  ite_eq_left (α := ℝ) h

/-- Vanishing of `compactGaussianDelta` outside `(-ε, ε)`. -/
@[simp]
theorem compactGaussianDelta_of_notMem {κ ε ξ : ℝ} (h : ξ ∉ Set.Ioo (-ε) ε) :
    compactGaussianDelta κ ε ξ = 0 :=
  ite_eq_right (α := ℝ) h

/-- Active contact-point dendritic index set `𝕀 = {i ∈ Fin n_ξ | ξ_i - ξ₀ ∈ (-ε, ε)}`. -/
noncomputable def activeIdxSet (ε ξ₀ L_ξ : ℝ) (n_ξ : ℕ) : Finset (Fin n_ξ) :=
  Finset.univ.filter fun i ↦ -ε < gridXi L_ξ n_ξ i - ξ₀ ∧ gridXi L_ξ n_ξ i - ξ₀ < ε

/-- Membership characterization for `activeIdxSet`. -/
@[simp, grind =]
theorem mem_activeIdxSet_iff {ε ξ₀ L_ξ : ℝ} {n_ξ : ℕ} {i : Fin n_ξ} :
    i ∈ activeIdxSet ε ξ₀ L_ξ n_ξ ↔ gridXi L_ξ n_ξ i - ξ₀ ∈ Set.Ioo (-ε) ε := by
  simp [activeIdxSet, Set.mem_Ioo]

/-- Active somatic-source dendritic index set `𝕀' = {i' ∈ Fin n_ξ | ξ_{i'} ∈ (-ε, ε)}`. -/
noncomputable def activeIdxSet' (ε L_ξ : ℝ) (n_ξ : ℕ) : Finset (Fin n_ξ) :=
  Finset.univ.filter fun i' ↦ -ε < gridXi L_ξ n_ξ i' ∧ gridXi L_ξ n_ξ i' < ε

/-- Membership characterization for `activeIdxSet'`. -/
@[simp, grind =]
theorem mem_activeIdxSet'_iff {ε L_ξ : ℝ} {n_ξ : ℕ} {i' : Fin n_ξ} :
    i' ∈ activeIdxSet' ε L_ξ n_ξ ↔ gridXi L_ξ n_ξ i' ∈ Set.Ioo (-ε) ε := by
  simp [activeIdxSet', Set.mem_Ioo]

/-- Inactive dendritic rows `i ∉ 𝕀` of `quadOp` vanish identically under `compactGaussianDelta`. -/
theorem quadOp_compactDelta_eq_zero_of_notMem (w S : ℝ → ℝ) (κ ε ξ₀ L_x L_ξ : ℝ)
    (n_ξ n_x : ℕ) (V : Matrix (Fin n_ξ) (Fin n_x) ℝ) {i : Fin n_ξ}
    (hi : i ∉ activeIdxSet ε ξ₀ L_ξ n_ξ) (j : Fin n_x) :
    quadOp (axoDendriticKernel w (compactGaussianDelta κ ε) ξ₀) S L_x L_ξ n_ξ n_x V i j = 0 := by
  simp [quadOp_apply, axoDendriticKernel_apply,
    compactGaussianDelta_of_notMem (mt mem_activeIdxSet_iff.mpr hi)]

/-- Active-index reduction of `quadOp` for `compactGaussianDelta` on `(i, j) ∈ 𝕀 × Fin n_x`. -/
theorem quadOp_compactDelta_eq_active_sum (w S : ℝ → ℝ) (κ ε ξ₀ L_x L_ξ : ℝ)
    (n_ξ n_x : ℕ) [NeZero n_x] (hper : ∀ u : ℝ, w (u + 2 * L_x) = w u)
    (heven : ∀ u : ℝ, w (-u) = w u) (V : Matrix (Fin n_ξ) (Fin n_x) ℝ)
    {i : Fin n_ξ} (hi : i ∈ activeIdxSet ε ξ₀ L_ξ n_ξ) (j : Fin n_x) :
    quadOp (axoDendriticKernel w (compactGaussianDelta κ ε) ξ₀) S L_x L_ξ n_ξ n_x V i j =
      κ * Real.exp (-((gridXi L_ξ n_ξ i - ξ₀) ^ 2 / ε ^ 2)) *
        ∑ j' : Fin n_x, circulantKernelVec w L_x n_x ((j.1 : ZMod n_x) - (j'.1 : ZMod n_x)) *
          weightX L_x n_x j' * ∑ i' ∈ activeIdxSet' ε L_ξ n_ξ,
            κ * Real.exp (-(gridXi L_ξ n_ξ i' ^ 2 / ε ^ 2)) *
              weightXi L_ξ n_ξ i' * S (V i' j') := by
  rw [quadOp_eq_product_circulant w (compactGaussianDelta κ ε) S ξ₀ L_x L_ξ n_ξ n_x hper heven,
    compactGaussianDelta_of_mem (mem_activeIdxSet_iff.mp hi)]
  congr 1; refine Finset.sum_congr rfl fun j' _ ↦ ?_; congr 1
  calc ∑ i' : Fin n_ξ, compactGaussianDelta κ ε (gridXi L_ξ n_ξ i') *
          weightXi L_ξ n_ξ i' * S (V i' j')
      = ∑ i' ∈ activeIdxSet' ε L_ξ n_ξ, compactGaussianDelta κ ε (gridXi L_ξ n_ξ i') *
          weightXi L_ξ n_ξ i' * S (V i' j') := (Finset.sum_subset (Finset.subset_univ _)
          fun i' _ hi' ↦ by rw [compactGaussianDelta_of_notMem (by simpa using hi'), zero_mul,
            zero_mul]).symm
    _ = ∑ i' ∈ activeIdxSet' ε L_ξ n_ξ, κ * Real.exp (-(gridXi L_ξ n_ξ i' ^ 2 / ε ^ 2)) *
          weightXi L_ξ n_ξ i' * S (V i' j') := Finset.sum_congr rfl fun i' hi' ↦ by
            rw [compactGaussianDelta_of_mem (mem_activeIdxSet'_iff.mp hi')]

/-- Linear non-FFT operation count `(2 |𝕀| + |𝕀'|) * n_x` for compact-support quadrature. -/
def compactDeltaLinearFlops {n_ξ : ℕ} (n_x : ℕ) (𝕀 𝕀' : Finset (Fin n_ξ)) : ℕ :=
  (2 * 𝕀.card + 𝕀'.card) * n_x

/-- Total operation count `(2 |𝕀| + |𝕀'|) n_x + 2 c_fft n_x log n_x` for compact-support
pseudospectral quadrature. -/
noncomputable def compactDeltaQuadFlops (c_fft : ℝ) {n_ξ : ℕ} (n_x : ℕ)
    (𝕀 𝕀' : Finset (Fin n_ξ)) : ℝ :=
  ((2 * 𝕀.card + 𝕀'.card) * n_x : ℝ) + 2 * c_fft * ((n_x : ℝ) * Real.log n_x)

/-- Upper bound `(2 |𝕀| + |𝕀'|) * n_x ≤ 3 * n_ξ * n_x`. -/
theorem compactDeltaLinearFlops_le {n_ξ : ℕ} (n_x : ℕ) (𝕀 𝕀' : Finset (Fin n_ξ)) :
    compactDeltaLinearFlops n_x 𝕀 𝕀' ≤ 3 * n_ξ * n_x := by
  have h1 : 𝕀.card ≤ n_ξ := (Finset.card_le_univ 𝕀).trans_eq (Fintype.card_fin n_ξ)
  have h2 : 𝕀'.card ≤ n_ξ := (Finset.card_le_univ 𝕀').trans_eq (Fintype.card_fin n_ξ)
  rw [compactDeltaLinearFlops]; nlinarith

/-- Compact-support quadrature flops never exceed full-grid matrix IMEX per-step flops. -/
theorem compactDeltaQuadFlops_le_algSmartStepFlops (c_fft : ℝ) {n_ξ n_x : ℕ} (hnξ : 1 ≤ n_ξ)
    (𝕀 𝕀' : Finset (Fin n_ξ)) :
    compactDeltaQuadFlops c_fft n_x 𝕀 𝕀' ≤ algSmartStepFlops c_fft n_ξ n_x := by
  rw [compactDeltaQuadFlops, algSmartStepFlops_eq]
  have hlin : ((2 * 𝕀.card + 𝕀'.card) * n_x : ℝ) ≤ 3 * (n_ξ : ℝ) * n_x := by
    exact_mod_cast compactDeltaLinearFlops_le n_x 𝕀 𝕀'
  have h1 : (1 : ℝ) ≤ n_ξ := by exact_mod_cast hnξ
  have h2 : (0 : ℝ) ≤ n_x := Nat.cast_nonneg n_x; nlinarith

private lemma active_finset_card_lt {ε L_ξ : ℝ} (hε : 0 < ε) (hLξ : 0 < L_ξ)
    {n_ξ : ℕ} (hnξ : 2 ≤ n_ξ) (S : Finset (Fin n_ξ)) (ξ₀ : ℝ)
    (hS : ∀ i ∈ S, gridXi L_ξ n_ξ i - ξ₀ ∈ Set.Ioo (-ε) ε) :
    (S.card : ℝ) < 2 * ε / stepXi L_ξ n_ξ + 1 := by
  have hhξ : 0 < stepXi L_ξ n_ξ := stepXi_pos hLξ hnξ
  by_cases hne : S.Nonempty
  · let T : Finset ℕ := S.image Fin.val
    have hTne : T.Nonempty := hne.image Fin.val
    obtain ⟨im, himS, him_val⟩ := Finset.mem_image.mp (Finset.min'_mem T hTne)
    obtain ⟨iM, hiMS, hiM_val⟩ := Finset.mem_image.mp (Finset.max'_mem T hTne)
    have hmM : T.min' hTne ≤ T.max' hTne := Finset.min'_le T _ (Finset.max'_mem T hTne)
    have hcard_le : S.card ≤ T.max' hTne - T.min' hTne + 1 := by
      calc S.card = T.card := (Finset.card_image_of_injective S Fin.val_injective).symm
        _ ≤ (Finset.Icc (T.min' hTne) (T.max' hTne)).card := Finset.card_le_card fun x hx ↦
            Finset.mem_Icc.mpr ⟨Finset.min'_le T x hx, Finset.le_max' T x hx⟩
        _ = T.max' hTne - T.min' hTne + 1 := by rw [Nat.card_Icc]; omega
    obtain ⟨hm_lo, hm_hi⟩ := Set.mem_Ioo.mp (hS im himS)
    obtain ⟨hM_lo, hM_hi⟩ := Set.mem_Ioo.mp (hS iM hiMS)
    have hdiff : ((T.max' hTne - T.min' hTne : ℕ) : ℝ) * stepXi L_ξ n_ξ =
        gridXi L_ξ n_ξ iM - gridXi L_ξ n_ξ im := by
      rw [Nat.cast_sub hmM, ← hiM_val, ← him_val, gridXi_def, gridXi_def]; ring
    have hlt_eps : ((T.max' hTne - T.min' hTne : ℕ) : ℝ) * stepXi L_ξ n_ξ < 2 * ε := by
      rw [hdiff]; linarith
    have hcard_real : (S.card : ℝ) ≤ ((T.max' hTne - T.min' hTne : ℕ) : ℝ) + 1 := by
      exact_mod_cast hcard_le
    linarith [(lt_div_iff₀ hhξ).mpr hlt_eps]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]; positivity

/-- Cardinality bound `|𝕀| < 2 ε / h_ξ + 1` showing `O(ε / h_ξ)` active rows. -/
theorem activeIdxSet_card_lt {ε L_ξ : ℝ} (hε : 0 < ε) (hLξ : 0 < L_ξ)
    {n_ξ : ℕ} (hnξ : 2 ≤ n_ξ) (ξ₀ : ℝ) :
    ((activeIdxSet ε ξ₀ L_ξ n_ξ).card : ℝ) < 2 * ε / stepXi L_ξ n_ξ + 1 :=
  active_finset_card_lt hε hLξ hnξ _ ξ₀ fun _ hi ↦ mem_activeIdxSet_iff.mp hi

/-- Cardinality bound `|𝕀'| < 2 ε / h_ξ + 1` showing `O(ε / h_ξ)` active columns. -/
theorem activeIdxSet'_card_lt {ε L_ξ : ℝ} (hε : 0 < ε) (hLξ : 0 < L_ξ)
    {n_ξ : ℕ} (hnξ : 2 ≤ n_ξ) :
    ((activeIdxSet' ε L_ξ n_ξ).card : ℝ) < 2 * ε / stepXi L_ξ n_ξ + 1 :=
  active_finset_card_lt hε hLξ hnξ _ 0 fun _ hi' ↦ by
    simpa only [sub_zero] using mem_activeIdxSet'_iff.mp hi'

end Papers.arxiv_2003_12761
