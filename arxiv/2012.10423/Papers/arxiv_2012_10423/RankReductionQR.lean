module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Bemporad and Gionata Cimini,
   "Reduction of the Number of Variables in Parametric Constrained Least-Squares Problems",
   arXiv:2012.10423 (v1), https://arxiv.org/abs/2012.10423v1. Original paper copyright (c) 2020
   Alberto Bemporad and Gionata Cimini, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2012_10423.EqualityElimination
public import Mathlib.Data.Matrix.ColumnRowPartitioned

import PaperLib.NumericalAnalysis.LinearAlgebra.Sparsity.Frobenius
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic

/-!
# Rank-Revealing QR Elimination, Variable Preservation, and Slack Extension

This module continues the formalization of equality-constraint QR variable elimination from
Sections 2.1 (`\label{rmk:qr}`), 4.1 (`\label{sec:z1}`), and 5 (`\label{eq:extQR}`) of Alberto
Bemporad and Gionata Cimini, *"Reduction of the Number of Variables in Parametric Constrained
Least-Squares Problems"*, arXiv:2012.10423v1:

1. **Rank-revealing and approximate CPQR elimination (`exists_cpqr_eq_elim`,
   `exists_cpqr_eq_elim_tall`, `cpqr_approx_spectral_error_le`)**: column-pivoted QR elimination for
   rank-deficient equality matrices (`n_3 ≤ n_e`, `n_3 ≤ ell`, and `ell ≤ n_e`), plus spectral
   truncation error `‖C - C_approx‖ ≤ ‖R₂₂‖ ≤ ε` for approximate rank truncation.
2. **Preservation of selected optimization variables (`qTwoKept`, `zBarKept`, `scaleKept`,
   `unscaleKept`)**: block null-space elimination retaining $z_1 \in \mathbb{R}^k$ explicitly inside
   $s = [z_1;\ s_2]$ and inverse $\tau$-rescaling.
3. **Extended QR factorization with slacks (`extQR_factorization`, `fromCols_zero_mulVec_eq_iff`)**:
   orthogonal augmentation for $[C\ 0_{n_\zeta}]$ leaving $\zeta \in \mathbb{R}^{n_\zeta}$ free.
4. **Concrete `Fin 3` witness (`qr_eq_elim_fin_three_witness`)**.

## Main declarations

- `exists_cpqr_eq_elim`, `exists_cpqr_eq_elim_tall`, `cpqr_approx_spectral_error_le`: exact and
  approximate CPQR equality elimination (`\label{rmk:qr}`).
- `qTwoKept`, `zBarKept`, `fromCols_mulVec_zBarKept`, `fromCols_mul_qTwoKept`,
  `fromCols_mulVec_kept_iff`, `scaleKept`, `unscaleKept`, `unscaleKept_scaleKept`,
  `scaleKept_unscaleKept`: kept-variable QR elimination and $\tau$-scaling (`\label{sec:z1}`).
- `extQR_factorization`, `fromCols_zero_mulVec_eq_iff`: slack-extended QR factorization
  (`\label{eq:extQR}`).
- `qr_eq_elim_fin_three_witness`: non-degenerate `Fin 3` CLS benchmark witness.

## Source correspondence

- `arXiv:2012.10423v1`, Section 2.1 (`\label{rmk:qr}`): `exists_cpqr_eq_elim`,
  `exists_cpqr_eq_elim_tall`, `cpqr_approx_spectral_error_le`.
- `arXiv:2012.10423v1`, Section 4.1 (`\label{sec:z1}`): `qTwoKept`, `zBarKept`,
  `fromCols_mulVec_zBarKept`, `fromCols_mul_qTwoKept`, `fromCols_mulVec_kept_iff`, `scaleKept`,
  `unscaleKept`, `unscaleKept_scaleKept`, `scaleKept_unscaleKept`.
- `arXiv:2012.10423v1`, Section 5 (`\label{eq:extQR}`): `extQR_factorization`,
  `fromCols_zero_mulVec_eq_iff`.

## Formalization Notes

1. **Dimension swap in `P_2` (Remark `rmk:qr`, L286)**: prints
   `P_2 \in \rr^{n_e \times (n_3 - n_e)}` with `n_3 < n_e`; the trailing permutation block has
   dimension `n_e \times (n_e - n_3)` (`exists_cpqr_eq_elim`).
-/

@[expose] public section

namespace Papers.arxiv_2012_10423

open Matrix

/-! ### 1. Rank-Revealing and Approximate CPQR Elimination (`rmk:qr`) -/

section RankRevealingQR

/-- **Rank-revealing CPQR variable elimination (`rmk:qr`)**: for any equality matrix
$C \in \mathbb{R}^{n_e \times \ell}$ of arbitrary rank $n_3 := \mathrm{rank}(C)$ (automatically
satisfying $n_3 \le n_e$ and $n_3 \le \ell$), $C^\top$ admits a column-pivoted QR factorization
$C^\top P = Q R$ with $P = \pi.\text{permMatrix}\,\mathbb{R}$, $Q \in \mathrm{O}(\ell)$,
invertible upper-triangular leading block $R_{11} \in \mathbb{R}^{n_3 \times n_3}$ of strictly
positive diagonal, vanishing bottom rows ($R_{21} = 0$, $R_{22} = 0$), orthonormal column blocks
$Q_1 \in \mathbb{R}^{\ell \times n_3}$ and $Q_2 \in \mathbb{R}^{\ell \times (\ell - n_3)}$, and
leading permutation slice $P_1 \in \mathbb{R}^{n_e \times n_3}$ such that for every consistent
right-hand side $e \in \mathrm{Im}(C)$, setting $\bar s = (R_{11}^\top)^{-1} P_1^\top e$ and
$\bar z = Q_1 \bar s$ characterizes the exact solution set:
$C z = e \iff \exists s \in \mathbb{R}^{\ell - n_3},\ z = Q_2 s + \bar z$. -/
theorem exists_cpqr_eq_elim {n_e ell : ℕ} (C : Matrix (Fin n_e) (Fin ell) ℝ) :
    have hn_ell : C.rank ≤ ell := by simpa using C.rank_le_card_width
    have hn_e : C.rank ≤ n_e := by simpa using C.rank_le_card_height
    ∃ Q ∈ unitaryGroup (Fin ell) ℝ, ∃ R : Matrix (Fin ell) (Fin n_e) ℝ,
      ∃ π : Equiv.Perm (Fin n_e),
      let P : Matrix (Fin n_e) (Fin n_e) ℝ := π.permMatrix ℝ
      let P₁ : Matrix (Fin n_e) (Fin C.rank) ℝ := P.submatrix id (Fin.castLE hn_e)
      let P₂ : Matrix (Fin n_e) (Fin (n_e - C.rank)) ℝ :=
        P.submatrix id (fun t : Fin (n_e - C.rank) ↦ ⟨C.rank + t.1, by omega⟩)
      let Q₁ : Matrix (Fin ell) (Fin C.rank) ℝ := Q.submatrix id (Fin.castLE hn_ell)
      let Q₂ : Matrix (Fin ell) (Fin (ell - C.rank)) ℝ :=
        Q.submatrix id (fun t : Fin (ell - C.rank) ↦ ⟨C.rank + t.1, by omega⟩)
      let R₁₁ : Matrix (Fin C.rank) (Fin C.rank) ℝ :=
        R.submatrix (Fin.castLE hn_ell) (Fin.castLE hn_e)
      let R₂₂ : Matrix (Fin (ell - C.rank)) (Fin (n_e - C.rank)) ℝ :=
        R.submatrix (fun t ↦ ⟨C.rank + t.1, by omega⟩) (fun t ↦ ⟨C.rank + t.1, by omega⟩)
      Cᵀ * P = Q * R ∧
      R₁₁.IsUpperTriangular ∧ (∀ i : Fin C.rank, 0 < R₁₁ i i) ∧ IsUnit R₁₁ ∧
      R₂₂ = 0 ∧
      Q₁.IsUnitaryCols ∧ Q₂.IsUnitaryCols ∧
      P₁.IsUnitaryCols ∧ P₂.IsUnitaryCols ∧
      C * Q₂ = 0 ∧
      ∀ e : Fin n_e → ℝ, (∃ z₀ : Fin ell → ℝ, C *ᵥ z₀ = e) →
        ∀ z : Fin ell → ℝ,
          C *ᵥ z = e ↔
            ∃ s : Fin (ell - C.rank) → ℝ,
              z = Q₂ *ᵥ s + Q₁ *ᵥ ((R₁₁ᵀ)⁻¹ *ᵥ (P₁ᵀ *ᵥ e)) := by
  intro hn_ell hn_e
  obtain ⟨Q, hQ, R, π, hR_trap, hR_zero, hR_pos, _, hCT_eq⟩ :=
    exists_cpqr_factorization Cᵀ
  have hrk : Cᵀ.rank = C.rank := rank_transpose C
  let P : Matrix (Fin n_e) (Fin n_e) ℝ := π.permMatrix ℝ
  have hP_unit : P ∈ unitaryGroup (Fin n_e) ℝ := permMatrix_mem_unitary π
  let P₁ : Matrix (Fin n_e) (Fin C.rank) ℝ := P.submatrix id (Fin.castLE hn_e)
  let P₂ : Matrix (Fin n_e) (Fin (n_e - C.rank)) ℝ :=
    P.submatrix id (fun t : Fin (n_e - C.rank) ↦ ⟨C.rank + t.1, by omega⟩)
  let Q₁ : Matrix (Fin ell) (Fin C.rank) ℝ := Q.submatrix id (Fin.castLE hn_ell)
  let Q₂ : Matrix (Fin ell) (Fin (ell - C.rank)) ℝ :=
    Q.submatrix id (fun t : Fin (ell - C.rank) ↦ ⟨C.rank + t.1, by omega⟩)
  let R₁₁ : Matrix (Fin C.rank) (Fin C.rank) ℝ :=
    R.submatrix (Fin.castLE hn_ell) (Fin.castLE hn_e)
  let R₁₂ : Matrix (Fin C.rank) (Fin (n_e - C.rank)) ℝ :=
    R.submatrix (Fin.castLE hn_ell) (fun t ↦ ⟨C.rank + t.1, by omega⟩)
  let R₂₂ : Matrix (Fin (ell - C.rank)) (Fin (n_e - C.rank)) ℝ :=
    R.submatrix (fun t ↦ ⟨C.rank + t.1, by omega⟩) (fun t ↦ ⟨C.rank + t.1, by omega⟩)
  have hCTP : Cᵀ * P = Q * R := by
    calc Cᵀ * P = (Q * R * Pᴴ) * P := by rw [hCT_eq]
      _ = Q * R * (Pᴴ * P) := by simp only [Matrix.mul_assoc]
      _ = Q * R := by rw [conjTranspose_permMatrix_mul, Matrix.mul_one]
  have hR₁₁_tri : R₁₁.IsUpperTriangular := hR_trap.submatrix_castLE_isUpperTriangular hn_ell hn_e
  have hR₁₁_pos : ∀ i : Fin C.rank, 0 < R₁₁ i i := fun i ↦ by
    let i' : Fin Cᵀ.rank := finCongr hrk.symm i
    have h0 := hR_pos i'
    have hle : (0 : ℝ) ≤ R (Fin.castLE Cᵀ.rank_le_height i')
        (Fin.castLE Cᵀ.rank_le_width i') := (RCLike.le_iff_re_im.mp h0.le).1
    have hlt_real : (0 : ℝ) < R (Fin.castLE Cᵀ.rank_le_height i')
        (Fin.castLE Cᵀ.rank_le_width i') := lt_of_le_of_ne hle h0.ne
    have hrow : Fin.castLE Cᵀ.rank_le_height i' = Fin.castLE hn_ell i := Fin.ext rfl
    have hcol : Fin.castLE Cᵀ.rank_le_width i' = Fin.castLE hn_e i := Fin.ext rfl
    simpa only [R₁₁, submatrix_apply, hrow, hcol] using hlt_real
  have hR₁₁_det : IsUnit R₁₁.det := by
    rw [det_of_isUpperTriangular hR₁₁_tri, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hR₁₁_pos i).ne'
  have hR₁₁_unit : IsUnit R₁₁ := (isUnit_iff_isUnit_det R₁₁).mpr hR₁₁_det
  have hR₁₁T_det : IsUnit R₁₁ᵀ.det := by rwa [det_transpose]
  have hR_zero' : ∀ i : Fin ell, C.rank ≤ (i : ℕ) → ∀ j : Fin n_e, R i j = 0 := fun i hi j ↦
    hR_zero i (hrk.symm ▸ hi) j
  have hR₂₂_zero : R₂₂ = 0 := by
    ext i j
    exact hR_zero' ⟨C.rank + i.1, by omega⟩ (by simp) ⟨C.rank + j.1, by omega⟩
  have hQ₁ : Q₁.IsUnitaryCols := isUnitaryCols_submatrix_castLE_of_mem_unitaryGroup hQ hn_ell
  have hQ₂ : Q₂.IsUnitaryCols := isUnitaryCols_submatrix_tail_of_mem_unitaryGroup hQ hn_ell
  have hP₁ : P₁.IsUnitaryCols := isUnitaryCols_submatrix_castLE_of_mem_unitaryGroup hP_unit hn_e
  have hP₂ : P₂.IsUnitaryCols := isUnitaryCols_submatrix_tail_of_mem_unitaryGroup hP_unit hn_e
  have hQ₁_mul : Q₁ᵀ * Q₁ = 1 := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using isUnitaryCols_iff.mp hQ₁
  have hQ₂₁ : Q₂ᵀ * Q₁ = 0 := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      conjTranspose_submatrix_tail_mul_castLE_of_mem_unitaryGroup hQ hn_ell
  have hQ₁₂ : Q₁ᵀ * Q₂ = 0 := by
    simpa only [transpose_mul, transpose_transpose, transpose_zero] using congrArg transpose hQ₂₁
  have hQ_proj : Q₁ * Q₁ᵀ + Q₂ * Q₂ᵀ = 1 := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      submatrix_castLE_mul_conjTranspose_add_tail_of_mem_unitaryGroup hQ hn_ell
  have hP_proj : P₁ * P₁ᵀ + P₂ * P₂ᵀ = 1 := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      submatrix_castLE_mul_conjTranspose_add_tail_of_mem_unitaryGroup hP_unit hn_e
  have hQR_thin : Q * R = Q₁ * R.submatrix (Fin.castLE hn_ell) id := by
    ext i j; rw [Matrix.mul_apply, Matrix.mul_apply]
    have hsub : Finset.univ.image (Fin.castLE hn_ell) ⊆ (Finset.univ : Finset (Fin ell)) :=
      Finset.subset_univ _
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_image fun a _ b _ hab ↦ Fin.castLE_injective hn_ell hab]; rfl
    · intro l _ hl
      have hkl : C.rank ≤ (l : ℕ) := by
        by_contra hlt
        exact hl (Finset.mem_image.mpr ⟨⟨l.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      rw [hR_zero' l hkl j, mul_zero]
  have hCTP₁ : Cᵀ * P₁ = Q₁ * R₁₁ := by
    have h1 : (Cᵀ * P).submatrix id (Fin.castLE hn_e) = Cᵀ * P₁ := by
      ext i j; simp [P₁, Matrix.mul_apply]
    rw [← h1, hCTP, hQR_thin]; ext i j; simp [R₁₁, Matrix.mul_apply]
  have hCTP₂ : Cᵀ * P₂ = Q₁ * R₁₂ := by
    have h1 : (Cᵀ * P).submatrix id (fun t : Fin (n_e - C.rank) ↦ ⟨C.rank + t.1, by omega⟩) =
        Cᵀ * P₂ := by ext i j; simp [P₂, Matrix.mul_apply]
    rw [← h1, hCTP, hQR_thin]; ext i j; simp [R₁₂, Matrix.mul_apply]
  have hP₁C : P₁ᵀ * C = R₁₁ᵀ * Q₁ᵀ := by
    simpa only [transpose_mul, transpose_transpose] using congrArg transpose hCTP₁
  have hP₂C : P₂ᵀ * C = R₁₂ᵀ * Q₁ᵀ := by
    simpa only [transpose_mul, transpose_transpose] using congrArg transpose hCTP₂
  have hC_decomp : C = P₁ * (R₁₁ᵀ * Q₁ᵀ) + P₂ * (R₁₂ᵀ * Q₁ᵀ) := by
    calc C = (P₁ * P₁ᵀ + P₂ * P₂ᵀ) * C := by rw [hP_proj, Matrix.one_mul]
      _ = P₁ * (P₁ᵀ * C) + P₂ * (P₂ᵀ * C) := by simp only [Matrix.add_mul, Matrix.mul_assoc]
      _ = P₁ * (R₁₁ᵀ * Q₁ᵀ) + P₂ * (R₁₂ᵀ * Q₁ᵀ) := by rw [hP₁C, hP₂C]
  have hCQ₂ : C * Q₂ = 0 := by
    calc C * Q₂ = (P₁ * (R₁₁ᵀ * Q₁ᵀ) + P₂ * (R₁₂ᵀ * Q₁ᵀ)) * Q₂ := congrArg (· * Q₂) hC_decomp
      _ = 0 := by
          rw [Matrix.add_mul, Matrix.mul_assoc P₁, Matrix.mul_assoc R₁₁ᵀ, hQ₁₂,
            Matrix.mul_zero, Matrix.mul_zero, Matrix.mul_assoc P₂, Matrix.mul_assoc R₁₂ᵀ, hQ₁₂,
            Matrix.mul_zero, Matrix.mul_zero, add_zero]
  have hCQ₁ : C * Q₁ = P₁ * R₁₁ᵀ + P₂ * R₁₂ᵀ := by
    calc C * Q₁ = (P₁ * (R₁₁ᵀ * Q₁ᵀ) + P₂ * (R₁₂ᵀ * Q₁ᵀ)) * Q₁ := congrArg (· * Q₁) hC_decomp
      _ = P₁ * R₁₁ᵀ + P₂ * R₁₂ᵀ := by
          rw [Matrix.add_mul, Matrix.mul_assoc P₁, Matrix.mul_assoc R₁₁ᵀ, hQ₁_mul,
            Matrix.mul_one, Matrix.mul_assoc P₂, Matrix.mul_assoc R₁₂ᵀ, hQ₁_mul, Matrix.mul_one]
  refine ⟨Q, hQ, R, π, hCTP, hR₁₁_tri, hR₁₁_pos, hR₁₁_unit, hR₂₂_zero, hQ₁, hQ₂, hP₁, hP₂,
    hCQ₂, fun e ⟨z₀, hz₀⟩ z ↦ ?_⟩
  let sb : Fin C.rank → ℝ := (R₁₁ᵀ)⁻¹ *ᵥ (P₁ᵀ *ᵥ e)
  have hsb_z₀ : Q₁ᵀ *ᵥ z₀ = sb := by
    have h1 : R₁₁ᵀ *ᵥ (Q₁ᵀ *ᵥ z₀) = P₁ᵀ *ᵥ e := by
      rw [mulVec_mulVec, ← hP₁C, ← mulVec_mulVec, hz₀]
    calc Q₁ᵀ *ᵥ z₀
        = ((R₁₁ᵀ)⁻¹ * R₁₁ᵀ) *ᵥ (Q₁ᵀ *ᵥ z₀) := by
            rw [nonsing_inv_mul R₁₁ᵀ hR₁₁T_det, one_mulVec]
      _ = (R₁₁ᵀ)⁻¹ *ᵥ (R₁₁ᵀ *ᵥ (Q₁ᵀ *ᵥ z₀)) := (mulVec_mulVec _ _ _).symm
      _ = sb := by rw [h1]
  have he_P₂ : P₂ᵀ *ᵥ e = R₁₂ᵀ *ᵥ sb := by
    rw [← hz₀, mulVec_mulVec, hP₂C, ← mulVec_mulVec, hsb_z₀]
  have hzBar_sol : C *ᵥ (Q₁ *ᵥ sb) = e := by
    rw [mulVec_mulVec, hCQ₁, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
    have hR₁₁_sb : R₁₁ᵀ *ᵥ sb = P₁ᵀ *ᵥ e := by
      dsimp only [sb]
      rw [mulVec_mulVec, mul_nonsing_inv R₁₁ᵀ hR₁₁T_det, one_mulVec]
    rw [hR₁₁_sb, ← he_P₂, mulVec_mulVec, mulVec_mulVec, ← add_mulVec, hP_proj, one_mulVec]
  refine ⟨fun hz ↦ ⟨Q₂ᵀ *ᵥ z, ?_⟩, ?_⟩
  · have hQ₁z : Q₁ᵀ *ᵥ z = sb := by
      have h1 : R₁₁ᵀ *ᵥ (Q₁ᵀ *ᵥ z) = P₁ᵀ *ᵥ e := by
        rw [mulVec_mulVec, ← hP₁C, ← mulVec_mulVec, hz]
      calc Q₁ᵀ *ᵥ z
          = ((R₁₁ᵀ)⁻¹ * R₁₁ᵀ) *ᵥ (Q₁ᵀ *ᵥ z) := by
              rw [nonsing_inv_mul R₁₁ᵀ hR₁₁T_det, one_mulVec]
        _ = (R₁₁ᵀ)⁻¹ *ᵥ (R₁₁ᵀ *ᵥ (Q₁ᵀ *ᵥ z)) := (mulVec_mulVec _ _ _).symm
        _ = sb := by rw [h1]
    calc z = (Q₁ * Q₁ᵀ + Q₂ * Q₂ᵀ) *ᵥ z := by rw [hQ_proj, one_mulVec]
      _ = Q₁ *ᵥ (Q₁ᵀ *ᵥ z) + Q₂ *ᵥ (Q₂ᵀ *ᵥ z) := by
          rw [add_mulVec, mulVec_mulVec, mulVec_mulVec]
      _ = Q₂ *ᵥ (Q₂ᵀ *ᵥ z) + Q₁ *ᵥ sb := by rw [hQ₁z, add_comm]
  · rintro ⟨s, rfl⟩
    rw [mulVec_add, mulVec_mulVec, hCQ₂, zero_mulVec, zero_add, hzBar_sol]

/-- **Overconstrained (`ell ≤ n_e`) specialization of Remark `rmk:qr`**: when $\ell \le n_e$ (with
possibly $\mathrm{rank}(C) < n_e$), `exists_cpqr_eq_elim` specializes directly with
$n_3 := \mathrm{rank}(C) \le \ell \le n_e$, eliminating $n_3$ variables and leaving $\ell - n_3$
free variables (`0` free variables when $\mathrm{rank}(C) = \ell$). -/
theorem exists_cpqr_eq_elim_tall {n_e ell : ℕ} (hell : ell ≤ n_e)
    (C : Matrix (Fin n_e) (Fin ell) ℝ) :
    C.rank ≤ ell ∧ C.rank ≤ n_e ∧
    ∃ Q ∈ unitaryGroup (Fin ell) ℝ, ∃ π : Equiv.Perm (Fin n_e),
      ∃ R₁₁ : Matrix (Fin C.rank) (Fin C.rank) ℝ,
      R₁₁.IsUpperTriangular ∧ IsUnit R₁₁ ∧
      let P₁ : Matrix (Fin n_e) (Fin C.rank) ℝ :=
        (π.permMatrix ℝ).submatrix id
          (Fin.castLE (le_trans (by simpa using C.rank_le_card_width) hell))
      let Q₁ : Matrix (Fin ell) (Fin C.rank) ℝ :=
        Q.submatrix id (Fin.castLE (by simpa using C.rank_le_card_width))
      let Q₂ : Matrix (Fin ell) (Fin (ell - C.rank)) ℝ :=
        Q.submatrix id (fun t : Fin (ell - C.rank) ↦
          ⟨C.rank + t.1, by have := C.rank_le_card_width; simp at this; omega⟩)
      ∀ e : Fin n_e → ℝ, (∃ z₀ : Fin ell → ℝ, C *ᵥ z₀ = e) →
        ∀ z : Fin ell → ℝ,
          C *ᵥ z = e ↔
            ∃ s : Fin (ell - C.rank) → ℝ,
              z = Q₂ *ᵥ s + Q₁ *ᵥ ((R₁₁ᵀ)⁻¹ *ᵥ (P₁ᵀ *ᵥ e)) := by
  have hn_ell : C.rank ≤ ell := by simpa using C.rank_le_card_width
  have hn_e : C.rank ≤ n_e := le_trans hn_ell hell
  obtain ⟨Q, hQ, R, π, -, hR₁₁_tri, -, hR₁₁_unit, -, -, -, -, -, -, hiff⟩ :=
    exists_cpqr_eq_elim C
  exact ⟨hn_ell, hn_e, Q, hQ, π, R.submatrix (Fin.castLE hn_ell) (Fin.castLE hn_e),
    hR₁₁_tri, hR₁₁_unit, hiff⟩

/-- **Approximate rank-revealing QR elimination (`rmk:qr`)**: given a CPQR factorization
$C^\top P = Q R$ truncated at rank $n_3 \le \min(n_e, \ell)$ with vanishing lower-left block
$R_{21} = 0$ and $\|R_{22}\|_2 \le \varepsilon$, dropping the bottom rows of $R$ produces an
approximant $C_{\mathrm{approx}}$ satisfying $\|C - C_{\mathrm{approx}}\|_2 = \|R_{22}\|_2 \le
\varepsilon$, $C_{\mathrm{approx}} Q_2 = 0$, and (when $R_{11}$ is invertible) exact projected
equivalence $P_1^\top (C_{\mathrm{approx}} z) = P_1^\top e \iff
\exists s,\ z = z(Q_1, Q_2, R_{11}, P_1^\top e, s)$. -/
theorem cpqr_approx_spectral_error_le {n_e ell n₃ : ℕ}
    (hn_e : n₃ ≤ n_e) (hn_ell : n₃ ≤ ell)
    {C : Matrix (Fin n_e) (Fin ell) ℝ}
    {Q : Matrix (Fin ell) (Fin ell) ℝ} {R : Matrix (Fin ell) (Fin n_e) ℝ}
    {π : Equiv.Perm (Fin n_e)} {ε : ℝ}
    (hQ : Q ∈ unitaryGroup (Fin ell) ℝ)
    (hQR : Cᵀ * π.permMatrix ℝ = Q * R)
    (hR₂₁ : ∀ i : Fin ell, n₃ ≤ (i : ℕ) → ∀ j : Fin n_e, (j : ℕ) < n₃ → R i j = 0)
    (hR₂₂_le : open scoped Matrix.Norms.L2Operator in
      ‖R.submatrix (fun t : Fin (ell - n₃) ↦ ⟨n₃ + t.1, by omega⟩)
        (fun t : Fin (n_e - n₃) ↦ ⟨n₃ + t.1, by omega⟩)‖ ≤ ε) :
    let P : Matrix (Fin n_e) (Fin n_e) ℝ := π.permMatrix ℝ
    let P₁ : Matrix (Fin n_e) (Fin n₃) ℝ := P.submatrix id (Fin.castLE hn_e)
    let Q₁ : Matrix (Fin ell) (Fin n₃) ℝ := Q.submatrix id (Fin.castLE hn_ell)
    let Q₂ : Matrix (Fin ell) (Fin (ell - n₃)) ℝ :=
      Q.submatrix id (fun t : Fin (ell - n₃) ↦ ⟨n₃ + t.1, by omega⟩)
    let R₁₁ : Matrix (Fin n₃) (Fin n₃) ℝ := R.submatrix (Fin.castLE hn_ell) (Fin.castLE hn_e)
    let R_trunc : Matrix (Fin ell) (Fin n_e) ℝ :=
      Matrix.of fun i j ↦ if (i : ℕ) < n₃ then R i j else 0
    let C_approx : Matrix (Fin n_e) (Fin ell) ℝ := (Q * R_trunc * Pᵀ)ᵀ
    (open scoped Matrix.Norms.L2Operator in ‖C - C_approx‖ ≤ ε) ∧
      C_approx * Q₂ = 0 ∧
      (IsUnit R₁₁ → ∀ (e : Fin n_e → ℝ) (z : Fin ell → ℝ),
        P₁ᵀ *ᵥ (C_approx *ᵥ z) = P₁ᵀ *ᵥ e ↔
          ∃ s : Fin (ell - n₃) → ℝ, z = zOfS Q₁ Q₂ R₁₁ (P₁ᵀ *ᵥ e) s) := by
  open scoped Matrix.Norms.L2Operator in
  intro P P₁ Q₁ Q₂ R₁₁ R_trunc C_approx
  let R₂₂ : Matrix (Fin (ell - n₃)) (Fin (n_e - n₃)) ℝ :=
    R.submatrix (fun t ↦ ⟨n₃ + t.1, by omega⟩) (fun t ↦ ⟨n₃ + t.1, by omega⟩)
  have hP_unit : P ∈ unitaryGroup (Fin n_e) ℝ := permMatrix_mem_unitary π
  have hP_orth : P * Pᵀ = 1 := by
    calc P * Pᵀ = P * Pᴴ := by rw [conjTranspose_eq_transpose_of_trivial]
      _ = 1 := permMatrix_mul_conjTranspose π
  have hPT_orth : Pᵀ * P = 1 := by
    calc Pᵀ * P = Pᴴ * P := by rw [conjTranspose_eq_transpose_of_trivial]
      _ = 1 := conjTranspose_permMatrix_mul π
  let I_row : Matrix (Fin ell) (Fin (ell - n₃)) ℝ :=
    (1 : Matrix (Fin ell) (Fin ell) ℝ).submatrix id (fun t ↦ ⟨n₃ + t.1, by omega⟩)
  let I_col : Matrix (Fin n_e) (Fin (n_e - n₃)) ℝ :=
    (1 : Matrix (Fin n_e) (Fin n_e) ℝ).submatrix id (fun t ↦ ⟨n₃ + t.1, by omega⟩)
  have hI_row : I_row.IsUnitaryCols :=
    isUnitaryCols_submatrix_tail_of_mem_unitaryGroup (one_mem _) hn_ell
  have hI_col : I_col.IsUnitaryCols :=
    isUnitaryCols_submatrix_tail_of_mem_unitaryGroup (one_mem _) hn_e
  have hR_diff : R - R_trunc = I_row * R₂₂ * I_colᵀ := by
    ext i j
    rw [Matrix.sub_apply]
    dsimp only [R_trunc]
    rw [Matrix.of_apply]
    simp only [Matrix.mul_apply, transpose_apply, I_row, I_col, submatrix_apply, id_eq,
      Matrix.one_apply]
    by_cases hi : (i : ℕ) < n₃
    · rw [ite_eq_left hi, sub_self]; symm
      refine Finset.sum_eq_zero fun b _ ↦ mul_eq_zero_of_left
        (Finset.sum_eq_zero fun a _ ↦ ?_) _
      have hne : i ≠ ⟨n₃ + a.1, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
      simp [hne]
    · have hi_le : n₃ ≤ (i : ℕ) := Nat.le_of_not_lt hi
      rw [ite_eq_right hi, sub_zero]
      by_cases hj : (j : ℕ) < n₃
      · rw [hR₂₁ i hi_le j hj]; symm
        refine Finset.sum_eq_zero fun b _ ↦ mul_eq_zero_of_right _ ?_
        have hne : j ≠ ⟨n₃ + b.1, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
        simp [hne]
      · have hj_le : n₃ ≤ (j : ℕ) := Nat.le_of_not_lt hj
        let a₀ : Fin (ell - n₃) := ⟨i.1 - n₃, by omega⟩
        let b₀ : Fin (n_e - n₃) := ⟨j.1 - n₃, by omega⟩
        symm
        rw [Finset.sum_eq_single b₀, Finset.sum_eq_single a₀]
        · have ha : (⟨n₃ + a₀.1, by omega⟩ : Fin ell) = i := Fin.ext (by dsimp [a₀]; omega)
          have hb : (⟨n₃ + b₀.1, by omega⟩ : Fin n_e) = j := Fin.ext (by dsimp [b₀]; omega)
          simp [R₂₂, ha, hb]
        · intro a _ ha
          have hne : i ≠ ⟨n₃ + a.1, by omega⟩ :=
            Fin.ne_of_val_ne (fun h ↦ ha (Fin.ext (by dsimp [a₀] at h ⊢; omega)))
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
        · intro b _ hb
          have hne : j ≠ ⟨n₃ + b.1, by omega⟩ :=
            Fin.ne_of_val_ne (fun h ↦ hb (Fin.ext (by dsimp [b₀] at h ⊢; omega)))
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
  have hdiffT : (C - C_approx)ᵀ = (Q * I_row) * (R₂₂ * (P * I_col)ᵀ) := by
    have hCT_eq : Cᵀ = Q * R * Pᵀ := by
      calc Cᵀ = Cᵀ * (P * Pᵀ) := by rw [hP_orth, Matrix.mul_one]
        _ = (Cᵀ * P) * Pᵀ := (Matrix.mul_assoc _ _ _).symm
        _ = Q * R * Pᵀ := by rw [hQR]
    calc (C - C_approx)ᵀ = Q * R * Pᵀ - Q * R_trunc * Pᵀ := by
          simp only [transpose_sub, transpose_transpose, C_approx, hCT_eq]
      _ = Q * (R - R_trunc) * Pᵀ := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      _ = (Q * I_row) * (R₂₂ * (P * I_col)ᵀ) := by
          rw [hR_diff, transpose_mul]; simp only [Matrix.mul_assoc]
  have hnorm : ‖C - C_approx‖ ≤ ε := by
    have hQI : (Q * I_row).IsUnitaryCols := (IsUnitaryCols.of_mem_unitaryGroup hQ).mul hI_row
    have hPI : (P * I_col).IsUnitaryCols := (IsUnitaryCols.of_mem_unitaryGroup hP_unit).mul hI_col
    have heq : ‖C - C_approx‖ = ‖R₂₂‖ := by
      calc ‖C - C_approx‖ = ‖(C - C_approx)ᴴ‖ := (l2_opNorm_conjTranspose (C - C_approx)).symm
        _ = ‖(C - C_approx)ᵀ‖ := by rw [conjTranspose_eq_transpose_of_trivial]
        _ = ‖R₂₂ * (P * I_col)ᵀ‖ := by rw [hdiffT, hQI.l2_opNorm_mul]
        _ = ‖(R₂₂ * (P * I_col)ᵀ)ᴴ‖ := (l2_opNorm_conjTranspose (R₂₂ * (P * I_col)ᵀ)).symm
        _ = ‖(P * I_col) * R₂₂ᵀ‖ := by
            rw [conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_transpose]
        _ = ‖R₂₂ᵀ‖ := hPI.l2_opNorm_mul R₂₂ᵀ
        _ = ‖R₂₂ᴴ‖ := by rw [conjTranspose_eq_transpose_of_trivial]
        _ = ‖R₂₂‖ := l2_opNorm_conjTranspose R₂₂
    exact heq.trans_le hR₂₂_le
  have hQ₁ : Q₁.IsUnitaryCols := isUnitaryCols_submatrix_castLE_of_mem_unitaryGroup hQ hn_ell
  have hQ₁_mul : Q₁ᵀ * Q₁ = 1 := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using isUnitaryCols_iff.mp hQ₁
  have hQ₂₁ : Q₂ᵀ * Q₁ = 0 := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      conjTranspose_submatrix_tail_mul_castLE_of_mem_unitaryGroup hQ hn_ell
  have hQ₁₂ : Q₁ᵀ * Q₂ = 0 := by
    simpa only [transpose_mul, transpose_transpose, transpose_zero] using congrArg transpose hQ₂₁
  have hQ_proj : Q₁ * Q₁ᵀ + Q₂ * Q₂ᵀ = 1 := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      submatrix_castLE_mul_conjTranspose_add_tail_of_mem_unitaryGroup hQ hn_ell
  have hQR_thin : Q * R_trunc = Q₁ * R.submatrix (Fin.castLE hn_ell) id := by
    ext i j; rw [Matrix.mul_apply, Matrix.mul_apply]
    have hsub : Finset.univ.image (Fin.castLE hn_ell) ⊆ (Finset.univ : Finset (Fin ell)) :=
      Finset.subset_univ _
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_image fun a _ b _ hab ↦ Fin.castLE_injective hn_ell hab]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp [Q₁, R_trunc, a.isLt]
    · intro l _ hl
      have hkl : ¬ (l : ℕ) < n₃ := fun hlt ↦
        hl (Finset.mem_image.mpr ⟨⟨l.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      simp [R_trunc, hkl]
  have hCapproxQ₂ : C_approx * Q₂ = 0 := by
    have hCa : C_approx = P * (R.submatrix (Fin.castLE hn_ell) id)ᵀ * Q₁ᵀ := by
      simp only [C_approx, hQR_thin, transpose_mul, transpose_transpose, Matrix.mul_assoc]
    rw [hCa, Matrix.mul_assoc, hQ₁₂, Matrix.mul_zero]
  refine ⟨hnorm, hCapproxQ₂, fun hR₁₁ e z ↦ ?_⟩
  have hD_T : (P₁ᵀ * C_approx)ᵀ = Q₁ * R₁₁ := by
    have hsubP : (C_approxᵀ * P).submatrix id (Fin.castLE hn_e) = C_approxᵀ * P₁ := by
      ext i j; simp [P₁, Matrix.mul_apply]
    have hCaP : C_approxᵀ * P = Q₁ * R.submatrix (Fin.castLE hn_ell) id := by
      simp only [C_approx, transpose_transpose, Matrix.mul_assoc, hPT_orth, Matrix.mul_one,
        hQR_thin]
    rw [transpose_mul P₁ᵀ C_approx, transpose_transpose P₁, ← hsubP, hCaP]
    ext i j; simp [R₁₁, Matrix.mul_apply]
  rw [show P₁ᵀ *ᵥ (C_approx *ᵥ z) = (P₁ᵀ * C_approx) *ᵥ z from mulVec_mulVec z P₁ᵀ C_approx]
  exact mulVec_eq_iff_exists_zOfS hQ₁_mul hQ₁₂ hQ_proj hR₁₁ hD_T (P₁ᵀ *ᵥ e) z

end RankRevealingQR

/-! ### 2. Selected-Variable Preservation (`sec:z1`) and Slack Extension (`eq:extQR`) -/

section VariablePreservationAndSlack

/-- Block null-space basis matrix
$Q_2^{\mathrm{kept}} = \begin{bmatrix} I_k & 0 \\ -\bar Q_1 (\bar R_1^\top)^{-1} C_1 & \bar Q_2
\end{bmatrix}$ preserving the first $k$ optimization variables $z_1$ directly inside
$s = [z_1;\ s_2]$ (`eq:z1-kept`). -/
noncomputable def qTwoKept {k m₂ n_e r₂ : ℕ}
    (C₁ : Matrix (Fin n_e) (Fin k) ℝ)
    (Qbar₁ : Matrix (Fin m₂) (Fin n_e) ℝ)
    (Qbar₂ : Matrix (Fin m₂) (Fin r₂) ℝ)
    (Rbar₁ : Matrix (Fin n_e) (Fin n_e) ℝ) :
    Matrix (Fin k ⊕ Fin m₂) (Fin k ⊕ Fin r₂) ℝ :=
  fromBlocks (1 : Matrix (Fin k) (Fin k) ℝ) 0 (-(Qbar₁ * (Rbar₁ᵀ)⁻¹ * C₁)) Qbar₂

/-- Definitional formula for `qTwoKept`. -/
theorem qTwoKept_def {k m₂ n_e r₂ : ℕ}
    (C₁ : Matrix (Fin n_e) (Fin k) ℝ) (Qbar₁ : Matrix (Fin m₂) (Fin n_e) ℝ)
    (Qbar₂ : Matrix (Fin m₂) (Fin r₂) ℝ) (Rbar₁ : Matrix (Fin n_e) (Fin n_e) ℝ) :
    qTwoKept C₁ Qbar₁ Qbar₂ Rbar₁ =
      fromBlocks (1 : Matrix (Fin k) (Fin k) ℝ) 0 (-(Qbar₁ * (Rbar₁ᵀ)⁻¹ * C₁)) Qbar₂ := rfl

/-- Particular equality-feasible vector
$\bar z^{\mathrm{kept}} = \begin{bmatrix} 0 \\ \bar Q_1 (\bar R_1^\top)^{-1} e \end{bmatrix}$ with
zero $z_1$-block (`eq:z1-kept`). -/
noncomputable def zBarKept {k m₂ n_e : ℕ}
    (Qbar₁ : Matrix (Fin m₂) (Fin n_e) ℝ)
    (Rbar₁ : Matrix (Fin n_e) (Fin n_e) ℝ)
    (e : Fin n_e → ℝ) : Fin k ⊕ Fin m₂ → ℝ :=
  Sum.elim (0 : Fin k → ℝ) (Qbar₁ *ᵥ ((Rbar₁ᵀ)⁻¹ *ᵥ e))

/-- Definitional formula for `zBarKept`. -/
theorem zBarKept_def {k m₂ n_e : ℕ}
    (Qbar₁ : Matrix (Fin m₂) (Fin n_e) ℝ) (Rbar₁ : Matrix (Fin n_e) (Fin n_e) ℝ)
    (e : Fin n_e → ℝ) :
    zBarKept (k := k) Qbar₁ Rbar₁ e = Sum.elim (0 : Fin k → ℝ) (Qbar₁ *ᵥ ((Rbar₁ᵀ)⁻¹ *ᵥ e)) := rfl

@[simp, grind =]
theorem zBarKept_inl {k m₂ n_e : ℕ}
    (Qbar₁ : Matrix (Fin m₂) (Fin n_e) ℝ) (Rbar₁ : Matrix (Fin n_e) (Fin n_e) ℝ)
    (e : Fin n_e → ℝ) (i : Fin k) :
    zBarKept (k := k) Qbar₁ Rbar₁ e (Sum.inl i) = 0 := rfl

@[simp, grind =]
theorem zBarKept_inr {k m₂ n_e : ℕ}
    (Qbar₁ : Matrix (Fin m₂) (Fin n_e) ℝ) (Rbar₁ : Matrix (Fin n_e) (Fin n_e) ℝ)
    (e : Fin n_e → ℝ) (j : Fin m₂) :
    zBarKept (k := k) Qbar₁ Rbar₁ e (Sum.inr j) = (Qbar₁ *ᵥ ((Rbar₁ᵀ)⁻¹ *ᵥ e)) j := rfl

/-- Particular-solution satisfaction $[C_1\ C_2] \bar z^{\mathrm{kept}} = e$. -/
theorem fromCols_mulVec_zBarKept {k m₂ n_e : ℕ}
    (C₁ : Matrix (Fin n_e) (Fin k) ℝ)
    {C₂ : Matrix (Fin n_e) (Fin m₂) ℝ}
    {Qbar₁ : Matrix (Fin m₂) (Fin n_e) ℝ}
    {Rbar₁ : Matrix (Fin n_e) (Fin n_e) ℝ}
    (hQbar₁ : Qbar₁ᵀ * Qbar₁ = 1) (hRbar₁ : IsUnit Rbar₁) (hC₂T : C₂ᵀ = Qbar₁ * Rbar₁)
    (e : Fin n_e → ℝ) :
    fromCols C₁ C₂ *ᵥ zBarKept Qbar₁ Rbar₁ e = e := by
  rw [zBarKept_def, fromCols_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, mulVec_zero, zero_add]
  exact mulVec_zBar hQbar₁ hRbar₁ hC₂T e

/-- Null-space annihilation $[C_1\ C_2] Q_2^{\mathrm{kept}} = 0$. -/
theorem fromCols_mul_qTwoKept {k m₂ n_e r₂ : ℕ}
    (C₁ : Matrix (Fin n_e) (Fin k) ℝ)
    {C₂ : Matrix (Fin n_e) (Fin m₂) ℝ}
    {Qbar₁ : Matrix (Fin m₂) (Fin n_e) ℝ}
    {Qbar₂ : Matrix (Fin m₂) (Fin r₂) ℝ}
    {Rbar₁ : Matrix (Fin n_e) (Fin n_e) ℝ}
    (hQbar₁ : Qbar₁ᵀ * Qbar₁ = 1) (hQbar₁₂ : Qbar₁ᵀ * Qbar₂ = 0)
    (hRbar₁ : IsUnit Rbar₁) (hC₂T : C₂ᵀ = Qbar₁ * Rbar₁) :
    fromCols C₁ C₂ * qTwoKept C₁ Qbar₁ Qbar₂ Rbar₁ = 0 := by
  have hRbar₁T_det : IsUnit Rbar₁ᵀ.det := by
    rw [det_transpose]; exact (isUnit_iff_isUnit_det Rbar₁).mp hRbar₁
  have hC₂Q₁ : C₂ * Qbar₁ = Rbar₁ᵀ := mul_qOne_eq_transpose hQbar₁ hC₂T
  have hC₂Q₂ : C₂ * Qbar₂ = 0 := mul_qTwo_eq_zero hQbar₁₂ hC₂T
  rw [qTwoKept_def, fromCols_mul_fromBlocks, Matrix.mul_one, Matrix.mul_zero, zero_add, hC₂Q₂,
    Matrix.mul_neg]
  have hcancel : C₂ * (Qbar₁ * (Rbar₁ᵀ)⁻¹ * C₁) = C₁ := by
    calc C₂ * (Qbar₁ * (Rbar₁ᵀ)⁻¹ * C₁)
        = (C₂ * Qbar₁) * (Rbar₁ᵀ)⁻¹ * C₁ := by simp only [Matrix.mul_assoc]
      _ = (Rbar₁ᵀ * (Rbar₁ᵀ)⁻¹) * C₁ := by rw [hC₂Q₁]
      _ = C₁ := by rw [mul_nonsing_inv Rbar₁ᵀ hRbar₁T_det, Matrix.one_mul]
  rw [hcancel, add_neg_cancel, fromCols_zero]

/-- **Variable-preserving equality elimination (`eq:s=z1s2`, `eq:z1-kept`)**: for partitioned
$z : \mathrm{Fin}\,k \oplus \mathrm{Fin}\,(\ell - k) \to \mathbb{R}$ and $C = [C_1\ C_2]$ with
$C_2^\top = \bar Q_1 \bar R_1$, $[C_1\ C_2] z = e$ holds if and only if
$z = Q_2^{\mathrm{kept}} s + \bar z^{\mathrm{kept}}$ for some
$s : \mathrm{Fin}\,k \oplus \mathrm{Fin}\,(\ell - k - n_e) \to \mathbb{R}$, with first block
$s \circ \mathrm{Sum.inl} = z \circ \mathrm{Sum.inl}$. -/
theorem fromCols_mulVec_kept_iff {k ell n_e : ℕ}
    (C₁ : Matrix (Fin n_e) (Fin k) ℝ)
    {C₂ : Matrix (Fin n_e) (Fin (ell - k)) ℝ}
    {Qbar₁ : Matrix (Fin (ell - k)) (Fin n_e) ℝ}
    {Qbar₂ : Matrix (Fin (ell - k)) (Fin (ell - k - n_e)) ℝ}
    {Rbar₁ : Matrix (Fin n_e) (Fin n_e) ℝ}
    (hQbar₁ : Qbar₁ᵀ * Qbar₁ = 1) (hQbar₁₂ : Qbar₁ᵀ * Qbar₂ = 0)
    (hproj : Qbar₁ * Qbar₁ᵀ + Qbar₂ * Qbar₂ᵀ = 1)
    (hRbar₁ : IsUnit Rbar₁) (hC₂T : C₂ᵀ = Qbar₁ * Rbar₁)
    (e : Fin n_e → ℝ) (z : Fin k ⊕ Fin (ell - k) → ℝ) :
    fromCols C₁ C₂ *ᵥ z = e ↔
      ∃ s : Fin k ⊕ Fin (ell - k - n_e) → ℝ,
        z = qTwoKept C₁ Qbar₁ Qbar₂ Rbar₁ *ᵥ s + zBarKept Qbar₁ Rbar₁ e ∧
          s ∘ Sum.inl = z ∘ Sum.inl := by
  let z₁ : Fin k → ℝ := z ∘ Sum.inl
  let z₂ : Fin (ell - k) → ℝ := z ∘ Sum.inr
  have hz_sum : z = Sum.elim z₁ z₂ := by ext (i | j) <;> rfl
  refine ⟨fun hz ↦ ?_, ?_⟩
  · have hz' : C₂ *ᵥ z₂ = e - C₁ *ᵥ z₁ := by
      rw [hz_sum, fromCols_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr] at hz
      exact eq_sub_of_add_eq' hz
    obtain ⟨_, hz₂_eq⟩ := eq_zOfS_of_mulVec_eq hproj hRbar₁ hC₂T hz'
    let s₂ : Fin (ell - k - n_e) → ℝ := Qbar₂ᵀ *ᵥ z₂
    refine ⟨Sum.elim z₁ s₂, ?_, rfl⟩
    rw [hz_sum, qTwoKept_def, zBarKept_def, fromBlocks_mulVec,
      Sum.elim_comp_inl, Sum.elim_comp_inr]
    ext (i | j)
    · simp
    · simp only [Sum.elim_inr, Pi.add_apply, Matrix.neg_mulVec, Pi.neg_apply]
      have hj := congrFun hz₂_eq j
      rw [zOfS_def, zBar_def, sBar_def, mulVec_sub, mulVec_sub] at hj
      have hmul : (Qbar₁ * (Rbar₁ᵀ)⁻¹ * C₁) *ᵥ z₁ = Qbar₁ *ᵥ ((Rbar₁ᵀ)⁻¹ *ᵥ (C₁ *ᵥ z₁)) := by
        simp only [mulVec_mulVec, Matrix.mul_assoc]
      rw [hmul]
      simp only [Pi.add_apply, Pi.sub_apply] at hj
      change z₂ j = -(Qbar₁ *ᵥ ((Rbar₁ᵀ)⁻¹ *ᵥ (C₁ *ᵥ z₁))) j + (Qbar₂ *ᵥ s₂) j +
        (Qbar₁ *ᵥ ((Rbar₁ᵀ)⁻¹ *ᵥ e)) j
      linarith
  · rintro ⟨s, rfl, -⟩
    rw [mulVec_add, mulVec_mulVec, fromCols_mul_qTwoKept C₁ hQbar₁ hQbar₁₂ hRbar₁ hC₂T,
      zero_mulVec, zero_add, fromCols_mulVec_zBarKept C₁ hQbar₁ hRbar₁ hC₂T e]

/-- Weighted sample scaling $\begin{bmatrix} z_1 \\ s_2 \end{bmatrix} \mapsto
\begin{bmatrix} \tau z_1 \\ s_2 \end{bmatrix}$ emphasizing the preserved $z_1$-components during
SVD reduction (`sec:z1`). -/
def scaleKept {k r₂ : ℕ} (τ : ℝ) (s : Fin k ⊕ Fin r₂ → ℝ) : Fin k ⊕ Fin r₂ → ℝ :=
  Sum.elim (τ • (s ∘ Sum.inl)) (s ∘ Sum.inr)

/-- Inverse bias rescaling $\begin{bmatrix} \phi_{0,1} \\ \phi_{0,2} \end{bmatrix} \mapsto
\begin{bmatrix} \tau^{-1} \phi_{0,1} \\ \phi_{0,2} \end{bmatrix}$ dividing the first $k$ components
by $\tau$ (`sec:z1`). -/
noncomputable def unscaleKept {k r₂ : ℕ} (τ : ℝ) (φ₀ : Fin k ⊕ Fin r₂ → ℝ) :
    Fin k ⊕ Fin r₂ → ℝ :=
  Sum.elim (τ⁻¹ • (φ₀ ∘ Sum.inl)) (φ₀ ∘ Sum.inr)

/-- Definitional formula for `scaleKept`. -/
theorem scaleKept_def {k r₂ : ℕ} (τ : ℝ) (s : Fin k ⊕ Fin r₂ → ℝ) :
    scaleKept τ s = Sum.elim (τ • (s ∘ Sum.inl)) (s ∘ Sum.inr) := rfl

/-- Definitional formula for `unscaleKept`. -/
theorem unscaleKept_def {k r₂ : ℕ} (τ : ℝ) (φ₀ : Fin k ⊕ Fin r₂ → ℝ) :
    unscaleKept τ φ₀ = Sum.elim (τ⁻¹ • (φ₀ ∘ Sum.inl)) (φ₀ ∘ Sum.inr) := rfl

/-- For $\tau > 1$, `unscaleKept τ` is the left inverse of `scaleKept τ`. -/
theorem unscaleKept_scaleKept {k r₂ : ℕ} {τ : ℝ} (hτ : 1 < τ)
    (s : Fin k ⊕ Fin r₂ → ℝ) :
    unscaleKept τ (scaleKept τ s) = s := by
  have hne : τ ≠ 0 := (zero_lt_one.trans hτ).ne'
  ext (i | j)
  · simp only [unscaleKept_def, scaleKept_def, Sum.elim_inl, Function.comp_apply, Pi.smul_apply,
      smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  · simp [unscaleKept_def, scaleKept_def]

/-- For $\tau > 1$, `unscaleKept τ` is the right inverse of `scaleKept τ`. -/
theorem scaleKept_unscaleKept {k r₂ : ℕ} {τ : ℝ} (hτ : 1 < τ)
    (φ₀ : Fin k ⊕ Fin r₂ → ℝ) :
    scaleKept τ (unscaleKept τ φ₀) = φ₀ := by
  have hne : τ ≠ 0 := (zero_lt_one.trans hτ).ne'
  ext (i | j)
  · simp only [scaleKept_def, unscaleKept_def, Sum.elim_inl, Function.comp_apply, Pi.smul_apply,
      smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  · simp [scaleKept_def, unscaleKept_def]

/-- **Extended QR factorization with slack variables (`eq:extQR`)**: if $C^\top = Q R$ with
$Q \in \mathrm{O}(\ell)$, then the slack-extended equality matrix $[C\ 0_{n_\zeta}]$ satisfies
$[C\ 0_{n_\zeta}]^\top = \begin{bmatrix} Q & 0 \\ 0 & I_{n_\zeta} \end{bmatrix}
\begin{bmatrix} R \\ 0 \end{bmatrix}$ with orthogonal block factor
$\begin{bmatrix} Q & 0 \\ 0 & I_{n_\zeta} \end{bmatrix}$. -/
theorem extQR_factorization {n_e ell n_zeta : ℕ}
    {C : Matrix (Fin n_e) (Fin ell) ℝ} {Q : Matrix (Fin ell) (Fin ell) ℝ}
    {R : Matrix (Fin ell) (Fin n_e) ℝ}
    (hQ : Q ∈ unitaryGroup (Fin ell) ℝ) (hQR : Cᵀ = Q * R) :
    let Q_ext : Matrix (Fin ell ⊕ Fin n_zeta) (Fin ell ⊕ Fin n_zeta) ℝ :=
      fromBlocks Q 0 0 (1 : Matrix (Fin n_zeta) (Fin n_zeta) ℝ)
    Q_ext ∈ unitaryGroup (Fin ell ⊕ Fin n_zeta) ℝ ∧
      (fromCols C (0 : Matrix (Fin n_e) (Fin n_zeta) ℝ))ᵀ =
        Q_ext * fromRows R (0 : Matrix (Fin n_zeta) (Fin n_e) ℝ) := by
  intro Q_ext
  have hQ_orth : Qᵀ * Q = 1 := by
    simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      mem_unitaryGroup_iff'.mp hQ
  refine ⟨?_, ?_⟩
  · rw [mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
    dsimp only [Q_ext]
    rw [fromBlocks_transpose, fromBlocks_multiply]
    simp [hQ_orth, ← fromBlocks_one]
  · dsimp only [Q_ext]
    rw [transpose_fromCols, transpose_zero, fromBlocks_mul_fromRows]
    simp [hQR]

/-- **Slack-variable freedom under equality elimination (`eq:extQR`)**: $[C\ 0_{n_\zeta}]
\begin{bmatrix} z \\ \zeta \end{bmatrix} = e$ holds if and only if $z = Q_2 s + \bar z$ for some
$s \in \mathbb{R}^{n_r}$, leaving the slack vector $\zeta \in \mathbb{R}^{n_\zeta}$ completely
unconstrained. -/
theorem fromCols_zero_mulVec_eq_iff {n_e ell n_r n_zeta : ℕ}
    {C : Matrix (Fin n_e) (Fin ell) ℝ}
    {Q₁ : Matrix (Fin ell) (Fin n_e) ℝ}
    {Q₂ : Matrix (Fin ell) (Fin n_r) ℝ}
    {R₁ : Matrix (Fin n_e) (Fin n_e) ℝ}
    (hQ₁ : Q₁ᵀ * Q₁ = 1) (hQ₁₂ : Q₁ᵀ * Q₂ = 0)
    (hproj : Q₁ * Q₁ᵀ + Q₂ * Q₂ᵀ = 1) (hR₁ : IsUnit R₁) (hCT : Cᵀ = Q₁ * R₁)
    (e : Fin n_e → ℝ) (z : Fin ell → ℝ) (ζ : Fin n_zeta → ℝ) :
    fromCols C (0 : Matrix (Fin n_e) (Fin n_zeta) ℝ) *ᵥ Sum.elim z ζ = e ↔
      ∃ s : Fin n_r → ℝ, z = zOfS Q₁ Q₂ R₁ e s := by
  rw [fromCols_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, add_zero,
    mulVec_eq_iff_exists_zOfS hQ₁ hQ₁₂ hproj hR₁ hCT e z]

end VariablePreservationAndSlack

/-! ### 3. Non-Degenerate Intended-Domain Benchmark Witness (`ell = 3, n_e = 1`) -/

section ConcreteWitness

/-- **Concrete non-degenerate `ell = 3, n_e = 1` QR elimination witness**: for the non-unit equality
matrix $C = \begin{bmatrix} 3 & 4 & 0 \end{bmatrix}$ and $e = [10]$, explicit orthogonal factors
$Q_1 \in \mathbb{R}^{3 \times 1}$, $Q_2 \in \mathbb{R}^{3 \times 2}$, and $R_1 = [5]$ satisfy
$C \bar z = e$ ($\bar z = [6/5, 8/5, 0]^\top$), $C Q_2 = 0$, $\bar z = C^+ e$, and exact
optimal-value preservation between the 3-variable equality-constrained CLS problem with
$A = I_3$, $b = [2, 3, 4]^\top$, $G = 0$, $g = 0$ and its 2-variable equality-free reduction. -/
theorem qr_eq_elim_fin_three_witness :
    let C : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of ![![3, 4, 0]]
    let e : Fin 1 → ℝ := ![10]
    let Q₁ : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of ![![3 / 5], ![4 / 5], ![0]]
    let Q₂ : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![-(4 / 5), 0], ![3 / 5, 0], ![0, 1]]
    let R₁ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![5]]
    let A : Matrix (Fin 3) (Fin 3) ℝ := 1
    let b : Fin 3 → ℝ := ![2, 3, 4]
    let G : Matrix (Fin 1) (Fin 3) ℝ := 0
    let g : Fin 1 → ℝ := 0
    let s_opt : Fin 2 → ℝ := ![1 / 5, 4]
    Q₁.IsUnitaryCols ∧ Q₂.IsUnitaryCols ∧ IsUnit R₁ ∧ Cᵀ = Q₁ * R₁ ∧
      zBar Q₁ R₁ e = ![6 / 5, 8 / 5, 0] ∧
      C *ᵥ zBar Q₁ R₁ e = e ∧
      C * Q₂ = 0 ∧
      zBar Q₁ R₁ e = C.pinv *ᵥ e ∧
      IsReducedCLSOpt (A * Q₂) (b - A *ᵥ zBar Q₁ R₁ e) (G * Q₂) (g - G *ᵥ zBar Q₁ R₁ e) s_opt ∧
      IsPCLSOpt A b C e G g (zOfS Q₁ Q₂ R₁ e s_opt) ∧
      pclsCost A b (zOfS Q₁ Q₂ R₁ e s_opt) =
        pclsCost (A * Q₂) (b - A *ᵥ zBar Q₁ R₁ e) s_opt := by
  intro C e Q₁ Q₂ R₁ A b G g s_opt
  have hQ₁ : Q₁.IsUnitaryCols := by
    rw [isUnitaryCols_iff]
    ext i j; fin_cases i; fin_cases j
    simp [Q₁, Matrix.mul_apply, Fin.sum_univ_three]; norm_num
  have hQ₂ : Q₂.IsUnitaryCols := by
    rw [isUnitaryCols_iff]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Q₂, Matrix.mul_apply, Fin.sum_univ_three]; norm_num
  have hQ₁_mul : Q₁ᵀ * Q₁ = 1 := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using isUnitaryCols_iff.mp hQ₁
  have hQ₁₂ : Q₁ᵀ * Q₂ = 0 := by
    ext i j; fin_cases i; fin_cases j <;>
      simp [Q₁, Q₂, Matrix.mul_apply, Fin.sum_univ_three]; norm_num
  have hproj : Q₁ * Q₁ᵀ + Q₂ * Q₂ᵀ = 1 := by
    ext i j; rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
    fin_cases i <;> fin_cases j <;> simp [Q₁, Q₂] <;> norm_num
  have hR₁_det : R₁.det = 5 := by simp [R₁]
  have hR₁ : IsUnit R₁ :=
    (isUnit_iff_isUnit_det R₁).mpr (hR₁_det ▸ (by norm_num : (5 : ℝ) ≠ 0).isUnit)
  have hCT : Cᵀ = Q₁ * R₁ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [C, Q₁, R₁, Matrix.mul_apply]
  have hR₁T_inv : (R₁ᵀ)⁻¹ = Matrix.of ![![(1 / 5 : ℝ)]] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i; fin_cases j; simp [R₁, Matrix.mul_apply]
  have hzBar : zBar Q₁ R₁ e = ![6 / 5, 8 / 5, 0] := by
    rw [zBar_def, sBar_def, hR₁T_inv]
    ext i; fin_cases i <;> simp [Q₁, e, mulVec, dotProduct] <;> norm_num
  have hCzBar : C *ᵥ zBar Q₁ R₁ e = e := mulVec_zBar hQ₁_mul hR₁ hCT e
  have hCQ₂ : C * Q₂ = 0 := mul_qTwo_eq_zero hQ₁₂ hCT
  have hpinv : zBar Q₁ R₁ e = C.pinv *ᵥ e := zBar_eq_pinv_mulVec hQ₁ hR₁ hCT e
  have hred_opt :
      IsReducedCLSOpt (A * Q₂) (b - A *ᵥ zBar Q₁ R₁ e) (G * Q₂) (g - G *ᵥ zBar Q₁ R₁ e) s_opt := by
    rw [isReducedCLSOpt_def]
    refine ⟨fun i ↦ by fin_cases i; simp [G, g], fun s' _ ↦ ?_⟩
    have hcost_opt : pclsCost (A * Q₂) (b - A *ᵥ zBar Q₁ R₁ e) s_opt = 32 / 25 := by
      rw [pclsCost_def, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp [A, Q₂, b, hzBar, s_opt, Real.norm_eq_abs, sq_abs]; norm_num
    rw [hcost_opt, pclsCost_def, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    have h0 : ((A * Q₂) *ᵥ s' - (b - A *ᵥ zBar Q₁ R₁ e)) 0 = -(4 / 5) * s' 0 - 4 / 5 := by
      simp [A, Q₂, b, hzBar, dotProduct]; ring
    have h1 : ((A * Q₂) *ᵥ s' - (b - A *ᵥ zBar Q₁ R₁ e)) 1 = (3 / 5) * s' 0 - 7 / 5 := by
      simp [A, Q₂, b, hzBar, dotProduct]; ring
    have h2 : ((A * Q₂) *ᵥ s' - (b - A *ᵥ zBar Q₁ R₁ e)) 2 = s' 1 - 4 := by
      simp [A, Q₂, b, hzBar, dotProduct]
    simp only [Real.norm_eq_abs, sq_abs, h0, h1, h2]
    have hsq :
        (-(4 / 5) * s' 0 - 4 / 5) ^ 2 + ((3 / 5) * s' 0 - 7 / 5) ^ 2 + (s' 1 - 4) ^ 2 =
          64 / 25 + (s' 0 - 1 / 5) ^ 2 + (s' 1 - 4) ^ 2 := by ring
    nlinarith [sq_nonneg (s' 0 - 1 / 5), sq_nonneg (s' 1 - 4)]
  have hpcls_opt : IsPCLSOpt A b C e G g (zOfS Q₁ Q₂ R₁ e s_opt) :=
    (isPCLSOpt_zOfS_iff hQ₁_mul hQ₁₂ hproj hR₁ hCT A b e G g s_opt).mpr hred_opt
  exact ⟨hQ₁, hQ₂, hR₁, hCT, hzBar, hCzBar, hCQ₂, hpinv, hred_opt, hpcls_opt,
    pclsCost_zOfS A b e s_opt⟩

end ConcreteWitness

end Papers.arxiv_2012_10423
