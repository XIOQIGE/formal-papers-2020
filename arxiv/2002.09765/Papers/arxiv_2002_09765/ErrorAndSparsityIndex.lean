module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfredo Nava-Tudela, "Predictive refinement
   methodology for compressed sensing imaging", arXiv:2002.09765 (v1),
   https://arxiv.org/abs/2002.09765. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2002_09765.Sparsity
public import Papers.arxiv_2002_09765.SinglePixelCamera

import Mathlib.Tactic.FinCases

/-!
# Error Analysis under Coefficient Truncation, Sparsity Index, and Predictive Refinement

This module formalizes orthogonal-transform truncation error analysis, mean squared error and peak
signal-to-noise ratio bounds in terms of weak-`ℓᵖ` quasi-norms and the sparsity functional, the
five-summand logarithmic decomposition of the PSNR lower bound, the two-dimensional DCT sparsity
index, and the reference-free compressed sensing refinement threshold rule from Alfredo
Nava-Tudela, *"Predictive refinement methodology for compressed sensing imaging"*,
`arXiv:2002.09765v1`, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `truncateSmallest`, `ordering_truncateSmallest`, `l0Count_truncateSmallest_le`: truncation of
  the `i₀` smallest-magnitude entries of `x : EuclideanSpace ℝ (Fin n)` and its rearrangement.
* `mse`, `mse_pos_iff`, `psnr`, `norm_sub_toEuclideanLin_transpose`,
  `norm_sub_toEuclideanLin_inv`, `mse_toEuclideanLin_transpose`, `mse_toEuclideanLin_inv`: mean
  squared error, peak signal-to-noise ratio, and orthogonal synthesis error isometries.
* `norm_sub_truncateSmallest_sq`, `norm_sub_truncateSmallest_sq_le`, `rpow_sqrt_norm_sub_lt`,
  `ordering_iStar_rpow_eq`, `norm_sub_lt_of_truncateSmallest`, `mse_lt_of_truncateSmallest`,
  `mse_lt_sparsity_of_truncateSmallest`, `psnrSparsityLowerBound`,
  `psnr_gt_weakLpNorm_of_truncateSmallest`, `psnr_gt_of_truncateSmallest`: truncation error
  identities, MSE upper bounds, and PSNR lower bounds.
* `psnrSigma1`, `psnrSigma2`, `psnrSigma3`, `psnrSigma4`, `psnrSigma5`,
  `psnrSparsityLowerBound_eq_sum_sigmas`, and termwise sign, boundary, monotonicity, and limit
  theorems, together with the `2 × 2` 2D-DCT witness `exists_dct2_psnr_gt_witness`.
* `sparsityIndex`, `sparsityIndex_bounds`, `sparsityIndex_mem_Icc`,
  `sparsityIndex_unstackCols_idct2SynthesisMatrix`, `sub_le_zeroEntryCount_and_pos`,
  `exists_ompRun_zeroEntryCount_bounds`, `psnrApproxBound`,
  `psnrApproxBound_eq_psnrSparsityLowerBound`, `strictAntiOn_psnrApproxBound`,
  `RefinementHypothesis`, `IsTypeIError`, `IsTypeIIError`, `le_iff_le_iff_refinementHypothesis`,
  `quality_of_typeI_and_typeII`, `refinementHypothesis_trichotomy`: two-dimensional DCT sparsity
  index and reference-free predictive refinement decision rule.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2002_09765

/-! ### Truncation of smallest-magnitude coordinates and ordering preservation -/

/-- Truncation operator `x̃` zeroing out the `i₀` smallest-magnitude entries of `x`. -/
def truncateSmallest {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i₀ : ℕ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun j : Fin n ↦ if ((absSortPerm x).symm j).1 < i₀ then 0 else x j)

/-- Definitional unfolding of `truncateSmallest`. -/
theorem truncateSmallest_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i₀ : ℕ) :
    truncateSmallest x i₀ =
      WithLp.toLp 2 (fun j : Fin n ↦ if ((absSortPerm x).symm j).1 < i₀ then 0 else x j) := rfl

/-- Coordinate evaluation of `truncateSmallest x i₀` at `j : Fin n`. -/
@[simp] theorem truncateSmallest_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i₀ : ℕ)
    (j : Fin n) :
    truncateSmallest x i₀ j = if ((absSortPerm x).symm j).1 < i₀ then 0 else x j := rfl

/-- Rearrangement formula for `truncateSmallest x i₀`: the first `i₀` ordered magnitudes vanish and
all remaining coordinates coincide with `ordering x`. -/
theorem ordering_truncateSmallest {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i₀ : ℕ) (k : Fin n) :
    ordering (truncateSmallest x i₀) k = if k.1 < i₀ then 0 else ordering x k := by
  let w : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 (fun m : Fin n ↦ if m.1 < i₀ then 0 else ordering x m)
  have hw : w = ordering (truncateSmallest x i₀) := by
    refine eq_ordering_iff_exists_perm_and_monotone.2 ⟨⟨absSortPerm x, fun m ↦ ?_⟩, ?_⟩
    · simp only [w, truncateSmallest_apply, Equiv.symm_apply_apply]
      split_ifs <;> simp [ordering_apply]
    · intro m₁ m₂ hm
      by_cases h₁ : m₁.1 < i₀ <;> by_cases h₂ : m₂.1 < i₀ <;> simp only [w, h₁, h₂, ↓reduceIte]
      · exact le_rfl
      · exact ordering_apply_nonneg x m₂
      · exact absurd (lt_of_le_of_lt (Fin.le_def.1 hm) h₂) h₁
      · exact monotone_ordering x hm
  exact (congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v k) hw).symm

/-- Zeroing out the `i₀` smallest-magnitude entries leaves at most `n - i₀` nonzero coordinates. -/
theorem l0Count_truncateSmallest_le {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i₀ : ℕ) :
    l0Count (truncateSmallest x i₀) ≤ n - i₀ := by
  rw [← l0Count_ordering, l0Count_def]
  by_cases hi₀ : i₀ < n
  · refine (Finset.card_le_card fun j hj ↦ ?_).trans_eq (Fin.card_Ici ⟨i₀, hi₀⟩)
    have hj0 := (Finset.mem_filter.1 hj).2
    rw [ordering_truncateSmallest] at hj0
    rw [Finset.mem_Ici, Fin.le_def]
    by_contra hlt
    have hlt' : j.1 < i₀ := not_le.1 hlt
    simp [hlt'] at hj0
  · have h0 : Finset.univ.filter (fun j : Fin n ↦ ordering (truncateSmallest x i₀) j ≠ 0) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun j _ ↦ by
        rw [ordering_truncateSmallest]
        have hj_lt : j.1 < i₀ := j.2.trans_le (not_lt.1 hi₀)
        simp [hj_lt]
    rw [h0, Finset.card_empty]; exact Nat.zero_le _

/-! ### Mean squared error, peak signal-to-noise ratio, and orthogonal error isometry -/

/-- Mean squared error `MSE(v, ṽ) = ‖v - ṽ‖² / n` on `EuclideanSpace ℝ (Fin n)`. -/
def mse {n : ℕ} (v vTilde : EuclideanSpace ℝ (Fin n)) : ℝ := ‖v - vTilde‖ ^ 2 / (n : ℝ)

/-- Definitional unfolding of `mse`. -/
theorem mse_def {n : ℕ} (v vTilde : EuclideanSpace ℝ (Fin n)) :
    mse v vTilde = ‖v - vTilde‖ ^ 2 / (n : ℝ) := rfl

/-- Nonnegativity of `mse v vTilde`. -/
theorem mse_nonneg {n : ℕ} (v vTilde : EuclideanSpace ℝ (Fin n)) : 0 ≤ mse v vTilde :=
  div_nonneg (sq_nonneg _) (Nat.cast_nonneg n)

/-- Mean squared error between any vector and itself is `0`. -/
@[simp] theorem mse_self {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) : mse v v = 0 := by simp [mse_def]

/-- For `[NeZero n]`, `0 < mse v vTilde` holds if and only if `v ≠ vTilde`. -/
theorem mse_pos_iff {n : ℕ} [NeZero n] {v vTilde : EuclideanSpace ℝ (Fin n)} :
    0 < mse v vTilde ↔ v ≠ vTilde := by
  rw [mse_def, div_pos_iff_of_pos_right (Nat.cast_pos.2 (NeZero.pos n)), sq_pos_iff,
    norm_ne_zero_iff, sub_ne_zero]

/-- Peak signal-to-noise ratio `PSNR(v, ṽ) = 10 log₁₀(maxVal² / MSE(v, ṽ))` in decibels. -/
def psnr {n : ℕ} (maxVal : ℝ) (v vTilde : EuclideanSpace ℝ (Fin n)) : ℝ :=
  10 * Real.logb 10 (maxVal ^ 2 / mse v vTilde)

/-- Definitional unfolding of `psnr`. -/
theorem psnr_def {n : ℕ} (maxVal : ℝ) (v vTilde : EuclideanSpace ℝ (Fin n)) :
    psnr maxVal v vTilde = 10 * Real.logb 10 (maxVal ^ 2 / mse v vTilde) := rfl

private lemma inv_eq_transpose_of_orthogonal {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : T ∈ Matrix.orthogonalGroup (Fin n) ℝ) : T⁻¹ = Tᵀ :=
  Matrix.inv_eq_left_inv (mul_eq_one_comm.1 ((Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).1 hT))

private lemma norm_toEuclideanLin_of_orthogonal {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : T ∈ Matrix.orthogonalGroup (Fin n) ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    ‖T.toEuclideanLin u‖ = ‖u‖ := by
  have hTtT : Tᵀ * T = 1 := mul_eq_one_comm.1 ((Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).1 hT)
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; congr 1
  calc ∑ i : Fin n, ‖T.toEuclideanLin u i‖ ^ 2
      = ∑ i : Fin n, (∑ j : Fin n, T i j * u j) * (∑ k : Fin n, T i k * u k) :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [Real.norm_eq_abs, sq_abs, sq]
          simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct]
    _ = ∑ j : Fin n, ∑ k : Fin n, u j * u k * (Tᵀ * T) j k := by
        simp_rw [Finset.sum_mul, Finset.mul_sum, Matrix.mul_apply, Matrix.transpose_apply]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = ∑ j : Fin n, ‖u j‖ ^ 2 := by simp [hTtT, Matrix.one_apply, Real.norm_eq_abs, sq]

/-- Orthogonal synthesis error isometry `‖v - Tᵀ x̃‖ = ‖T v - x̃‖` for `T ∈ orthogonalGroup`. -/
theorem norm_sub_toEuclideanLin_transpose {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : T ∈ Matrix.orthogonalGroup (Fin n) ℝ) (v xTilde : EuclideanSpace ℝ (Fin n)) :
    ‖v - Tᵀ.toEuclideanLin xTilde‖ = ‖T.toEuclideanLin v - xTilde‖ := by
  have hTTt : T * Tᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).1 hT
  have hx : T.toEuclideanLin (Tᵀ.toEuclideanLin xTilde) = xTilde := by
    ext i
    have hmul : (T.mulVec (Tᵀ.mulVec xTilde.ofLp)) i = ((T * Tᵀ).mulVec xTilde.ofLp) i := by
      rw [Matrix.mulVec_mulVec]
    simp [Matrix.toLpLin_apply, hTTt] at hmul ⊢
  rw [← norm_toEuclideanLin_of_orthogonal hT (v - Tᵀ.toEuclideanLin xTilde), map_sub, hx]

/-- Orthogonal synthesis error isometry `‖v - T⁻¹ x̃‖ = ‖T v - x̃‖` for `T ∈ orthogonalGroup`. -/
theorem norm_sub_toEuclideanLin_inv {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : T ∈ Matrix.orthogonalGroup (Fin n) ℝ) (v xTilde : EuclideanSpace ℝ (Fin n)) :
    ‖v - T⁻¹.toEuclideanLin xTilde‖ = ‖T.toEuclideanLin v - xTilde‖ := by
  rw [inv_eq_transpose_of_orthogonal hT, norm_sub_toEuclideanLin_transpose hT]

/-- Mean squared error invariance `MSE(v, Tᵀ x̃) = MSE(T v, x̃)` for orthogonal `T`. -/
theorem mse_toEuclideanLin_transpose {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : T ∈ Matrix.orthogonalGroup (Fin n) ℝ) (v xTilde : EuclideanSpace ℝ (Fin n)) :
    mse v (Tᵀ.toEuclideanLin xTilde) = mse (T.toEuclideanLin v) xTilde := by
  rw [mse_def, mse_def, norm_sub_toEuclideanLin_transpose hT]

/-- Mean squared error invariance `MSE(v, T⁻¹ x̃) = MSE(T v, x̃)` for orthogonal `T`. -/
theorem mse_toEuclideanLin_inv {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : T ∈ Matrix.orthogonalGroup (Fin n) ℝ) (v xTilde : EuclideanSpace ℝ (Fin n)) :
    mse v (T⁻¹.toEuclideanLin xTilde) = mse (T.toEuclideanLin v) xTilde := by
  rw [inv_eq_transpose_of_orthogonal hT, mse_toEuclideanLin_transpose hT]

/-! ### Truncation square error, `y_{i_⋆}^{p_⋆}`, MSE upper bounds, and PSNR lower bounds -/

private lemma card_filter_val_lt {n i₀ : ℕ} (hi₀ : i₀ ≤ n) :
    (Finset.univ.filter fun k : Fin n ↦ k.1 < i₀).card = i₀ := by
  conv_rhs => rw [← Fintype.card_fin i₀, ← Finset.card_univ]
  refine Finset.card_bij (fun k hk ↦ (⟨k.1, (Finset.mem_filter.1 hk).2⟩ : Fin i₀))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin i₀ → ℕ) h))
    fun m _ ↦ ⟨⟨m.1, m.2.trans_le hi₀⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, m.2⟩, Fin.ext rfl⟩

/-- Exact squared `ℓ²` truncation error
`‖x - truncateSmallest x i₀‖² = ∑_{k < i₀} (ordering x k)²`. -/
theorem norm_sub_truncateSmallest_sq {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i₀ : ℕ) :
    ‖x - truncateSmallest x i₀‖ ^ 2 =
      ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k.1 < i₀), ordering x k ^ 2 := by
  calc ‖x - truncateSmallest x i₀‖ ^ 2
      = ∑ j : Fin n, (x j - truncateSmallest x i₀ j) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]; simp [sq]
    _ = ∑ k : Fin n, (x (absSortPerm x k) - truncateSmallest x i₀ (absSortPerm x k)) ^ 2 :=
        (Equiv.sum_comp (absSortPerm x) (fun j ↦ (x j - truncateSmallest x i₀ j) ^ 2)).symm
    _ = ∑ k : Fin n, (if k.1 < i₀ then ordering x k ^ 2 else 0) :=
        Finset.sum_congr rfl fun k _ ↦ by
          rw [truncateSmallest_apply, Equiv.symm_apply_apply]
          split_ifs
          · rw [sub_zero, ← sq_abs, ordering_apply]
          · simp
    _ = ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k.1 < i₀), ordering x k ^ 2 :=
        (Finset.sum_filter _ _).symm

/-- Upper bound `‖x - truncateSmallest x i₀‖² ≤ i₀ * (ordering x (i₀ - 1))²` for `0 < i₀` and
`i₀ - 1 < n`. -/
theorem norm_sub_truncateSmallest_sq_le {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) {i₀ : ℕ}
    (hi₀_pos : 0 < i₀) (hi₀_lt : i₀ - 1 < n) :
    ‖x - truncateSmallest x i₀‖ ^ 2 ≤ (i₀ : ℝ) * ordering x ⟨i₀ - 1, hi₀_lt⟩ ^ 2 := by
  rw [norm_sub_truncateSmallest_sq]
  calc ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k.1 < i₀), ordering x k ^ 2
      ≤ ∑ _k ∈ Finset.univ.filter (fun k : Fin n ↦ k.1 < i₀),
          ordering x ⟨i₀ - 1, hi₀_lt⟩ ^ 2 :=
        Finset.sum_le_sum fun k hk ↦ pow_le_pow_left₀ (ordering_apply_nonneg x k)
          (monotone_ordering x (Fin.mk_le_mk.2 (by have := (Finset.mem_filter.1 hk).2; omega))) 2
    _ = (i₀ : ℝ) * ordering x ⟨i₀ - 1, hi₀_lt⟩ ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul, card_filter_val_lt (by omega)]

/-- Strict `p_⋆`-power truncation error bound `(√(‖v - ṽ‖²))^{p_⋆} < (√i₀)^{p_⋆} y_{i_⋆}^{p_⋆}` for
orthogonal `T`, `pStar ∈ (0, 1]`, and `0 < i₀ ≤ (iStar (T v) pStar).1`. -/
theorem rpow_sqrt_norm_sub_lt {n : ℕ} [NeZero n] {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : T ∈ Matrix.orthogonalGroup (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n))
    {pStar : ℝ} (hp : pStar ∈ Set.Ioc (0 : ℝ) 1) {i₀ : ℕ} (hi₀_pos : 0 < i₀)
    (hi₀ : i₀ ≤ (iStar (T.toEuclideanLin v) pStar).1) :
    let x := T.toEuclideanLin v
    let vTilde := Tᵀ.toEuclideanLin (truncateSmallest x i₀)
    (Real.sqrt (‖v - vTilde‖ ^ 2)) ^ pStar <
      Real.sqrt (i₀ : ℝ) ^ pStar * ordering x (iStar x pStar) ^ pStar := by
  intro x vTilde
  have hi₀_x : i₀ ≤ (iStar x pStar).1 := hi₀
  have hiStar_n : (iStar x pStar).1 < n := (iStar x pStar).2
  have hi₀_lt : i₀ - 1 < n := by omega
  have hord_lt : ordering x ⟨i₀ - 1, hi₀_lt⟩ < ordering x (iStar x pStar) :=
    ordering_lt_ordering_iStar (Fin.mk_lt_of_lt_val (by omega))
  have hsqrt_le : Real.sqrt (‖v - vTilde‖ ^ 2) ≤
      Real.sqrt (i₀ : ℝ) * ordering x ⟨i₀ - 1, hi₀_lt⟩ := by
    rw [norm_sub_toEuclideanLin_transpose hT]
    exact (Real.sqrt_le_sqrt (norm_sub_truncateSmallest_sq_le x hi₀_pos hi₀_lt)).trans_eq
      (by rw [Real.sqrt_mul (Nat.cast_nonneg i₀), Real.sqrt_sq (ordering_apply_nonneg x _)])
  have hsqrt_pos : 0 < Real.sqrt (i₀ : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hi₀_pos)
  calc (Real.sqrt (‖v - vTilde‖ ^ 2)) ^ pStar
      ≤ (Real.sqrt (i₀ : ℝ) * ordering x ⟨i₀ - 1, hi₀_lt⟩) ^ pStar :=
        Real.rpow_le_rpow (Real.sqrt_nonneg _) hsqrt_le hp.1.le
    _ = Real.sqrt (i₀ : ℝ) ^ pStar * ordering x ⟨i₀ - 1, hi₀_lt⟩ ^ pStar :=
        Real.mul_rpow hsqrt_pos.le (ordering_apply_nonneg x _)
    _ < Real.sqrt (i₀ : ℝ) ^ pStar * ordering x (iStar x pStar) ^ pStar :=
        mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (ordering_apply_nonneg x _) hord_lt hp.1)
          (Real.rpow_pos_of_pos hsqrt_pos pStar)

/-- Exact identity `ordering x (iStar x pStar) ^ pStar = ‖x‖_{wℓ^{pStar}}^{pStar} / (n - i_⋆)` for
`[NeZero n]` and `0 < pStar`. -/
theorem ordering_iStar_rpow_eq {n : ℕ} [NeZero n] (x : EuclideanSpace ℝ (Fin n))
    {pStar : ℝ} (hp : 0 < pStar) :
    ordering x (iStar x pStar) ^ pStar =
      weakLpNorm pStar x ^ pStar / ((n - (iStar x pStar).1 : ℕ) : ℝ) := by
  have hm_pos : 0 < ((n - (iStar x pStar).1 : ℕ) : ℝ) :=
    Nat.cast_pos.2 (Nat.sub_pos_of_lt (iStar x pStar).2)
  rw [eq_div_iff hm_pos.ne', mul_comm, sub_iStar_mul_ordering_rpow_eq x hp]

/-- Euclidean error bound `‖v - ṽ‖ < (√i₀ / (n - i_⋆)^{1/p_⋆}) ‖x‖_{wℓ^{p_⋆}}` under coefficient
truncation at `0 < i₀ ≤ (iStar x pStar).1`. -/
theorem norm_sub_lt_of_truncateSmallest {n : ℕ} [NeZero n] {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : T ∈ Matrix.orthogonalGroup (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n))
    {pStar : ℝ} (hp : pStar ∈ Set.Ioc (0 : ℝ) 1) {i₀ : ℕ} (hi₀_pos : 0 < i₀)
    (hi₀ : i₀ ≤ (iStar (T.toEuclideanLin v) pStar).1) :
    let x := T.toEuclideanLin v
    let vTilde := Tᵀ.toEuclideanLin (truncateSmallest x i₀)
    ‖v - vTilde‖ <
      Real.sqrt (i₀ : ℝ) / ((n - (iStar x pStar).1 : ℕ) : ℝ) ^ (1 / pStar) *
        weakLpNorm pStar x := by
  intro x vTilde
  have hm_pos : 0 < ((n - (iStar x pStar).1 : ℕ) : ℝ) :=
    Nat.cast_pos.2 (Nat.sub_pos_of_lt (iStar x pStar).2)
  have hrpow := rpow_sqrt_norm_sub_lt hT v hp hi₀_pos hi₀
  dsimp only at hrpow
  rw [Real.sqrt_sq (norm_nonneg _), ordering_iStar_rpow_eq x hp.1] at hrpow
  have hlt := Real.rpow_lt_rpow (Real.rpow_nonneg (norm_nonneg _) pStar) hrpow (one_div_pos.2 hp.1)
  have hsqrt_nn : 0 ≤ Real.sqrt (i₀ : ℝ) := Real.sqrt_nonneg _
  have hw_nn : 0 ≤ weakLpNorm pStar x := weakLpNorm_nonneg pStar x
  rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp.1.ne', Real.rpow_one,
    Real.mul_rpow (Real.rpow_nonneg hsqrt_nn _) (div_nonneg (Real.rpow_nonneg hw_nn _) hm_pos.le),
    ← Real.rpow_mul hsqrt_nn, mul_one_div_cancel hp.1.ne', Real.rpow_one,
    Real.div_rpow (Real.rpow_nonneg hw_nn _) hm_pos.le, ← Real.rpow_mul hw_nn,
    mul_one_div_cancel hp.1.ne', Real.rpow_one] at hlt
  simpa [mul_div_assoc, div_mul_eq_mul_div] using hlt

/-- Mean squared error upper bound `MSE(v, ṽ) < (i₀ / (n (n - i_⋆)^{2/p_⋆})) ‖x‖_{wℓ^{p_⋆}}²` under
coefficient truncation at `0 < i₀ ≤ (iStar x pStar).1`. -/
theorem mse_lt_of_truncateSmallest {n : ℕ} [NeZero n] {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : T ∈ Matrix.orthogonalGroup (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n))
    {pStar : ℝ} (hp : pStar ∈ Set.Ioc (0 : ℝ) 1) {i₀ : ℕ} (hi₀_pos : 0 < i₀)
    (hi₀ : i₀ ≤ (iStar (T.toEuclideanLin v) pStar).1) :
    let x := T.toEuclideanLin v
    let vTilde := Tᵀ.toEuclideanLin (truncateSmallest x i₀)
    mse v vTilde <
      (i₀ : ℝ) / ((n : ℝ) * ((n - (iStar x pStar).1 : ℕ) : ℝ) ^ (2 / pStar)) *
        weakLpNorm pStar x ^ 2 := by
  intro x vTilde
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.2 (NeZero.pos n)
  have hm_pos : 0 < ((n - (iStar x pStar).1 : ℕ) : ℝ) :=
    Nat.cast_pos.2 (Nat.sub_pos_of_lt (iStar x pStar).2)
  have hsq := pow_lt_pow_left₀ (norm_sub_lt_of_truncateSmallest hT v hp hi₀_pos hi₀)
    (norm_nonneg _) two_ne_zero
  have hrpow_sq : (((n - (iStar x pStar).1 : ℕ) : ℝ) ^ (1 / pStar)) ^ 2 =
      ((n - (iStar x pStar).1 : ℕ) : ℝ) ^ (2 / pStar) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hm_pos.le]; congr 1; ring
  rw [mul_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg i₀), hrpow_sq] at hsq
  exact (div_lt_div_of_pos_right hsq hn_pos).trans_eq (by ring)

/-- Sparsity-form MSE upper bound `MSE(v, ṽ) < (i₀ s(x)^{2/p_⋆}) / (n (n - i_⋆)^{2/p_⋆})` when
`sparsity x = sparsityOrderP pStar x`. -/
theorem mse_lt_sparsity_of_truncateSmallest {n : ℕ} [NeZero n] {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : T ∈ Matrix.orthogonalGroup (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n))
    {pStar : ℝ} (hp : pStar ∈ Set.Ioc (0 : ℝ) 1)
    (hsp : sparsity (T.toEuclideanLin v) = sparsityOrderP pStar (T.toEuclideanLin v))
    {i₀ : ℕ} (hi₀_pos : 0 < i₀) (hi₀ : i₀ ≤ (iStar (T.toEuclideanLin v) pStar).1) :
    let x := T.toEuclideanLin v
    let vTilde := Tᵀ.toEuclideanLin (truncateSmallest x i₀)
    mse v vTilde <
      (i₀ : ℝ) * sparsity x ^ (2 / pStar) /
        ((n : ℝ) * ((n - (iStar x pStar).1 : ℕ) : ℝ) ^ (2 / pStar)) := by
  intro x vTilde
  have hsp_sq : sparsity x ^ (2 / pStar) = weakLpNorm pStar x ^ 2 := by
    rw [hsp, sparsityOrderP_def, ← Real.rpow_mul (weakLpNorm_nonneg pStar x),
      mul_div_cancel₀ 2 hp.1.ne', Real.rpow_two]
  rw [hsp_sq, ← div_mul_eq_mul_div]
  exact mse_lt_of_truncateSmallest hT v hp hi₀_pos hi₀

/-- Analytic PSNR lower-bound formula
`10 log₁₀((n (n - iStarIdx)^{2/pStar} maxVal²) / (i₀ s^{2/pStar}))` in decibels. -/
def psnrSparsityLowerBound (n iStarIdx i₀ : ℕ) (pStar maxVal s : ℝ) : ℝ :=
  10 * Real.logb 10
    ((n : ℝ) * ((n - iStarIdx : ℕ) : ℝ) ^ (2 / pStar) * maxVal ^ 2 /
      ((i₀ : ℝ) * s ^ (2 / pStar)))

/-- Definitional unfolding of `psnrSparsityLowerBound`. -/
theorem psnrSparsityLowerBound_def (n iStarIdx i₀ : ℕ) (pStar maxVal s : ℝ) :
    psnrSparsityLowerBound n iStarIdx i₀ pStar maxVal s =
      10 * Real.logb 10
        ((n : ℝ) * ((n - iStarIdx : ℕ) : ℝ) ^ (2 / pStar) * maxVal ^ 2 /
          ((i₀ : ℝ) * s ^ (2 / pStar))) := rfl

/-- Weak-`ℓᵖ` PSNR lower bound
`10 log₁₀((n (n - i_⋆)^{2/p_⋆} maxVal²) / (i₀ ‖x‖_{wℓ^{p_⋆}}²)) < PSNR(v, ṽ)` when `0 < maxVal`
and `0 < MSE(v, ṽ)`. -/
theorem psnr_gt_weakLpNorm_of_truncateSmallest {n : ℕ} [NeZero n] {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : T ∈ Matrix.orthogonalGroup (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n))
    {pStar maxVal : ℝ} (hp : pStar ∈ Set.Ioc (0 : ℝ) 1) {i₀ : ℕ} (hi₀_pos : 0 < i₀)
    (hi₀ : i₀ ≤ (iStar (T.toEuclideanLin v) pStar).1) (hmax : 0 < maxVal)
    (hmse : 0 < mse v (Tᵀ.toEuclideanLin (truncateSmallest (T.toEuclideanLin v) i₀))) :
    let x := T.toEuclideanLin v
    let vTilde := Tᵀ.toEuclideanLin (truncateSmallest x i₀)
    10 * Real.logb 10
        ((n : ℝ) * ((n - (iStar x pStar).1 : ℕ) : ℝ) ^ (2 / pStar) * maxVal ^ 2 /
          ((i₀ : ℝ) * weakLpNorm pStar x ^ 2)) <
      psnr maxVal v vTilde := by
  intro x vTilde
  have hD_pos : 0 < (n : ℝ) * ((n - (iStar x pStar).1 : ℕ) : ℝ) ^ (2 / pStar) :=
    mul_pos (Nat.cast_pos.2 (NeZero.pos n))
      (Real.rpow_pos_of_pos (Nat.cast_pos.2 (Nat.sub_pos_of_lt (iStar x pStar).2)) _)
  have hmse_lt : mse v vTilde < ((i₀ : ℝ) * weakLpNorm pStar x ^ 2) /
      ((n : ℝ) * ((n - (iStar x pStar).1 : ℕ) : ℝ) ^ (2 / pStar)) :=
    (mse_lt_of_truncateSmallest hT v hp hi₀_pos hi₀).trans_eq (div_mul_eq_mul_div _ _ _)
  have hB_pos : 0 < (i₀ : ℝ) * weakLpNorm pStar x ^ 2 := by
    by_contra hle
    exact (hmse.trans hmse_lt).not_ge (div_nonpos_of_nonpos_of_nonneg (not_lt.1 hle) hD_pos.le)
  have harg_lt : (n : ℝ) * ((n - (iStar x pStar).1 : ℕ) : ℝ) ^ (2 / pStar) * maxVal ^ 2 /
      ((i₀ : ℝ) * weakLpNorm pStar x ^ 2) < maxVal ^ 2 / mse v vTilde := by
    calc (n : ℝ) * ((n - (iStar x pStar).1 : ℕ) : ℝ) ^ (2 / pStar) * maxVal ^ 2 /
            ((i₀ : ℝ) * weakLpNorm pStar x ^ 2)
        = maxVal ^ 2 / (((i₀ : ℝ) * weakLpNorm pStar x ^ 2) /
            ((n : ℝ) * ((n - (iStar x pStar).1 : ℕ) : ℝ) ^ (2 / pStar))) := by
          rw [div_div_eq_mul_div, mul_comm (maxVal ^ 2)]
      _ < maxVal ^ 2 / mse v vTilde := div_lt_div_of_pos_left (sq_pos_of_pos hmax) hmse hmse_lt
  rw [psnr_def]
  exact mul_lt_mul_of_pos_left
    (Real.logb_lt_logb (by norm_num) (div_pos (mul_pos hD_pos (sq_pos_of_pos hmax)) hB_pos)
      harg_lt) (by norm_num)

/-- Sparsity-form PSNR lower bound
`psnrSparsityLowerBound n (iStar x pStar).1 i₀ pStar maxVal (sparsity x) < psnr maxVal v vTilde`
when `sparsity x = sparsityOrderP pStar x`, `0 < maxVal`, and `0 < mse v vTilde`. -/
theorem psnr_gt_of_truncateSmallest {n : ℕ} [NeZero n] {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : T ∈ Matrix.orthogonalGroup (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n))
    {pStar maxVal : ℝ} (hp : pStar ∈ Set.Ioc (0 : ℝ) 1)
    (hsp : sparsity (T.toEuclideanLin v) = sparsityOrderP pStar (T.toEuclideanLin v))
    {i₀ : ℕ} (hi₀_pos : 0 < i₀) (hi₀ : i₀ ≤ (iStar (T.toEuclideanLin v) pStar).1)
    (hmax : 0 < maxVal)
    (hmse : 0 < mse v (Tᵀ.toEuclideanLin (truncateSmallest (T.toEuclideanLin v) i₀))) :
    let x := T.toEuclideanLin v
    let vTilde := Tᵀ.toEuclideanLin (truncateSmallest x i₀)
    psnrSparsityLowerBound n (iStar x pStar).1 i₀ pStar maxVal (sparsity x) <
      psnr maxVal v vTilde := by
  intro x vTilde
  have hsp_sq : sparsity x ^ (2 / pStar) = weakLpNorm pStar x ^ 2 := by
    rw [hsp, sparsityOrderP_def, ← Real.rpow_mul (weakLpNorm_nonneg pStar x),
      mul_div_cancel₀ 2 hp.1.ne', Real.rpow_two]
  rw [psnrSparsityLowerBound_def, hsp_sq]
  exact psnr_gt_weakLpNorm_of_truncateSmallest hT v hp hi₀_pos hi₀ hmax hmse

/-! ### Five-summand logarithmic decomposition of the PSNR lower bound and parameter behavior -/

/-- First PSNR lower-bound summand `σ₁ = -(20 / p_⋆) log₁₀(s / n)`. -/
def psnrSigma1 (n : ℕ) (pStar s : ℝ) : ℝ := -(20 / pStar) * Real.logb 10 (s / (n : ℝ))

/-- Definitional unfolding of `psnrSigma1`. -/
theorem psnrSigma1_def (n : ℕ) (pStar s : ℝ) :
    psnrSigma1 n pStar s = -(20 / pStar) * Real.logb 10 (s / (n : ℝ)) := rfl

/-- Second PSNR lower-bound summand `σ₂ = 10 ((p_⋆ - 2) / p_⋆) log₁₀(n)`. -/
def psnrSigma2 (n : ℕ) (pStar : ℝ) : ℝ := 10 * ((pStar - 2) / pStar) * Real.logb 10 (n : ℝ)

/-- Definitional unfolding of `psnrSigma2`. -/
theorem psnrSigma2_def (n : ℕ) (pStar : ℝ) :
    psnrSigma2 n pStar = 10 * ((pStar - 2) / pStar) * Real.logb 10 (n : ℝ) := rfl

/-- Third PSNR lower-bound summand `σ₃ = (20 / p_⋆) log₁₀(n - i_⋆)` (0-based index `iStarIdx`). -/
def psnrSigma3 (n iStarIdx : ℕ) (pStar : ℝ) : ℝ :=
  (20 / pStar) * Real.logb 10 ((n - iStarIdx : ℕ) : ℝ)

/-- Definitional unfolding of `psnrSigma3`. -/
theorem psnrSigma3_def (n iStarIdx : ℕ) (pStar : ℝ) :
    psnrSigma3 n iStarIdx pStar = (20 / pStar) * Real.logb 10 ((n - iStarIdx : ℕ) : ℝ) := rfl

/-- Fourth PSNR lower-bound summand `σ₄ = 20 log₁₀(maxVal)`. -/
def psnrSigma4 (maxVal : ℝ) : ℝ := 20 * Real.logb 10 maxVal

/-- Definitional unfolding of `psnrSigma4`. -/
theorem psnrSigma4_def (maxVal : ℝ) : psnrSigma4 maxVal = 20 * Real.logb 10 maxVal := rfl

/-- Fifth PSNR lower-bound summand `σ₅ = -10 log₁₀(i₀)`. -/
def psnrSigma5 (i₀ : ℕ) : ℝ := -10 * Real.logb 10 (i₀ : ℝ)

/-- Definitional unfolding of `psnrSigma5`. -/
theorem psnrSigma5_def (i₀ : ℕ) : psnrSigma5 i₀ = -10 * Real.logb 10 (i₀ : ℝ) := rfl

/-- Exact five-summand logarithmic decomposition
`psnrSparsityLowerBound = σ₁ + σ₂ + σ₃ + σ₄ + σ₅` for positive arguments. -/
theorem psnrSparsityLowerBound_eq_sum_sigmas {n iStarIdx i₀ : ℕ} {pStar maxVal s : ℝ}
    (hn : 0 < n) (hiStar : iStarIdx < n) (hi₀ : 0 < i₀) (hp : 0 < pStar)
    (hmax : 0 < maxVal) (hs : 0 < s) :
    psnrSparsityLowerBound n iStarIdx i₀ pStar maxVal s =
      psnrSigma1 n pStar s + psnrSigma2 n pStar + psnrSigma3 n iStarIdx pStar +
        psnrSigma4 maxVal + psnrSigma5 i₀ := by
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.2 hn
  have hmR : 0 < ((n - iStarIdx : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.sub_pos_of_lt hiStar)
  have hiR : 0 < (i₀ : ℝ) := Nat.cast_pos.2 hi₀
  have hm_rpow : 0 < ((n - iStarIdx : ℕ) : ℝ) ^ (2 / pStar) := Real.rpow_pos_of_pos hmR _
  have hs_rpow : 0 < s ^ (2 / pStar) := Real.rpow_pos_of_pos hs _
  have hlog10 : Real.log 10 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  simp only [psnrSparsityLowerBound_def, psnrSigma1_def, psnrSigma2_def, psnrSigma3_def,
    psnrSigma4_def, psnrSigma5_def, Real.logb]
  rw [Real.log_div (mul_pos (mul_pos hnR hm_rpow) (sq_pos_of_pos hmax)).ne'
      (mul_pos hiR hs_rpow).ne',
    Real.log_mul (mul_pos hnR hm_rpow).ne' (sq_pos_of_pos hmax).ne',
    Real.log_mul hnR.ne' hm_rpow.ne', Real.log_mul hiR.ne' hs_rpow.ne',
    Real.log_rpow hmR, Real.log_rpow hs, Real.log_pow, Real.log_div hs.ne' hnR.ne']
  have hp_ne : pStar ≠ 0 := hp.ne'
  field_simp [hp_ne, hlog10]; ring

/-- For `0 < n`, `pStar ∈ (0, 1]`, and `0 < s ≤ n`, `psnrSigma1 n pStar s` is nonnegative. -/
theorem psnrSigma1_nonneg {n : ℕ} {pStar s : ℝ} (hn : 0 < n) (hp : pStar ∈ Set.Ioc (0 : ℝ) 1)
    (hs_pos : 0 < s) (hs_le : s ≤ (n : ℝ)) : 0 ≤ psnrSigma1 n pStar s := by
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.2 hn
  have hlog_nonpos : Real.log (s / (n : ℝ)) ≤ 0 :=
    Real.log_nonpos (div_pos hs_pos hnR).le (div_le_one_of_le₀ hs_le hnR.le)
  rw [psnrSigma1_def]
  exact mul_nonneg_of_nonpos_of_nonpos (neg_lt_zero.2 (div_pos (by norm_num) hp.1)).le
    (div_nonpos_of_nonpos_of_nonneg hlog_nonpos (Real.log_pos (by norm_num)).le)

/-- At maximal sparsity `s = n` (`0 < n`), `psnrSigma1 n pStar n = 0`. -/
@[simp] theorem psnrSigma1_self_eq_zero {n : ℕ} (hn : 0 < n) (pStar : ℝ) :
    psnrSigma1 n pStar (n : ℝ) = 0 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  simp [psnrSigma1_def, Real.logb, hn0]

/-- As `s → 0⁺`, `psnrSigma1 n pStar s → +∞` for every `0 < n` and `0 < pStar`. -/
theorem tendsto_psnrSigma1_atTop {n : ℕ} {pStar : ℝ} (hn : 0 < n) (hp : 0 < pStar) :
    Filter.Tendsto (psnrSigma1 n pStar) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.2 hn
  have hc_pos : 0 < 20 / (pStar * Real.log 10) :=
    div_pos (by norm_num) (mul_pos hp (Real.log_pos (by norm_num)))
  rw [Filter.tendsto_atTop]
  intro B
  let M : ℝ := max 1 (Real.exp (B / (20 / (pStar * Real.log 10))))
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (div_pos hnR hM_pos)), self_mem_nhdsWithin]
    with s (hs_lt : s < (n : ℝ) / M) (hs_pos : 0 < s)
  have hM_lt : M < (n : ℝ) / s := by
    have hmul : s * M < (n : ℝ) := (lt_div_iff₀ hM_pos).1 hs_lt
    exact (lt_div_iff₀ hs_pos).2 (by linarith)
  have hexp_lt : Real.exp (B / (20 / (pStar * Real.log 10))) < (n : ℝ) / s :=
    lt_of_le_of_lt (le_max_right _ _) hM_lt
  have hlog_gt : B / (20 / (pStar * Real.log 10)) < Real.log ((n : ℝ) / s) := by
    rw [← Real.log_exp (B / (20 / (pStar * Real.log 10)))]
    exact Real.log_lt_log (Real.exp_pos _) hexp_lt
  have hval : psnrSigma1 n pStar s = (20 / (pStar * Real.log 10)) * Real.log ((n : ℝ) / s) := by
    rw [psnrSigma1_def, Real.logb, Real.log_div hs_pos.ne' hnR.ne',
      Real.log_div hnR.ne' hs_pos.ne']; ring
  rw [hval]
  exact ((div_lt_iff₀ hc_pos).1 hlog_gt).le.trans_eq (mul_comm _ _)

/-- For fixed `0 < n` and `0 < pStar`, `s ↦ psnrSigma1 n pStar s` is strictly decreasing on
`(0, ∞)`. -/
theorem strictAntiOn_psnrSigma1 {n : ℕ} {pStar : ℝ} (hn : 0 < n) (hp : 0 < pStar) :
    StrictAntiOn (psnrSigma1 n pStar) (Set.Ioi 0) := by
  intro s₁ hs₁ s₂ _ hlt
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.2 hn
  rw [psnrSigma1_def, psnrSigma1_def]
  exact mul_lt_mul_of_neg_left
    (Real.logb_lt_logb (by norm_num) (div_pos hs₁ hnR) (div_lt_div_of_pos_right hlt hnR))
    (neg_lt_zero.2 (div_pos (by norm_num) hp))

/-- For ambient dimension `1 < n` and `pStar ∈ (0, 1]`, `psnrSigma2 n pStar` is negative. -/
theorem psnrSigma2_neg {n : ℕ} {pStar : ℝ} (hn : 1 < n) (hp : pStar ∈ Set.Ioc (0 : ℝ) 1) :
    psnrSigma2 n pStar < 0 := by
  rw [psnrSigma2_def]
  exact mul_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (by norm_num) (div_neg_of_neg_of_pos (by linarith [hp.2]) hp.1))
    (Real.logb_pos (by norm_num) (Nat.one_lt_cast.2 hn))

/-- For fixed `pStar ∈ (0, 1]`, `psnrSigma2 n pStar` decreases strictly as `0 < n` increases. -/
theorem psnrSigma2_strictAnti_dim {m n : ℕ} {pStar : ℝ} (hp : pStar ∈ Set.Ioc (0 : ℝ) 1)
    (hm : 0 < m) (hmn : m < n) : psnrSigma2 n pStar < psnrSigma2 m pStar := by
  rw [psnrSigma2_def, psnrSigma2_def]
  exact mul_lt_mul_of_neg_left
    (Real.logb_lt_logb (by norm_num) (Nat.cast_pos.2 hm) (Nat.cast_lt.2 hmn))
    (mul_neg_of_pos_of_neg (by norm_num) (div_neg_of_neg_of_pos (by linarith [hp.2]) hp.1))

/-- For `iStarIdx < n` and `0 < pStar`, `psnrSigma3 n iStarIdx pStar` is nonnegative. -/
theorem psnrSigma3_nonneg {n iStarIdx : ℕ} {pStar : ℝ} (hi : iStarIdx < n) (hp : 0 < pStar) :
    0 ≤ psnrSigma3 n iStarIdx pStar := by
  rw [psnrSigma3_def]
  exact mul_nonneg (div_nonneg (by norm_num) hp.le)
    (Real.logb_nonneg (by norm_num) (Nat.one_le_cast.2 (Nat.sub_pos_of_lt hi)))

/-- For fixed `n` and `0 < pStar`, `psnrSigma3 n iStarIdx pStar` decreases strictly in
`iStarIdx`. -/
theorem psnrSigma3_strictAnti_iStar {n i₁ i₂ : ℕ} {pStar : ℝ} (hi₁₂ : i₁ < i₂) (hi₂ : i₂ < n)
    (hp : 0 < pStar) : psnrSigma3 n i₂ pStar < psnrSigma3 n i₁ pStar := by
  rw [psnrSigma3_def, psnrSigma3_def]
  exact mul_lt_mul_of_pos_left
    (Real.logb_lt_logb (by norm_num) (Nat.cast_pos.2 (Nat.sub_pos_of_lt hi₂))
      (Nat.cast_lt.2 (by omega)))
    (div_pos (by norm_num) hp)

/-- The dynamic-range summand `psnrSigma4` is strictly increasing on `(0, ∞)`. -/
theorem strictMonoOn_psnrSigma4 : StrictMonoOn psnrSigma4 (Set.Ioi 0) :=
  fun _ ha _ _ hab ↦ mul_lt_mul_of_pos_left (Real.logb_lt_logb (by norm_num) ha hab) (by norm_num)

/-- At `i₀ = 1`, the fifth summand `psnrSigma5 1` vanishes. -/
@[simp] theorem psnrSigma5_one_eq_zero : psnrSigma5 1 = 0 := by simp [psnrSigma5_def, Real.logb]

/-- The truncation-count summand `psnrSigma5 i₀` decreases strictly for `1 ≤ i₁ < i₂`. -/
theorem psnrSigma5_strictAnti {i₁ i₂ : ℕ} (hi₁ : 1 ≤ i₁) (hi₁₂ : i₁ < i₂) :
    psnrSigma5 i₂ < psnrSigma5 i₁ := by
  rw [psnrSigma5_def, psnrSigma5_def]
  exact mul_lt_mul_of_neg_left
    (Real.logb_lt_logb (by norm_num) (Nat.cast_pos.2 hi₁) (Nat.cast_lt.2 hi₁₂)) (by norm_num)

/-- Worst-case lower bound `-10 log₁₀(n) ≤ psnrSigma5 i₀` for `1 ≤ i₀ ≤ n`. -/
theorem psnrSigma5_ge_neg_ten_logb_dim {n i₀ : ℕ} (hi₁ : 1 ≤ i₀) (hi_le : i₀ ≤ n) :
    -10 * Real.logb 10 (n : ℝ) ≤ psnrSigma5 i₀ := by
  rw [psnrSigma5_def]
  exact mul_le_mul_of_nonpos_left
    (Real.logb_le_logb_of_le (by norm_num) (Nat.cast_pos.2 hi₁) (Nat.cast_le.2 hi_le))
    (by norm_num)

/-! ### Joint non-vacuity witness on a `2 × 2` two-dimensional DCT image block -/

/-- Concrete `2 × 2` image-block witness with orthogonal 2D-DCT analysis matrix
`T = (idct2SynthesisMatrix 2)ᵀ` simultaneously satisfying every hypothesis and the strict PSNR
inequality of `psnr_gt_of_truncateSmallest` at `i₀ = 2 ≤ (iStar x 1).1 = 3`. -/
theorem exists_dct2_psnr_gt_witness :
    ∃ (T : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℝ) (v : EuclideanSpace ℝ (Fin (2 * 2)))
      (pStar maxVal : ℝ) (i₀ : ℕ),
      let x := T.toEuclideanLin v
      let vTilde := Tᵀ.toEuclideanLin (truncateSmallest x i₀)
      T ∈ Matrix.orthogonalGroup (Fin (2 * 2)) ℝ ∧ pStar ∈ Set.Ioc (0 : ℝ) 1 ∧
        sparsity x = sparsityOrderP pStar x ∧ 0 < i₀ ∧ i₀ ≤ (iStar x pStar).1 ∧
        0 < maxVal ∧ 0 < mse v vTilde ∧
        psnrSparsityLowerBound (2 * 2) (iStar x pStar).1 i₀ pStar maxVal (sparsity x) <
          psnr maxVal v vTilde := by
  let A := idct2SynthesisMatrix 2
  have hAAt : A * Aᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff (Fin (2 * 2)) ℝ).1 (idct2SynthesisMatrix_mem_orthogonalGroup 2)
  have hAtA : Aᵀ * A = 1 := mul_eq_one_comm.1 hAAt
  have hT : Aᵀ ∈ Matrix.orthogonalGroup (Fin (2 * 2)) ℝ :=
    (Matrix.mem_orthogonalGroup_iff (Fin (2 * 2)) ℝ).2 (by simpa using hAtA)
  let x₀ : EuclideanSpace ℝ (Fin (2 * 2)) := WithLp.toLp 2 ![0, 1 / 16, 1 / 16, 1 / 2]
  let v := A.toEuclideanLin x₀
  have hx_eq : Aᵀ.toEuclideanLin v = x₀ := by
    ext i
    have hmul : (Aᵀ.mulVec (A.mulVec x₀.ofLp)) i = ((Aᵀ * A).mulVec x₀.ofLp) i := by
      rw [Matrix.mulVec_mulVec]
    simp [v, Matrix.toLpLin_apply, hAtA] at hmul ⊢
  have hord : ordering x₀ = x₀ := (eq_ordering_iff_exists_perm_and_monotone.2
    ⟨⟨Equiv.refl _, fun i ↦ by fin_cases i <;> norm_num [x₀]⟩,
      fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [x₀]⟩).symm
  have ht3 : tailGeCount (ordering x₀) (3 : Fin (2 * 2)) = 1 := by
    rw [tailGeCount_def, hord]
    have hf : Finset.univ.filter (fun j : Fin (2 * 2) ↦ x₀ 3 ≤ x₀ j) = {3} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      fin_cases j <;> norm_num [x₀]
    rw [hf]; rfl
  have hsp1 : sparsityOrderP 1 x₀ = 1 / 2 := by
    refine le_antisymm ?_ ?_
    · rw [sparsityOrderP_def, ← sub_iStar_mul_ordering_rpow_eq x₀ zero_lt_one, hord]
      generalize iStar x₀ 1 = k; fin_cases k <;> norm_num [x₀]
    · calc (1 / 2 : ℝ) = (tailGeCount (ordering x₀) 3 : ℝ) * ordering x₀ 3 ^ (1 : ℝ) := by
            rw [ht3, hord]; norm_num [x₀]
        _ ≤ sparsityOrderP 1 x₀ :=
            (mul_rpow_le_iStar x₀ 1 3).trans_eq (iStar_spec x₀ zero_lt_one)
  have hiStar : (iStar x₀ 1).1 = 3 := by
    have hspec := sub_iStar_mul_ordering_rpow_eq x₀ zero_lt_one
    rw [← sparsityOrderP_def, hsp1, hord] at hspec
    revert hspec; generalize iStar x₀ 1 = k
    fin_cases k <;> norm_num [x₀]
  have hsp_eq : sparsity x₀ = sparsityOrderP 1 x₀ := by
    refine le_antisymm (sparsity_le_sparsityOrderP x₀ ⟨zero_lt_one, le_rfl⟩)
      (le_sparsity_iff.2 fun p hp ↦ ?_)
    calc sparsityOrderP 1 x₀ = (1 / 2 : ℝ) ^ (1 : ℝ) := by rw [hsp1, Real.rpow_one]
      _ ≤ (1 / 2 : ℝ) ^ p := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hp.2
      _ = (tailGeCount (ordering x₀) 3 : ℝ) * ordering x₀ 3 ^ p := by rw [ht3, hord]; norm_num [x₀]
      _ ≤ sparsityOrderP p x₀ := (mul_rpow_le_iStar x₀ p 3).trans_eq (iStar_spec x₀ hp.1)
  have hmse_pos : 0 < mse v ((Aᵀ)ᵀ.toEuclideanLin (truncateSmallest (Aᵀ.toEuclideanLin v) 2)) := by
    rw [mse_toEuclideanLin_transpose hT, hx_eq, mse_def]
    refine div_pos ?_ (by norm_num)
    rw [norm_sub_truncateSmallest_sq, hord]
    have hmem1 : (1 : Fin (2 * 2)) ∈ Finset.univ.filter (fun k : Fin (2 * 2) ↦ k.1 < 2) := by
      decide
    exact lt_of_lt_of_le (by norm_num [x₀] : (0 : ℝ) < x₀ 1 ^ 2)
      (Finset.single_le_sum (fun k _ ↦ sq_nonneg (x₀ k)) hmem1)
  refine ⟨Aᵀ, v, 1, 2, 2, hT, ⟨zero_lt_one, le_rfl⟩, ?_, by decide, ?_, by norm_num, hmse_pos, ?_⟩
  · simpa [hx_eq] using hsp_eq
  · simp [hx_eq, hiStar]
  · exact psnr_gt_of_truncateSmallest hT v ⟨zero_lt_one, le_rfl⟩ (by simpa [hx_eq] using hsp_eq)
      (by decide) (by simp [hx_eq, hiStar]) (by norm_num) hmse_pos

/-! ### Two-dimensional DCT sparsity index and reference-free predictive refinement -/

/-- Two-dimensional DCT sparsity index `ℰ(V) = s(stackCols k l (dct2 V)) / (k * l)` of a matrix
`V : Matrix (Fin k) (Fin l) ℝ`. -/
def sparsityIndex {k l : ℕ} (V : Matrix (Fin k) (Fin l) ℝ) : ℝ :=
  sparsity (stackCols k l (dct2 V)) / ((k * l : ℕ) : ℝ)

/-- Definitional unfolding of `sparsityIndex`. -/
theorem sparsityIndex_def {k l : ℕ} (V : Matrix (Fin k) (Fin l) ℝ) :
    sparsityIndex V = sparsity (stackCols k l (dct2 V)) / ((k * l : ℕ) : ℝ) := rfl

/-- Unit-interval bounds `0 ≤ sparsityIndex V ≤ 1` for `[NeZero k] [NeZero l]`. -/
theorem sparsityIndex_bounds {k l : ℕ} [NeZero k] [NeZero l] (V : Matrix (Fin k) (Fin l) ℝ) :
    0 ≤ sparsityIndex V ∧ sparsityIndex V ≤ 1 := by
  have hkl_pos : 0 < ((k * l : ℕ) : ℝ) :=
    Nat.cast_pos.2 (Nat.mul_pos (NeZero.pos k) (NeZero.pos l))
  rw [sparsityIndex_def]
  refine ⟨div_nonneg (sparsity_nonneg _) hkl_pos.le, (div_le_one hkl_pos).2 ?_⟩
  have hl0 : l0Count (stackCols k l (dct2 V)) ≤ k * l :=
    (Finset.card_filter_le _ _).trans_eq (by simp)
  exact (sparsity_le_l0Count _).trans (Nat.cast_le.2 hl0)

/-- Membership form `sparsityIndex V ∈ Set.Icc 0 1` for `[NeZero k] [NeZero l]`. -/
theorem sparsityIndex_mem_Icc {k l : ℕ} [NeZero k] [NeZero l] (V : Matrix (Fin k) (Fin l) ℝ) :
    sparsityIndex V ∈ Set.Icc (0 : ℝ) 1 := sparsityIndex_bounds V

/-- Block reconstruction identity: for any DCT coefficient vector `xStar` and reconstructed `l × l`
block `Ṽ = unstackCols l l (A xStar)` under `A = idct2SynthesisMatrix l`,
`sparsityIndex Ṽ = sparsity xStar / l²`. -/
@[simp] theorem sparsityIndex_unstackCols_idct2SynthesisMatrix (l : ℕ)
    (xStar : EuclideanSpace ℝ (Fin (l * l))) :
    sparsityIndex (unstackCols l l ((idct2SynthesisMatrix l).toEuclideanLin xStar)) =
      sparsity xStar / ((l * l : ℕ) : ℝ) := by simp [sparsityIndex_def]

/-- Zero-entry lower bound for `K`-sparse reconstructions (`K < N`): if `l0Count xStar ≤ K`, then
`N - K ≤ N - l0Count xStar` and `0 < N - l0Count xStar`. -/
theorem sub_le_zeroEntryCount_and_pos {N K : ℕ} {xStar : EuclideanSpace ℝ (Fin N)}
    (hl0 : l0Count xStar ≤ K) (hKN : K < N) :
    N - K ≤ N - l0Count xStar ∧ 0 < N - l0Count xStar := by omega

/-- Orthogonal Matching Pursuit zero-entry guarantee: for any full-row-rank compressed sensing
matrix `Φ : Matrix (Fin K) (Fin N) ℝ` with `K < N` and tolerance `0 ≤ ε`, OMP halts at some step
`m ≤ K` whose solution `xStar = (ompRun Φ y ε m).x` satisfies `l0Count xStar ≤ K`,
`N - K ≤ N - l0Count xStar`, and `0 < N - l0Count xStar`. -/
theorem exists_ompRun_zeroEntryCount_bounds {K N : ℕ} {Φ : Matrix (Fin K) (Fin N) ℝ}
    (hΦ : Function.Surjective Φ.toEuclideanLin) (hKN : K < N) (y : EuclideanSpace ℝ (Fin K))
    {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ m ≤ K,
      let xStar := (ompRun Φ y ε m).x
      ‖y - Φ.toEuclideanLin xStar‖ ≤ ε ∧ l0Count xStar ≤ K ∧
        N - K ≤ N - l0Count xStar ∧ 0 < N - l0Count xStar := by
  rcases exists_ompRun_residual_le hΦ y hε with ⟨m, hm_rank, hres, hl0_m, _⟩
  rw [rank_eq_of_surjective_toEuclideanLin hΦ] at hm_rank
  have hl0 : l0Count (ompRun Φ y ε m).x ≤ K := hl0_m.trans hm_rank
  have hz := sub_le_zeroEntryCount_and_pos hl0 hKN
  exact ⟨m, hm_rank, hres, hl0, hz.1, hz.2⟩

/-- Reference-free PSNR lower-bound approximation evaluated from reconstructed quantities. -/
def psnrApproxBound (N iStarIdx l0 : ℕ) (pStar maxVal eVal : ℝ) : ℝ :=
  -(20 / pStar) * Real.logb 10 eVal + 10 * ((pStar - 2) / pStar) * Real.logb 10 (N : ℝ) +
    (20 / pStar) * Real.logb 10 ((N - iStarIdx : ℕ) : ℝ) + 20 * Real.logb 10 maxVal -
    10 * Real.logb 10 ((N - l0 : ℕ) : ℝ)

/-- Definitional unfolding of `psnrApproxBound`. -/
theorem psnrApproxBound_def (N iStarIdx l0 : ℕ) (pStar maxVal eVal : ℝ) :
    psnrApproxBound N iStarIdx l0 pStar maxVal eVal =
      -(20 / pStar) * Real.logb 10 eVal + 10 * ((pStar - 2) / pStar) * Real.logb 10 (N : ℝ) +
        (20 / pStar) * Real.logb 10 ((N - iStarIdx : ℕ) : ℝ) + 20 * Real.logb 10 maxVal -
        10 * Real.logb 10 ((N - l0 : ℕ) : ℝ) := rfl

/-- Identification of `psnrApproxBound N iStarIdx l0 pStar maxVal eVal` with
`psnrSparsityLowerBound N iStarIdx (N - l0) pStar maxVal (N * eVal)`. -/
theorem psnrApproxBound_eq_psnrSparsityLowerBound {N iStarIdx l0 : ℕ} {pStar maxVal eVal : ℝ}
    (hN : 0 < N) (hiStar : iStarIdx < N) (hl0 : l0 < N) (hp : 0 < pStar)
    (hmax : 0 < maxVal) (he : 0 < eVal) :
    psnrApproxBound N iStarIdx l0 pStar maxVal eVal =
      psnrSparsityLowerBound N iStarIdx (N - l0) pStar maxVal ((N : ℝ) * eVal) := by
  rw [psnrSparsityLowerBound_eq_sum_sigmas hN hiStar (Nat.sub_pos_of_lt hl0) hp hmax
    (mul_pos (Nat.cast_pos.2 hN) he)]
  simp only [psnrApproxBound_def, psnrSigma1_def, psnrSigma2_def, psnrSigma3_def, psnrSigma4_def,
    psnrSigma5_def, mul_div_cancel_left₀ eVal (Nat.cast_ne_zero.2 hN.ne')]
  ring

/-- Holding all other parameters fixed with `0 < pStar`, `eVal ↦ psnrApproxBound ... eVal` is
strictly decreasing on `(0, 1]`. -/
theorem strictAntiOn_psnrApproxBound (N iStarIdx l0 : ℕ) {pStar : ℝ} (hp : 0 < pStar)
    (maxVal : ℝ) :
    StrictAntiOn (fun eVal ↦ psnrApproxBound N iStarIdx l0 pStar maxVal eVal) (Set.Ioc 0 1) := by
  intro e₁ he₁ e₂ _ hlt
  have hterm : -(20 / pStar) * Real.logb 10 e₂ < -(20 / pStar) * Real.logb 10 e₁ :=
    mul_lt_mul_of_neg_left (Real.logb_lt_logb (by norm_num) he₁.1 hlt)
      (neg_lt_zero.2 (div_pos (by norm_num) hp))
  simp only [psnrApproxBound_def]; linarith

/-- Predictive refinement hypothesis `H : t₀ < eVal ↔ psnrVal < r₀` relating sparsity-index
exceedance above threshold `t₀` to PSNR falling below target `r₀`. -/
def RefinementHypothesis (t₀ r₀ eVal psnrVal : ℝ) : Prop := t₀ < eVal ↔ psnrVal < r₀

/-- Definitional unfolding of `RefinementHypothesis`. -/
theorem refinementHypothesis_def (t₀ r₀ eVal psnrVal : ℝ) :
    RefinementHypothesis t₀ r₀ eVal psnrVal = (t₀ < eVal ↔ psnrVal < r₀) := rfl

/-- Equivalence characterization of `RefinementHypothesis`. -/
@[simp] theorem refinementHypothesis_iff {t₀ r₀ eVal psnrVal : ℝ} :
    RefinementHypothesis t₀ r₀ eVal psnrVal ↔ (t₀ < eVal ↔ psnrVal < r₀) := Iff.rfl

/-- Type I (false-positive) prediction error `t₀ < eVal ∧ r₀ ≤ psnrVal`. -/
def IsTypeIError (t₀ r₀ eVal psnrVal : ℝ) : Prop := t₀ < eVal ∧ r₀ ≤ psnrVal

/-- Definitional unfolding of `IsTypeIError`. -/
theorem isTypeIError_def (t₀ r₀ eVal psnrVal : ℝ) :
    IsTypeIError t₀ r₀ eVal psnrVal = (t₀ < eVal ∧ r₀ ≤ psnrVal) := rfl

/-- Equivalence characterization of `IsTypeIError`. -/
@[simp] theorem isTypeIError_iff {t₀ r₀ eVal psnrVal : ℝ} :
    IsTypeIError t₀ r₀ eVal psnrVal ↔ t₀ < eVal ∧ r₀ ≤ psnrVal := Iff.rfl

/-- Type II (false-negative) prediction error `eVal ≤ t₀ ∧ psnrVal < r₀`. -/
def IsTypeIIError (t₀ r₀ eVal psnrVal : ℝ) : Prop := eVal ≤ t₀ ∧ psnrVal < r₀

/-- Definitional unfolding of `IsTypeIIError`. -/
theorem isTypeIIError_def (t₀ r₀ eVal psnrVal : ℝ) :
    IsTypeIIError t₀ r₀ eVal psnrVal = (eVal ≤ t₀ ∧ psnrVal < r₀) := rfl

/-- Equivalence characterization of `IsTypeIIError`. -/
@[simp] theorem isTypeIIError_iff {t₀ r₀ eVal psnrVal : ℝ} :
    IsTypeIIError t₀ r₀ eVal psnrVal ↔ eVal ≤ t₀ ∧ psnrVal < r₀ := Iff.rfl

/-- Equivalence between `eVal ≤ t₀ ↔ r₀ ≤ psnrVal` and `RefinementHypothesis t₀ r₀ eVal psnrVal`. -/
theorem le_iff_le_iff_refinementHypothesis (t₀ r₀ eVal psnrVal : ℝ) :
    (eVal ≤ t₀ ↔ r₀ ≤ psnrVal) ↔ RefinementHypothesis t₀ r₀ eVal psnrVal := by
  rw [refinementHypothesis_iff, ← not_lt (a := t₀), ← not_lt (a := psnrVal), not_iff_not]

/-- Benign quality guarantee under a Type I error (`r₀ ≤ psnrVal`) versus violation under
Type II (`psnrVal < r₀`). -/
theorem quality_of_typeI_and_typeII {t₀ r₀ eVal psnrVal : ℝ} :
    (IsTypeIError t₀ r₀ eVal psnrVal → r₀ ≤ psnrVal) ∧
      (IsTypeIIError t₀ r₀ eVal psnrVal → psnrVal < r₀) :=
  ⟨And.right, And.right⟩

/-- Exact pairwise-disjoint quadrant partition of `(eVal, psnrVal) ∈ ℝ × ℝ` around `(t₀, r₀)` into
`RefinementHypothesis`, `IsTypeIError` (first quadrant), and `IsTypeIIError` (third quadrant). -/
theorem refinementHypothesis_trichotomy (t₀ r₀ eVal psnrVal : ℝ) :
    (RefinementHypothesis t₀ r₀ eVal psnrVal ∨ IsTypeIError t₀ r₀ eVal psnrVal ∨
        IsTypeIIError t₀ r₀ eVal psnrVal) ∧
      ¬(RefinementHypothesis t₀ r₀ eVal psnrVal ∧ IsTypeIError t₀ r₀ eVal psnrVal) ∧
      ¬(RefinementHypothesis t₀ r₀ eVal psnrVal ∧ IsTypeIIError t₀ r₀ eVal psnrVal) ∧
      ¬(IsTypeIError t₀ r₀ eVal psnrVal ∧ IsTypeIIError t₀ r₀ eVal psnrVal) := by
  rcases lt_or_ge t₀ eVal with ht | ht <;> rcases lt_or_ge psnrVal r₀ with hr | hr <;>
    simp [RefinementHypothesis, IsTypeIError, IsTypeIIError, ht, hr, not_lt_of_ge, not_le_of_gt]

end Papers.arxiv_2002_09765
