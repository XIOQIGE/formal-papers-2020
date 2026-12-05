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
public import PaperLib.LinearAlgebra.Matrix.DiagDominant
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases

/-!
# Matrix Norms, Spectrum, Varah Bounds, and IMEX Boundedness

Analytical properties of the IMEX discretization: induced `ℓ_∞` norm vs. `gridMaxNorm`, cosine
spectrum of `neumannGhostDelta` and `imexMatrix` (plus `n_ξ = 2` counterexample to the `2 n_ξ`
denominator typo), strict row diagonal dominance and Varah's bound, uniform boundedness of
`imexSeq`, and discrete M-matrix comparison.

## Main declarations

* `Papers.arxiv_2003_12761.gridMaxNorm`, `Papers.arxiv_2003_12761.gridMaxNorm_le_norm`,
  `Papers.arxiv_2003_12761.norm_le_nat_mul_gridMaxNorm`: entrywise max-norm and `ℓ_∞` norm.
* `Papers.arxiv_2003_12761.neumannCosMode`, `Papers.arxiv_2003_12761.imexEigenvalue`,
  `Papers.arxiv_2003_12761.neumannGhostDelta_mulVec_cosMode`,
  `Papers.arxiv_2003_12761.imexMatrix_mulVec_cosMode`,
  `Papers.arxiv_2003_12761.paper_eigenvalue_formula_counterexample_n2`: spectrum and denominator
  counterexample.
* `Papers.arxiv_2003_12761.rowDomMargin_imexMatrix`,
  `Papers.arxiv_2003_12761.isStrictlyRowDiagDominant_imexMatrix`,
  `Papers.arxiv_2003_12761.isUnit_imexMatrix`,
  `Papers.arxiv_2003_12761.norm_inv_imexMatrix_mulVec_le`,
  `Papers.arxiv_2003_12761.norm_inv_imexMatrix_le`: diagonal dominance and Varah bound.
* `Papers.arxiv_2003_12761.gridInput`, `Papers.arxiv_2003_12761.norm_quadOp_le`,
  `Papers.arxiv_2003_12761.imexSeq`, `Papers.arxiv_2003_12761.existsUnique_imexSequence`,
  `Papers.arxiv_2003_12761.imex_boundedness`: quadrature bound, unique existence, and uniform
  boundedness under standard Lean axioms.
* `Papers.arxiv_2003_12761.imexMatrix_nonneg_of_mulVec_nonneg`,
  `Papers.arxiv_2003_12761.abs_le_of_imexMatrix_mulVec_abs_le`: discrete M-matrix comparison.

## Source correspondence

From `manuscript.tex` (`arXiv:2003.12761v1`), Section 2.5:

* Norms, Lemma 2.2, and Eq. (2.11): `gridMaxNorm`,
  `neumannCosMode`, `imexEigenvalue`, `neumannGhostDelta_mulVec_cosMode`,
  `imexMatrix_mulVec_cosMode`, `paper_eigenvalue_formula_counterexample_n2`,
  `rowDomMargin_imexMatrix`, `isStrictlyRowDiagDominant_imexMatrix`, `isUnit_imexMatrix`,
  `norm_inv_imexMatrix_mulVec_le`, `norm_inv_imexMatrix_le`, `norm_quadOp_le`,
  `norm_gridInput_le`, `existsUnique_imexSequence`, `imex_boundedness`.

## Formalization notes

* In Section 2.5, the proof of Lemma 2.2 (lines 533–535) writes denominator `2 n_ξ` inside
  `sin(π (k - 1) / (2 n_ξ))` for the eigenvalues of `A` with Eq. (2.9) (`D_{ξξ} = Δ / h_ξ^2`).
  For `Δ` on `n_ξ` nodes (`h_ξ = 2 L_ξ / (n_ξ - 1)`), the exact denominator is `2 (n_ξ - 1)`
  (`imexMatrix_mulVec_cosMode`). When `n_ξ = 2` (`k = 2`), `2 n_ξ` yields
  `1 + γ τ + 2 ν τ / h_ξ^2`, which is not an eigenvalue of `A`, whereas the true eigenvalue on
  `(1, -1)^T` is `1 + γ τ + 4 ν τ / h_ξ^2` (`paper_eigenvalue_formula_counterexample_n2`).
-/

@[expose] public section

namespace Papers.arxiv_2003_12761

open scoped BigOperators Matrix Matrix.Norms.Operator

/-! ### 1. Matrix Induced Infinity-Norm and Entrywise Grid Max-Norm -/

section Norms

/-- Every row `ℓ₁` norm of `M` is bounded by the induced `ℓ_∞` operator norm `‖M‖`. -/
theorem rowSum_le_norm {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    (∑ j : Fin n, |M i j|) ≤ ‖M‖ := by
  have h : (∑ j : Fin n, ‖M i j‖₊) ≤ ‖M‖₊ := by
    rw [Matrix.linfty_opNNNorm_def]
    exact Finset.le_sup (f := fun k : Fin m ↦ ∑ j : Fin n, ‖M k j‖₊) (Finset.mem_univ i)
  simpa [NNReal.coe_sum, coe_nnNorm, Real.norm_eq_abs] using NNReal.coe_le_coe.mpr h

/-- For `0 ≤ c`, `‖M‖ ≤ c` iff every row sum `∑ j, |M i j|` is at most `c`. -/
theorem norm_le_iff_rowSum_le {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ} {c : ℝ} (hc : 0 ≤ c) :
    ‖M‖ ≤ c ↔ ∀ i : Fin m, (∑ j : Fin n, |M i j|) ≤ c := by
  refine ⟨fun h i ↦ (rowSum_le_norm M i).trans h, fun h ↦ ?_⟩
  have hnn : ‖M‖₊ ≤ ⟨c, hc⟩ := by
    rw [Matrix.linfty_opNNNorm_def]
    refine Finset.sup_le fun i _ ↦ NNReal.coe_le_coe.mp ?_
    rw [NNReal.coe_sum]; change (∑ j : Fin n, (‖M i j‖₊ : ℝ)) ≤ c
    simp_rw [coe_nnNorm, Real.norm_eq_abs]; exact h i
  exact NNReal.coe_le_coe.mpr hnn

/-- Operator-norm bound from `mulVec` bounds: if `0 ≤ c` and `‖M *ᵥ v‖ ≤ c * ‖v‖`, then
`‖M‖ ≤ c`. -/
theorem norm_le_of_mulVec_le {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hM : ∀ v : Fin n → ℝ, ‖M *ᵥ v‖ ≤ c * ‖v‖) : ‖M‖ ≤ c := by
  refine (norm_le_iff_rowSum_le hc).mpr fun i ↦ ?_
  let s : Fin n → ℝ := fun j ↦ if 0 ≤ M i j then 1 else -1
  have hs : ‖s‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j ↦ by
    dsimp [s]; split_ifs <;> norm_num
  have hsum : ∑ j : Fin n, |M i j| = (M *ᵥ s) i := by
    rw [Matrix.mulVec, dotProduct]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp [s]; split_ifs with hij
    · rw [abs_of_nonneg hij, mul_one]
    · rw [abs_of_neg (lt_of_not_ge hij), mul_neg_one]
  calc ∑ j : Fin n, |M i j| = (M *ᵥ s) i := hsum
    _ ≤ ‖M *ᵥ s‖ := (le_abs_self _).trans (by
        simpa [Real.norm_eq_abs] using norm_le_pi_norm (M *ᵥ s) i)
    _ ≤ c * ‖s‖ := hM s
    _ ≤ c := by simpa using mul_le_mul_of_nonneg_left hs hc

/-- Entrywise grid max-norm `max_{i, j} |M i j|` on `Matrix (Fin m) (Fin n) ℝ` (zero if either
dimension is zero). -/
noncomputable def gridMaxNorm {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  if h : 0 < m ∧ 0 < n then
    Finset.univ.sup' ⟨(⟨0, h.1⟩, ⟨0, h.2⟩), Finset.mem_univ _⟩ (fun p : Fin m × Fin n ↦ |M p.1 p.2|)
  else 0

/-- Definitional unfolding of `gridMaxNorm`. -/
theorem gridMaxNorm_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    gridMaxNorm M = if h : 0 < m ∧ 0 < n then
      Finset.univ.sup' ⟨(⟨0, h.1⟩, ⟨0, h.2⟩), Finset.mem_univ _⟩
        (fun p : Fin m × Fin n ↦ |M p.1 p.2|) else 0 := rfl

/-- Nonnegativity of `gridMaxNorm`. -/
theorem gridMaxNorm_nonneg {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ gridMaxNorm M := by
  rw [gridMaxNorm_def]; split_ifs with h
  · exact (abs_nonneg _).trans
      (Finset.le_sup' (fun p : Fin m × Fin n ↦ |M p.1 p.2|) (Finset.mem_univ (⟨0, h.1⟩, ⟨0, h.2⟩)))
  · exact le_rfl

/-- Every entry `|M i j|` is bounded by `gridMaxNorm M`. -/
theorem abs_entry_le_gridMaxNorm {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (j : Fin n) : |M i j| ≤ gridMaxNorm M := by
  have h : 0 < m ∧ 0 < n := ⟨Nat.zero_lt_of_lt i.isLt, Nat.zero_lt_of_lt j.isLt⟩
  rw [gridMaxNorm_def]; split_ifs
  exact Finset.le_sup' (fun p : Fin m × Fin n ↦ |M p.1 p.2|) (Finset.mem_univ (i, j))

/-- For `0 ≤ c`, `gridMaxNorm M ≤ c` iff every entry satisfies `|M i j| ≤ c`. -/
theorem gridMaxNorm_le_iff {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ} {c : ℝ} (hc : 0 ≤ c) :
    gridMaxNorm M ≤ c ↔ ∀ (i : Fin m) (j : Fin n), |M i j| ≤ c := by
  refine ⟨fun h i j ↦ (abs_entry_le_gridMaxNorm M i j).trans h, fun h ↦ ?_⟩
  rw [gridMaxNorm_def]; split_ifs
  · exact Finset.sup'_le _ _ fun p _ ↦ h p.1 p.2
  · exact hc

/-- The `gridMaxNorm` of the zero matrix is `0`. -/
@[simp]
theorem gridMaxNorm_zero {m n : ℕ} : gridMaxNorm (0 : Matrix (Fin m) (Fin n) ℝ) = 0 :=
  le_antisymm ((gridMaxNorm_le_iff le_rfl).mpr fun _ _ ↦ by simp) (gridMaxNorm_nonneg _)

/-- `gridMaxNorm M = 0` iff `M = 0`. -/
theorem gridMaxNorm_eq_zero_iff {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    gridMaxNorm M = 0 ↔ M = 0 :=
  ⟨fun h ↦ by ext i j; exact abs_nonpos_iff.mp (h ▸ abs_entry_le_gridMaxNorm M i j),
   fun h ↦ by subst h; exact gridMaxNorm_zero⟩

/-- Negation invariance of `gridMaxNorm`. -/
@[simp]
theorem gridMaxNorm_neg {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    gridMaxNorm (-M) = gridMaxNorm M :=
  le_antisymm
    ((gridMaxNorm_le_iff (gridMaxNorm_nonneg M)).mpr fun i j ↦ by
      simpa using abs_entry_le_gridMaxNorm M i j)
    ((gridMaxNorm_le_iff (gridMaxNorm_nonneg (-M))).mpr fun i j ↦ by
      simpa using abs_entry_le_gridMaxNorm (-M) i j)

/-- Triangle inequality for `gridMaxNorm`. -/
theorem gridMaxNorm_add_le {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    gridMaxNorm (A + B) ≤ gridMaxNorm A + gridMaxNorm B :=
  (gridMaxNorm_le_iff (add_nonneg (gridMaxNorm_nonneg A) (gridMaxNorm_nonneg B))).mpr fun i j ↦
    (abs_add_le (A i j) (B i j)).trans
      (add_le_add (abs_entry_le_gridMaxNorm A i j) (abs_entry_le_gridMaxNorm B i j))

/-- Difference triangle inequality for `gridMaxNorm`. -/
theorem gridMaxNorm_sub_le {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    gridMaxNorm (A - B) ≤ gridMaxNorm A + gridMaxNorm B := by
  simpa [sub_eq_add_neg, gridMaxNorm_neg] using gridMaxNorm_add_le A (-B)

/-- Scalar homogeneity of `gridMaxNorm`. -/
theorem gridMaxNorm_smul {m n : ℕ} (c : ℝ) (M : Matrix (Fin m) (Fin n) ℝ) :
    gridMaxNorm (c • M) = |c| * gridMaxNorm M := by
  apply le_antisymm
  · refine (gridMaxNorm_le_iff (mul_nonneg (abs_nonneg c) (gridMaxNorm_nonneg M))).mpr fun i j ↦ ?_
    rw [Matrix.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_entry_le_gridMaxNorm M i j) (abs_nonneg c)
  · by_cases hc : c = 0
    · simp [hc]
    · have hcpos : 0 < |c| := abs_pos.mpr hc
      refine (le_inv_mul_iff₀ hcpos).mp ((gridMaxNorm_le_iff
        (mul_nonneg (inv_nonneg.mpr (abs_nonneg c)) (gridMaxNorm_nonneg _))).mpr fun i j ↦
        (le_inv_mul_iff₀ hcpos).mpr ?_)
      simpa [Matrix.smul_apply, smul_eq_mul, abs_mul] using abs_entry_le_gridMaxNorm (c • M) i j

/-- Each column vector of `M` has `Pi` sup norm bounded by `gridMaxNorm M`. -/
theorem pi_norm_col_le_gridMaxNorm {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) :
    ‖fun i : Fin m ↦ M i j‖ ≤ gridMaxNorm M :=
  (pi_norm_le_iff_of_nonneg (gridMaxNorm_nonneg M)).mpr fun i ↦ abs_entry_le_gridMaxNorm M i j

/-- Submultiplicative compatibility between `‖A‖` and `gridMaxNorm B`. -/
theorem gridMaxNorm_mul_le {l m n : ℕ} (A : Matrix (Fin l) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) : gridMaxNorm (A * B) ≤ ‖A‖ * gridMaxNorm B := by
  refine (gridMaxNorm_le_iff (mul_nonneg (norm_nonneg A) (gridMaxNorm_nonneg B))).mpr fun i j ↦ ?_
  change |(A *ᵥ (fun k ↦ B k j)) i| ≤ ‖A‖ * gridMaxNorm B
  calc |(A *ᵥ (fun k ↦ B k j)) i| ≤ ‖A *ᵥ (fun k ↦ B k j)‖ := by
        simpa [Real.norm_eq_abs] using norm_le_pi_norm (A *ᵥ (fun k ↦ B k j)) i
    _ ≤ ‖A‖ * ‖fun k ↦ B k j‖ := Matrix.linfty_opNorm_mulVec A _
    _ ≤ ‖A‖ * gridMaxNorm B :=
        mul_le_mul_of_nonneg_left (pi_norm_col_le_gridMaxNorm B j) (norm_nonneg A)

/-- The entrywise grid max-norm is bounded above by the induced `ℓ_∞` matrix norm. -/
theorem gridMaxNorm_le_norm {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : gridMaxNorm M ≤ ‖M‖ :=
  (gridMaxNorm_le_iff (norm_nonneg M)).mpr fun i j ↦ by
    simpa [Real.norm_eq_abs] using Matrix.norm_apply_le_linfty_opNorm M i j

/-- The induced `ℓ_∞` matrix norm is bounded above by `n * gridMaxNorm M`. -/
theorem norm_le_nat_mul_gridMaxNorm {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    ‖M‖ ≤ (n : ℝ) * gridMaxNorm M := by
  refine (norm_le_iff_rowSum_le (mul_nonneg (Nat.cast_nonneg n) (gridMaxNorm_nonneg M))).mpr
    fun i ↦ ?_
  calc ∑ j : Fin n, |M i j| ≤ ∑ _j : Fin n, gridMaxNorm M :=
        Finset.sum_le_sum fun j _ ↦ abs_entry_le_gridMaxNorm M i j
    _ = (n : ℝ) * gridMaxNorm M := by simp [Finset.sum_const, nsmul_eq_mul]

end Norms

/-! ### 2. Cosine Eigenvectors and Eigenvalues of `neumannGhostDelta` and `imexMatrix` -/

section Eigenvalues

/-- Discrete Neumann cosine mode `i ↦ cos(π k i / (n_ξ - 1))` on `Fin n_ξ`. -/
noncomputable def neumannCosMode (n_ξ k : ℕ) (i : Fin n_ξ) : ℝ :=
  Real.cos (Real.pi * (k : ℝ) * (i.1 : ℝ) / ((n_ξ - 1 : ℕ) : ℝ))

/-- Definitional unfolding of `neumannCosMode`. -/
theorem neumannCosMode_def (n_ξ k : ℕ) (i : Fin n_ξ) :
    neumannCosMode n_ξ k i = Real.cos (Real.pi * (k : ℝ) * (i.1 : ℝ) / ((n_ξ - 1 : ℕ) : ℝ)) := rfl

/-- Entry formula for `neumannCosMode`. -/
@[simp, grind =]
theorem neumannCosMode_apply (n_ξ k : ℕ) (i : Fin n_ξ) :
    neumannCosMode n_ξ k i = Real.cos (Real.pi * (k : ℝ) * (i.1 : ℝ) / ((n_ξ - 1 : ℕ) : ℝ)) := rfl

/-- Every cosine mode `neumannCosMode n_ξ k` is nonzero when `0 < n_ξ`. -/
theorem neumannCosMode_ne_zero {n_ξ k : ℕ} (hnξ : 0 < n_ξ) : neumannCosMode n_ξ k ≠ 0 := by
  intro h0; have h1 := congr_fun h0 ⟨0, hnξ⟩; simp at h1

/-- Exact `k`-th eigenvalue `1 + γ τ + (4 ν τ / h_ξ^2) sin^2(π k / (2 (n_ξ - 1)))` of
`imexMatrix γ ν τ L_ξ n_ξ`. -/
noncomputable def imexEigenvalue (γ ν τ L_ξ : ℝ) (n_ξ k : ℕ) : ℝ :=
  1 + γ * τ + 4 * ν * τ / stepXi L_ξ n_ξ ^ 2 *
    Real.sin (Real.pi * (k : ℝ) / (2 * ((n_ξ - 1 : ℕ) : ℝ))) ^ 2

/-- Definitional unfolding of `imexEigenvalue`. -/
theorem imexEigenvalue_def (γ ν τ L_ξ : ℝ) (n_ξ k : ℕ) :
    imexEigenvalue γ ν τ L_ξ n_ξ k = 1 + γ * τ + 4 * ν * τ / stepXi L_ξ n_ξ ^ 2 *
      Real.sin (Real.pi * (k : ℝ) / (2 * ((n_ξ - 1 : ℕ) : ℝ))) ^ 2 := rfl

/-- Strict positivity of `imexEigenvalue γ ν τ L_ξ n_ξ k` when `0 ≤ γ`, `0 ≤ ν`, and `0 ≤ τ`. -/
theorem imexEigenvalue_pos {γ ν τ L_ξ : ℝ} {n_ξ k : ℕ} (hγ : 0 ≤ γ) (hν : 0 ≤ ν) (hτ : 0 ≤ τ) :
    0 < imexEigenvalue γ ν τ L_ξ n_ξ k := by
  rw [imexEigenvalue_def]
  have h1 : 0 ≤ γ * τ := mul_nonneg hγ hτ
  have h2 : 0 ≤ 4 * ν * τ / stepXi L_ξ n_ξ ^ 2 *
      Real.sin (Real.pi * (k : ℝ) / (2 * ((n_ξ - 1 : ℕ) : ℝ))) ^ 2 := by positivity
  linarith

private lemma cos_minus_one_eq_neg_two_sin_sq_half (θ : ℝ) :
    Real.cos θ - 1 = -2 * Real.sin (θ / 2) ^ 2 := by
  have h := Real.cos_two_mul (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at h
  linarith [Real.sin_sq_add_cos_sq (θ / 2)]

/-- Exact eigenvalue identity for `neumannGhostDelta n_ξ` on `neumannCosMode n_ξ k` (`2 ≤ n_ξ`). -/
theorem neumannGhostDelta_mulVec_cosMode {n_ξ k : ℕ} (hnξ : 2 ≤ n_ξ) :
    neumannGhostDelta n_ξ *ᵥ neumannCosMode n_ξ k =
      (-4 * Real.sin (Real.pi * (k : ℝ) / (2 * ((n_ξ - 1 : ℕ) : ℝ))) ^ 2) •
        neumannCosMode n_ξ k := by
  set m : ℝ := ((n_ξ - 1 : ℕ) : ℝ); have hm_ne : m ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set θ : ℝ := Real.pi * (k : ℝ) / m
  have hcos : 2 * (Real.cos θ - 1) = -4 * Real.sin (Real.pi * (k : ℝ) / (2 * m)) ^ 2 := by
    rw [← show θ / 2 = Real.pi * (k : ℝ) / (2 * m) by dsimp [θ]; ring,
      cos_minus_one_eq_neg_two_sin_sq_half θ]; ring
  ext i; rw [Pi.smul_apply, smul_eq_mul]
  by_cases hi0 : i.1 = 0
  · rw [neumannGhostDelta_mulVec_zero hnξ _ hi0]
    simp only [neumannCosMode_apply, hi0, Nat.cast_zero, mul_zero, zero_div, Real.cos_zero,
      Nat.cast_one, mul_one]
    rw [show Real.pi * (k : ℝ) / ((n_ξ - 1 : ℕ) : ℝ) = θ from rfl]; linarith [hcos]
  · by_cases hilast : i.1 + 1 = n_ξ
    · rw [neumannGhostDelta_mulVec_last hnξ _ hilast]
      have him : (i.1 : ℝ) = m := congrArg (Nat.cast (R := ℝ)) (by omega : i.1 = n_ξ - 1)
      have hip : ((n_ξ - 2 : ℕ) : ℝ) = m - 1 := by
        rw [show n_ξ - 2 = (n_ξ - 1) - 1 by omega, Nat.cast_sub (by omega), Nat.cast_one]
      have hlast : Real.pi * (k : ℝ) * (i.1 : ℝ) / m = (k : ℝ) * Real.pi := by
        rw [him]; field_simp [hm_ne]
      have hprev : Real.pi * (k : ℝ) * ((n_ξ - 2 : ℕ) : ℝ) / m = (k : ℝ) * Real.pi - θ := by
        rw [hip]; dsimp [θ]; field_simp [hm_ne]
      simp only [neumannCosMode_apply]
      rw [hprev, hlast, Real.cos_sub, Real.sin_nat_mul_pi k, zero_mul, add_zero]
      linarith [congrArg (· * Real.cos ((k : ℝ) * Real.pi)) hcos,
        show 2 * (Real.cos ((k : ℝ) * Real.pi) * Real.cos θ) - 2 * Real.cos ((k : ℝ) * Real.pi) =
          2 * (Real.cos θ - 1) * Real.cos ((k : ℝ) * Real.pi) by ring]
    · rw [neumannGhostDelta_mulVec_interior hnξ _ (by omega) (lt_of_le_of_ne i.isLt hilast)]
      have him1 : ((i.1 - 1 : ℕ) : ℝ) = (i.1 : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      have hip1 : ((i.1 + 1 : ℕ) : ℝ) = (i.1 : ℝ) + 1 := by push_cast; ring
      set α : ℝ := Real.pi * (k : ℝ) * (i.1 : ℝ) / m
      simp only [neumannCosMode_apply]
      rw [show Real.pi * (k : ℝ) * ((i.1 - 1 : ℕ) : ℝ) / m = α - θ by rw [him1]; dsimp [α, θ]; ring,
        show Real.pi * (k : ℝ) * ((i.1 + 1 : ℕ) : ℝ) / m = α + θ by rw [hip1]; dsimp [α, θ]; ring,
        Real.cos_sub, Real.cos_add]
      linarith [congrArg (· * Real.cos α) hcos,
        show Real.cos α * Real.cos θ + Real.sin α * Real.sin θ - 2 * Real.cos α +
          (Real.cos α * Real.cos θ - Real.sin α * Real.sin θ) =
          2 * (Real.cos θ - 1) * Real.cos α by ring]

/-- Exact eigenvalue identity for `imexMatrix γ ν τ L_ξ n_ξ` on `neumannCosMode n_ξ k`. -/
theorem imexMatrix_mulVec_cosMode (γ ν τ L_ξ : ℝ) {n_ξ : ℕ} (hnξ : 2 ≤ n_ξ) (k : ℕ) :
    imexMatrix γ ν τ L_ξ n_ξ *ᵥ neumannCosMode n_ξ k =
      imexEigenvalue γ ν τ L_ξ n_ξ k • neumannCosMode n_ξ k := by
  rw [imexMatrix_def, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, diffXiXi_def,
    Matrix.smul_mulVec, Matrix.smul_mulVec, neumannGhostDelta_mulVec_cosMode hnξ, smul_smul,
    smul_smul, ← sub_smul, imexEigenvalue_def]
  congr 1; rw [div_eq_mul_inv]; ring

/-- On `0 ≤ k < n_ξ`, `imexEigenvalue γ ν τ L_ξ n_ξ k` is strictly increasing in `k` when
`0 < ν`, `0 < τ`, and `0 < L_ξ`. -/
theorem imexEigenvalue_strictMono {γ ν τ L_ξ : ℝ} {n_ξ k₁ k₂ : ℕ}
    (hν : 0 < ν) (hτ : 0 < τ) (hLξ : 0 < L_ξ) (hnξ : 2 ≤ n_ξ) (hk : k₁ < k₂) (hk₂ : k₂ < n_ξ) :
    imexEigenvalue γ ν τ L_ξ n_ξ k₁ < imexEigenvalue γ ν τ L_ξ n_ξ k₂ := by
  have hm_pos : (0 : ℝ) < ((n_ξ - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hhξ : 0 < stepXi L_ξ n_ξ := stepXi_pos hLξ hnξ
  set d : ℝ := 2 * ((n_ξ - 1 : ℕ) : ℝ); have hd_pos : 0 < d := by positivity
  set x₁ : ℝ := Real.pi * (k₁ : ℝ) / d; set x₂ : ℝ := Real.pi * (k₂ : ℝ) / d
  have hx₁_nn : 0 ≤ x₁ := by dsimp [x₁]; positivity
  have hx₂_le : x₂ ≤ Real.pi / 2 := by
    have hk_le : (k₂ : ℝ) ≤ ((n_ξ - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
    dsimp [x₂, d]; rw [div_le_div_iff₀ (by positivity) zero_lt_two]; nlinarith [Real.pi_pos]
  have hx₁₂ : x₁ < x₂ := div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hk) Real.pi_pos) hd_pos
  have hsin_lt : Real.sin x₁ < Real.sin x₂ :=
    Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) hx₂_le hx₁₂
  have hsin_nn : 0 ≤ Real.sin x₁ := Real.sin_nonneg_of_nonneg_of_le_pi hx₁_nn
    (hx₁₂.le.trans (hx₂_le.trans (by linarith [Real.pi_pos])))
  have hsq_lt : Real.sin x₁ ^ 2 < Real.sin x₂ ^ 2 := by nlinarith
  have hc_pos : 0 < 4 * ν * τ / stepXi L_ξ n_ξ ^ 2 := by positivity
  rw [imexEigenvalue_def, imexEigenvalue_def]; linarith [mul_lt_mul_of_pos_left hsq_lt hc_pos]

/-- Explicit `n_ξ = 2` counterexample showing that the sine denominator `2 n_ξ` in the source
proof gives a non-eigenvalue `1 + γ τ + 2 ν τ / h_ξ^2` of `imexMatrix`, whereas the true
eigenvalue on `(1, -1)^T` is `1 + γ τ + 4 ν τ / h_ξ^2`. -/
theorem paper_eigenvalue_formula_counterexample_n2 {γ ν τ L_ξ : ℝ}
    (hν : 0 < ν) (hτ : 0 < τ) (hLξ : 0 < L_ξ) :
    let v : Fin 2 → ℝ := fun i ↦ if i.1 = 0 then 1 else -1
    let lamTrue : ℝ := 1 + γ * τ + 4 * ν * τ / stepXi L_ξ 2 ^ 2
    let lamPaper : ℝ := 1 + γ * τ + 4 * ν * τ / stepXi L_ξ 2 ^ 2 *
      Real.sin (Real.pi * ((2 - 1 : ℕ) : ℝ) / (2 * (2 : ℕ))) ^ 2
    v ≠ 0 ∧ imexMatrix γ ν τ L_ξ 2 *ᵥ v = lamTrue • v ∧
      lamPaper = 1 + γ * τ + 2 * ν * τ / stepXi L_ξ 2 ^ 2 ∧ lamTrue ≠ lamPaper ∧
      ∀ w : Fin 2 → ℝ, imexMatrix γ ν τ L_ξ 2 *ᵥ w = lamPaper • w → w = 0 := by
  dsimp only; set v : Fin 2 → ℝ := fun i ↦ if i.1 = 0 then 1 else -1
  have hv_eq : v = neumannCosMode 2 1 := by
    ext i; fin_cases i <;> simp [v, neumannCosMode_apply]
  have hv_ne : v ≠ 0 := fun h0 ↦ by have h := congr_fun h0 0; simp [v] at h
  have hmul : imexMatrix γ ν τ L_ξ 2 *ᵥ v = (1 + γ * τ + 4 * ν * τ / stepXi L_ξ 2 ^ 2) • v := by
    rw [hv_eq, imexMatrix_mulVec_cosMode γ ν τ L_ξ (by omega) 1, imexEigenvalue_def]
    simp [Real.sin_pi_div_two]
  have hsin_sq : Real.sin (Real.pi * ((2 - 1 : ℕ) : ℝ) / (2 * (2 : ℕ))) ^ 2 = 1 / 2 := by
    rw [show Real.pi * ((2 - 1 : ℕ) : ℝ) / (2 * (2 : ℕ)) = Real.pi / 4 by norm_num,
      Real.sin_pi_div_four, div_pow, Real.sq_sqrt zero_le_two]; norm_num
  have hpaper_eq : 1 + γ * τ + 4 * ν * τ / stepXi L_ξ 2 ^ 2 *
      Real.sin (Real.pi * ((2 - 1 : ℕ) : ℝ) / (2 * (2 : ℕ))) ^ 2 =
      1 + γ * τ + 2 * ν * τ / stepXi L_ξ 2 ^ 2 := by rw [hsin_sq]; ring
  have hhξ_pos : 0 < stepXi L_ξ 2 := stepXi_pos hLξ (by omega)
  have hc_pos : 0 < ν * τ * (stepXi L_ξ 2 ^ 2)⁻¹ := by positivity
  have hneq : 1 + γ * τ + 4 * ν * τ / stepXi L_ξ 2 ^ 2 ≠
      1 + γ * τ + 4 * ν * τ / stepXi L_ξ 2 ^ 2 *
        Real.sin (Real.pi * ((2 - 1 : ℕ) : ℝ) / (2 * (2 : ℕ))) ^ 2 := by
    rw [hpaper_eq, div_eq_mul_inv, div_eq_mul_inv]; intro heq; linarith [hc_pos]
  refine ⟨hv_ne, hmul, hpaper_eq, hneq, fun w hw ↦ ?_⟩
  rw [hpaper_eq] at hw; have hw0 := congr_fun hw 0; have hw1 := congr_fun hw 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
    imexMatrix_apply, neumannGhostDelta_apply] at hw0 hw1
  norm_num at hw0 hw1; rw [div_eq_mul_inv] at hw0 hw1
  have hw1_z : w 1 = 0 :=
    (mul_eq_zero.mp (by linarith : -2 * (ν * τ * (stepXi L_ξ 2 ^ 2)⁻¹) * w 1 = 0)).resolve_left
      (by linarith)
  have hw0_z : w 0 = 0 :=
    (mul_eq_zero.mp (by linarith : -2 * (ν * τ * (stepXi L_ξ 2 ^ 2)⁻¹) * w 0 = 0)).resolve_left
      (by linarith)
  ext i; fin_cases i <;> simp [hw0_z, hw1_z]

end Eigenvalues

/-! ### 3. Diagonal Dominance, Invertibility, and Varah's Bound for `imexMatrix` -/

section VarahAndDominance

private lemma neumannGhostDelta_diag {n_ξ : ℕ} (hnξ : 2 ≤ n_ξ) (i : Fin n_ξ) :
    neumannGhostDelta n_ξ i i = -2 := by
  rw [neumannGhostDelta_apply, ite_eq_right (by omega : ¬ n_ξ ≤ 1), ite_eq_left rfl]

private lemma neumannGhostDelta_offDiag_nonneg {n_ξ : ℕ} {i j : Fin n_ξ} (hij : i ≠ j) :
    0 ≤ neumannGhostDelta n_ξ i j := by
  by_cases hn : n_ξ ≤ 1
  · rw [neumannGhostDelta_apply, ite_eq_left hn]
  · rw [neumannGhostDelta_apply, ite_eq_right hn, ite_eq_right hij]; split_ifs <;> norm_num

private lemma sum_erase_neumannGhostDelta {n_ξ : ℕ} (hnξ : 2 ≤ n_ξ) (i : Fin n_ξ) :
    (∑ j ∈ Finset.univ.erase i, neumannGhostDelta n_ξ i j) = 2 := by
  have hrow : (∑ j : Fin n_ξ, neumannGhostDelta n_ξ i j) = 0 := by
    simpa [Matrix.mulVec, dotProduct] using congr_fun (neumannGhostDelta_mulVec_one n_ξ) i
  rw [← Finset.add_sum_erase Finset.univ (fun j ↦ neumannGhostDelta n_ξ i j) (Finset.mem_univ i),
    neumannGhostDelta_diag hnξ i] at hrow; linarith

/-- Diagonal entry of `imexMatrix γ ν τ L_ξ n_ξ` for `2 ≤ n_ξ`. -/
theorem imexMatrix_diag {γ ν τ L_ξ : ℝ} {n_ξ : ℕ} (hnξ : 2 ≤ n_ξ) (i : Fin n_ξ) :
    imexMatrix γ ν τ L_ξ n_ξ i i = 1 + γ * τ + 2 * (τ * ν * (stepXi L_ξ n_ξ ^ 2)⁻¹) := by
  rw [imexMatrix_apply, ite_eq_left rfl, neumannGhostDelta_diag hnξ i]; ring

/-- Off-diagonal entry of `imexMatrix γ ν τ L_ξ n_ξ` for `i ≠ j`. -/
theorem imexMatrix_offDiag {γ ν τ L_ξ : ℝ} {n_ξ : ℕ} {i j : Fin n_ξ} (hij : i ≠ j) :
    imexMatrix γ ν τ L_ξ n_ξ i j =
      -(τ * ν * (stepXi L_ξ n_ξ ^ 2)⁻¹ * neumannGhostDelta n_ξ i j) := by
  rw [imexMatrix_apply, ite_eq_right hij]; ring

/-- Every off-diagonal entry of `imexMatrix γ ν τ L_ξ n_ξ` is nonpositive for `0 ≤ ν`, `0 ≤ τ`. -/
theorem imexMatrix_offDiag_nonpos {γ ν τ L_ξ : ℝ} {n_ξ : ℕ} (hν : 0 ≤ ν) (hτ : 0 ≤ τ)
    {i j : Fin n_ξ} (hij : i ≠ j) : imexMatrix γ ν τ L_ξ n_ξ i j ≤ 0 := by
  rw [imexMatrix_offDiag hij]
  exact neg_nonpos.mpr (mul_nonneg (by positivity) (neumannGhostDelta_offDiag_nonneg hij))

/-- Exact off-diagonal row sum of `imexMatrix γ ν τ L_ξ n_ξ` for `2 ≤ n_ξ`, `0 ≤ ν`, `0 ≤ τ`. -/
theorem offDiagRowSum_imexMatrix {γ ν τ L_ξ : ℝ} {n_ξ : ℕ}
    (hν : 0 ≤ ν) (hτ : 0 ≤ τ) (hnξ : 2 ≤ n_ξ) (i : Fin n_ξ) :
    (imexMatrix γ ν τ L_ξ n_ξ).offDiagRowSum i = 2 * (τ * ν * (stepXi L_ξ n_ξ ^ 2)⁻¹) := by
  rw [Matrix.offDiagRowSum_def]
  have hterm : ∀ j ∈ Finset.univ.erase i, ‖imexMatrix γ ν τ L_ξ n_ξ i j‖ =
      (τ * ν * (stepXi L_ξ n_ξ ^ 2)⁻¹) * neumannGhostDelta n_ξ i j := fun j hj ↦ by
    have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    rw [Real.norm_eq_abs, abs_of_nonpos (imexMatrix_offDiag_nonpos hν hτ hij),
      imexMatrix_offDiag hij, neg_neg]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_erase_neumannGhostDelta hnξ i, mul_comm]

/-- Every row diagonal-dominance margin of `imexMatrix γ ν τ L_ξ n_ξ` equals `1 + γ * τ`. -/
theorem rowDomMargin_imexMatrix {γ ν τ L_ξ : ℝ} {n_ξ : ℕ}
    (hγ : 0 ≤ γ) (hν : 0 ≤ ν) (hτ : 0 ≤ τ) (hnξ : 2 ≤ n_ξ) (i : Fin n_ξ) :
    (imexMatrix γ ν τ L_ξ n_ξ).rowDomMargin i = 1 + γ * τ := by
  rw [Matrix.rowDomMargin_def, imexMatrix_diag hnξ i, offDiagRowSum_imexMatrix hν hτ hnξ i,
    Real.norm_eq_abs, abs_of_nonneg (by positivity)]; ring

/-- `imexMatrix γ ν τ L_ξ n_ξ` is strictly row diagonally dominant. -/
theorem isStrictlyRowDiagDominant_imexMatrix {γ ν τ L_ξ : ℝ} {n_ξ : ℕ}
    (hγ : 0 ≤ γ) (hν : 0 ≤ ν) (hτ : 0 ≤ τ) (hnξ : 2 ≤ n_ξ) :
    (imexMatrix γ ν τ L_ξ n_ξ).IsStrictlyRowDiagDominant :=
  Matrix.isStrictlyRowDiagDominant_of_pos_le_rowDomMargin (by positivity : 0 < 1 + γ * τ)
    fun i ↦ (rowDomMargin_imexMatrix hγ hν hτ hnξ i).ge

/-- Invertibility (`IsUnit`) of `imexMatrix γ ν τ L_ξ n_ξ`. -/
theorem isUnit_imexMatrix {γ ν τ L_ξ : ℝ} {n_ξ : ℕ}
    (hγ : 0 ≤ γ) (hν : 0 ≤ ν) (hτ : 0 ≤ τ) (hnξ : 2 ≤ n_ξ) :
    IsUnit (imexMatrix γ ν τ L_ξ n_ξ) :=
  Matrix.isUnit_of_pos_le_rowDomMargin (by positivity : 0 < 1 + γ * τ)
    fun i ↦ (rowDomMargin_imexMatrix hγ hν hτ hnξ i).ge

private lemma isUnit_det_imexMatrix {γ ν τ L_ξ : ℝ} {n_ξ : ℕ}
    (hγ : 0 ≤ γ) (hν : 0 ≤ ν) (hτ : 0 ≤ τ) (hnξ : 2 ≤ n_ξ) :
    IsUnit (imexMatrix γ ν τ L_ξ n_ξ).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_imexMatrix hγ hν hτ hnξ)

/-- Varah's `ℓ_∞` vector bound `‖A⁻¹ *ᵥ y‖ ≤ (1 + γ * τ)⁻¹ * ‖y‖` for `imexMatrix`. -/
theorem norm_inv_imexMatrix_mulVec_le {γ ν τ L_ξ : ℝ} {n_ξ : ℕ}
    (hγ : 0 ≤ γ) (hν : 0 ≤ ν) (hτ : 0 ≤ τ) (hnξ : 2 ≤ n_ξ) (y : Fin n_ξ → ℝ) :
    ‖(imexMatrix γ ν τ L_ξ n_ξ)⁻¹ *ᵥ y‖ ≤ (1 + γ * τ)⁻¹ * ‖y‖ :=
  Matrix.norm_inv_mulVec_le_of_pos_le_rowDomMargin (by positivity : 0 < 1 + γ * τ)
    (fun i ↦ (rowDomMargin_imexMatrix hγ hν hτ hnξ i).ge) y

/-- Varah's induced `ℓ_∞` matrix norm bound `‖A⁻¹‖ ≤ (1 + γ * τ)⁻¹` for `imexMatrix`. -/
theorem norm_inv_imexMatrix_le {γ ν τ L_ξ : ℝ} {n_ξ : ℕ}
    (hγ : 0 ≤ γ) (hν : 0 ≤ ν) (hτ : 0 ≤ τ) (hnξ : 2 ≤ n_ξ) :
    ‖(imexMatrix γ ν τ L_ξ n_ξ)⁻¹‖ ≤ (1 + γ * τ)⁻¹ :=
  norm_le_of_mulVec_le (by positivity) (norm_inv_imexMatrix_mulVec_le hγ hν hτ hnξ)

/-- Operator `ℓ_∞` bound `‖A⁻¹ * M‖ ≤ (1 + γ * τ)⁻¹ * ‖M‖`. -/
theorem norm_inv_imexMatrix_mul_le {γ ν τ L_ξ : ℝ} {n_ξ n_x : ℕ}
    (hγ : 0 ≤ γ) (hν : 0 ≤ ν) (hτ : 0 ≤ τ) (hnξ : 2 ≤ n_ξ) (M : Matrix (Fin n_ξ) (Fin n_x) ℝ) :
    ‖(imexMatrix γ ν τ L_ξ n_ξ)⁻¹ * M‖ ≤ (1 + γ * τ)⁻¹ * ‖M‖ :=
  (Matrix.linfty_opNorm_mul _ M).trans
    (mul_le_mul_of_nonneg_right (norm_inv_imexMatrix_le hγ hν hτ hnξ) (norm_nonneg M))

/-- Entrywise max-norm bound `gridMaxNorm (A⁻¹ * M) ≤ (1 + γ * τ)⁻¹ * gridMaxNorm M`. -/
theorem gridMaxNorm_inv_imexMatrix_mul_le {γ ν τ L_ξ : ℝ} {n_ξ n_x : ℕ}
    (hγ : 0 ≤ γ) (hν : 0 ≤ ν) (hτ : 0 ≤ τ) (hnξ : 2 ≤ n_ξ) (M : Matrix (Fin n_ξ) (Fin n_x) ℝ) :
    gridMaxNorm ((imexMatrix γ ν τ L_ξ n_ξ)⁻¹ * M) ≤ (1 + γ * τ)⁻¹ * gridMaxNorm M :=
  (gridMaxNorm_mul_le _ M).trans
    (mul_le_mul_of_nonneg_right (norm_inv_imexMatrix_le hγ hν hτ hnξ) (gridMaxNorm_nonneg M))

end VarahAndDominance

/-! ### 4. Quadrature/Input Bounds, Unique Existence, and Uniform Boundedness -/

section Boundedness

/-- External forcing matrix `G^n` sampled at collocation nodes `(x_j, ξ_i, n τ)`. -/
noncomputable def gridInput (L_x L_ξ τ : ℝ) (n_ξ n_x : ℕ) (G : ℝ → ℝ → ℝ → ℝ) (n : ℕ) :
    Matrix (Fin n_ξ) (Fin n_x) ℝ :=
  Matrix.of fun i j ↦ G (gridX L_x n_x j) (gridXi L_ξ n_ξ i) ((n : ℝ) * τ)

/-- Definitional unfolding of `gridInput`. -/
theorem gridInput_def (L_x L_ξ τ : ℝ) (n_ξ n_x : ℕ) (G : ℝ → ℝ → ℝ → ℝ) (n : ℕ) :
    gridInput L_x L_ξ τ n_ξ n_x G n =
      Matrix.of fun i j ↦ G (gridX L_x n_x j) (gridXi L_ξ n_ξ i) ((n : ℝ) * τ) := rfl

/-- Entry formula for `gridInput`. -/
@[simp, grind =]
theorem gridInput_apply (L_x L_ξ τ : ℝ) (n_ξ n_x : ℕ) (G : ℝ → ℝ → ℝ → ℝ) (n : ℕ)
    (i : Fin n_ξ) (j : Fin n_x) :
    gridInput L_x L_ξ τ n_ξ n_x G n i j = G (gridX L_x n_x j) (gridXi L_ξ n_ξ i) ((n : ℝ) * τ) :=
  rfl

/-- Uniform entrywise bound on `quadOp W S L_x L_ξ n_ξ n_x V`. -/
theorem abs_quadOp_apply_le {L_x L_ξ C_W C_S : ℝ} {n_ξ n_x : ℕ}
    {W : ℝ → ℝ → ℝ → ℝ → ℝ} {S : ℝ → ℝ}
    (hCW : 0 < C_W) (hLx : 0 < L_x) (hLξ : 0 < L_ξ) (hnx : 0 < n_x) (hnξ : 2 ≤ n_ξ)
    (hW : ∀ x ∈ Set.Icc (-L_x) L_x, ∀ ξ ∈ Set.Icc (-L_ξ) L_ξ,
      ∀ y ∈ Set.Icc (-L_x) L_x, ∀ η ∈ Set.Icc (-L_ξ) L_ξ, |W x ξ y η| ≤ C_W)
    (hS : ∀ v : ℝ, |S v| ≤ C_S)
    (V : Matrix (Fin n_ξ) (Fin n_x) ℝ) (i : Fin n_ξ) (j : Fin n_x) :
    |quadOp W S L_x L_ξ n_ξ n_x V i j| ≤ (4 * L_x * L_ξ) * C_W * C_S := by
  rw [quadOp_apply]
  have h1 : |∑ j' : Fin n_x, ∑ i' : Fin n_ξ,
      W (gridX L_x n_x j) (gridXi L_ξ n_ξ i) (gridX L_x n_x j') (gridXi L_ξ n_ξ i') *
        S (V i' j') * weightX L_x n_x j' * weightXi L_ξ n_ξ i'| ≤
      ∑ j' : Fin n_x, ∑ i' : Fin n_ξ,
        (C_W * C_S) * (weightX L_x n_x j' * weightXi L_ξ n_ξ i') := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j' _ ↦
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i' _ ↦ ?_))
    have hWb := hW _ (gridX_mem_Icc hLx j) _ (gridXi_mem_Icc hLξ hnξ i)
      _ (gridX_mem_Icc hLx j') _ (gridXi_mem_Icc hLξ hnξ i')
    have hwX := (weightX_pos hLx hnx j').le; have hwXi := (weightXi_pos hLξ hnξ i').le
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hwX, abs_of_nonneg hwXi]
    have hWS := mul_le_mul hWb (hS (V i' j')) (abs_nonneg _) hCW.le
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hWS hwX) hwXi).trans_eq (by ring)
  have h2 : (∑ j' : Fin n_x, ∑ i' : Fin n_ξ,
      (C_W * C_S) * (weightX L_x n_x j' * weightXi L_ξ n_ξ i')) =
      (C_W * C_S) * ∑ j' : Fin n_x, ∑ i' : Fin n_ξ,
        weightX L_x n_x j' * weightXi L_ξ n_ξ i' := by simp_rw [Finset.mul_sum]
  rw [h2, sum_weights_eq_measure L_x L_ξ hnx hnξ] at h1; linarith

/-- Induced `ℓ_∞` bound on `quadOp`. -/
theorem norm_quadOp_le {L_x L_ξ C_W C_S : ℝ} {n_ξ n_x : ℕ}
    {W : ℝ → ℝ → ℝ → ℝ → ℝ} {S : ℝ → ℝ}
    (hCW : 0 < C_W) (hCS : 0 < C_S) (hLx : 0 < L_x) (hLξ : 0 < L_ξ) (hnx : 0 < n_x) (hnξ : 2 ≤ n_ξ)
    (hW : ∀ x ∈ Set.Icc (-L_x) L_x, ∀ ξ ∈ Set.Icc (-L_ξ) L_ξ,
      ∀ y ∈ Set.Icc (-L_x) L_x, ∀ η ∈ Set.Icc (-L_ξ) L_ξ, |W x ξ y η| ≤ C_W)
    (hS : ∀ v : ℝ, |S v| ≤ C_S)
    (V : Matrix (Fin n_ξ) (Fin n_x) ℝ) :
    ‖quadOp W S L_x L_ξ n_ξ n_x V‖ ≤ (n_x : ℝ) * (4 * L_x * L_ξ) * C_W * C_S := by
  refine (norm_le_iff_rowSum_le (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg n_x)
    (by positivity)) hCW.le) hCS.le)).mpr fun i ↦ ?_
  calc ∑ j : Fin n_x, |quadOp W S L_x L_ξ n_ξ n_x V i j|
      ≤ ∑ _j : Fin n_x, (4 * L_x * L_ξ) * C_W * C_S :=
        Finset.sum_le_sum fun j _ ↦ abs_quadOp_apply_le hCW hLx hLξ hnx hnξ hW hS V i j
    _ = (n_x : ℝ) * (4 * L_x * L_ξ) * C_W * C_S := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

/-- Induced `ℓ_∞` bound on `gridInput`. -/
theorem norm_gridInput_le {L_x L_ξ τ C_G : ℝ} {n_ξ n_x : ℕ} {G : ℝ → ℝ → ℝ → ℝ}
    (hCG : 0 < C_G) (hLx : 0 < L_x) (hLξ : 0 < L_ξ) (hnξ : 2 ≤ n_ξ)
    (hG : ∀ x ∈ Set.Icc (-L_x) L_x, ∀ ξ ∈ Set.Icc (-L_ξ) L_ξ, ∀ t : ℝ, |G x ξ t| ≤ C_G)
    (n : ℕ) :
    ‖gridInput L_x L_ξ τ n_ξ n_x G n‖ ≤ (n_x : ℝ) * C_G := by
  refine (norm_le_iff_rowSum_le (mul_nonneg (Nat.cast_nonneg n_x) hCG.le)).mpr fun i ↦ ?_
  calc ∑ j : Fin n_x, |gridInput L_x L_ξ τ n_ξ n_x G n i j|
      ≤ ∑ _j : Fin n_x, C_G := Finset.sum_le_sum fun j _ ↦ by
        rw [gridInput_apply]
        exact hG _ (gridX_mem_Icc hLx j) _ (gridXi_mem_Icc hLξ hnξ i) _
    _ = (n_x : ℝ) * C_G := by simp [Finset.sum_const, nsmul_eq_mul]

/-- Explicit recursive construction of the IMEX time-stepping sequence via `(imexMatrix ...)⁻¹`. -/
noncomputable def imexSeq (γ ν τ L_x L_ξ : ℝ) (n_ξ n_x : ℕ) (W : ℝ → ℝ → ℝ → ℝ → ℝ)
    (S : ℝ → ℝ) (G_seq : ℕ → Matrix (Fin n_ξ) (Fin n_x) ℝ)
    (V₀ : Matrix (Fin n_ξ) (Fin n_x) ℝ) : ℕ → Matrix (Fin n_ξ) (Fin n_x) ℝ
  | 0 => V₀
  | n + 1 => let Vn := imexSeq γ ν τ L_x L_ξ n_ξ n_x W S G_seq V₀ n
    (imexMatrix γ ν τ L_ξ n_ξ)⁻¹ * (Vn + τ • quadOp W S L_x L_ξ n_ξ n_x Vn + τ • G_seq n)

/-- Initial step of `imexSeq`. -/
@[simp]
theorem imexSeq_zero (γ ν τ L_x L_ξ : ℝ) (n_ξ n_x : ℕ) (W : ℝ → ℝ → ℝ → ℝ → ℝ) (S : ℝ → ℝ)
    (G_seq : ℕ → Matrix (Fin n_ξ) (Fin n_x) ℝ) (V₀ : Matrix (Fin n_ξ) (Fin n_x) ℝ) :
    imexSeq γ ν τ L_x L_ξ n_ξ n_x W S G_seq V₀ 0 = V₀ := rfl

/-- Recursive step of `imexSeq`. -/
theorem imexSeq_succ (γ ν τ L_x L_ξ : ℝ) (n_ξ n_x : ℕ) (W : ℝ → ℝ → ℝ → ℝ → ℝ) (S : ℝ → ℝ)
    (G_seq : ℕ → Matrix (Fin n_ξ) (Fin n_x) ℝ) (V₀ : Matrix (Fin n_ξ) (Fin n_x) ℝ) (n : ℕ) :
    imexSeq γ ν τ L_x L_ξ n_ξ n_x W S G_seq V₀ (n + 1) = (imexMatrix γ ν τ L_ξ n_ξ)⁻¹ *
      (imexSeq γ ν τ L_x L_ξ n_ξ n_x W S G_seq V₀ n +
        τ • quadOp W S L_x L_ξ n_ξ n_x (imexSeq γ ν τ L_x L_ξ n_ξ n_x W S G_seq V₀ n) +
        τ • G_seq n) := rfl

/-- `imexSeq` satisfies `IsIMEXSequence` for `0 ≤ γ`, `0 ≤ ν`, `0 ≤ τ`, and `2 ≤ n_ξ`. -/
theorem imexSeq_isIMEXSequence {γ ν τ L_x L_ξ : ℝ} {n_ξ n_x : ℕ}
    (hγ : 0 ≤ γ) (hν : 0 ≤ ν) (hτ : 0 ≤ τ) (hnξ : 2 ≤ n_ξ)
    (W : ℝ → ℝ → ℝ → ℝ → ℝ) (S : ℝ → ℝ) (G_seq : ℕ → Matrix (Fin n_ξ) (Fin n_x) ℝ)
    (V₀ : Matrix (Fin n_ξ) (Fin n_x) ℝ) :
    IsIMEXSequence γ ν τ L_x L_ξ n_ξ n_x W S G_seq V₀
      (imexSeq γ ν τ L_x L_ξ n_ξ n_x W S G_seq V₀) := by
  have hdet := isUnit_det_imexMatrix (L_ξ := L_ξ) hγ hν hτ hnξ
  rw [isIMEXSequence_iff]
  exact ⟨rfl, fun n ↦ by
    rw [imexSeq_succ, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]⟩

/-- Any sequence satisfying `IsIMEXSequence` equals `imexSeq`. -/
theorem eq_imexSeq_of_isIMEXSequence {γ ν τ L_x L_ξ : ℝ} {n_ξ n_x : ℕ}
    (hγ : 0 ≤ γ) (hν : 0 ≤ ν) (hτ : 0 ≤ τ) (hnξ : 2 ≤ n_ξ)
    {W : ℝ → ℝ → ℝ → ℝ → ℝ} {S : ℝ → ℝ} {G_seq : ℕ → Matrix (Fin n_ξ) (Fin n_x) ℝ}
    {V₀ : Matrix (Fin n_ξ) (Fin n_x) ℝ} {V : ℕ → Matrix (Fin n_ξ) (Fin n_x) ℝ}
    (hV : IsIMEXSequence γ ν τ L_x L_ξ n_ξ n_x W S G_seq V₀ V) :
    V = imexSeq γ ν τ L_x L_ξ n_ξ n_x W S G_seq V₀ := by
  have hdet := isUnit_det_imexMatrix (L_ξ := L_ξ) hγ hν hτ hnξ
  rw [isIMEXSequence_iff] at hV; funext n; induction n with
  | zero => rw [hV.1, imexSeq_zero]
  | succ n ih =>
    calc V (n + 1) = ((imexMatrix γ ν τ L_ξ n_ξ)⁻¹ * imexMatrix γ ν τ L_ξ n_ξ) * V (n + 1) := by
          rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
      _ = (imexMatrix γ ν τ L_ξ n_ξ)⁻¹ * (imexMatrix γ ν τ L_ξ n_ξ * V (n + 1)) :=
          Matrix.mul_assoc _ _ _
      _ = imexSeq γ ν τ L_x L_ξ n_ξ n_x W S G_seq V₀ (n + 1) := by rw [hV.2 n, ih, imexSeq_succ]

/-- Unique existence of the IMEX sequence solving `IsIMEXSequence`. -/
theorem existsUnique_imexSequence {γ ν τ L_x L_ξ : ℝ} {n_ξ n_x : ℕ}
    (hγ : 0 ≤ γ) (hν : 0 ≤ ν) (hτ : 0 ≤ τ) (hnξ : 2 ≤ n_ξ)
    (W : ℝ → ℝ → ℝ → ℝ → ℝ) (S : ℝ → ℝ) (G_seq : ℕ → Matrix (Fin n_ξ) (Fin n_x) ℝ)
    (V₀ : Matrix (Fin n_ξ) (Fin n_x) ℝ) :
    ∃! V : ℕ → Matrix (Fin n_ξ) (Fin n_x) ℝ,
      IsIMEXSequence γ ν τ L_x L_ξ n_ξ n_x W S G_seq V₀ V :=
  ⟨_, imexSeq_isIMEXSequence hγ hν hτ hnξ W S G_seq V₀,
    fun _ hV ↦ eq_imexSeq_of_isIMEXSequence hγ hν hτ hnξ hV⟩

/-- One-step contraction estimate for an IMEX step under Hypothesis 2.1 bounds. -/
theorem norm_imex_step_le {γ ν τ L_x L_ξ C_W C_S C_G : ℝ} {n_ξ n_x : ℕ}
    {W : ℝ → ℝ → ℝ → ℝ → ℝ} {S : ℝ → ℝ} {G : ℝ → ℝ → ℝ → ℝ}
    (hCW : 0 < C_W) (hCS : 0 < C_S) (hCG : 0 < C_G)
    (hγ : 0 ≤ γ) (hν : 0 ≤ ν) (hτ : 0 ≤ τ)
    (hLx : 0 < L_x) (hLξ : 0 < L_ξ) (hnx : 0 < n_x) (hnξ : 2 ≤ n_ξ)
    (hW : ∀ x ∈ Set.Icc (-L_x) L_x, ∀ ξ ∈ Set.Icc (-L_ξ) L_ξ,
      ∀ y ∈ Set.Icc (-L_x) L_x, ∀ η ∈ Set.Icc (-L_ξ) L_ξ, |W x ξ y η| ≤ C_W)
    (hS : ∀ v : ℝ, |S v| ≤ C_S)
    (hG : ∀ x ∈ Set.Icc (-L_x) L_x, ∀ ξ ∈ Set.Icc (-L_ξ) L_ξ, ∀ t : ℝ, |G x ξ t| ≤ C_G)
    {V₀ : Matrix (Fin n_ξ) (Fin n_x) ℝ} {V : ℕ → Matrix (Fin n_ξ) (Fin n_x) ℝ}
    (hV : IsIMEXSequence γ ν τ L_x L_ξ n_ξ n_x W S (gridInput L_x L_ξ τ n_ξ n_x G) V₀ V)
    (n : ℕ) :
    ‖V (n + 1)‖ ≤ (1 + γ * τ)⁻¹ *
      (‖V n‖ + τ * ((n_x : ℝ) * ((4 * L_x * L_ξ) * C_W * C_S + C_G))) := by
  have hdet := isUnit_det_imexMatrix (L_ξ := L_ξ) hγ hν hτ hnξ
  rw [isIMEXSequence_iff] at hV
  have hsol : V (n + 1) = (imexMatrix γ ν τ L_ξ n_ξ)⁻¹ *
      (V n + τ • quadOp W S L_x L_ξ n_ξ n_x (V n) + τ • gridInput L_x L_ξ τ n_ξ n_x G n) := by
    calc V (n + 1) = ((imexMatrix γ ν τ L_ξ n_ξ)⁻¹ * imexMatrix γ ν τ L_ξ n_ξ) * V (n + 1) := by
          rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
      _ = _ := by rw [Matrix.mul_assoc, hV.2 n]
  rw [hsol]
  refine (norm_inv_imexMatrix_mul_le hγ hν hτ hnξ _).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hQ := norm_quadOp_le hCW hCS hLx hLξ hnx hnξ hW hS (V n)
  have hGb := norm_gridInput_le (τ := τ) (n_x := n_x) hCG hLx hLξ hnξ hG n
  calc ‖V n + τ • quadOp W S L_x L_ξ n_ξ n_x (V n) + τ • gridInput L_x L_ξ τ n_ξ n_x G n‖
      ≤ ‖V n‖ + ‖τ • quadOp W S L_x L_ξ n_ξ n_x (V n)‖ +
          ‖τ • gridInput L_x L_ξ τ n_ξ n_x G n‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ = ‖V n‖ + τ * ‖quadOp W S L_x L_ξ n_ξ n_x (V n)‖ +
          τ * ‖gridInput L_x L_ξ τ n_ξ n_x G n‖ := by simp [norm_smul, Real.norm_of_nonneg hτ]
    _ ≤ ‖V n‖ + τ * ((n_x : ℝ) * (4 * L_x * L_ξ) * C_W * C_S) +
          τ * ((n_x : ℝ) * C_G) := by gcongr
    _ = ‖V n‖ + τ * ((n_x : ℝ) * ((4 * L_x * L_ξ) * C_W * C_S + C_G)) := by ring

/-- Uniform boundedness of the IMEX sequence (Lemma 2.2): for all `n : ℕ`,
`‖V n‖ ≤ ‖V 0‖ + n_x * ((4 * L_x * L_ξ) * C_W * C_S + C_G) / γ`. -/
theorem imex_boundedness {γ ν τ L_x L_ξ C_W C_S C_G : ℝ} {n_ξ n_x : ℕ}
    {W : ℝ → ℝ → ℝ → ℝ → ℝ} {S : ℝ → ℝ} {G : ℝ → ℝ → ℝ → ℝ}
    (hCW : 0 < C_W) (hCS : 0 < C_S) (hCG : 0 < C_G)
    (hγ : 0 < γ) (hν : 0 ≤ ν) (hτ : 0 ≤ τ)
    (hLx : 0 < L_x) (hLξ : 0 < L_ξ) (hnx : 0 < n_x) (hnξ : 2 ≤ n_ξ)
    (hW : ∀ x ∈ Set.Icc (-L_x) L_x, ∀ ξ ∈ Set.Icc (-L_ξ) L_ξ,
      ∀ y ∈ Set.Icc (-L_x) L_x, ∀ η ∈ Set.Icc (-L_ξ) L_ξ, |W x ξ y η| ≤ C_W)
    (hS : ∀ v : ℝ, |S v| ≤ C_S)
    (hG : ∀ x ∈ Set.Icc (-L_x) L_x, ∀ ξ ∈ Set.Icc (-L_ξ) L_ξ, ∀ t : ℝ, |G x ξ t| ≤ C_G)
    {V₀ : Matrix (Fin n_ξ) (Fin n_x) ℝ} {V : ℕ → Matrix (Fin n_ξ) (Fin n_x) ℝ}
    (hV : IsIMEXSequence γ ν τ L_x L_ξ n_ξ n_x W S (gridInput L_x L_ξ τ n_ξ n_x G) V₀ V)
    (n : ℕ) :
    ‖V n‖ ≤ ‖V 0‖ + (n_x : ℝ) * ((4 * L_x * L_ξ) * C_W * C_S + C_G) / γ := by
  set r : ℝ := (1 + γ * τ)⁻¹
  set B : ℝ := (n_x : ℝ) * ((4 * L_x * L_ξ) * C_W * C_S + C_G)
  have hden_pos : 0 < 1 + γ * τ := by positivity
  have hr_nn : 0 ≤ r := by dsimp [r]; positivity
  have hr_le_one : r ≤ 1 := inv_le_one_of_one_le₀ (by linarith [mul_nonneg hγ.le hτ])
  have hB_nn : 0 ≤ B := mul_nonneg (Nat.cast_nonneg n_x)
    (add_nonneg (mul_nonneg (mul_nonneg (by positivity) hCW.le) hCS.le) hCG.le)
  have hrγτ : r * γ * τ = 1 - r := by dsimp [r]; field_simp [hden_pos.ne']; ring
  have hgeom : ∀ k : ℕ, ‖V k‖ ≤ r ^ k * ‖V 0‖ + (1 - r ^ k) * (B / γ) := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      have hstep := norm_imex_step_le hCW hCS hCG hγ.le hν hτ hLx hLξ hnx hnξ hW hS hG hV k
      have h1 : ‖V (k + 1)‖ ≤ r * (r ^ k * ‖V 0‖ + (1 - r ^ k) * (B / γ) + τ * B) :=
        hstep.trans (mul_le_mul_of_nonneg_left (by linarith) hr_nn)
      have hτB : r * (τ * B) = (1 - r) * (B / γ) := by
        calc r * (τ * B) = (r * γ * τ) * (B / γ) := by field_simp [hγ.ne']
          _ = (1 - r) * (B / γ) := by rw [hrγτ]
      refine h1.trans_eq ?_
      calc r * (r ^ k * ‖V 0‖ + (1 - r ^ k) * (B / γ) + τ * B)
          = (r * r ^ k) * ‖V 0‖ + r * (1 - r ^ k) * (B / γ) + r * (τ * B) := by ring
        _ = r ^ (k + 1) * ‖V 0‖ + (1 - r ^ (k + 1)) * (B / γ) := by rw [hτB, pow_succ']; ring
  exact (hgeom n).trans (add_le_add
    (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hr_nn hr_le_one))
    (mul_le_of_le_one_left (div_nonneg hB_nn hγ.le) (by linarith [pow_nonneg hr_nn n])))

/-- Combined unique existence and uniform boundedness of the IMEX sequence (Lemma 2.2) under
`IsBoundedNeuralFieldData`. -/
theorem imex_existsUnique_bounded {γ ν τ L_x L_ξ : ℝ} {n_ξ n_x : ℕ}
    {W : ℝ → ℝ → ℝ → ℝ → ℝ} {S : ℝ → ℝ} {G : ℝ → ℝ → ℝ → ℝ}
    (hb : IsBoundedNeuralFieldData L_x L_ξ W S G) (hγ : 0 < γ) (hν : 0 ≤ ν) (hτ : 0 ≤ τ)
    (hLx : 0 < L_x) (hLξ : 0 < L_ξ) (hnx : 0 < n_x) (hnξ : 2 ≤ n_ξ)
    (V₀ : Matrix (Fin n_ξ) (Fin n_x) ℝ) :
    ∃ C_W C_S C_G : ℝ, 0 < C_W ∧ 0 < C_S ∧ 0 < C_G ∧
      ∃! V : ℕ → Matrix (Fin n_ξ) (Fin n_x) ℝ,
        IsIMEXSequence γ ν τ L_x L_ξ n_ξ n_x W S (gridInput L_x L_ξ τ n_ξ n_x G) V₀ V ∧
        ∀ n : ℕ, ‖V n‖ ≤
          ‖V 0‖ + (n_x : ℝ) * ((4 * L_x * L_ξ) * C_W * C_S + C_G) / γ := by
  obtain ⟨C_W, C_S, C_G, hCW, hCS, hCG, hW, hS, hG⟩ := hb
  obtain ⟨V, hV, huniq⟩ :=
    existsUnique_imexSequence hγ.le hν hτ hnξ W S (gridInput L_x L_ξ τ n_ξ n_x G) V₀
  exact ⟨C_W, C_S, C_G, hCW, hCS, hCG, V,
    ⟨hV, imex_boundedness hCW hCS hCG hγ hν hτ hLx hLξ hnx hnξ hW hS hG hV⟩,
    fun V' hV' ↦ huniq V' hV'.1⟩

end Boundedness

/-! ### 5. Discrete M-Matrix Comparison Principle for `imexMatrix` -/

section ComparisonPrinciple

/-- Discrete M-matrix monotonicity for `imexMatrix`: if `0 ≤ (A *ᵥ v) i` for all `i`, then
`0 ≤ v i` for all `i`. -/
theorem imexMatrix_nonneg_of_mulVec_nonneg {γ ν τ L_ξ : ℝ} {n_ξ : ℕ}
    (hγ : 0 ≤ γ) (hν : 0 ≤ ν) (hτ : 0 ≤ τ) (hnξ : 2 ≤ n_ξ)
    {v : Fin n_ξ → ℝ} (hv : ∀ i : Fin n_ξ, 0 ≤ (imexMatrix γ ν τ L_ξ n_ξ *ᵥ v) i)
    (i : Fin n_ξ) : 0 ≤ v i := by
  have hne : (Finset.univ : Finset (Fin n_ξ)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨i₀, -, hi₀_min⟩ := Finset.exists_min_image Finset.univ v hne
  have hrow_sum : (∑ j : Fin n_ξ, imexMatrix γ ν τ L_ξ n_ξ i₀ j) = 1 + γ * τ := by
    simpa [Matrix.mulVec, dotProduct] using congr_fun (imexMatrix_mulVec_one γ ν τ L_ξ n_ξ) i₀
  have hmul : (imexMatrix γ ν τ L_ξ n_ξ *ᵥ v) i₀ ≤ (1 + γ * τ) * v i₀ := by
    rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase Finset.univ
      (fun j ↦ imexMatrix γ ν τ L_ξ n_ξ i₀ j * v j) (Finset.mem_univ i₀)]
    have hoff : (∑ j ∈ Finset.univ.erase i₀, imexMatrix γ ν τ L_ξ n_ξ i₀ j * v j) ≤
        ∑ j ∈ Finset.univ.erase i₀, imexMatrix γ ν τ L_ξ n_ξ i₀ j * v i₀ :=
      Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonpos_left (hi₀_min j (Finset.mem_univ j))
        (imexMatrix_offDiag_nonpos hν hτ (Finset.mem_erase.mp hj).1.symm)
    calc imexMatrix γ ν τ L_ξ n_ξ i₀ i₀ * v i₀ +
          ∑ j ∈ Finset.univ.erase i₀, imexMatrix γ ν τ L_ξ n_ξ i₀ j * v j
        ≤ imexMatrix γ ν τ L_ξ n_ξ i₀ i₀ * v i₀ +
            ∑ j ∈ Finset.univ.erase i₀, imexMatrix γ ν τ L_ξ n_ξ i₀ j * v i₀ :=
          add_le_add le_rfl hoff
      _ = (∑ j : Fin n_ξ, imexMatrix γ ν τ L_ξ n_ξ i₀ j) * v i₀ := by
          rw [← Finset.sum_mul, ← add_mul, Finset.add_sum_erase Finset.univ
            (fun j ↦ imexMatrix γ ν τ L_ξ n_ξ i₀ j) (Finset.mem_univ i₀)]
      _ = (1 + γ * τ) * v i₀ := by rw [hrow_sum]
  exact (nonneg_of_mul_nonneg_right ((hv i₀).trans hmul) (by positivity : 0 < 1 + γ * τ)).trans
    (hi₀_min i (Finset.mem_univ i))

/-- Discrete M-matrix comparison principle for `imexMatrix`: if `|(A *ᵥ w) i| ≤ (A *ᵥ b) i`
for all `i`, then `|w i| ≤ b i` for all `i`. -/
theorem abs_le_of_imexMatrix_mulVec_abs_le {γ ν τ L_ξ : ℝ} {n_ξ : ℕ}
    (hγ : 0 ≤ γ) (hν : 0 ≤ ν) (hτ : 0 ≤ τ) (hnξ : 2 ≤ n_ξ) {w b : Fin n_ξ → ℝ}
    (hwb : ∀ i : Fin n_ξ,
      |(imexMatrix γ ν τ L_ξ n_ξ *ᵥ w) i| ≤ (imexMatrix γ ν τ L_ξ n_ξ *ᵥ b) i)
    (i : Fin n_ξ) : |w i| ≤ b i := by
  have h1 : 0 ≤ (b - w) i := imexMatrix_nonneg_of_mulVec_nonneg hγ hν hτ hnξ (v := b - w)
    (fun j ↦ by rw [Matrix.mulVec_sub, Pi.sub_apply]; linarith [(le_abs_self _).trans (hwb j)]) i
  have h2 : 0 ≤ (b + w) i := imexMatrix_nonneg_of_mulVec_nonneg hγ hν hτ hnξ (v := b + w)
    (fun j ↦ by rw [Matrix.mulVec_add, Pi.add_apply]; linarith [(neg_le_abs _).trans (hwb j)]) i
  rw [Pi.sub_apply] at h1; rw [Pi.add_apply] at h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Matrix-column form of the discrete M-matrix comparison principle for `imexMatrix`. -/
theorem abs_entry_le_of_imexMatrix_mul_abs_le {γ ν τ L_ξ : ℝ} {n_ξ n_x : ℕ}
    (hγ : 0 ≤ γ) (hν : 0 ≤ ν) (hτ : 0 ≤ τ) (hnξ : 2 ≤ n_ξ)
    {W B : Matrix (Fin n_ξ) (Fin n_x) ℝ}
    (hWB : ∀ (i : Fin n_ξ) (j : Fin n_x),
      |(imexMatrix γ ν τ L_ξ n_ξ * W) i j| ≤ (imexMatrix γ ν τ L_ξ n_ξ * B) i j)
    (i : Fin n_ξ) (j : Fin n_x) : |W i j| ≤ B i j :=
  abs_le_of_imexMatrix_mulVec_abs_le hγ hν hτ hnξ (fun k ↦ hWB k j) i

end ComparisonPrinciple

end Papers.arxiv_2003_12761
