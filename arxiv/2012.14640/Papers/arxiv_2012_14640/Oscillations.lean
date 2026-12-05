module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Corban Harwood and Ethan Jensen, "Eigenvector decomposition to determine the existence, shape, and
location of numerical oscillations in Parabolic PDEs", arXiv:2012.14640v1 (2020),
https://arxiv.org/abs/2012.14640v1. Original paper copyright (c) 2020 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2012_14640.RationalSchemes
public import Papers.arxiv_2012_14640.Toeplitz

/-!
# Spectral Expansion and the Fundamental Theorem of Numerical Oscillations (`arXiv:2012.14640v1`)

This module formalizes Section 3 (lines 98–141) of Corban Harwood and Ethan Jensen, *Eigenvector
decomposition to determine the existence, shape, and location of numerical oscillations in
Parabolic PDEs* (`FinalDraft.tex`), building directly on
`Papers.arxiv_2012_14640.Toeplitz` and `Papers.arxiv_2012_14640.RationalSchemes`.

## Main declarations

* Discrete finite sine transform (DST) and modal expansion: `Papers.arxiv_2012_14640.dstCoeff`,
  `Papers.arxiv_2012_14640.dstCoeff_def`, `Papers.arxiv_2012_14640.dstCoeff_apply`,
  `Papers.arxiv_2012_14640.dstCoeff_eq_sineEigMatrix_mulVec`,
  `Papers.arxiv_2012_14640.dstCoeff_discreteSineMode`, `Papers.arxiv_2012_14640.dstCoeff_add`,
  `Papers.arxiv_2012_14640.dstCoeff_sub`, `Papers.arxiv_2012_14640.dstCoeff_smul`,
  `Papers.arxiv_2012_14640.eq_sum_smul_dstCoeff`.
* Shifted Laplacian Toeplitz (`r • T₀ - c • I`) and rational step actions:
  `Papers.arxiv_2012_14640.isSymm_shiftedLaplacianToeplitz`,
  `Papers.arxiv_2012_14640.posSemidef_neg_shiftedLaplacianToeplitz`,
  `Papers.arxiv_2012_14640.mulVec_shiftedLaplacianToeplitz_discreteSineMode`,
  `Papers.arxiv_2012_14640.isSymm_aeval`, `Papers.arxiv_2012_14640.isSymm_rationalStepMatrix`,
  `Papers.arxiv_2012_14640.mulVec_rationalStepMatrix_shiftedLaplacianToeplitz`,
  `Papers.arxiv_2012_14640.mulVec_pow_rationalStepMatrix_shiftedLaplacianToeplitz`,
  `Papers.arxiv_2012_14640.dstCoeff_pow_rationalStepMatrix_shifted_mulVec`,
  `Papers.arxiv_2012_14640.mulVec_rationalStepMatrix_laplacianToeplitz`,
  `Papers.arxiv_2012_14640.mulVec_pow_rationalStepMatrix_laplacianToeplitz`,
  `Papers.arxiv_2012_14640.dstCoeff_pow_rationalStepMatrix_mulVec`.
* Spectral expansion of affine rational time stepping:
  `Papers.arxiv_2012_14640.affineStepSeq_shifted_spectral_expansion`,
  `Papers.arxiv_2012_14640.dstCoeff_affineStepSeq_shifted_sub`,
  `Papers.arxiv_2012_14640.affineStepSeq_rational_spectral_expansion`,
  `Papers.arxiv_2012_14640.dstCoeff_affineStepSeq_sub`.
* Fundamental Theorem of Numerical Oscillations:
  `Papers.arxiv_2012_14640.IsModalOscillationFree`,
  `Papers.arxiv_2012_14640.isModalOscillationFree_def`,
  `Papers.arxiv_2012_14640.isModalOscillationFree_iff`,
  `Papers.arxiv_2012_14640.fundamental_theorem_numerical_oscillations_shifted`,
  `Papers.arxiv_2012_14640.fundamental_theorem_numerical_oscillations`,
  `Papers.arxiv_2012_14640.fundamental_theorem_numerical_oscillations_of_tendsto_pow_zero`,
  `Papers.arxiv_2012_14640.modal_oscillation_alternates_of_neg_shifted`,
  `Papers.arxiv_2012_14640.modal_oscillation_alternates_of_neg`.
* Scheme eigenspectra, unconditional oscillation-freeness, and high-frequency oscillation shape:
  `Papers.arxiv_2012_14640.mulVec_taylorRK_discreteSineMode`,
  `Papers.arxiv_2012_14640.mulVec_backwardEuler_discreteSineMode`,
  `Papers.arxiv_2012_14640.mulVec_crankNicolson_discreteSineMode`,
  `Papers.arxiv_2012_14640.isModalOscillationFree_even_taylorRK_shifted`,
  `Papers.arxiv_2012_14640.isModalOscillationFree_even_taylorRK`,
  `Papers.arxiv_2012_14640.isModalOscillationFree_backwardEuler_shifted`,
  `Papers.arxiv_2012_14640.isModalOscillationFree_backwardEuler`,
  `Papers.arxiv_2012_14640.strictAnti_odd_taylorRK_eig`,
  `Papers.arxiv_2012_14640.strictAnti_crankNicolson_eig`,
  `Papers.arxiv_2012_14640.neg_of_le_of_strictAnti`,
  `Papers.arxiv_2012_14640.neg_last_of_exists_neg_of_strictAnti`,
  `Papers.arxiv_2012_14640.odd_taylorRK_eig_neg_suffix`,
  `Papers.arxiv_2012_14640.odd_taylorRK_last_eig_neg_of_exists_neg`,
  `Papers.arxiv_2012_14640.crankNicolson_eig_neg_suffix`,
  `Papers.arxiv_2012_14640.crankNicolson_last_eig_neg_of_exists_neg`,
  `Papers.arxiv_2012_14640.crankNicolson_three_oscillation_witness`,
  `Papers.arxiv_2012_14640.crankNicolson_three_smooth_initial_witness`.

## Source correspondence

* `FinalDraft.tex`, Section 3 (lines 98–141):
  * Spectral expansion and DST coefficients (lines 118–125):
    `Papers.arxiv_2012_14640.dstCoeff`, `Papers.arxiv_2012_14640.eq_sum_smul_dstCoeff`,
    `Papers.arxiv_2012_14640.affineStepSeq_rational_spectral_expansion`,
    `Papers.arxiv_2012_14640.dstCoeff_affineStepSeq_sub`,
    `Papers.arxiv_2012_14640.affineStepSeq_shifted_spectral_expansion`,
    `Papers.arxiv_2012_14640.dstCoeff_affineStepSeq_shifted_sub`.
  * Theorem 3 (Fundamental Theorem of Numerical Oscillations, lines 100–129):
    `Papers.arxiv_2012_14640.IsModalOscillationFree`,
    `Papers.arxiv_2012_14640.fundamental_theorem_numerical_oscillations`,
    `Papers.arxiv_2012_14640.fundamental_theorem_numerical_oscillations_of_tendsto_pow_zero`,
    `Papers.arxiv_2012_14640.fundamental_theorem_numerical_oscillations_shifted`,
    `Papers.arxiv_2012_14640.modal_oscillation_alternates_of_neg`,
    `Papers.arxiv_2012_14640.modal_oscillation_alternates_of_neg_shifted`.
  * Section 3.1 (lines 132–136): `Papers.arxiv_2012_14640.mulVec_taylorRK_discreteSineMode`,
    `Papers.arxiv_2012_14640.mulVec_backwardEuler_discreteSineMode`,
    `Papers.arxiv_2012_14640.mulVec_crankNicolson_discreteSineMode`,
    `Papers.arxiv_2012_14640.isModalOscillationFree_even_taylorRK`,
    `Papers.arxiv_2012_14640.isModalOscillationFree_backwardEuler`.
  * Section 3.2 (lines 137–141): `Papers.arxiv_2012_14640.strictAnti_odd_taylorRK_eig`,
    `Papers.arxiv_2012_14640.strictAnti_crankNicolson_eig`,
    `Papers.arxiv_2012_14640.neg_of_le_of_strictAnti`,
    `Papers.arxiv_2012_14640.neg_last_of_exists_neg_of_strictAnti`,
    `Papers.arxiv_2012_14640.odd_taylorRK_eig_neg_suffix`,
    `Papers.arxiv_2012_14640.odd_taylorRK_last_eig_neg_of_exists_neg`,
    `Papers.arxiv_2012_14640.crankNicolson_eig_neg_suffix`,
    `Papers.arxiv_2012_14640.crankNicolson_last_eig_neg_of_exists_neg`.

## Formalization notes

None for the formalized Section 3 statements (note that Section 3.2 writes that the
Crank–Nicolson eigenspectrum is increasing on `(-4, 0)`, whereas as a function of the scaled
eigenvalue `r * λ_j < 0`, `(1 + x / 2) / (1 - x / 2)` is strictly increasing on all of
`(-∞, 2)`, yielding strict antitone ordering in `j` for every `r > 0`).
-/

@[expose] public section

open Filter Set
open scoped Matrix

namespace Papers.arxiv_2012_14640

/-! ### 1. Discrete Finite Sine Transform and Spectral Expansion -/

section DiscreteSineTransform

/-- The `j`-th discrete finite sine transform (DST) coefficient
`a_j = x_j ⬝ᵥ v` of a vector `v : Fin k → ℝ` against the `j`-th discrete sine mode
`Matrix.discreteSineMode k j`. -/
noncomputable def dstCoeff (k : ℕ) (v : Fin k → ℝ) (j : Fin k) : ℝ :=
  dotProduct (Matrix.discreteSineMode k j) v

/-- Definitional unfolding of `Papers.arxiv_2012_14640.dstCoeff`. -/
theorem dstCoeff_def (k : ℕ) (v : Fin k → ℝ) (j : Fin k) :
    dstCoeff k v j = dotProduct (Matrix.discreteSineMode k j) v :=
  rfl

/-- Evaluation formula for `Papers.arxiv_2012_14640.dstCoeff`. -/
@[simp, grind =]
theorem dstCoeff_apply (k : ℕ) (v : Fin k → ℝ) (j : Fin k) :
    dstCoeff k v j = dotProduct (Matrix.discreteSineMode k j) v :=
  rfl

/-- The DST coefficient vector of `v` equals `sineEigMatrix k *ᵥ v`. -/
theorem dstCoeff_eq_sineEigMatrix_mulVec (k : ℕ) (v : Fin k → ℝ) (j : Fin k) :
    dstCoeff k v j = (sineEigMatrix k *ᵥ v) j := by
  rw [dstCoeff_apply, Matrix.mulVec, dotProduct, dotProduct]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [(isSymm_sineEigMatrix k).apply n j, sineEigMatrix_apply]

/-- Orthogonality of discrete sine modes under `dstCoeff`:
`dstCoeff k (discreteSineMode k i) j = if i = j then (k + 1) / 2 else 0`. -/
theorem dstCoeff_discreteSineMode (k : ℕ) (i j : Fin k) :
    dstCoeff k (Matrix.discreteSineMode k i) j = if i = j then ((k : ℝ) + 1) / 2 else 0 := by
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl, dstCoeff_apply, Matrix.dotProduct_discreteSineMode_self]
  · rw [ite_eq_right hij, dstCoeff_apply, Matrix.dotProduct_discreteSineMode_eq_zero (Ne.symm hij)]

/-- Additivity of `dstCoeff`. -/
theorem dstCoeff_add (k : ℕ) (u v : Fin k → ℝ) (j : Fin k) :
    dstCoeff k (u + v) j = dstCoeff k u j + dstCoeff k v j := by
  rw [dstCoeff_apply, dstCoeff_apply, dstCoeff_apply, dotProduct_add]

/-- Subtraction linearity of `dstCoeff`. -/
theorem dstCoeff_sub (k : ℕ) (u v : Fin k → ℝ) (j : Fin k) :
    dstCoeff k (u - v) j = dstCoeff k u j - dstCoeff k v j := by
  rw [dstCoeff_apply, dstCoeff_apply, dstCoeff_apply, dotProduct_sub]

/-- Scalar-multiplication linearity of `dstCoeff`. -/
theorem dstCoeff_smul (k : ℕ) (c : ℝ) (v : Fin k → ℝ) (j : Fin k) :
    dstCoeff k (c • v) j = c * dstCoeff k v j := by
  rw [dstCoeff_apply, dstCoeff_apply, dotProduct_smul, smul_eq_mul]

/-- **Discrete finite sine inversion formula**:
every vector `v : Fin k → ℝ` expands in the discrete sine eigenbasis as
`v = (2 / (k + 1)) • ∑ j, dstCoeff k v j • Matrix.discreteSineMode k j`. -/
theorem eq_sum_smul_dstCoeff (k : ℕ) (v : Fin k → ℝ) :
    v = (2 / ((k : ℝ) + 1)) • ∑ j : Fin k, dstCoeff k v j • Matrix.discreteSineMode k j := by
  have hdet : IsUnit (sineEigMatrix k).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_sineEigMatrix k)
  have hmul : sineEigMatrix k * ((2 / ((k : ℝ) + 1)) • sineEigMatrix k) = 1 := by
    rw [← sineEigMatrix_inv k]
    exact Matrix.mul_nonsing_inv _ hdet
  have hv : v = (2 / ((k : ℝ) + 1)) • (sineEigMatrix k *ᵥ (sineEigMatrix k *ᵥ v)) := by
    calc
      v = (1 : Matrix (Fin k) (Fin k) ℝ) *ᵥ v := (Matrix.one_mulVec v).symm
      _ = (sineEigMatrix k * ((2 / ((k : ℝ) + 1)) • sineEigMatrix k)) *ᵥ v := by rw [hmul]
      _ = (sineEigMatrix k *ᵥ (((2 / ((k : ℝ) + 1)) • sineEigMatrix k) *ᵥ v)) :=
          (Matrix.mulVec_mulVec v _ _).symm
      _ = (2 / ((k : ℝ) + 1)) • (sineEigMatrix k *ᵥ (sineEigMatrix k *ᵥ v)) := by
          rw [Matrix.smul_mulVec, Matrix.mulVec_smul]
  conv_lhs => rw [hv]
  congr 1
  ext i
  rw [Matrix.mulVec, dotProduct, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Pi.smul_apply, smul_eq_mul, sineEigMatrix_apply, dstCoeff_eq_sineEigMatrix_mulVec, mul_comm]

end DiscreteSineTransform

/-! ### 2. Shifted Laplacian Toeplitz and Rational Step Actions -/

section ShiftedLaplacianAndRationalActions

/-- The shifted Laplacian Toeplitz matrix `r • T₀ - c • I` is symmetric for all `r c : ℝ`. -/
theorem isSymm_shiftedLaplacianToeplitz (k : ℕ) (r c : ℝ) :
    (r • laplacianToeplitz k - c • (1 : Matrix (Fin k) (Fin k) ℝ)).IsSymm :=
  ((isSymm_laplacianToeplitz k).smul r).sub ((Matrix.isSymm_one).smul c)

/-- For `0 ≤ r` and `0 ≤ c`, `-(r • T₀ - c • I)` is positive semidefinite. -/
theorem posSemidef_neg_shiftedLaplacianToeplitz {k : ℕ} {r c : ℝ} (hr : 0 ≤ r) (hc : 0 ≤ c) :
    (-(r • laplacianToeplitz k - c • (1 : Matrix (Fin k) (Fin k) ℝ))).PosSemidef := by
  have hneg : -(r • laplacianToeplitz k - c • (1 : Matrix (Fin k) (Fin k) ℝ)) =
      r • (-laplacianToeplitz k) + c • (1 : Matrix (Fin k) (Fin k) ℝ) := by
    rw [neg_sub, smul_neg, sub_eq_add_neg, add_comm]
  rw [hneg]
  exact ((posDef_neg_laplacianToeplitz k).posSemidef.smul hr).add
    (Matrix.PosDef.one.posSemidef.smul hc)

/-- Exact sine eigenpairs of the shifted Laplacian Toeplitz matrix `r • T₀ - c • I`:
`(r • T₀ - c • I) *ᵥ x_j = (r * λ_j - c) • x_j`. -/
theorem mulVec_shiftedLaplacianToeplitz_discreteSineMode (k : ℕ) (r c : ℝ) (j : Fin k) :
    (r • laplacianToeplitz k - c • (1 : Matrix (Fin k) (Fin k) ℝ)) *ᵥ
        Matrix.discreteSineMode k j =
      (r * laplacianToeplitzEig k j - c) • Matrix.discreteSineMode k j := by
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, mulVec_laplacianToeplitz_discreteSineMode,
    Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul, sub_smul]

/-- Evaluating any polynomial at a symmetric matrix yields a symmetric matrix. -/
theorem isSymm_aeval {n K : Type*} [Fintype n] [DecidableEq n] [CommRing K]
    {B : Matrix n n K} (hB : B.IsSymm) (p : Polynomial K) :
    (Polynomial.aeval B p).IsSymm := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
    exact Matrix.isSymm_one.smul a
  | add p q hp hq =>
    rw [map_add]
    exact hp.add hq
  | monomial m a _ =>
    simp only [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
      Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul]
    exact (hB.pow (m + 1)).smul a

/-- Any rational polynomial function `rationalStepMatrix p q B` of a symmetric matrix `B` is
symmetric whenever `Polynomial.aeval B q` is invertible. -/
theorem isSymm_rationalStepMatrix {n K : Type*} [Fintype n] [DecidableEq n] [Field K]
    {p q : Polynomial K} {B : Matrix n n K} (hB : B.IsSymm)
    (hq : IsUnit (Polynomial.aeval B q)) :
    (rationalStepMatrix p q B).IsSymm := by
  rw [Matrix.IsSymm, rationalStepMatrix_def, Matrix.transpose_mul, Matrix.transpose_nonsing_inv,
    (isSymm_aeval hB p).eq, (isSymm_aeval hB q).eq, ← rationalStepMatrix_def,
    ← rationalStepMatrix_eq_inv_mul hq]

private lemma mulVec_pow_of_mulVec_eq_smul {n K : Type*} [Fintype n] [DecidableEq n] [CommRing K]
    {M : Matrix n n K} {μ : K} {x : n → K} (hx : M *ᵥ x = μ • x) (m : ℕ) :
    (M ^ m) *ᵥ x = (μ ^ m) • x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hx, smul_smul, mul_comm,
      ← pow_succ']

private lemma dstCoeff_pow_mulVec_of_isSymm {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ}
    (hM : M.IsSymm) {μ : ℝ} {j : Fin k}
    (hx : M *ᵥ Matrix.discreteSineMode k j = μ • Matrix.discreteSineMode k j)
    (v : Fin k → ℝ) (n : ℕ) :
    dstCoeff k ((M ^ n) *ᵥ v) j = (μ ^ n) * dstCoeff k v j := by
  rw [dstCoeff_apply, (hM.pow n).dotProduct_mulVec_comm, mulVec_pow_of_mulVec_eq_smul hx n,
    dotProduct_smul, smul_eq_mul, dotProduct_comm, dstCoeff_apply]

/-- Action of a rational step matrix of `r • T₀ - c • I` on `Matrix.discreteSineMode k j`. -/
theorem mulVec_rationalStepMatrix_shiftedLaplacianToeplitz {k : ℕ} {p q : Polynomial ℝ}
    {r c : ℝ} (hq : IsUnit (Polynomial.aeval (r • laplacianToeplitz k - c • 1) q)) (j : Fin k) :
    rationalStepMatrix p q (r • laplacianToeplitz k - c • 1) *ᵥ Matrix.discreteSineMode k j =
      (p.eval (r * laplacianToeplitzEig k j - c) *
        (q.eval (r * laplacianToeplitzEig k j - c))⁻¹) • Matrix.discreteSineMode k j :=
  (rationalStepMatrix_mulVec_of_mulVec_eq_smul hq (Matrix.discreteSineMode_ne_zero k j)
    (mulVec_shiftedLaplacianToeplitz_discreteSineMode k r c j)).2

/-- Action of the `n`-th power of a rational step matrix of `r • T₀ - c • I` on
`Matrix.discreteSineMode k j`. -/
theorem mulVec_pow_rationalStepMatrix_shiftedLaplacianToeplitz {k : ℕ} {p q : Polynomial ℝ}
    {r c : ℝ} (hq : IsUnit (Polynomial.aeval (r • laplacianToeplitz k - c • 1) q))
    (j : Fin k) (n : ℕ) :
    (rationalStepMatrix p q (r • laplacianToeplitz k - c • 1) ^ n) *ᵥ
        Matrix.discreteSineMode k j =
      ((p.eval (r * laplacianToeplitzEig k j - c) *
        (q.eval (r * laplacianToeplitzEig k j - c))⁻¹) ^ n) • Matrix.discreteSineMode k j :=
  mulVec_pow_of_mulVec_eq_smul (mulVec_rationalStepMatrix_shiftedLaplacianToeplitz hq j) n

/-- Modal scaling of `dstCoeff` under `(rationalStepMatrix p q (r • T₀ - c • I)) ^ n *ᵥ v`. -/
theorem dstCoeff_pow_rationalStepMatrix_shifted_mulVec {k : ℕ} {p q : Polynomial ℝ} {r c : ℝ}
    (hq : IsUnit (Polynomial.aeval (r • laplacianToeplitz k - c • 1) q))
    (v : Fin k → ℝ) (j : Fin k) (n : ℕ) :
    dstCoeff k ((rationalStepMatrix p q (r • laplacianToeplitz k - c • 1) ^ n) *ᵥ v) j =
      ((p.eval (r * laplacianToeplitzEig k j - c) *
        (q.eval (r * laplacianToeplitzEig k j - c))⁻¹) ^ n) * dstCoeff k v j :=
  dstCoeff_pow_mulVec_of_isSymm
    (isSymm_rationalStepMatrix (isSymm_shiftedLaplacianToeplitz k r c) hq)
    (mulVec_rationalStepMatrix_shiftedLaplacianToeplitz hq j) v n

/-- Action of a rational step matrix of `r • T₀` on `Matrix.discreteSineMode k j`. -/
theorem mulVec_rationalStepMatrix_laplacianToeplitz {k : ℕ} {p q : Polynomial ℝ} {r : ℝ}
    (hq : IsUnit (Polynomial.aeval (r • laplacianToeplitz k) q)) (j : Fin k) :
    rationalStepMatrix p q (r • laplacianToeplitz k) *ᵥ Matrix.discreteSineMode k j =
      (p.eval (r * laplacianToeplitzEig k j) *
        (q.eval (r * laplacianToeplitzEig k j))⁻¹) • Matrix.discreteSineMode k j := by
  have hq0 : IsUnit (Polynomial.aeval (r • laplacianToeplitz k - (0 : ℝ) • 1) q) := by
    simpa only [zero_smul, sub_zero] using hq
  simpa only [zero_smul, sub_zero] using
    mulVec_rationalStepMatrix_shiftedLaplacianToeplitz hq0 j

/-- Action of the `n`-th power of a rational step matrix of `r • T₀` on
`Matrix.discreteSineMode k j`. -/
theorem mulVec_pow_rationalStepMatrix_laplacianToeplitz {k : ℕ} {p q : Polynomial ℝ} {r : ℝ}
    (hq : IsUnit (Polynomial.aeval (r • laplacianToeplitz k) q)) (j : Fin k) (n : ℕ) :
    (rationalStepMatrix p q (r • laplacianToeplitz k) ^ n) *ᵥ Matrix.discreteSineMode k j =
      ((p.eval (r * laplacianToeplitzEig k j) *
        (q.eval (r * laplacianToeplitzEig k j))⁻¹) ^ n) • Matrix.discreteSineMode k j :=
  mulVec_pow_of_mulVec_eq_smul (mulVec_rationalStepMatrix_laplacianToeplitz hq j) n

/-- Modal scaling of `dstCoeff` under `(rationalStepMatrix p q (r • T₀)) ^ n *ᵥ v`. -/
theorem dstCoeff_pow_rationalStepMatrix_mulVec {k : ℕ} {p q : Polynomial ℝ} {r : ℝ}
    (hq : IsUnit (Polynomial.aeval (r • laplacianToeplitz k) q))
    (v : Fin k → ℝ) (j : Fin k) (n : ℕ) :
    dstCoeff k ((rationalStepMatrix p q (r • laplacianToeplitz k) ^ n) *ᵥ v) j =
      ((p.eval (r * laplacianToeplitzEig k j) *
        (q.eval (r * laplacianToeplitzEig k j))⁻¹) ^ n) * dstCoeff k v j :=
  dstCoeff_pow_mulVec_of_isSymm
    (isSymm_rationalStepMatrix ((isSymm_laplacianToeplitz k).smul r) hq)
    (mulVec_rationalStepMatrix_laplacianToeplitz hq j) v n

end ShiftedLaplacianAndRationalActions

/-! ### 3. Spectral Expansion of Affine Rational Time-Stepping -/

section SpectralExpansion

/-- **Spectral expansion for shifted rational time stepping** (`r • T₀ - c • I`):
for any steady state `uBar` satisfying `M *ᵥ uBar + B = uBar`,
`u_n = (2 / (k + 1)) • ∑ j, (a_j * R(r λ_j - c) ^ n) • x_j + uBar`. -/
theorem affineStepSeq_shifted_spectral_expansion {k : ℕ} {p q : Polynomial ℝ} {r c : ℝ}
    (hq : IsUnit (Polynomial.aeval (r • laplacianToeplitz k - c • 1) q))
    {B u₀ uBar : Fin k → ℝ}
    (huBar : rationalStepMatrix p q (r • laplacianToeplitz k - c • 1) *ᵥ uBar + B = uBar)
    (n : ℕ) :
    affineStepSeq (rationalStepMatrix p q (r • laplacianToeplitz k - c • 1)) B u₀ n =
      (2 / ((k : ℝ) + 1)) • ∑ j : Fin k,
        (dstCoeff k (u₀ - uBar) j *
          (p.eval (r * laplacianToeplitzEig k j - c) *
            (q.eval (r * laplacianToeplitzEig k j - c))⁻¹) ^ n) •
          Matrix.discreteSineMode k j + uBar := by
  let M := rationalStepMatrix p q (r • laplacianToeplitz k - c • 1)
  have hsub : affineStepSeq M B u₀ n - uBar = (M ^ n) *ᵥ (u₀ - uBar) :=
    affineStepSeq_sub_steadyState huBar n
  have hexp : u₀ - uBar =
      (2 / ((k : ℝ) + 1)) • ∑ j : Fin k, dstCoeff k (u₀ - uBar) j • Matrix.discreteSineMode k j :=
    eq_sum_smul_dstCoeff k (u₀ - uBar)
  have hmul : (M ^ n) *ᵥ (u₀ - uBar) =
      (2 / ((k : ℝ) + 1)) • ∑ j : Fin k,
        (dstCoeff k (u₀ - uBar) j *
          (p.eval (r * laplacianToeplitzEig k j - c) *
            (q.eval (r * laplacianToeplitzEig k j - c))⁻¹) ^ n) •
          Matrix.discreteSineMode k j := by
    calc
      (M ^ n) *ᵥ (u₀ - uBar)
          = (M ^ n) *ᵥ ((2 / ((k : ℝ) + 1)) •
              ∑ j : Fin k, dstCoeff k (u₀ - uBar) j • Matrix.discreteSineMode k j) := by
            conv_lhs => rw [hexp]
      _ = (2 / ((k : ℝ) + 1)) •
            ∑ j : Fin k, dstCoeff k (u₀ - uBar) j • ((M ^ n) *ᵥ Matrix.discreteSineMode k j) := by
            rw [Matrix.mulVec_smul, Matrix.mulVec_sum]
            congr 1
            exact Finset.sum_congr rfl fun j _ ↦ Matrix.mulVec_smul _ _ _
      _ = (2 / ((k : ℝ) + 1)) • ∑ j : Fin k,
            (dstCoeff k (u₀ - uBar) j *
              (p.eval (r * laplacianToeplitzEig k j - c) *
                (q.eval (r * laplacianToeplitzEig k j - c))⁻¹) ^ n) •
              Matrix.discreteSineMode k j := by
            congr 1
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [mulVec_pow_rationalStepMatrix_shiftedLaplacianToeplitz hq j n, smul_smul]
  exact eq_add_of_sub_eq (hsub.trans hmul)

/-- Modal evolution of DST coefficients for shifted rational time stepping (`r • T₀ - c • I`):
`dstCoeff k (u_n - uBar) j = dstCoeff k (u₀ - uBar) j * R(r λ_j - c) ^ n`. -/
theorem dstCoeff_affineStepSeq_shifted_sub {k : ℕ} {p q : Polynomial ℝ} {r c : ℝ}
    (hq : IsUnit (Polynomial.aeval (r • laplacianToeplitz k - c • 1) q))
    {B u₀ uBar : Fin k → ℝ}
    (huBar : rationalStepMatrix p q (r • laplacianToeplitz k - c • 1) *ᵥ uBar + B = uBar)
    (j : Fin k) (n : ℕ) :
    dstCoeff k
        (affineStepSeq (rationalStepMatrix p q (r • laplacianToeplitz k - c • 1)) B u₀ n - uBar)
        j =
      dstCoeff k (u₀ - uBar) j *
        (p.eval (r * laplacianToeplitzEig k j - c) *
          (q.eval (r * laplacianToeplitzEig k j - c))⁻¹) ^ n := by
  rw [affineStepSeq_sub_steadyState huBar n,
    dstCoeff_pow_rationalStepMatrix_shifted_mulVec hq (u₀ - uBar) j n, mul_comm]

/-- **Spectral expansion for rational time stepping** (`r • T₀`):
for any steady state `uBar` satisfying `M *ᵥ uBar + B = uBar`,
`u_n = (2 / (k + 1)) • ∑ j, (a_j * R(r λ_j) ^ n) • x_j + uBar`. -/
theorem affineStepSeq_rational_spectral_expansion {k : ℕ} {p q : Polynomial ℝ} {r : ℝ}
    (hq : IsUnit (Polynomial.aeval (r • laplacianToeplitz k) q))
    {B u₀ uBar : Fin k → ℝ}
    (huBar : rationalStepMatrix p q (r • laplacianToeplitz k) *ᵥ uBar + B = uBar) (n : ℕ) :
    affineStepSeq (rationalStepMatrix p q (r • laplacianToeplitz k)) B u₀ n =
      (2 / ((k : ℝ) + 1)) • ∑ j : Fin k,
        (dstCoeff k (u₀ - uBar) j *
          (p.eval (r * laplacianToeplitzEig k j) *
            (q.eval (r * laplacianToeplitzEig k j))⁻¹) ^ n) •
          Matrix.discreteSineMode k j + uBar := by
  have hq0 : IsUnit (Polynomial.aeval (r • laplacianToeplitz k - (0 : ℝ) • 1) q) := by
    simpa only [zero_smul, sub_zero] using hq
  have hu0 :
      rationalStepMatrix p q (r • laplacianToeplitz k - (0 : ℝ) • 1) *ᵥ uBar + B = uBar := by
    simpa only [zero_smul, sub_zero] using huBar
  simpa only [zero_smul, sub_zero] using affineStepSeq_shifted_spectral_expansion hq0 hu0 n

/-- Modal evolution of DST coefficients for rational time stepping (`r • T₀`):
`dstCoeff k (u_n - uBar) j = dstCoeff k (u₀ - uBar) j * R(r λ_j) ^ n`. -/
theorem dstCoeff_affineStepSeq_sub {k : ℕ} {p q : Polynomial ℝ} {r : ℝ}
    (hq : IsUnit (Polynomial.aeval (r • laplacianToeplitz k) q))
    {B u₀ uBar : Fin k → ℝ}
    (huBar : rationalStepMatrix p q (r • laplacianToeplitz k) *ᵥ uBar + B = uBar)
    (j : Fin k) (n : ℕ) :
    dstCoeff k
        (affineStepSeq (rationalStepMatrix p q (r • laplacianToeplitz k)) B u₀ n - uBar) j =
      dstCoeff k (u₀ - uBar) j *
        (p.eval (r * laplacianToeplitzEig k j) *
          (q.eval (r * laplacianToeplitzEig k j))⁻¹) ^ n := by
  have hq0 : IsUnit (Polynomial.aeval (r • laplacianToeplitz k - (0 : ℝ) • 1) q) := by
    simpa only [zero_smul, sub_zero] using hq
  have hu0 :
      rationalStepMatrix p q (r • laplacianToeplitz k - (0 : ℝ) • 1) *ᵥ uBar + B = uBar := by
    simpa only [zero_smul, sub_zero] using huBar
  simpa only [zero_smul, sub_zero] using dstCoeff_affineStepSeq_shifted_sub hq0 hu0 j n

end SpectralExpansion

/-! ### 4. Fundamental Theorem of Numerical Oscillations -/

section FundamentalTheorem

/-- A discrete time-stepping trajectory `u : ℕ → Fin k → ℝ` is **modally oscillation-free**
relative to a steady state `uBar : Fin k → ℝ` if no discrete sine transform mode reverses sign
between consecutive steps: `0 ≤ dstCoeff k (u n - uBar) j * dstCoeff k (u (n + 1) - uBar) j`
for all modes `j : Fin k` and all steps `n : ℕ`. -/
def IsModalOscillationFree (k : ℕ) (u : ℕ → Fin k → ℝ) (uBar : Fin k → ℝ) : Prop :=
  ∀ j : Fin k, ∀ n : ℕ, 0 ≤ dstCoeff k (u n - uBar) j * dstCoeff k (u (n + 1) - uBar) j

/-- Definitional unfolding of `Papers.arxiv_2012_14640.IsModalOscillationFree`. -/
theorem isModalOscillationFree_def (k : ℕ) (u : ℕ → Fin k → ℝ) (uBar : Fin k → ℝ) :
    IsModalOscillationFree k u uBar =
      (∀ j : Fin k, ∀ n : ℕ, 0 ≤ dstCoeff k (u n - uBar) j * dstCoeff k (u (n + 1) - uBar) j) :=
  rfl

/-- Characterization equivalence for `Papers.arxiv_2012_14640.IsModalOscillationFree`. -/
@[simp, grind =]
theorem isModalOscillationFree_iff {k : ℕ} {u : ℕ → Fin k → ℝ} {uBar : Fin k → ℝ} :
    IsModalOscillationFree k u uBar ↔
      ∀ j : Fin k, ∀ n : ℕ, 0 ≤ dstCoeff k (u n - uBar) j * dstCoeff k (u (n + 1) - uBar) j :=
  Iff.rfl

private lemma forall_pow_mul_nonneg_iff_abs_mul_nonneg (a R : ℝ) :
    (∀ n : ℕ, 0 ≤ (a * R ^ n) * (a * R ^ (n + 1))) ↔ 0 ≤ |a| * R := by
  constructor
  · intro h
    have h0 : 0 ≤ a * (a * R) := by simpa using h 0
    by_cases ha : a = 0
    · simp [ha]
    · have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
      have hmul : 0 ≤ a ^ 2 * R := by nlinarith
      have hR : 0 ≤ R := nonneg_of_mul_nonneg_right hmul ha2
      exact mul_nonneg (abs_nonneg a) hR
  · intro h n
    by_cases ha : a = 0
    · simp [ha]
    · have hR : 0 ≤ R := nonneg_of_mul_nonneg_right h (abs_pos.mpr ha)
      have hid : (a * R ^ n) * (a * R ^ (n + 1)) = (a * R ^ n) ^ 2 * R := by
        rw [pow_succ]
        ring
      rw [hid]
      exact mul_nonneg (sq_nonneg _) hR

private lemma pow_succ_mul_pow_neg_of_abs_mul_neg {a R : ℝ} (h : |a| * R < 0) (n : ℕ) :
    (a * R ^ (n + 1)) * (a * R ^ n) < 0 := by
  have ha : a ≠ 0 := by
    intro ha0
    simp [ha0] at h
  have hR : R < 0 := neg_of_mul_neg_right h (abs_nonneg a)
  have hpow : a * R ^ n ≠ 0 := mul_ne_zero ha (pow_ne_zero n hR.ne)
  have hid : (a * R ^ (n + 1)) * (a * R ^ n) = (a * R ^ n) ^ 2 * R := by
    rw [pow_succ]
    ring
  rw [hid]
  exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hpow) hR

/-- **Fundamental Theorem of Numerical Oscillations** (shifted form for `r • T₀ - c • I`):
an affine rational scheme `u_{n+1} = M u_n + B` with `M = R(r • T₀ - c • I)` and steady state
`uBar` (`M *ᵥ uBar + B = uBar`) is modally oscillation-free if and only if
`0 ≤ |dstCoeff k (u₀ - uBar) j| * R(r λ_j - c)` for every mode `j : Fin k`. -/
theorem fundamental_theorem_numerical_oscillations_shifted {k : ℕ} {p q : Polynomial ℝ}
    {r c : ℝ} (hq : IsUnit (Polynomial.aeval (r • laplacianToeplitz k - c • 1) q))
    {B u₀ uBar : Fin k → ℝ}
    (huBar : rationalStepMatrix p q (r • laplacianToeplitz k - c • 1) *ᵥ uBar + B = uBar) :
    IsModalOscillationFree k
        (affineStepSeq (rationalStepMatrix p q (r • laplacianToeplitz k - c • 1)) B u₀) uBar ↔
      ∀ j : Fin k, 0 ≤ |dstCoeff k (u₀ - uBar) j| *
        (p.eval (r * laplacianToeplitzEig k j - c) *
          (q.eval (r * laplacianToeplitzEig k j - c))⁻¹) := by
  rw [isModalOscillationFree_iff]
  refine forall_congr' fun j ↦ ?_
  have hcoeff : ∀ n : ℕ,
      dstCoeff k
          (affineStepSeq (rationalStepMatrix p q (r • laplacianToeplitz k - c • 1)) B u₀ n -
            uBar)
          j =
        dstCoeff k (u₀ - uBar) j *
          (p.eval (r * laplacianToeplitzEig k j - c) *
            (q.eval (r * laplacianToeplitzEig k j - c))⁻¹) ^ n :=
    dstCoeff_affineStepSeq_shifted_sub hq huBar j
  simp_rw [hcoeff]
  exact forall_pow_mul_nonneg_iff_abs_mul_nonneg _ _

/-- **Fundamental Theorem of Numerical Oscillations**:
for `M = rationalStepMatrix p q (r • T₀)` with `Polynomial.aeval (r • T₀) q` invertible and
steady state `uBar` satisfying `M *ᵥ uBar + B = uBar`, the sequence `affineStepSeq M B u₀` is
modally oscillation-free if and only if
`0 ≤ |dstCoeff k (u₀ - uBar) j| * (p.eval (r * λ_j) * (q.eval (r * λ_j))⁻¹)` for all `j`. -/
theorem fundamental_theorem_numerical_oscillations {k : ℕ} {p q : Polynomial ℝ} {r : ℝ}
    (hq : IsUnit (Polynomial.aeval (r • laplacianToeplitz k) q))
    {B u₀ uBar : Fin k → ℝ}
    (huBar : rationalStepMatrix p q (r • laplacianToeplitz k) *ᵥ uBar + B = uBar) :
    IsModalOscillationFree k
        (affineStepSeq (rationalStepMatrix p q (r • laplacianToeplitz k)) B u₀) uBar ↔
      ∀ j : Fin k, 0 ≤ |dstCoeff k (u₀ - uBar) j| *
        (p.eval (r * laplacianToeplitzEig k j) * (q.eval (r * laplacianToeplitzEig k j))⁻¹) := by
  have hq0 : IsUnit (Polynomial.aeval (r • laplacianToeplitz k - (0 : ℝ) • 1) q) := by
    simpa only [zero_smul, sub_zero] using hq
  have hu0 :
      rationalStepMatrix p q (r • laplacianToeplitz k - (0 : ℝ) • 1) *ᵥ uBar + B = uBar := by
    simpa only [zero_smul, sub_zero] using huBar
  simpa only [zero_smul, sub_zero] using
    fundamental_theorem_numerical_oscillations_shifted hq0 hu0

/-- **Fundamental Theorem of Numerical Oscillations under stability**:
when `M = rationalStepMatrix p q (r • T₀)` satisfies `M ^ n → 0` as `n → ∞`, `1 - M` is
invertible and `uBar = (1 - M)⁻¹ *ᵥ B` is the limiting steady state, giving the modal
oscillation-freeness equivalence relative to `(1 - M)⁻¹ *ᵥ B`. -/
theorem fundamental_theorem_numerical_oscillations_of_tendsto_pow_zero {k : ℕ}
    {p q : Polynomial ℝ} {r : ℝ}
    (hq : IsUnit (Polynomial.aeval (r • laplacianToeplitz k) q))
    (hstab : Filter.Tendsto
      (fun n ↦ rationalStepMatrix p q (r • laplacianToeplitz k) ^ n) Filter.atTop (nhds 0))
    (B u₀ : Fin k → ℝ) :
    IsModalOscillationFree k
        (affineStepSeq (rationalStepMatrix p q (r • laplacianToeplitz k)) B u₀)
        ((1 - rationalStepMatrix p q (r • laplacianToeplitz k))⁻¹ *ᵥ B) ↔
      ∀ j : Fin k, 0 ≤
        |dstCoeff k (u₀ - (1 - rationalStepMatrix p q (r • laplacianToeplitz k))⁻¹ *ᵥ B) j| *
          (p.eval (r * laplacianToeplitzEig k j) *
            (q.eval (r * laplacianToeplitzEig k j))⁻¹) :=
  fundamental_theorem_numerical_oscillations hq
    (mulVec_one_sub_inv_add_eq (isUnit_one_sub_of_tendsto_pow_zero hstab) B)

/-- **Strict modal sign-alternation converse** (shifted form for `r • T₀ - c • I`):
if `|dstCoeff k (u₀ - uBar) j| * R(r λ_j - c) < 0`, then mode `j` strictly changes sign
between step `n` and step `n + 1` for every `n : ℕ`. -/
theorem modal_oscillation_alternates_of_neg_shifted {k : ℕ} {p q : Polynomial ℝ} {r c : ℝ}
    (hq : IsUnit (Polynomial.aeval (r • laplacianToeplitz k - c • 1) q))
    {B u₀ uBar : Fin k → ℝ}
    (huBar : rationalStepMatrix p q (r • laplacianToeplitz k - c • 1) *ᵥ uBar + B = uBar)
    {j : Fin k}
    (hneg : |dstCoeff k (u₀ - uBar) j| *
      (p.eval (r * laplacianToeplitzEig k j - c) *
        (q.eval (r * laplacianToeplitzEig k j - c))⁻¹) < 0)
    (n : ℕ) :
    dstCoeff k
        (affineStepSeq (rationalStepMatrix p q (r • laplacianToeplitz k - c • 1)) B u₀ (n + 1) -
          uBar) j *
      dstCoeff k
        (affineStepSeq (rationalStepMatrix p q (r • laplacianToeplitz k - c • 1)) B u₀ n -
          uBar) j < 0 := by
  rw [dstCoeff_affineStepSeq_shifted_sub hq huBar j (n + 1),
    dstCoeff_affineStepSeq_shifted_sub hq huBar j n]
  exact pow_succ_mul_pow_neg_of_abs_mul_neg hneg n

/-- **Strict modal sign-alternation converse**:
if `|dstCoeff k (u₀ - uBar) j| * R(r λ_j) < 0`, then mode `j` strictly alternates sign at every
step `n : ℕ`. -/
theorem modal_oscillation_alternates_of_neg {k : ℕ} {p q : Polynomial ℝ} {r : ℝ}
    (hq : IsUnit (Polynomial.aeval (r • laplacianToeplitz k) q))
    {B u₀ uBar : Fin k → ℝ}
    (huBar : rationalStepMatrix p q (r • laplacianToeplitz k) *ᵥ uBar + B = uBar)
    {j : Fin k}
    (hneg : |dstCoeff k (u₀ - uBar) j| *
      (p.eval (r * laplacianToeplitzEig k j) * (q.eval (r * laplacianToeplitzEig k j))⁻¹) < 0)
    (n : ℕ) :
    dstCoeff k
        (affineStepSeq (rationalStepMatrix p q (r • laplacianToeplitz k)) B u₀ (n + 1) -
          uBar) j *
      dstCoeff k
        (affineStepSeq (rationalStepMatrix p q (r • laplacianToeplitz k)) B u₀ n - uBar) j <
      0 := by
  have hq0 : IsUnit (Polynomial.aeval (r • laplacianToeplitz k - (0 : ℝ) • 1) q) := by
    simpa only [zero_smul, sub_zero] using hq
  have hu0 :
      rationalStepMatrix p q (r • laplacianToeplitz k - (0 : ℝ) • 1) *ᵥ uBar + B = uBar := by
    simpa only [zero_smul, sub_zero] using huBar
  have hneg0 : |dstCoeff k (u₀ - uBar) j| *
      (p.eval (r * laplacianToeplitzEig k j - 0) *
        (q.eval (r * laplacianToeplitzEig k j - 0))⁻¹) < 0 := by
    simpa only [sub_zero] using hneg
  simpa only [zero_smul, sub_zero] using
    modal_oscillation_alternates_of_neg_shifted hq0 hu0 hneg0 n

end FundamentalTheorem

/-! ### 5. Scheme Eigenspectra and High-Frequency Oscillation Shape -/

section EigenspectraAndShape

/-- Exact sine eigenpairs of the `d`-stage Taylor–RK time-step matrix
`rationalStepMatrix (taylorPoly d) 1 (r • T₀)`. -/
theorem mulVec_taylorRK_discreteSineMode (k d : ℕ) (r : ℝ) (j : Fin k) :
    rationalStepMatrix (taylorPoly d) 1 (r • laplacianToeplitz k) *ᵥ
        Matrix.discreteSineMode k j =
      (taylorPoly d).eval (r * laplacianToeplitzEig k j) • Matrix.discreteSineMode k j := by
  have h1 : IsUnit (Polynomial.aeval (r • laplacianToeplitz k) (1 : Polynomial ℝ)) := by
    rw [map_one]
    exact isUnit_one
  simpa only [Polynomial.eval_one, inv_one, mul_one] using
    mulVec_rationalStepMatrix_laplacianToeplitz h1 j

/-- Exact sine eigenpairs of the Backward Euler time-step matrix
`rationalStepMatrix 1 backwardEulerDenom (r • T₀)` for `0 ≤ r`. -/
theorem mulVec_backwardEuler_discreteSineMode {k : ℕ} {r : ℝ} (hr : 0 ≤ r) (j : Fin k) :
    rationalStepMatrix 1 backwardEulerDenom (r • laplacianToeplitz k) *ᵥ
        Matrix.discreteSineMode k j =
      backwardEulerEval (r * laplacianToeplitzEig k j) • Matrix.discreteSineMode k j := by
  have hpsd : (-(r • laplacianToeplitz k)).PosSemidef := by
    simpa only [zero_smul, sub_zero] using posSemidef_neg_shiftedLaplacianToeplitz hr le_rfl
  have hunit := isUnit_aeval_backwardEulerDenom hpsd
  have hstep := mulVec_rationalStepMatrix_laplacianToeplitz (p := 1) hunit j
  simpa only [Polynomial.eval_one, one_mul, backwardEulerDenom_eval, ← backwardEulerEval_def]
    using hstep

/-- Exact sine eigenpairs of the Crank–Nicolson time-step matrix
`rationalStepMatrix crankNicolsonNum crankNicolsonDenom (r • T₀)` for `0 ≤ r`. -/
theorem mulVec_crankNicolson_discreteSineMode {k : ℕ} {r : ℝ} (hr : 0 ≤ r) (j : Fin k) :
    rationalStepMatrix crankNicolsonNum crankNicolsonDenom (r • laplacianToeplitz k) *ᵥ
        Matrix.discreteSineMode k j =
      crankNicolsonEval (r * laplacianToeplitzEig k j) • Matrix.discreteSineMode k j := by
  have hpsd : (-(r • laplacianToeplitz k)).PosSemidef := by
    simpa only [zero_smul, sub_zero] using posSemidef_neg_shiftedLaplacianToeplitz hr le_rfl
  have hunit := isUnit_aeval_crankNicolsonDenom hpsd
  have hstep := mulVec_rationalStepMatrix_laplacianToeplitz (p := crankNicolsonNum) hunit j
  rwa [← crankNicolsonEval_eq_eval_mul_inv] at hstep

/-- **Unconditional oscillation-freeness of even-order Taylor–RK schemes** (shifted form):
for every `m : ℕ` and all `r, c : ℝ`, the `2 * m`-stage Taylor–RK scheme on `r • T₀ - c • I`
is modally oscillation-free relative to any steady state `uBar`. -/
theorem isModalOscillationFree_even_taylorRK_shifted {k : ℕ} (m : ℕ) (r c : ℝ)
    {B u₀ uBar : Fin k → ℝ}
    (huBar : rationalStepMatrix (taylorPoly (2 * m)) 1 (r • laplacianToeplitz k - c • 1) *ᵥ
        uBar + B = uBar) :
    IsModalOscillationFree k
      (affineStepSeq
        (rationalStepMatrix (taylorPoly (2 * m)) 1 (r • laplacianToeplitz k - c • 1)) B u₀)
      uBar := by
  have hq :
      IsUnit (Polynomial.aeval (r • laplacianToeplitz k - c • 1) (1 : Polynomial ℝ)) := by
    rw [map_one]
    exact isUnit_one
  refine (fundamental_theorem_numerical_oscillations_shifted hq huBar).mpr fun j ↦ ?_
  rw [Polynomial.eval_one, inv_one, mul_one]
  exact mul_nonneg (abs_nonneg _)
    (taylorPoly_even_pos m (r * laplacianToeplitzEig k j - c)).le

/-- **Unconditional oscillation-freeness of even-order Taylor–RK schemes**:
for every `m : ℕ`, `r : ℝ`, and any steady state `uBar`, the `2 * m`-stage Taylor–RK scheme
`rationalStepMatrix (taylorPoly (2 * m)) 1 (r • T₀)` is modally oscillation-free. -/
theorem isModalOscillationFree_even_taylorRK {k : ℕ} (m : ℕ) (r : ℝ)
    {B u₀ uBar : Fin k → ℝ}
    (huBar : rationalStepMatrix (taylorPoly (2 * m)) 1 (r • laplacianToeplitz k) *ᵥ uBar + B =
      uBar) :
    IsModalOscillationFree k
      (affineStepSeq (rationalStepMatrix (taylorPoly (2 * m)) 1 (r • laplacianToeplitz k)) B u₀)
      uBar := by
  have hu0 :
      rationalStepMatrix (taylorPoly (2 * m)) 1 (r • laplacianToeplitz k - (0 : ℝ) • 1) *ᵥ
        uBar + B = uBar := by
    simpa only [zero_smul, sub_zero] using huBar
  simpa only [zero_smul, sub_zero] using isModalOscillationFree_even_taylorRK_shifted m r 0 hu0

/-- **Unconditional oscillation-freeness of Backward Euler** (shifted form):
for `0 ≤ r` and `0 ≤ c`, the Backward Euler scheme on `r • T₀ - c • I` is modally
oscillation-free relative to any steady state `uBar`. -/
theorem isModalOscillationFree_backwardEuler_shifted {k : ℕ} {r c : ℝ} (hr : 0 ≤ r) (hc : 0 ≤ c)
    {B u₀ uBar : Fin k → ℝ}
    (huBar : rationalStepMatrix 1 backwardEulerDenom (r • laplacianToeplitz k - c • 1) *ᵥ
        uBar + B = uBar) :
    IsModalOscillationFree k
      (affineStepSeq
        (rationalStepMatrix 1 backwardEulerDenom (r • laplacianToeplitz k - c • 1)) B u₀)
      uBar := by
  have hpsd := posSemidef_neg_shiftedLaplacianToeplitz (k := k) hr hc
  have hq := isUnit_aeval_backwardEulerDenom hpsd
  refine (fundamental_theorem_numerical_oscillations_shifted hq huBar).mpr fun j ↦ ?_
  rw [Polynomial.eval_one, one_mul, backwardEulerDenom_eval, ← backwardEulerEval_def]
  have hx_nonpos : r * laplacianToeplitzEig k j - c ≤ 0 := by
    have hlam : laplacianToeplitzEig k j ≤ 0 := (laplacianToeplitzEig_neg k j).le
    nlinarith
  exact mul_nonneg (abs_nonneg _) (backwardEulerEval_pos hx_nonpos).le

/-- **Unconditional oscillation-freeness of Backward Euler**:
for all `0 ≤ r` and any steady state `uBar`, the Backward Euler scheme
`rationalStepMatrix 1 backwardEulerDenom (r • T₀)` is modally oscillation-free. -/
theorem isModalOscillationFree_backwardEuler {k : ℕ} {r : ℝ} (hr : 0 ≤ r)
    {B u₀ uBar : Fin k → ℝ}
    (huBar : rationalStepMatrix 1 backwardEulerDenom (r • laplacianToeplitz k) *ᵥ uBar + B =
      uBar) :
    IsModalOscillationFree k
      (affineStepSeq (rationalStepMatrix 1 backwardEulerDenom (r • laplacianToeplitz k)) B u₀)
      uBar := by
  have hu0 :
      rationalStepMatrix 1 backwardEulerDenom (r • laplacianToeplitz k - (0 : ℝ) • 1) *ᵥ
        uBar + B = uBar := by
    simpa only [zero_smul, sub_zero] using huBar
  simpa only [zero_smul, sub_zero] using
    isModalOscillationFree_backwardEuler_shifted hr le_rfl hu0

/-- For `0 < r`, the eigenvalues of any odd-order Taylor–RK scheme are strictly decreasing in the
mode index `j : Fin k`. -/
theorem strictAnti_odd_taylorRK_eig (k m : ℕ) {r : ℝ} (hr : 0 < r) :
    StrictAnti (fun j : Fin k ↦ (taylorPoly (2 * m + 1)).eval (r * laplacianToeplitzEig k j)) :=
  (taylorPoly_odd_strictMono m).comp_strictAnti
    ((strictMono_mul_left_of_pos hr).comp_strictAnti (strictAnti_laplacianToeplitzEig k))

/-- For `0 < r`, the eigenvalues `crankNicolsonEval (r * λ_j)` of the Crank–Nicolson scheme are
strictly decreasing in the mode index `j : Fin k`. -/
theorem strictAnti_crankNicolson_eig (k : ℕ) {r : ℝ} (hr : 0 < r) :
    StrictAnti (fun j : Fin k ↦ crankNicolsonEval (r * laplacianToeplitzEig k j)) := by
  intro j₁ j₂ hj
  have h1 : r * laplacianToeplitzEig k j₁ ∈ Set.Iio (2 : ℝ) := by
    rw [Set.mem_Iio]
    have hlam := laplacianToeplitzEig_neg k j₁
    nlinarith
  have h2 : r * laplacianToeplitzEig k j₂ ∈ Set.Iio (2 : ℝ) := by
    rw [Set.mem_Iio]
    have hlam := laplacianToeplitzEig_neg k j₂
    nlinarith
  have hlt : r * laplacianToeplitzEig k j₂ < r * laplacianToeplitzEig k j₁ :=
    mul_lt_mul_of_pos_left (strictAnti_laplacianToeplitzEig k hj) hr
  exact crankNicolsonEval_strictMonoOn h2 h1 hlt

/-- **Suffix property for strictly decreasing eigenspectra**:
if `eig : Fin k → ℝ` is strictly antitone and `eig j₁ < 0`, then `eig j₂ < 0` for all
`j₂ ≥ j₁`. -/
theorem neg_of_le_of_strictAnti {k : ℕ} {eig : Fin k → ℝ} (heig : StrictAnti eig)
    {j₁ j₂ : Fin k} (hj : j₁ ≤ j₂) (h1 : eig j₁ < 0) : eig j₂ < 0 :=
  lt_of_le_of_lt (heig.antitone hj) h1

/-- **Highest-frequency negativity theorem for strictly decreasing eigenspectra**:
for `[NeZero k]`, if `eig : Fin k → ℝ` is strictly antitone and has at least one negative entry,
then its last entry `⟨k - 1, ...⟩` (the highest-frequency discrete sine mode) is negative. -/
theorem neg_last_of_exists_neg_of_strictAnti {k : ℕ} [NeZero k] {eig : Fin k → ℝ}
    (heig : StrictAnti eig) (hex : ∃ j : Fin k, eig j < 0) :
    eig ⟨k - 1, Nat.sub_lt (NeZero.pos k) Nat.one_pos⟩ < 0 := by
  obtain ⟨j, hj⟩ := hex
  exact neg_of_le_of_strictAnti heig (Fin.mk_le_mk.mpr (Nat.le_pred_of_lt j.isLt)) hj

/-- Any negative eigenvalue of an odd-order Taylor–RK scheme (`0 < r`) forces all higher-frequency
modes `j₂ ≥ j₁` to have negative eigenvalues. -/
theorem odd_taylorRK_eig_neg_suffix {k m : ℕ} {r : ℝ} (hr : 0 < r) {j₁ j₂ : Fin k}
    (hj : j₁ ≤ j₂)
    (h1 : (taylorPoly (2 * m + 1)).eval (r * laplacianToeplitzEig k j₁) < 0) :
    (taylorPoly (2 * m + 1)).eval (r * laplacianToeplitzEig k j₂) < 0 :=
  neg_of_le_of_strictAnti (strictAnti_odd_taylorRK_eig k m hr) hj h1

/-- For `[NeZero k]` and `0 < r`, if an odd-order Taylor–RK scheme has any negative eigenvalue,
then its highest-frequency mode `⟨k - 1, ...⟩` has a negative eigenvalue. -/
theorem odd_taylorRK_last_eig_neg_of_exists_neg {k m : ℕ} [NeZero k] {r : ℝ} (hr : 0 < r)
    (hex : ∃ j : Fin k, (taylorPoly (2 * m + 1)).eval (r * laplacianToeplitzEig k j) < 0) :
    (taylorPoly (2 * m + 1)).eval
      (r * laplacianToeplitzEig k ⟨k - 1, Nat.sub_lt (NeZero.pos k) Nat.one_pos⟩) < 0 :=
  neg_last_of_exists_neg_of_strictAnti (strictAnti_odd_taylorRK_eig k m hr) hex

/-- Any negative eigenvalue of the Crank–Nicolson scheme (`0 < r`) forces all higher-frequency
modes `j₂ ≥ j₁` to have negative eigenvalues. -/
theorem crankNicolson_eig_neg_suffix {k : ℕ} {r : ℝ} (hr : 0 < r) {j₁ j₂ : Fin k}
    (hj : j₁ ≤ j₂) (h1 : crankNicolsonEval (r * laplacianToeplitzEig k j₁) < 0) :
    crankNicolsonEval (r * laplacianToeplitzEig k j₂) < 0 :=
  neg_of_le_of_strictAnti (strictAnti_crankNicolson_eig k hr) hj h1

/-- For `[NeZero k]` and `0 < r`, if the Crank–Nicolson scheme has any negative eigenvalue, then
its highest-frequency mode `⟨k - 1, ...⟩` has a negative eigenvalue. -/
theorem crankNicolson_last_eig_neg_of_exists_neg {k : ℕ} [NeZero k] {r : ℝ} (hr : 0 < r)
    (hex : ∃ j : Fin k, crankNicolsonEval (r * laplacianToeplitzEig k j) < 0) :
    crankNicolsonEval
      (r * laplacianToeplitzEig k ⟨k - 1, Nat.sub_lt (NeZero.pos k) Nat.one_pos⟩) < 0 :=
  neg_last_of_exists_neg_of_strictAnti (strictAnti_crankNicolson_eig k hr) hex

end EigenspectraAndShape

/-! ### 6. Concrete `k = 3` Crank–Nicolson Oscillation Witness -/

section Witness

/-- Concrete `k = 3` Crank–Nicolson witness instantiating
`fundamental_theorem_numerical_oscillations` and `modal_oscillation_alternates_of_neg`:
for `u₀ = x_0 + x_2`, `B = 0`, `uBar = 0`:
1. At `r = 1 > 1 / 2`, mode `0` has strictly positive eigenvalue and strictly positive
   consecutive modal products at every step, whereas the highest-frequency mode `2` has strictly
   negative eigenvalue and strictly alternating sign at every step, so the trajectory is not
   modally oscillation-free.
2. At `r = 1 / 4`, all three eigenvalues are strictly positive and the trajectory is modally
   oscillation-free. -/
theorem crankNicolson_three_oscillation_witness :
    let M₁ := rationalStepMatrix crankNicolsonNum crankNicolsonDenom ((1 : ℝ) • laplacianToeplitz 3)
    let M₄ :=
      rationalStepMatrix crankNicolsonNum crankNicolsonDenom ((1 / 4 : ℝ) • laplacianToeplitz 3)
    let u₀ : Fin 3 → ℝ := Matrix.discreteSineMode 3 0 + Matrix.discreteSineMode 3 2
    let u₁ := affineStepSeq M₁ 0 u₀
    let u₄ := affineStepSeq M₄ 0 u₀
    (0 < crankNicolsonEval ((1 : ℝ) * laplacianToeplitzEig 3 0) ∧
      (∀ n : ℕ, 0 < dstCoeff 3 (u₁ n - 0) 0 * dstCoeff 3 (u₁ (n + 1) - 0) 0) ∧
      crankNicolsonEval ((1 : ℝ) * laplacianToeplitzEig 3 2) < 0 ∧
      (∀ n : ℕ, dstCoeff 3 (u₁ (n + 1) - 0) 2 * dstCoeff 3 (u₁ n - 0) 2 < 0) ∧
      ¬ IsModalOscillationFree 3 u₁ 0) ∧
    ((∀ j : Fin 3, 0 < crankNicolsonEval ((1 / 4 : ℝ) * laplacianToeplitzEig 3 j)) ∧
      IsModalOscillationFree 3 u₄ 0) := by
  intro M₁ M₄ u₀ u₁ u₄
  have hpsd₁ : (-((1 : ℝ) • laplacianToeplitz 3)).PosSemidef := by
    simpa only [zero_smul, sub_zero] using
      posSemidef_neg_shiftedLaplacianToeplitz (k := 3) (by norm_num : (0 : ℝ) ≤ 1) le_rfl
  have hpsd₄ : (-((1 / 4 : ℝ) • laplacianToeplitz 3)).PosSemidef := by
    simpa only [zero_smul, sub_zero] using
      posSemidef_neg_shiftedLaplacianToeplitz (k := 3) (by norm_num : (0 : ℝ) ≤ 1 / 4) le_rfl
  have hq₁ := isUnit_aeval_crankNicolsonDenom hpsd₁
  have hq₄ := isUnit_aeval_crankNicolsonDenom hpsd₄
  have huBar₁ : M₁ *ᵥ 0 + 0 = 0 := by simp [M₁]
  have huBar₄ : M₄ *ᵥ 0 + 0 = 0 := by simp [M₄]
  have hmid : laplacianToeplitzEig 3 1 = -2 := by
    simpa using laplacianToeplitzEig_mid_of_odd 1
  have hlam0 : -2 < laplacianToeplitzEig 3 0 := by
    rw [← hmid]
    exact strictAnti_laplacianToeplitzEig 3 (by decide : (0 : Fin 3) < 1)
  have hlam2 : laplacianToeplitzEig 3 2 < -2 := by
    rw [← hmid]
    exact strictAnti_laplacianToeplitzEig 3 (by decide : (1 : Fin 3) < 2)
  have hcn0 : 0 < crankNicolsonEval ((1 : ℝ) * laplacianToeplitzEig 3 0) := by
    rw [crankNicolsonEval_def]
    have hlam0_neg : laplacianToeplitzEig 3 0 < 0 := laplacianToeplitzEig_neg 3 0
    exact div_pos (by linarith) (by linarith)
  have hcn2 : crankNicolsonEval ((1 : ℝ) * laplacianToeplitzEig 3 2) < 0 := by
    rw [crankNicolsonEval_def]
    have hlam2_neg : laplacianToeplitzEig 3 2 < 0 := laplacianToeplitzEig_neg 3 2
    exact div_neg_of_neg_of_pos (by linarith) (by linarith)
  have ha0 : dstCoeff 3 (u₀ - 0) 0 = 2 := by
    dsimp only [u₀]
    rw [sub_zero, dstCoeff_add, dstCoeff_discreteSineMode, dstCoeff_discreteSineMode]
    norm_num
  have ha2 : dstCoeff 3 (u₀ - 0) 2 = 2 := by
    dsimp only [u₀]
    rw [sub_zero, dstCoeff_add, dstCoeff_discreteSineMode, dstCoeff_discreteSineMode]
    norm_num
  have hpos0 : ∀ n : ℕ, 0 < dstCoeff 3 (u₁ n - 0) 0 * dstCoeff 3 (u₁ (n + 1) - 0) 0 := by
    intro n
    dsimp only [u₁]
    rw [dstCoeff_affineStepSeq_sub hq₁ huBar₁ 0 n, dstCoeff_affineStepSeq_sub hq₁ huBar₁ 0 (n + 1),
      ← crankNicolsonEval_eq_eval_mul_inv, ha0]
    have hpow : 0 < crankNicolsonEval ((1 : ℝ) * laplacianToeplitzEig 3 0) ^ n := pow_pos hcn0 n
    have hpow1 : 0 < crankNicolsonEval ((1 : ℝ) * laplacianToeplitzEig 3 0) ^ (n + 1) :=
      pow_pos hcn0 (n + 1)
    nlinarith
  have halt2 : ∀ n : ℕ, dstCoeff 3 (u₁ (n + 1) - 0) 2 * dstCoeff 3 (u₁ n - 0) 2 < 0 := by
    intro n
    have hneg : |dstCoeff 3 (u₀ - 0) 2| *
        (crankNicolsonNum.eval ((1 : ℝ) * laplacianToeplitzEig 3 2) *
          (crankNicolsonDenom.eval ((1 : ℝ) * laplacianToeplitzEig 3 2))⁻¹) < 0 := by
      rw [← crankNicolsonEval_eq_eval_mul_inv, ha2]
      norm_num
      linarith [show crankNicolsonEval (laplacianToeplitzEig 3 2) < 0 by simpa using hcn2]
    exact modal_oscillation_alternates_of_neg hq₁ huBar₁ hneg n
  have hnotfree : ¬ IsModalOscillationFree 3 u₁ 0 := by
    intro hfree
    have hcond := (fundamental_theorem_numerical_oscillations hq₁ huBar₁).mp hfree 2
    rw [← crankNicolsonEval_eq_eval_mul_inv, ha2] at hcond
    norm_num at hcond
    linarith [show crankNicolsonEval (laplacianToeplitzEig 3 2) < 0 by simpa using hcn2]
  have hcn4 : ∀ j : Fin 3, 0 < crankNicolsonEval ((1 / 4 : ℝ) * laplacianToeplitzEig 3 j) := by
    intro j
    rw [crankNicolsonEval_def]
    have hmem := laplacianToeplitzEig_mem_Ioo 3 j
    exact div_pos (by linarith [hmem.1, hmem.2]) (by linarith [hmem.1, hmem.2])
  have hfree4 : IsModalOscillationFree 3 u₄ 0 := by
    refine (fundamental_theorem_numerical_oscillations hq₄ huBar₄).mpr fun j ↦ ?_
    rw [← crankNicolsonEval_eq_eval_mul_inv]
    exact mul_nonneg (abs_nonneg _) (hcn4 j).le
  exact ⟨⟨hcn0, hpos0, hcn2, halt2, hnotfree⟩, ⟨hcn4, hfree4⟩⟩

/-- Concrete `k = 3` Crank–Nicolson witness at `r = 1 > 1 / 2` showing initial-condition
dependence in `fundamental_theorem_numerical_oscillations`: when the initial vector
`u₀ = Matrix.discreteSineMode 3 0` has zero projection on the negative-eigenvalue mode `j = 2`,
the trajectory remains modally oscillation-free even though `r = 1 > 1 / 2`. -/
theorem crankNicolson_three_smooth_initial_witness :
    let M₁ := rationalStepMatrix crankNicolsonNum crankNicolsonDenom ((1 : ℝ) • laplacianToeplitz 3)
    let u₀ : Fin 3 → ℝ := Matrix.discreteSineMode 3 0
    IsModalOscillationFree 3 (affineStepSeq M₁ 0 u₀) 0 := by
  intro M₁ u₀
  have hpsd₁ : (-((1 : ℝ) • laplacianToeplitz 3)).PosSemidef := by
    simpa only [zero_smul, sub_zero] using
      posSemidef_neg_shiftedLaplacianToeplitz (k := 3) (by norm_num : (0 : ℝ) ≤ 1) le_rfl
  have hq₁ := isUnit_aeval_crankNicolsonDenom hpsd₁
  have huBar₁ : M₁ *ᵥ 0 + 0 = 0 := by simp [M₁]
  refine (fundamental_theorem_numerical_oscillations hq₁ huBar₁).mpr fun j ↦ ?_
  rw [← crankNicolsonEval_eq_eval_mul_inv]
  fin_cases j
  · have hmid : laplacianToeplitzEig 3 1 = -2 := by
      simpa using laplacianToeplitzEig_mid_of_odd 1
    have hlam0 : -2 < laplacianToeplitzEig 3 0 := by
      rw [← hmid]
      exact strictAnti_laplacianToeplitzEig 3 (by decide : (0 : Fin 3) < 1)
    have hlam0_neg : laplacianToeplitzEig 3 0 < 0 := laplacianToeplitzEig_neg 3 0
    have hcn0 : 0 ≤ crankNicolsonEval ((1 : ℝ) * laplacianToeplitzEig 3 0) := by
      rw [crankNicolsonEval_def]
      exact div_nonneg (by linarith) (by linarith)
    exact mul_nonneg (abs_nonneg _) hcn0
  · dsimp only [u₀]
    rw [sub_zero, dstCoeff_discreteSineMode]
    norm_num
  · dsimp only [u₀]
    rw [sub_zero, dstCoeff_discreteSineMode]
    norm_num

end Witness

end Papers.arxiv_2012_14640
