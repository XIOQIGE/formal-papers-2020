module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Corban Harwood and Ethan Jensen, "Eigenvector decomposition to determine the existence, shape, and
location of numerical oscillations in Parabolic PDEs", arXiv:2012.14640v1 (2020),
https://arxiv.org/abs/2012.14640v1. Original paper copyright (c) 2020 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian
public import PaperLib.NumericalAnalysis.FiniteDifference.CenteredExpansion.Taylor

/-!
# Second Central Difference and Laplacian Toeplitz Spectral Properties (`arXiv:2012.14640v1`)

This module formalizes Sections 2.1 and 2.2 of Corban Harwood and Ethan Jensen, *Eigenvector
decomposition to determine the existence, shape, and location of numerical oscillations in
Parabolic PDEs* (`FinalDraft.tex`), building directly on
`PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian` and
`PaperLib.NumericalAnalysis.FiniteDifference.CenteredExpansion.Taylor`.

## Main declarations

* `Papers.arxiv_2012_14640.secondCentralDiff`, `Papers.arxiv_2012_14640.secondCentralDiff_def`,
  `Papers.arxiv_2012_14640.secondCentralDiff_apply`,
  `Papers.arxiv_2012_14640.secondCentralDiff_eq_truncatedArsinhLaplacian1D`,
  `Papers.arxiv_2012_14640.secondCentralDiff_sub_iteratedDeriv_two_isBigO`: second central finite
  difference approximation to `u''(x)` and its `O(Δx²)` Taylor consistency.
* `Papers.arxiv_2012_14640.laplacianToeplitz`, `Papers.arxiv_2012_14640.laplacianToeplitz_def`,
  `Papers.arxiv_2012_14640.laplacianToeplitz_apply`,
  `Papers.arxiv_2012_14640.isSymm_laplacianToeplitz`,
  `Papers.arxiv_2012_14640.posDef_neg_laplacianToeplitz`,
  `Papers.arxiv_2012_14640.dotProduct_laplacianToeplitz_mulVec_nonpos`,
  `Papers.arxiv_2012_14640.dotProduct_laplacianToeplitz_mulVec_neg`,
  `Papers.arxiv_2012_14640.secondCentralDiff_grid_eq_laplacianToeplitz`,
  `Papers.arxiv_2012_14640.secondCentralDiff_realGrid_eq_laplacianToeplitz`: the Dirichlet
  Laplacian Toeplitz matrix `T₀ = -Matrix.poissonTridiag k`, symmetry, negative definiteness, and
  grid action.
* `laplacianToeplitzEig`, `laplacianToeplitzEig_def`,
  `Papers.arxiv_2012_14640.laplacianToeplitzEig_eq`,
  `Papers.arxiv_2012_14640.laplacianToeplitzEig_neg`,
  `Papers.arxiv_2012_14640.laplacianToeplitzEig_gt_neg_four`,
  `Papers.arxiv_2012_14640.laplacianToeplitzEig_mem_Ioo`,
  `Papers.arxiv_2012_14640.strictAnti_laplacianToeplitzEig`,
  `Papers.arxiv_2012_14640.laplacianToeplitzEig_add_rev`,
  `Papers.arxiv_2012_14640.laplacianToeplitzEig_mul_rev_nonneg`,
  `Papers.arxiv_2012_14640.laplacianToeplitzEig_mul_rev_le_four`,
  `Papers.arxiv_2012_14640.laplacianToeplitzEig_mid_of_odd`: exact eigenvalues
  `λ_j = -4 sin²((j + 1) π / (2(k + 1)))`, ordering, bounds in `(-4, 0)`, and reflection
  identities.
* `Papers.arxiv_2012_14640.sineEigMatrix`, `Papers.arxiv_2012_14640.sineEigMatrix_def`,
  `Papers.arxiv_2012_14640.sineEigMatrix_apply`,
  `Papers.arxiv_2012_14640.sineEigMatrix_eq_smul_dstOneMatrix`,
  `Papers.arxiv_2012_14640.mulVec_laplacianToeplitz_discreteSineMode`,
  `Papers.arxiv_2012_14640.hasEigenvector_laplacianToeplitz_discreteSineMode`,
  `Papers.arxiv_2012_14640.laplacianToeplitz_eq_sineEigMatrix_mul_diagonal`: discrete sine
  eigenvector matrix `S`, eigenpair identities, and spectral diagonalization.
* `Papers.arxiv_2012_14640.sineEigMatrix_transpose_mul_self`,
  `Papers.arxiv_2012_14640.isSymm_sineEigMatrix`, `Papers.arxiv_2012_14640.sineEigMatrix_mul_self`,
  `Papers.arxiv_2012_14640.isUnit_sineEigMatrix`, `Papers.arxiv_2012_14640.sineEigMatrix_inv`:
  orthogonality, symmetry, and explicit inverse `S⁻¹ = (2 / (k + 1)) • S`.
* `Papers.arxiv_2012_14640.discreteSineMode_rev`, `Papers.arxiv_2012_14640.sineEigMatrix_rev`,
  `Papers.arxiv_2012_14640.sineEigMatrix_rev_pow`: column-reversal sign symmetry of the discrete
  sine modes and `sineEigMatrix`.

## Source correspondence

* `FinalDraft.tex`, Sections 2.1–2.2 (lines 36–78):
  * Second central difference and `O(Δx²)` error (lines 36–39):
    `Papers.arxiv_2012_14640.secondCentralDiff`,
    `Papers.arxiv_2012_14640.secondCentralDiff_eq_truncatedArsinhLaplacian1D`,
    `Papers.arxiv_2012_14640.secondCentralDiff_sub_iteratedDeriv_two_isBigO`,
    `Papers.arxiv_2012_14640.secondCentralDiff_grid_eq_laplacianToeplitz`.
  * Toeplitz matrix `T₀`, eigenvalues `λ_j`, and eigenvector matrix `S` (lines 40–54):
    `Papers.arxiv_2012_14640.laplacianToeplitz`, `Papers.arxiv_2012_14640.laplacianToeplitzEig`,
    `Papers.arxiv_2012_14640.sineEigMatrix`,
    `Papers.arxiv_2012_14640.mulVec_laplacianToeplitz_discreteSineMode`,
    `Papers.arxiv_2012_14640.hasEigenvector_laplacianToeplitz_discreteSineMode`,
    `Papers.arxiv_2012_14640.laplacianToeplitz_eq_sineEigMatrix_mul_diagonal`.
  * Lemma 1 (lines 55–67):
    `Papers.arxiv_2012_14640.sineEigMatrix_transpose_mul_self`,
    `Papers.arxiv_2012_14640.isSymm_sineEigMatrix`,
    `Papers.arxiv_2012_14640.sineEigMatrix_mul_self`,
    `Papers.arxiv_2012_14640.isUnit_sineEigMatrix`,
    `Papers.arxiv_2012_14640.sineEigMatrix_inv`.
  * Lemma 2 (lines 70–78):
    `Papers.arxiv_2012_14640.discreteSineMode_rev`, `Papers.arxiv_2012_14640.sineEigMatrix_rev`,
    `Papers.arxiv_2012_14640.sineEigMatrix_rev_pow`.

## Formalization notes

None for the formalized statements (in the informal proof of Lemma 1, line 62 of `FinalDraft.tex`
writes `+ ∑ cos(...)` in place of `- (1 / 2) ∑ cos(...)` in the double-angle expansion of `sin²`,
which does not affect the lemma statement).
-/

@[expose] public section

open Filter Set
open NumericalAnalysis (truncatedArsinhLaplacian1D truncatedArsinhLaplacian1D_def
  arsinhHalfSqCoeff_one evenCenteredDiff_one truncatedArsinhLaplacian1D_sub_deriv2_isBigO)
open scoped Asymptotics Matrix Topology

namespace Papers.arxiv_2012_14640

/-! ### 1. Second Central Difference Approximation -/

section SecondCentralDiff

/-- Second-order centered finite-difference approximation to the second spatial derivative:
`(u (x + dx) - 2 * u x + u (x - dx)) / dx ^ 2`. -/
noncomputable def secondCentralDiff (dx : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  (u (x + dx) - 2 * u x + u (x - dx)) / dx ^ 2

/-- Definitional unfolding of `Papers.arxiv_2012_14640.secondCentralDiff`. -/
theorem secondCentralDiff_def (dx : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    secondCentralDiff dx u x = (u (x + dx) - 2 * u x + u (x - dx)) / dx ^ 2 :=
  rfl

/-- Evaluation formula for `Papers.arxiv_2012_14640.secondCentralDiff`. -/
@[simp, grind =]
theorem secondCentralDiff_apply (dx : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    secondCentralDiff dx u x = (u (x + dx) - 2 * u x + u (x - dx)) / dx ^ 2 :=
  rfl

/-- For `dx ≠ 0`, `secondCentralDiff dx u x` agrees with the 1-term truncated hyperbolic `arsinh`
centered-difference Laplacian `truncatedArsinhLaplacian1D 1 dx u x`. -/
theorem secondCentralDiff_eq_truncatedArsinhLaplacian1D {dx : ℝ} (hdx : dx ≠ 0) (u : ℝ → ℝ)
    (x : ℝ) :
    secondCentralDiff dx u x = truncatedArsinhLaplacian1D 1 dx u x := by
  rw [secondCentralDiff_apply, truncatedArsinhLaplacian1D_def]
  simp only [Finset.Icc_self, Finset.sum_singleton, arsinhHalfSqCoeff_one, one_mul,
    evenCenteredDiff_one, nsmul_eq_mul, Nat.cast_ofNat, zpow_neg, zpow_ofNat]
  field_simp

/-- Second-order consistency of `secondCentralDiff`: for `ContDiff ℝ 4 u` and `x : ℝ`,
`secondCentralDiff dx u x - iteratedDeriv 2 u x = O(dx ^ 2)` along `𝓝[≠] 0`. -/
theorem secondCentralDiff_sub_iteratedDeriv_two_isBigO {u : ℝ → ℝ} (hu : ContDiff ℝ 4 u)
    (x : ℝ) :
    (fun dx : ℝ ↦ secondCentralDiff dx u x - iteratedDeriv 2 u x) =O[𝓝[≠] 0]
      (fun dx : ℝ ↦ dx ^ 2) := by
  refine (truncatedArsinhLaplacian1D_sub_deriv2_isBigO (p := 1) le_rfl hu x).congr'
    (Eventually.mono self_mem_nhdsWithin fun dx (hdx : dx ≠ 0) ↦ ?_) EventuallyEq.rfl
  dsimp only
  rw [secondCentralDiff_eq_truncatedArsinhLaplacian1D hdx]

end SecondCentralDiff

/-! ### 2. Laplacian Toeplitz Matrix and Spectral Decomposition -/

section LaplacianToeplitz

/-- The `k × k` symmetric tridiagonal Toeplitz matrix `T₀ = -Matrix.poissonTridiag k`
representing the 1D discrete Dirichlet Laplacian, with `-2` on the main diagonal, `1` on the
first sub- and super-diagonals, and `0` elsewhere. -/
def laplacianToeplitz (k : ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  -Matrix.poissonTridiag k

/-- Definitional unfolding of `Papers.arxiv_2012_14640.laplacianToeplitz`. -/
theorem laplacianToeplitz_def (k : ℕ) :
    laplacianToeplitz k = -Matrix.poissonTridiag k :=
  rfl

/-- Entry formula for `Papers.arxiv_2012_14640.laplacianToeplitz`. -/
@[simp, grind =]
theorem laplacianToeplitz_apply (k : ℕ) (i j : Fin k) :
    laplacianToeplitz k i j =
      if i.1 = j.1 then -2
      else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then 1
      else 0 := by
  rw [laplacianToeplitz_def, Matrix.neg_apply, Matrix.poissonTridiag_apply]
  split_ifs <;> norm_num

/-- `Papers.arxiv_2012_14640.laplacianToeplitz k` is symmetric. -/
theorem isSymm_laplacianToeplitz (k : ℕ) : (laplacianToeplitz k).IsSymm := by
  rw [laplacianToeplitz_def]
  exact (Matrix.isSymm_poissonTridiag k).neg

/-- `-laplacianToeplitz k` is symmetric positive definite (`T₀` is negative definite). -/
theorem posDef_neg_laplacianToeplitz (k : ℕ) : (-laplacianToeplitz k).PosDef := by
  rw [laplacianToeplitz_def, neg_neg]
  exact Matrix.posDef_poissonTridiag k

/-- The quadratic form `v ⬝ᵥ (laplacianToeplitz k *ᵥ v)` is nonpositive for every vector
`v : Fin k → ℝ`. -/
theorem dotProduct_laplacianToeplitz_mulVec_nonpos (k : ℕ) (v : Fin k → ℝ) :
    v ⬝ᵥ (laplacianToeplitz k *ᵥ v) ≤ 0 := by
  have hnn : 0 ≤ star v ⬝ᵥ ((-laplacianToeplitz k) *ᵥ v) :=
    (posDef_neg_laplacianToeplitz k).posSemidef.dotProduct_mulVec_nonneg v
  rw [star_trivial, Matrix.neg_mulVec, dotProduct_neg] at hnn
  linarith

/-- For every nonzero vector `v : Fin k → ℝ`, `v ⬝ᵥ (laplacianToeplitz k *ᵥ v) < 0`. -/
theorem dotProduct_laplacianToeplitz_mulVec_neg {k : ℕ} {v : Fin k → ℝ} (hv : v ≠ 0) :
    v ⬝ᵥ (laplacianToeplitz k *ᵥ v) < 0 := by
  have hpos : 0 < star v ⬝ᵥ ((-laplacianToeplitz k) *ᵥ v) :=
    (posDef_neg_laplacianToeplitz k).dotProduct_mulVec_pos hv
  rw [star_trivial, Matrix.neg_mulVec, dotProduct_neg] at hpos
  linarith

private lemma laplacianToeplitz_mulVec_apply (k : ℕ) (u : Fin k → ℝ) (i : Fin k) :
    let uExt : ℤ → ℝ := fun r ↦ if h : 0 ≤ r ∧ r < k then u ⟨r.toNat, by omega⟩ else 0
    (laplacianToeplitz k *ᵥ u) i =
      uExt ((i.1 : ℤ) + 1) - 2 * uExt (i.1 : ℤ) + uExt ((i.1 : ℤ) - 1) := by
  intro uExt
  rw [Matrix.mulVec, dotProduct]
  have hpt : ∀ j : Fin k,
      laplacianToeplitz k i j * u j =
        (if (j.1 : ℤ) = (i.1 : ℤ) + 1 then u j else 0) +
          (if j = i then (-2) * u j else 0) +
          (if (j.1 : ℤ) = (i.1 : ℤ) - 1 then u j else 0) := fun j ↦ by
    rw [laplacianToeplitz_apply]
    by_cases h1 : i.1 = j.1
    · have hj : j = i := Fin.ext h1.symm
      rw [ite_eq_left h1, ite_eq_left hj,
        ite_eq_right (by omega : (j.1 : ℤ) ≠ (i.1 : ℤ) + 1),
        ite_eq_right (by omega : (j.1 : ℤ) ≠ (i.1 : ℤ) - 1)]
      ring
    · have hj : j ≠ i := fun h ↦ h1 (congrArg Fin.val h).symm
      by_cases h2 : i.1 + 1 = j.1
      · have h2z : (j.1 : ℤ) = (i.1 : ℤ) + 1 := by omega
        rw [ite_eq_right h1, ite_eq_left (Or.inl h2), ite_eq_left h2z,
          ite_eq_right hj, ite_eq_right (by omega : (j.1 : ℤ) ≠ (i.1 : ℤ) - 1)]
        ring
      · by_cases h3 : j.1 + 1 = i.1
        · have h3z : (j.1 : ℤ) = (i.1 : ℤ) - 1 := by omega
          rw [ite_eq_right h1, ite_eq_left (Or.inr h3),
            ite_eq_right (by omega : (j.1 : ℤ) ≠ (i.1 : ℤ) + 1), ite_eq_right hj, ite_eq_left h3z]
          ring
        · rw [ite_eq_right h1, ite_eq_right (by tauto : ¬ (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1)),
            ite_eq_right (by omega : (j.1 : ℤ) ≠ (i.1 : ℤ) + 1), ite_eq_right hj,
            ite_eq_right (by omega : (j.1 : ℤ) ≠ (i.1 : ℤ) - 1)]
          ring
  simp_rw [hpt, Finset.sum_add_distrib]
  have hmid : (∑ j : Fin k, if j = i then (-2) * u j else 0) = -2 * uExt (i.1 : ℤ) := by
    have hi : 0 ≤ (i.1 : ℤ) ∧ (i.1 : ℤ) < k := ⟨by omega, by omega⟩
    rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ i)]
    dsimp only [uExt]
    rw [dite_eq_left hi]
    congr 2
  have hr : (∑ j : Fin k, if (j.1 : ℤ) = (i.1 : ℤ) + 1 then u j else 0) =
      uExt ((i.1 : ℤ) + 1) := by
    by_cases hi1 : i.1 + 1 < k
    · let jr : Fin k := ⟨i.1 + 1, hi1⟩
      have hcond : ∀ j : Fin k, (j.1 : ℤ) = (i.1 : ℤ) + 1 ↔ j = jr := fun j ↦
        ⟨fun h ↦ Fin.ext (by dsimp [jr]; omega), fun h ↦ by subst h; rfl⟩
      simp_rw [hcond, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      have hir : 0 ≤ (i.1 : ℤ) + 1 ∧ (i.1 : ℤ) + 1 < k := ⟨by omega, by omega⟩
      dsimp only [uExt]
      rw [dite_eq_left hir]
      congr 1
    · have hcond : ∀ j : Fin k, (j.1 : ℤ) ≠ (i.1 : ℤ) + 1 := fun j h ↦ hi1 (by omega)
      have hir : ¬ (0 ≤ (i.1 : ℤ) + 1 ∧ (i.1 : ℤ) + 1 < k) := by omega
      rw [Finset.sum_eq_zero fun j _ ↦ ite_eq_right (hcond j)]
      dsimp only [uExt]
      rw [dite_eq_right hir]
  have hl : (∑ j : Fin k, if (j.1 : ℤ) = (i.1 : ℤ) - 1 then u j else 0) =
      uExt ((i.1 : ℤ) - 1) := by
    by_cases hi0 : 0 < i.1
    · let jl : Fin k := ⟨i.1 - 1, by omega⟩
      have hcond : ∀ j : Fin k, (j.1 : ℤ) = (i.1 : ℤ) - 1 ↔ j = jl := fun j ↦
        ⟨fun h ↦ Fin.ext (by dsimp [jl]; omega), fun h ↦ by subst h; dsimp [jl]; omega⟩
      simp_rw [hcond, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      have hil : 0 ≤ (i.1 : ℤ) - 1 ∧ (i.1 : ℤ) - 1 < k := ⟨by omega, by omega⟩
      dsimp only [uExt]
      rw [dite_eq_left hil]
      congr 1; ext; dsimp [jl]; omega
    · have hcond : ∀ j : Fin k, (j.1 : ℤ) ≠ (i.1 : ℤ) - 1 := fun j h ↦ hi0 (by omega)
      have hil : ¬ (0 ≤ (i.1 : ℤ) - 1 ∧ (i.1 : ℤ) - 1 < k) := by omega
      rw [Finset.sum_eq_zero fun j _ ↦ ite_eq_right (hcond j)]
      dsimp only [uExt]
      rw [dite_eq_right hil]
  rw [hr, hmid, hl]
  ring

/-- Discrete second central difference of a grid vector `u : Fin k → ℝ` zero-extended outside
`Fin k` equals `(1 / dx ^ 2) * (laplacianToeplitz k *ᵥ u) i` at every index `i : Fin k`. -/
theorem secondCentralDiff_grid_eq_laplacianToeplitz (k : ℕ) (dx : ℝ) (u : Fin k → ℝ)
    (i : Fin k) :
    let uExt : ℤ → ℝ := fun r ↦ if h : 0 ≤ r ∧ r < k then u ⟨r.toNat, by omega⟩ else 0
    (uExt ((i.1 : ℤ) + 1) - 2 * uExt (i.1 : ℤ) + uExt ((i.1 : ℤ) - 1)) / dx ^ 2 =
      (1 / dx ^ 2) * (laplacianToeplitz k *ᵥ u) i := by
  intro uExt
  rw [← laplacianToeplitz_mulVec_apply k u i]
  ring

/-- For `dx ≠ 0`, applying `secondCentralDiff dx` at grid node `((i.1 : ℝ) + 1) * dx` to the
zero-extended real-line grid function of `u : Fin k → ℝ` equals
`(1 / dx ^ 2) * (laplacianToeplitz k *ᵥ u) i`. -/
theorem secondCentralDiff_realGrid_eq_laplacianToeplitz (k : ℕ) {dx : ℝ} (hdx : dx ≠ 0)
    (u : Fin k → ℝ) (i : Fin k) :
    let uGrid : ℝ → ℝ := fun x ↦ ∑ j : Fin k, if x = ((j.1 : ℝ) + 1) * dx then u j else 0
    secondCentralDiff dx uGrid (((i.1 : ℝ) + 1) * dx) =
      (1 / dx ^ 2) * (laplacianToeplitz k *ᵥ u) i := by
  intro uGrid
  have heval : ∀ r : ℤ,
      uGrid (((r : ℝ) + 1) * dx) =
        if h : 0 ≤ r ∧ r < k then u ⟨r.toNat, by omega⟩ else 0 := fun r ↦ by
    dsimp only [uGrid]
    by_cases hr : 0 ≤ r ∧ r < k
    · let jr : Fin k := ⟨r.toNat, by omega⟩
      have hcond : ∀ j : Fin k, (((r : ℝ) + 1) * dx = ((j.1 : ℝ) + 1) * dx) ↔ j = jr :=
        fun j ↦ by
          rw [mul_left_inj' hdx]
          constructor
          · intro h
            ext
            have hnat : (r.toNat : ℝ) = (r : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hr.1
            have hjr : (j.1 : ℝ) = (r.toNat : ℝ) := by linarith
            exact_mod_cast hjr
          · intro h
            subst h
            have hnat : (r.toNat : ℝ) = (r : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hr.1
            dsimp [jr]
            linarith
      simp_rw [hcond, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [dite_eq_left hr]
    · have hcond : ∀ j : Fin k, ((r : ℝ) + 1) * dx ≠ ((j.1 : ℝ) + 1) * dx := fun j h ↦ by
        rw [mul_left_inj' hdx] at h
        have hj : (r : ℝ) = (j.1 : ℝ) := by linarith
        have hzj : r = (j.1 : ℤ) := by exact_mod_cast hj
        omega
      rw [Finset.sum_eq_zero fun j _ ↦ ite_eq_right (hcond j)]
      rw [dite_eq_right hr]
  have hp : ((i.1 : ℝ) + 1) * dx + dx = (((((i.1 : ℤ) + 1 : ℤ) : ℝ) + 1) * dx) := by
    push_cast; ring
  have h0 : ((i.1 : ℝ) + 1) * dx = ((((i.1 : ℤ) : ℝ) + 1) * dx) := by push_cast; ring
  have hm : ((i.1 : ℝ) + 1) * dx - dx = (((((i.1 : ℤ) - 1 : ℤ) : ℝ) + 1) * dx) := by
    push_cast; ring
  rw [secondCentralDiff_apply, hp, hm, h0, heval ((i.1 : ℤ) + 1), heval (i.1 : ℤ),
    heval ((i.1 : ℤ) - 1)]
  exact secondCentralDiff_grid_eq_laplacianToeplitz k dx u i

/-- The `j`-th eigenvalue of `laplacianToeplitz k`:
`λ_j = -4 sin²(((j + 1) π) / (2(k + 1)))`. -/
noncomputable def laplacianToeplitzEig (k : ℕ) (j : Fin k) : ℝ :=
  -Matrix.poissonTridiagEig k j

/-- Definitional unfolding of `Papers.arxiv_2012_14640.laplacianToeplitzEig`. -/
theorem laplacianToeplitzEig_def (k : ℕ) (j : Fin k) :
    laplacianToeplitzEig k j = -Matrix.poissonTridiagEig k j :=
  rfl

/-- Explicit trigonometric formula for `laplacianToeplitzEig`:
`λ_j = -4 sin²(((j + 1) π) / (2(k + 1)))`. -/
theorem laplacianToeplitzEig_eq (k : ℕ) (j : Fin k) :
    laplacianToeplitzEig k j =
      -4 * Real.sin (((j.1 + 1 : ℝ) * Real.pi) / (2 * ((k : ℝ) + 1))) ^ 2 := by
  rw [laplacianToeplitzEig_def, Matrix.poissonTridiagEig_def]
  ring

/-- Every eigenvalue `laplacianToeplitzEig k j` is strictly negative. -/
theorem laplacianToeplitzEig_neg (k : ℕ) (j : Fin k) : laplacianToeplitzEig k j < 0 := by
  rw [laplacianToeplitzEig_def]
  exact neg_lt_zero.mpr (Matrix.poissonTridiagEig_pos k j)

private lemma laplacianToeplitzEig_angle_mem_Ioo (k : ℕ) (j : Fin k) :
    ((j.1 + 1 : ℝ) * Real.pi) / (2 * ((k : ℝ) + 1)) ∈ Set.Ioo 0 (Real.pi / 2) := by
  refine ⟨by positivity, ?_⟩
  rw [div_lt_div_iff₀ (by positivity) two_pos]
  have hj : (j.1 : ℝ) + 1 < (k : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ j.isLt
  nlinarith [Real.pi_pos]

/-- Every eigenvalue `laplacianToeplitzEig k j` is strictly greater than `-4`. -/
theorem laplacianToeplitzEig_gt_neg_four (k : ℕ) (j : Fin k) :
    -4 < laplacianToeplitzEig k j := by
  have hθ := laplacianToeplitzEig_angle_mem_Ioo k j
  have hcos : 0 < Real.cos (((j.1 + 1 : ℝ) * Real.pi) / (2 * ((k : ℝ) + 1))) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩
  have hsc := Real.sin_sq_add_cos_sq (((j.1 + 1 : ℝ) * Real.pi) / (2 * ((k : ℝ) + 1)))
  rw [laplacianToeplitzEig_eq]
  nlinarith [sq_pos_of_pos hcos]

/-- Every eigenvalue `laplacianToeplitzEig k j` lies in the open interval `(-4, 0)`. -/
theorem laplacianToeplitzEig_mem_Ioo (k : ℕ) (j : Fin k) :
    laplacianToeplitzEig k j ∈ Set.Ioo (-4) 0 :=
  ⟨laplacianToeplitzEig_gt_neg_four k j, laplacianToeplitzEig_neg k j⟩

/-- The eigenvalues `laplacianToeplitzEig k` are strictly decreasing in the mode index `j`. -/
theorem strictAnti_laplacianToeplitzEig (k : ℕ) : StrictAnti (laplacianToeplitzEig k) := by
  intro j₁ j₂ hj
  have h1 := laplacianToeplitzEig_angle_mem_Ioo k j₁
  have h2 := laplacianToeplitzEig_angle_mem_Ioo k j₂
  have hlt : ((j₁.1 + 1 : ℝ) * Real.pi) / (2 * ((k : ℝ) + 1)) <
      ((j₂.1 + 1 : ℝ) * Real.pi) / (2 * ((k : ℝ) + 1)) := by
    refine div_lt_div_of_pos_right ?_ (by positivity)
    have hjr : (j₁.1 : ℝ) < (j₂.1 : ℝ) := by exact_mod_cast hj
    nlinarith [Real.pi_pos]
  have hsin_lt : Real.sin (((j₁.1 + 1 : ℝ) * Real.pi) / (2 * ((k : ℝ) + 1))) <
      Real.sin (((j₂.1 + 1 : ℝ) * Real.pi) / (2 * ((k : ℝ) + 1))) :=
    Real.strictMonoOn_sin
      ⟨by linarith [Real.pi_pos, h1.1], h1.2.le⟩
      ⟨by linarith [Real.pi_pos, h2.1], h2.2.le⟩ hlt
  have hsin1_pos : 0 < Real.sin (((j₁.1 + 1 : ℝ) * Real.pi) / (2 * ((k : ℝ) + 1))) :=
    Real.sin_pos_of_pos_of_lt_pi h1.1 (by linarith [h1.2, Real.pi_pos])
  have hsq_lt := pow_lt_pow_left₀ hsin_lt hsin1_pos.le (by norm_num : 2 ≠ 0)
  rw [laplacianToeplitzEig_eq, laplacianToeplitzEig_eq]
  linarith

private lemma fin_rev_val_add_one (k : ℕ) (j : Fin k) :
    ((Fin.rev j).1 : ℝ) + 1 = (k : ℝ) + 1 - ((j.1 : ℝ) + 1) := by
  rw [Fin.val_rev]
  have hj : j.1 + 1 ≤ k := j.isLt
  have hnat : k - (j.1 + 1) + 1 = k + 1 - (j.1 + 1) := by omega
  calc ((k - (j.1 + 1) : ℕ) : ℝ) + 1
      = ((k - (j.1 + 1) + 1 : ℕ) : ℝ) := by push_cast; rfl
    _ = ((k + 1 - (j.1 + 1) : ℕ) : ℝ) := by rw [hnat]
    _ = (k : ℝ) + 1 - ((j.1 : ℝ) + 1) := by
        rw [Nat.cast_sub (by omega : j.1 + 1 ≤ k + 1)]; push_cast; ring

/-- Symmetry of complementary eigenvalues: `λ_j + λ_{rev j} = -4`. -/
theorem laplacianToeplitzEig_add_rev (k : ℕ) (j : Fin k) :
    laplacianToeplitzEig k j + laplacianToeplitzEig k (Fin.rev j) = -4 := by
  rw [laplacianToeplitzEig_eq, laplacianToeplitzEig_eq]
  have hang : (((Fin.rev j).1 + 1 : ℝ) * Real.pi) / (2 * ((k : ℝ) + 1)) =
      Real.pi / 2 - (((j.1 + 1 : ℝ) * Real.pi) / (2 * ((k : ℝ) + 1))) := by
    rw [fin_rev_val_add_one]
    have hk_ne : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  rw [hang, Real.sin_pi_div_two_sub]
  have hsc := Real.sin_sq_add_cos_sq (((j.1 + 1 : ℝ) * Real.pi) / (2 * ((k : ℝ) + 1)))
  linarith

/-- Product of complementary eigenvalues is nonnegative: `0 ≤ λ_j * λ_{rev j}`. -/
theorem laplacianToeplitzEig_mul_rev_nonneg (k : ℕ) (j : Fin k) :
    0 ≤ laplacianToeplitzEig k j * laplacianToeplitzEig k (Fin.rev j) :=
  mul_nonneg_of_nonpos_of_nonpos
    (laplacianToeplitzEig_neg k j).le
    (laplacianToeplitzEig_neg k (Fin.rev j)).le

/-- Product of complementary eigenvalues is bounded above by `4`: `λ_j * λ_{rev j} ≤ 4`. -/
theorem laplacianToeplitzEig_mul_rev_le_four (k : ℕ) (j : Fin k) :
    laplacianToeplitzEig k j * laplacianToeplitzEig k (Fin.rev j) ≤ 4 := by
  have hadd := laplacianToeplitzEig_add_rev k j
  nlinarith [sq_nonneg (laplacianToeplitzEig k j - laplacianToeplitzEig k (Fin.rev j))]

/-- For odd dimension `k = 2 * m + 1`, the middle eigenvalue equals `-2`. -/
theorem laplacianToeplitzEig_mid_of_odd (m : ℕ) :
    laplacianToeplitzEig (2 * m + 1) ⟨m, by omega⟩ = -2 := by
  have hrev : Fin.rev (⟨m, by omega⟩ : Fin (2 * m + 1)) = ⟨m, by omega⟩ := by
    ext
    rw [Fin.val_rev]
    dsimp
    omega
  have hadd := laplacianToeplitzEig_add_rev (2 * m + 1) ⟨m, by omega⟩
  rw [hrev] at hadd
  linarith

/-- The `k × k` discrete sine eigenvector matrix `S`, whose `j`-th column is the `j`-th
discrete sine mode `Matrix.discreteSineMode k j` and whose `(n, j)`-entry is
`sin(((n + 1)(j + 1) π) / (k + 1))`. -/
noncomputable def sineEigMatrix (k : ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun n j ↦ Matrix.discreteSineMode k j n

/-- Definitional unfolding of `Papers.arxiv_2012_14640.sineEigMatrix`. -/
theorem sineEigMatrix_def (k : ℕ) :
    sineEigMatrix k = Matrix.of fun n j ↦ Matrix.discreteSineMode k j n :=
  rfl

/-- Entry formula for `Papers.arxiv_2012_14640.sineEigMatrix`. -/
@[simp, grind =]
theorem sineEigMatrix_apply (k : ℕ) (n j : Fin k) :
    sineEigMatrix k n j = Matrix.discreteSineMode k j n :=
  rfl

/-- Relation between `sineEigMatrix k` and the orthonormal DST-I matrix `Matrix.dstOneMatrix k`:
`S = √((k + 1) / 2) • Q_k`. -/
theorem sineEigMatrix_eq_smul_dstOneMatrix (k : ℕ) :
    sineEigMatrix k = Real.sqrt (((k : ℝ) + 1) / 2) • Matrix.dstOneMatrix k := by
  ext n j
  rw [sineEigMatrix_apply, Matrix.smul_apply, Matrix.dstOneMatrix_apply, smul_eq_mul,
    ← mul_assoc, ← Real.sqrt_mul (by positivity)]
  have hk_ne : (k : ℝ) + 1 ≠ 0 := by positivity
  have h1 : (((k : ℝ) + 1) / 2) * (2 / ((k : ℝ) + 1)) = 1 := by field_simp
  rw [h1, Real.sqrt_one, one_mul]

/-- **Exact sine eigenpair of `laplacianToeplitz k`**:
`T₀ *ᵥ v^{(j)} = λ_j • v^{(j)}`. -/
theorem mulVec_laplacianToeplitz_discreteSineMode (k : ℕ) (j : Fin k) :
    laplacianToeplitz k *ᵥ Matrix.discreteSineMode k j =
      laplacianToeplitzEig k j • Matrix.discreteSineMode k j := by
  rw [laplacianToeplitz_def, laplacianToeplitzEig_def, Matrix.neg_mulVec,
    Matrix.mulVec_poissonTridiag_discreteSineMode, ← Matrix.poissonTridiagEig_def, neg_smul]

/-- `Matrix.discreteSineMode k j` is an eigenvector of `Matrix.toLin' (laplacianToeplitz k)`
with eigenvalue `laplacianToeplitzEig k j`. -/
theorem hasEigenvector_laplacianToeplitz_discreteSineMode (k : ℕ) (j : Fin k) :
    Module.End.HasEigenvector (Matrix.toLin' (laplacianToeplitz k))
      (laplacianToeplitzEig k j) (Matrix.discreteSineMode k j) :=
  ⟨Module.End.mem_eigenspace_iff.mpr (by
    rw [Matrix.toLin'_apply]
    exact mulVec_laplacianToeplitz_discreteSineMode k j), Matrix.discreteSineMode_ne_zero k j⟩

end LaplacianToeplitz

/-! ### 3. Symmetry and Inverse of the Sine Eigenvector Matrix -/

section SineEigMatrixSymmetry

/-- Orthogonality of columns of `sineEigMatrix k`: `Sᵀ * S = ((k + 1) / 2) • I`. -/
theorem sineEigMatrix_transpose_mul_self (k : ℕ) :
    (sineEigMatrix k)ᵀ * sineEigMatrix k =
      (((k : ℝ) + 1) / 2) • (1 : Matrix (Fin k) (Fin k) ℝ) := by
  rw [sineEigMatrix_eq_smul_dstOneMatrix, Matrix.transpose_smul, smul_mul_assoc,
    mul_smul_comm, smul_smul, (Matrix.isSymm_dstOneMatrix k).eq,
    Matrix.dstOneMatrix_mul_self, Real.mul_self_sqrt (by positivity)]

/-- `sineEigMatrix k` is symmetric (`Sᵀ = S`). -/
theorem isSymm_sineEigMatrix (k : ℕ) : (sineEigMatrix k).IsSymm := by
  rw [sineEigMatrix_eq_smul_dstOneMatrix]
  exact (Matrix.isSymm_dstOneMatrix k).smul _

/-- `S * S = ((k + 1) / 2) • I`. -/
theorem sineEigMatrix_mul_self (k : ℕ) :
    sineEigMatrix k * sineEigMatrix k = (((k : ℝ) + 1) / 2) • 1 := by
  simpa only [(isSymm_sineEigMatrix k).eq] using sineEigMatrix_transpose_mul_self k

private lemma sineEigMatrix_mul_scaled (k : ℕ) :
    sineEigMatrix k * ((2 / ((k : ℝ) + 1)) • sineEigMatrix k) = 1 := by
  have hk_ne : (k : ℝ) + 1 ≠ 0 := by positivity
  rw [mul_smul_comm, sineEigMatrix_mul_self, smul_smul]
  have h1 : (2 / ((k : ℝ) + 1)) * (((k : ℝ) + 1) / 2) = 1 := by field_simp
  rw [h1, one_smul]

/-- `sineEigMatrix k` is invertible (`IsUnit`). -/
theorem isUnit_sineEigMatrix (k : ℕ) : IsUnit (sineEigMatrix k) := by
  have hright := sineEigMatrix_mul_scaled k
  have hleft : ((2 / ((k : ℝ) + 1)) • sineEigMatrix k) * sineEigMatrix k = 1 := by
    rw [smul_mul_assoc, sineEigMatrix_mul_self, smul_smul]
    have hk_ne : (k : ℝ) + 1 ≠ 0 := by positivity
    have h1 : (2 / ((k : ℝ) + 1)) * (((k : ℝ) + 1) / 2) = 1 := by field_simp
    rw [h1, one_smul]
  exact ⟨⟨sineEigMatrix k, (2 / ((k : ℝ) + 1)) • sineEigMatrix k, hright, hleft⟩, rfl⟩

/-- Explicit inverse formula for `sineEigMatrix k`: `S⁻¹ = (2 / (k + 1)) • S`. -/
theorem sineEigMatrix_inv (k : ℕ) :
    (sineEigMatrix k)⁻¹ = (2 / ((k : ℝ) + 1)) • sineEigMatrix k :=
  Matrix.inv_eq_right_inv (sineEigMatrix_mul_scaled k)

/-- **Exact spectral diagonalization of `laplacianToeplitz k`**:
`T₀ = S * diagonal (laplacianToeplitzEig k) * S⁻¹`. -/
theorem laplacianToeplitz_eq_sineEigMatrix_mul_diagonal (k : ℕ) :
    laplacianToeplitz k =
      sineEigMatrix k * Matrix.diagonal (laplacianToeplitzEig k) * (sineEigMatrix k)⁻¹ := by
  have hk_ne : (k : ℝ) + 1 ≠ 0 := by positivity
  have hsq : Real.sqrt (((k : ℝ) + 1) / 2) * Real.sqrt (((k : ℝ) + 1) / 2) =
      ((k : ℝ) + 1) / 2 := Real.mul_self_sqrt (by positivity)
  have hscalar :
      2 / ((k : ℝ) + 1) * Real.sqrt (((k : ℝ) + 1) / 2) * Real.sqrt (((k : ℝ) + 1) / 2) = 1 := by
    rw [mul_assoc, hsq]
    field_simp
  rw [sineEigMatrix_inv, sineEigMatrix_eq_smul_dstOneMatrix, smul_mul_assoc,
    mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_smul, smul_smul,
    hscalar, one_smul, laplacianToeplitz_def, Matrix.poissonTridiag_eq_dstOneMatrix_mul_diagonal]
  have hdiag : Matrix.diagonal (laplacianToeplitzEig k) =
      -Matrix.diagonal (Matrix.poissonTridiagEig k) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [laplacianToeplitzEig_def]
    · simp [hij]
  rw [hdiag, Matrix.mul_neg, Matrix.neg_mul]

end SineEigMatrixSymmetry

/-! ### 4. Column-Reversal Symmetry of Discrete Sine Modes -/

section SineModeReflection

/-- Reflection symmetry of discrete sine modes:
`discreteSineMode k j n = (-1) ^ (n + 2) * discreteSineMode k (Fin.rev j) n`. -/
theorem discreteSineMode_rev (k : ℕ) (n j : Fin k) :
    Matrix.discreteSineMode k j n =
      (-1 : ℝ) ^ (n.1 + 2) * Matrix.discreteSineMode k (Fin.rev j) n := by
  simp only [Matrix.discreteSineMode_apply]
  have harg : ((((n.1 + 1) * ((Fin.rev j).1 + 1) : ℕ) : ℝ) * Real.pi) / ((k : ℝ) + 1) =
      ((n.1 + 1 : ℕ) : ℝ) * Real.pi -
        ((((n.1 + 1) * (j.1 + 1) : ℕ) : ℝ) * Real.pi) / ((k : ℝ) + 1) := by
    push_cast
    rw [fin_rev_val_add_one]
    have hk_ne : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  rw [harg, Real.sin_nat_mul_pi_sub]
  have hpow : (-1 : ℝ) ^ (n.1 + 2) * (-((-1 : ℝ) ^ (n.1 + 1))) = 1 := by
    rw [show n.1 + 2 = (n.1 + 1) + 1 by omega, pow_succ]
    have hsq : ((-1 : ℝ) ^ (n.1 + 1)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    nlinarith
  calc Real.sin ((((n.1 + 1) * (j.1 + 1) : ℕ) : ℝ) * Real.pi / ((k : ℝ) + 1))
      = ((-1 : ℝ) ^ (n.1 + 2) * (-((-1 : ℝ) ^ (n.1 + 1)))) *
          Real.sin ((((n.1 + 1) * (j.1 + 1) : ℕ) : ℝ) * Real.pi / ((k : ℝ) + 1)) := by
          rw [hpow, one_mul]
    _ = (-1 : ℝ) ^ (n.1 + 2) *
          -((-1 : ℝ) ^ (n.1 + 1) *
            Real.sin ((((n.1 + 1) * (j.1 + 1) : ℕ) : ℝ) * Real.pi / ((k : ℝ) + 1))) := by ring

/-- Column-reversal symmetry of `sineEigMatrix k`:
`S n j = (-1) ^ (n + 2) * S n (Fin.rev j)`. -/
theorem sineEigMatrix_rev (k : ℕ) (n j : Fin k) :
    sineEigMatrix k n j = (-1 : ℝ) ^ (n.1 + 2) * sineEigMatrix k n (Fin.rev j) := by
  simp only [sineEigMatrix_apply]
  exact discreteSineMode_rev k n j

/-- Column-reversal symmetry of `sineEigMatrix k` with simplified sign exponent `(-1) ^ n`. -/
theorem sineEigMatrix_rev_pow (k : ℕ) (n j : Fin k) :
    sineEigMatrix k n j = (-1 : ℝ) ^ n.1 * sineEigMatrix k n (Fin.rev j) := by
  rw [sineEigMatrix_rev k n j, pow_add]
  norm_num

end SineModeReflection

end Papers.arxiv_2012_14640
