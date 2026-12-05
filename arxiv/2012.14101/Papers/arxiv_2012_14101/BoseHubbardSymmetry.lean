module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arindam Chakraborty, "Understanding Partial
   PT symmetry as Weighted Composition Conjugation in Reproducing Kernel Hilbert Space :An
   application to non-hermitian Bose-Hubbard type Hamiltonian in Fock space", arXiv:2012.14101,
   https://arxiv.org/abs/2012.14101, DOI: https://doi.org/10.1007/s10773-021-04946-2. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_14101.BoseHubbardOperators
public import Papers.arxiv_2012_14101.TridiagonalRecursion

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Partial $\mathcal{PT}$ Symmetry of Eigenstates of the Two-Mode Bose–Hubbard Hamiltonian

This module formalizes Section 3 of Chakraborty's paper on the spectral structure and partial
$\mathcal{PT}$ ($\partial_{\mathcal{PT}}$) symmetry of eigenstates of the non-Hermitian two-mode
Bose–Hubbard Hamiltonian $H = (a_1^\dagger a_1 - a_2^\dagger a_2) + i\gamma(a_1^\dagger a_2 +
a_2^\dagger a_1) + \alpha(a_1^\dagger a_1 - a_2^\dagger a_2)^2$ on finite-dimensional homogeneous
subspaces of the two-variable Segal–Bargmann / Fock space $\mathcal{F}^2(\mathbb{C}^2)$ under
standard Lean axioms:

1. **Homogeneous degree-$m$ Fock subspace and monomial basis**: `homogBasisElem` constructs the
   unnormalized homogeneous monomials $f_k(\zeta_1, \zeta_2) = \zeta_1^{m-k} \zeta_2^k$ inside
   `Complex.MultiBargmannFockSpace 1 2`, `homogSubspace` forms their span, and `homogBasis` equips
   `homogSubspace m` with a finite basis indexed by `Fin (m + 1)`.
2. **Tridiagonal matrix representation and restricted endomorphism**: `boseHubbardHomogEnd`
   restricts `boseHubbardOp γ α` to `homogSubspace m` (`coe_boseHubbardHomogEnd`), and
   `toMatrix_boseHubbardHomogEnd` identifies its matrix in `homogBasis m` with the tridiagonal
   matrix `boseHubbardMatrix γ α m`.
3. **Spectral characterization via three-term recursion**: `boseHubbardRecPoly` and
   `boseHubbardEigenstate` transfer the tridiagonal recursion spectrum from `TridiagonalRecursion`
   to `boseHubbardHomogEnd γ α m` whenever `γ ≠ 0`, characterizing all eigenvalues, eigenstates,
   and one-dimensional eigenspaces.
4. **Real eigenvalues and $\partial_{\mathcal{PT}}$ symmetry (even and odd homogeneity)**:
   `eval_boseHubbardRecPoly_ofReal` shows that real evaluations alternate between real and purely
   imaginary values ($P_k(\lambda_0) = i^k a_k$ with $a_k \in \mathbb{R}$, $a_0 = 1$). Even-degree
   eigenstates (`m = 2s`) are $\partial_{\mathcal{PT}}$-symmetric in both variables
   (`isPartialPTSymmetric_boseHubbardEigenstate_even`), while odd-degree eigenstates (`m = 2s - 1`,
   `1 ≤ s`) are antisymmetric under $\mathcal{C}_2^{(0)}$ and symmetric under $\mathcal{C}_2^{(1)}$
   (`partialPTConjugation_boseHubbardEigenstate_odd`).
5. **Absence of global $\mathcal{PT}$ symmetry**: for `1 ≤ s` and `γ ≠ 0`, real eigenstates fail
   global $\mathcal{PT}$ symmetry in both even
   (`not_isGlobalPTSymmetric_boseHubbardEigenstate_even`, proved via the binomial identity
   $P_{2r}(\lambda_0) = (-1)^r \binom{s}{r}$ forcing $\beta_{2s} = \beta_{-2s}$) and odd
   (`not_isGlobalPTSymmetric_boseHubbardEigenstate_odd`) sectors.
6. **$\partial_{\mathcal{PT}}$ symmetry breaking and $m = 2$ numerical benchmarks**: any nonzero
   eigenstate with non-real eigenvalue breaks both partial $\mathcal{PT}$ symmetries
   (`partialPTConjugation_ne_smul_of_eigenspace_im_ne_zero`,
   `not_isPartialPTSymmetric_of_eigenspace_im_ne_zero`,
   `not_isPartialPTSymmetric_boseHubbardEigenstate_of_im_ne_zero`). The closed-form $m = 2$
   characteristic polynomial (`charpoly_boseHubbardMatrix_two`) certifies both paper benchmarks:
   the symmetry-breaking regime $(\gamma, \alpha) = (1/2, 1/2)$ with one real and two complex
   conjugate eigenvalues, and the unbroken regime $(\gamma, \alpha) = (1/2, 4)$ with three simple
   real eigenvalues and all eigenstates $\partial_{\mathcal{PT}}$-symmetric.

## Main declarations

* `homogBasisElem`, `homogBasisElem_apply`, `homogSubspace`, `linearIndependent_homogBasisElem`,
  `homogBasis`, `instFiniteDimensionalHomogSubspace`, `finrank_homogSubspace`
* `bhBeta`, `bhDiag`, `bhSub`, `bhSup`, `boseHubbardMatrix`, `boseHubbardHomogEnd`,
  `coe_boseHubbardHomogEnd`, `toMatrix_boseHubbardHomogEnd`
* `boseHubbardRecPoly`, `boseHubbardEigenstate`, `hasEigenvalue_boseHubbardHomogEnd_iff`,
  `hasEigenvector_boseHubbardEigenstate_iff`, `eigenspace_boseHubbardHomogEnd_eq_span`
* `boseHubbardRealCoeff`, `eval_boseHubbardRecPoly_ofReal`,
  `conj_eval_boseHubbardRecPoly_ofReal`, `partialPTConjugation_zero_boseHubbardEigenstate_ofReal`,
  `partialPTConjugation_one_boseHubbardEigenstate_ofReal`,
  `isPartialPTSymmetric_boseHubbardEigenstate_even`,
  `partialPTConjugation_boseHubbardEigenstate_odd`
* `not_isGlobalPTSymmetric_boseHubbardEigenstate_even`,
  `not_isGlobalPTSymmetric_boseHubbardEigenstate_odd`
* `partialPTConjugation_ne_smul_of_eigenspace_im_ne_zero`,
  `not_isPartialPTSymmetric_of_eigenspace_im_ne_zero`,
  `partialPTConjugation_boseHubbardEigenstate_ne_of_im_ne_zero`,
  `not_isPartialPTSymmetric_boseHubbardEigenstate_of_im_ne_zero`,
  `charpoly_boseHubbardMatrix_two`,
  `exists_real_eigenvalue_boseHubbard_benchmark_broken`,
  `exists_complex_eigenvalues_boseHubbard_benchmark_broken`,
  `exists_three_real_eigenvalues_boseHubbard_benchmark_unbroken`,
  `all_eigenstates_isPartialPTSymmetric_boseHubbard_benchmark_unbroken`

## Source correspondence

From Arindam Chakraborty, *Understanding Partial $\mathcal{PT}$ symmetry as Weighted Composition
Conjugation in Reproducing Kernel Hilbert Space: An application to non-hermitian Bose-Hubbard type
Hamiltonian in Fock space*, `arXiv:2012.14101v1`
(`hilbert_romp.tex`):
* Section 3, eq. `\label{tri1}` (lines 153–167): `homogBasisElem`, `homogSubspace`, `homogBasis`,
  `bhBeta`, `bhDiag`, `bhSub`, `bhSup`, `boseHubbardMatrix`, `boseHubbardHomogEnd`,
  `coe_boseHubbardHomogEnd`, `toMatrix_boseHubbardHomogEnd`.
* Section 3, Theorem and application to `\label{tri1}` (lines 168–232): `boseHubbardRecPoly`,
  `boseHubbardEigenstate`, `hasEigenvalue_boseHubbardHomogEnd_iff`,
  `hasEigenvector_boseHubbardEigenstate_iff`, `eigenspace_boseHubbardHomogEnd_eq_span`.
* Section 3.1, Case-I (`m = 2s`, lines 238–257): `boseHubbardRealCoeff`,
  `eval_boseHubbardRecPoly_ofReal`, `conj_eval_boseHubbardRecPoly_ofReal`,
  `partialPTConjugation_zero_boseHubbardEigenstate_ofReal`,
  `partialPTConjugation_one_boseHubbardEigenstate_ofReal`,
  `isPartialPTSymmetric_boseHubbardEigenstate_even`.
* Section 3.1, Case-II (`m = 2s - 1`, lines 261–270):
  `partialPTConjugation_boseHubbardEigenstate_odd`.
* Section 3.1, Remark-I (lines 272–273): `not_isGlobalPTSymmetric_boseHubbardEigenstate_even`,
  `not_isGlobalPTSymmetric_boseHubbardEigenstate_odd`.
* Section 3.1, Remark-II (lines 275–280):
  `partialPTConjugation_ne_smul_of_eigenspace_im_ne_zero`,
  `not_isPartialPTSymmetric_of_eigenspace_im_ne_zero`,
  `partialPTConjugation_boseHubbardEigenstate_ne_of_im_ne_zero`,
  `not_isPartialPTSymmetric_boseHubbardEigenstate_of_im_ne_zero`,
  `charpoly_boseHubbardMatrix_two`,
  `exists_real_eigenvalue_boseHubbard_benchmark_broken`,
  `exists_complex_eigenvalues_boseHubbard_benchmark_broken`,
  `exists_three_real_eigenvalues_boseHubbard_benchmark_unbroken`,
  `all_eigenstates_isPartialPTSymmetric_boseHubbard_benchmark_unbroken`.

## Formalization Notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2012_14101

open Complex Matrix Finset Polynomial
open scoped Real ComplexConjugate Papers.arxiv_2012_14101

private local instance instFactZeroLtOne : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩

/-! ### 1. Homogeneous Degree-$m$ Subspace and Monomial Basis -/

section HomogeneousSubspace

/-- Unnormalized homogeneous monomial $f_k(\zeta_0, \zeta_1) = \zeta_0^{m-k} \zeta_1^k$ in the
two-variable Segal–Bargmann / Fock space `Complex.MultiBargmannFockSpace 1 2`. -/
def homogBasisElem (m : ℕ) (k : Fin (m + 1)) : Complex.MultiBargmannFockSpace 1 2 :=
  ((Real.sqrt (((m - (k : ℕ)).factorial * (k : ℕ).factorial : ℕ) : ℝ) : ℝ) : ℂ) •
    Complex.multiFockMonomial 1 2 ![m - (k : ℕ), (k : ℕ)]

/-- Definitional unfolding of `homogBasisElem`. -/
theorem homogBasisElem_def (m : ℕ) (k : Fin (m + 1)) :
    homogBasisElem m k =
      ((Real.sqrt (((m - (k : ℕ)).factorial * (k : ℕ).factorial : ℕ) : ℝ) : ℝ) : ℂ) •
        Complex.multiFockMonomial 1 2 ![m - (k : ℕ), (k : ℕ)] := by rfl

/-- Pointwise evaluation of `homogBasisElem m k` is the monomial
$(\zeta_0, \zeta_1) \mapsto \zeta_0^{m-k}\zeta_1^k$. -/
@[simp, grind =] theorem homogBasisElem_apply (m : ℕ) (k : Fin (m + 1)) (ζ : Fin 2 → ℂ) :
    homogBasisElem m k ζ = ζ 0 ^ (m - (k : ℕ)) * ζ 1 ^ (k : ℕ) := by
  rw [homogBasisElem_def, Complex.MultiBargmannFockSpace.smul_apply,
    Complex.multiFockMonomial_apply]
  have hpos : (0 : ℝ) < (((m - (k : ℕ)).factorial * (k : ℕ).factorial : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  have hfac :
      (∏ j : Fin 2, ((![m - (k : ℕ), (k : ℕ)] j).factorial : ℝ)) =
        (((m - (k : ℕ)).factorial * (k : ℕ).factorial : ℕ) : ℝ) := by
    simp [Fin.prod_univ_two]
  have hsqrt :
      Real.sqrt (((m - (k : ℕ)).factorial * (k : ℕ).factorial : ℕ) : ℝ) *
        Real.sqrt (1 / (((m - (k : ℕ)).factorial * (k : ℕ).factorial : ℕ) : ℝ)) = 1 := by
    rw [← Real.sqrt_mul hpos.le, mul_one_div_cancel hpos.ne', Real.sqrt_one]
  have hprod :
      (∏ j : Fin 2, ζ j ^ (![m - (k : ℕ), (k : ℕ)] j)) =
        ζ 0 ^ (m - (k : ℕ)) * ζ 1 ^ (k : ℕ) := by
    simp [Fin.prod_univ_two]
  rw [one_pow, hfac, hprod, ← mul_assoc, ← Complex.ofReal_mul, hsqrt, Complex.ofReal_one, one_mul]

/-- The homogeneous polynomial subspace of degree `m` in `Complex.MultiBargmannFockSpace 1 2`,
spanned by `homogBasisElem m`. -/
@[expose] def homogSubspace (m : ℕ) : Submodule ℂ (Complex.MultiBargmannFockSpace 1 2) :=
  Submodule.span ℂ (Set.range (homogBasisElem m))

/-- Definitional unfolding of `homogSubspace`. -/
theorem homogSubspace_def (m : ℕ) :
    homogSubspace m = Submodule.span ℂ (Set.range (homogBasisElem m)) := by rfl

/-- Linear independence of the homogeneous monomial family `homogBasisElem m` in
`Complex.MultiBargmannFockSpace 1 2`. -/
theorem linearIndependent_homogBasisElem (m : ℕ) : LinearIndependent ℂ (homogBasisElem m) := by
  have hmono : LinearIndependent ℂ
      (fun k : Fin (m + 1) ↦ Complex.multiFockMonomial 1 2 ![m - (k : ℕ), (k : ℕ)]) := by
    refine Complex.orthonormal_multiFockMonomial.linearIndependent.comp
      (fun k : Fin (m + 1) ↦ ![m - (k : ℕ), (k : ℕ)]) fun k₁ k₂ h ↦ ?_
    exact Fin.ext (by simpa using congrFun h 1)
  let c : Fin (m + 1) → ℂ := fun k ↦
    ((Real.sqrt (((m - (k : ℕ)).factorial * (k : ℕ).factorial : ℕ) : ℝ) : ℝ) : ℂ)
  have hc : ∀ k, c k ≠ 0 := fun k ↦ by
    have hpos : (0 : ℝ) < (((m - (k : ℕ)).factorial * (k : ℕ).factorial : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hpos)
  rw [Fintype.linearIndependent_iff] at hmono ⊢
  intro g hg k
  have hg' :
      ∑ j : Fin (m + 1),
        (g j * c j) • Complex.multiFockMonomial 1 2 ![m - (j : ℕ), (j : ℕ)] = 0 := by
    simpa [homogBasisElem_def, smul_smul, c] using hg
  exact (mul_eq_zero.mp (hmono (fun j ↦ g j * c j) hg' k)).resolve_right (hc k)

/-- Ordered monomial basis `(f_0, …, f_m)` of `homogSubspace m`. -/
def homogBasis (m : ℕ) : Module.Basis (Fin (m + 1)) ℂ (homogSubspace m) :=
  Module.Basis.span (linearIndependent_homogBasisElem m)

/-- Definitional unfolding of `homogBasis`. -/
theorem homogBasis_def (m : ℕ) :
    homogBasis m = Module.Basis.span (linearIndependent_homogBasisElem m) := by rfl

/-- Coercing `homogBasis m k` to `Complex.MultiBargmannFockSpace 1 2` yields `homogBasisElem m k`.
-/
@[simp, grind =] theorem coe_homogBasis_apply (m : ℕ) (k : Fin (m + 1)) :
    (homogBasis m k : Complex.MultiBargmannFockSpace 1 2) = homogBasisElem m k := by
  exact congrArg Subtype.val (Module.Basis.span_apply (linearIndependent_homogBasisElem m) k)

/-- `homogSubspace m` is finite-dimensional over `ℂ`. -/
scoped instance instFiniteDimensionalHomogSubspace (m : ℕ) :
    FiniteDimensional ℂ (homogSubspace m) :=
  Module.Finite.of_basis (homogBasis m)

/-- The homogeneous degree-`m` Fock subspace has dimension `m + 1`. -/
theorem finrank_homogSubspace (m : ℕ) : Module.finrank ℂ (homogSubspace m) = m + 1 := by
  rw [Module.finrank_eq_card_basis (homogBasis m), Fintype.card_fin]

private lemma coe_sum_fock {ι : Type*} (s : Finset ι)
    (f : ι → Complex.MultiBargmannFockSpace 1 2) (ζ : Fin 2 → ℂ) :
    ((∑ i ∈ s, f i : Complex.MultiBargmannFockSpace 1 2) : (Fin 2 → ℂ) → ℂ) ζ =
      ∑ i ∈ s, f i ζ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Complex.MultiBargmannFockSpace.add_apply, ih, Finset.sum_insert ha]

/-- Expansion of an element `ψ : homogSubspace m` in the homogeneous monomial basis inside
`Complex.MultiBargmannFockSpace 1 2`. -/
theorem coe_homogSubspace_eq_sum (m : ℕ) (ψ : homogSubspace m) :
    (ψ : Complex.MultiBargmannFockSpace 1 2) =
      ∑ k : Fin (m + 1), (homogBasis m).equivFun ψ k • homogBasisElem m k := by
  have hrepr : ψ = ∑ k : Fin (m + 1), (homogBasis m).equivFun ψ k • homogBasis m k := by
    simp [Module.Basis.equivFun_apply]
  conv_lhs => rw [hrepr]
  simp only [Submodule.coe_sum, SetLike.val_smul, coe_homogBasis_apply]

end HomogeneousSubspace

/-! ### 2. Tridiagonal Matrix Representation and Restricted Bose–Hubbard Endomorphism -/

section TridiagonalMatrixRep

/-- Diagonal weight $\beta_\mu = \mu + \alpha \mu^2$ of the two-mode Bose–Hubbard Hamiltonian. -/
def bhBeta (α : ℝ) (μ : ℤ) : ℂ := (μ : ℂ) + (α : ℂ) * (μ : ℂ) ^ 2

/-- Definitional unfolding of `bhBeta`. -/
theorem bhBeta_def (α : ℝ) (μ : ℤ) : bhBeta α μ = (μ : ℂ) + (α : ℂ) * (μ : ℂ) ^ 2 := by rfl

/-- Diagonal sequence $b_k = \beta_{m - 2k}$ of the degree-$m$ Bose–Hubbard tridiagonal matrix. -/
def bhDiag (α : ℝ) (m k : ℕ) : ℂ := bhBeta α ((m : ℤ) - 2 * (k : ℤ))

/-- Definitional unfolding of `bhDiag`. -/
theorem bhDiag_def (α : ℝ) (m k : ℕ) :
    bhDiag α m k = bhBeta α ((m : ℤ) - 2 * (k : ℤ)) := by rfl

/-- Subdiagonal sequence $c_k = i(m - k)\gamma$ of the degree-$m$ Bose–Hubbard tridiagonal matrix.
-/
def bhSub (γ : ℝ) (m k : ℕ) : ℂ := Complex.I * ((m : ℂ) - (k : ℂ)) * (γ : ℂ)

/-- Definitional unfolding of `bhSub`. -/
theorem bhSub_def (γ : ℝ) (m k : ℕ) :
    bhSub γ m k = Complex.I * ((m : ℂ) - (k : ℂ)) * (γ : ℂ) := by rfl

/-- Superdiagonal sequence $d_k = i(k + 1)\gamma$ of the degree-$m$ Bose–Hubbard tridiagonal
matrix. -/
def bhSup (γ : ℝ) (k : ℕ) : ℂ := Complex.I * ((k : ℂ) + 1) * (γ : ℂ)

/-- Definitional unfolding of `bhSup`. -/
theorem bhSup_def (γ : ℝ) (k : ℕ) : bhSup γ k = Complex.I * ((k : ℂ) + 1) * (γ : ℂ) := by rfl

/-- Every superdiagonal entry `bhSup γ k` is nonzero whenever `γ ≠ 0`. -/
theorem bhSup_ne_zero {γ : ℝ} (hγ : γ ≠ 0) (k : ℕ) : bhSup γ k ≠ 0 := by
  rw [bhSup_def]
  exact mul_ne_zero (mul_ne_zero Complex.I_ne_zero (Nat.cast_add_one_ne_zero k))
    (Complex.ofReal_ne_zero.mpr hγ)

/-- The $(m + 1) \times (m + 1)$ tridiagonal matrix representation of the two-mode Bose–Hubbard
Hamiltonian on the homogeneous degree-$m$ Fock subspace. -/
def boseHubbardMatrix (γ α : ℝ) (m : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
  Matrix.tridiagonalMatrix (bhSub γ m) (bhDiag α m) (bhSup γ) (m + 1)

/-- Definitional unfolding of `boseHubbardMatrix`. -/
theorem boseHubbardMatrix_def (γ α : ℝ) (m : ℕ) :
    boseHubbardMatrix γ α m =
      Matrix.tridiagonalMatrix (bhSub γ m) (bhDiag α m) (bhSup γ) (m + 1) := by rfl

/-- Entrywise formula for `boseHubbardMatrix`. -/
@[simp, grind =] theorem boseHubbardMatrix_apply (γ α : ℝ) (m : ℕ) (i j : Fin (m + 1)) :
    boseHubbardMatrix γ α m i j =
      if (i : ℕ) = (j : ℕ) then bhDiag α m i
      else if (i : ℕ) + 1 = (j : ℕ) then bhSup γ i
      else if (i : ℕ) = (j : ℕ) + 1 then bhSub γ m j
      else 0 := by
  rw [boseHubbardMatrix_def, Matrix.tridiagonalMatrix_apply]

/-- Restricted Bose–Hubbard endomorphism on `homogSubspace m`, defined on `homogBasis m` by the
tridiagonal action of `boseHubbardOp γ α`. -/
def boseHubbardHomogEnd (γ α : ℝ) (m : ℕ) : Module.End ℂ (homogSubspace m) :=
  (homogBasis m).constr ℂ fun k ↦
    (if hk0 : 0 < (k : ℕ) then
        bhSup γ ((k : ℕ) - 1) • homogBasis m ⟨(k : ℕ) - 1, by omega⟩
      else 0) +
    bhDiag α m k • homogBasis m k +
    (if hk1 : (k : ℕ) + 1 < m + 1 then
        bhSub γ m k • homogBasis m ⟨(k : ℕ) + 1, hk1⟩
      else 0)

/-- Definitional unfolding of `boseHubbardHomogEnd`. -/
theorem boseHubbardHomogEnd_def (γ α : ℝ) (m : ℕ) :
    boseHubbardHomogEnd γ α m =
      (homogBasis m).constr ℂ fun k ↦
        (if hk0 : 0 < (k : ℕ) then
            bhSup γ ((k : ℕ) - 1) • homogBasis m ⟨(k : ℕ) - 1, by omega⟩
          else 0) +
        bhDiag α m k • homogBasis m k +
        (if hk1 : (k : ℕ) + 1 < m + 1 then
            bhSub γ m k • homogBasis m ⟨(k : ℕ) + 1, hk1⟩
          else 0) := by rfl

/-- Action of `boseHubbardHomogEnd γ α m` on a basis vector `homogBasis m k`. -/
theorem boseHubbardHomogEnd_homogBasis (γ α : ℝ) (m : ℕ) (k : Fin (m + 1)) :
    boseHubbardHomogEnd γ α m (homogBasis m k) =
      (if hk0 : 0 < (k : ℕ) then
          bhSup γ ((k : ℕ) - 1) • homogBasis m ⟨(k : ℕ) - 1, by omega⟩
        else 0) +
      bhDiag α m k • homogBasis m k +
      (if hk1 : (k : ℕ) + 1 < m + 1 then
          bhSub γ m k • homogBasis m ⟨(k : ℕ) + 1, hk1⟩
        else 0) := by
  rw [boseHubbardHomogEnd_def, Module.Basis.constr_basis]

private lemma partialDeriv_monomial_zero (a b : ℕ) (ζ : Fin 2 → ℂ) :
    TauCeti.partialDeriv 0 (fun u : Fin 2 → ℂ ↦ u 0 ^ a * u 1 ^ b) ζ =
      (a : ℂ) * ζ 0 ^ (a - 1) * ζ 1 ^ b := by
  have hf : Differentiable ℂ (fun u : Fin 2 → ℂ ↦ u 0 ^ a * u 1 ^ b) :=
    ((differentiable_apply (0 : Fin 2)).pow a).mul ((differentiable_apply (1 : Fin 2)).pow b)
  rw [TauCeti.partialDeriv_eq_deriv_update (hf ζ) 0]
  have hfun : (fun s : ℂ ↦ Function.update ζ 0 s 0 ^ a * Function.update ζ 0 s 1 ^ b) =
      fun s : ℂ ↦ s ^ a * ζ 1 ^ b := funext fun s ↦ by simp
  rw [hfun, ((hasDerivAt_pow a (ζ 0)).mul_const (ζ 1 ^ b)).deriv]

private lemma partialDeriv_monomial_one (a b : ℕ) (ζ : Fin 2 → ℂ) :
    TauCeti.partialDeriv 1 (fun u : Fin 2 → ℂ ↦ u 0 ^ a * u 1 ^ b) ζ =
      ζ 0 ^ a * ((b : ℂ) * ζ 1 ^ (b - 1)) := by
  have hf : Differentiable ℂ (fun u : Fin 2 → ℂ ↦ u 0 ^ a * u 1 ^ b) :=
    ((differentiable_apply (0 : Fin 2)).pow a).mul ((differentiable_apply (1 : Fin 2)).pow b)
  rw [TauCeti.partialDeriv_eq_deriv_update (hf ζ) 1]
  have hfun : (fun s : ℂ ↦ Function.update ζ 1 s 0 ^ a * Function.update ζ 1 s 1 ^ b) =
      fun s : ℂ ↦ ζ 0 ^ a * s ^ b := funext fun s ↦ by simp
  rw [hfun, ((hasDerivAt_pow b (ζ 1)).const_mul (ζ 0 ^ a)).deriv]

private lemma modeDiffOp_monomial (a b : ℕ) :
    modeDiffOp (fun u : Fin 2 → ℂ ↦ u 0 ^ a * u 1 ^ b) =
      ((a : ℂ) - (b : ℂ)) • fun u : Fin 2 → ℂ ↦ u 0 ^ a * u 1 ^ b := by
  ext ζ
  rw [modeDiffOp_apply, numberOp_apply, numberOp_apply,
    partialDeriv_monomial_zero, partialDeriv_monomial_one, Pi.smul_apply, smul_eq_mul]
  have h0 : ζ 0 * ((a : ℂ) * ζ 0 ^ (a - 1) * ζ 1 ^ b) = (a : ℂ) * (ζ 0 ^ a * ζ 1 ^ b) := by
    cases a with
    | zero => simp
    | succ a' => simp [pow_succ]; ring
  have h1 : ζ 1 * (ζ 0 ^ a * ((b : ℂ) * ζ 1 ^ (b - 1))) = (b : ℂ) * (ζ 0 ^ a * ζ 1 ^ b) := by
    cases b with
    | zero => simp
    | succ b' => simp [pow_succ]; ring
  rw [h0, h1]; ring

private lemma boseHubbardOp_homogBasisElem (γ α : ℝ) (m : ℕ) (k : Fin (m + 1)) :
    boseHubbardOp γ α (homogBasisElem m k) =
      ((boseHubbardHomogEnd γ α m (homogBasis m k) : Complex.MultiBargmannFockSpace 1 2) :
        (Fin 2 → ℂ) → ℂ) := by
  have hfun : (homogBasisElem m k : (Fin 2 → ℂ) → ℂ) =
      fun ζ : Fin 2 → ℂ ↦ ζ 0 ^ (m - (k : ℕ)) * ζ 1 ^ (k : ℕ) :=
    funext (homogBasisElem_apply m k)
  ext ζ
  rw [boseHubbardOp_apply, hfun, modeDiffOp_monomial, modeDiffOp_smul, modeDiffOp_monomial]
  have hkm : (k : ℕ) ≤ m := Nat.le_of_lt_succ k.isLt
  have hdiff : (((m - (k : ℕ) : ℕ) : ℂ) - ((k : ℕ) : ℂ)) =
      (((m : ℤ) - 2 * ((k : ℕ) : ℤ) : ℤ) : ℂ) := by
    rw [Nat.cast_sub hkm]; push_cast; ring
  have hhop0 :
      creationOp 0 (annihilationOp 1 (fun u : Fin 2 → ℂ ↦ u 0 ^ (m - (k : ℕ)) * u 1 ^ (k : ℕ))) ζ =
        if hk0 : 0 < (k : ℕ) then
          (((k : ℕ) - 1 : ℕ) + 1 : ℂ) * homogBasisElem m ⟨(k : ℕ) - 1, by omega⟩ ζ
        else 0 := by
    rw [creationOp_apply, annihilationOp_apply, partialDeriv_monomial_one]
    split_ifs with hk0
    · rw [homogBasisElem_apply]
      have hpow : m - ((k : ℕ) - 1) = (m - (k : ℕ)) + 1 := by omega
      have hkc : (((k : ℕ) - 1 : ℕ) + 1 : ℂ) = ((k : ℕ) : ℂ) := by
        exact_mod_cast Nat.sub_add_cancel hk0
      rw [hpow, hkc, pow_succ]; ring
    · have hk_zero : (k : ℕ) = 0 := by omega
      simp [hk_zero]
  have hhop1 :
      creationOp 1 (annihilationOp 0 (fun u : Fin 2 → ℂ ↦ u 0 ^ (m - (k : ℕ)) * u 1 ^ (k : ℕ))) ζ =
        if hk1 : (k : ℕ) + 1 < m + 1 then
          ((m : ℂ) - ((k : ℕ) : ℂ)) * homogBasisElem m ⟨(k : ℕ) + 1, hk1⟩ ζ
        else 0 := by
    rw [creationOp_apply, annihilationOp_apply, partialDeriv_monomial_zero]
    split_ifs with hk1
    · rw [homogBasisElem_apply]
      have hpow : m - (k : ℕ) - 1 = m - ((k : ℕ) + 1) := by omega
      rw [hpow, Nat.cast_sub hkm, pow_succ]; ring
    · have hmk : m - (k : ℕ) = 0 := by omega
      simp [hmk]
  rw [hhop0, hhop1, boseHubbardHomogEnd_homogBasis]
  simp only [Submodule.coe_add, Complex.MultiBargmannFockSpace.add_apply,
    Complex.MultiBargmannFockSpace.smul_apply, Submodule.coe_smul, coe_homogBasis_apply,
    Pi.smul_apply, smul_eq_mul, hdiff]
  split_ifs with hk0 hk1 <;>
    simp [bhDiag_def, bhBeta_def, bhSub_def, bhSup_def] <;> ring

private lemma boseHubbardOp_zero (γ α : ℝ) : boseHubbardOp γ α 0 = 0 := by
  simpa using boseHubbardOp_smul γ α 0 (0 : (Fin 2 → ℂ) → ℂ)

private lemma boseHubbardOp_sum {ι : Type*} (γ α : ℝ) (s : Finset ι)
    (f : ι → Complex.MultiBargmannFockSpace 1 2) :
    boseHubbardOp γ α ((∑ i ∈ s, f i : Complex.MultiBargmannFockSpace 1 2) : (Fin 2 → ℂ) → ℂ) =
      ∑ i ∈ s, boseHubbardOp γ α (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : ((0 : Complex.MultiBargmannFockSpace 1 2) : (Fin 2 → ℂ) → ℂ) = 0 :=
      funext fun ζ ↦ by simp
    rw [Finset.sum_empty, Finset.sum_empty, h0, boseHubbardOp_zero]
  | insert a s ha ih =>
    have hcoe :
        ((∑ i ∈ insert a s, f i : Complex.MultiBargmannFockSpace 1 2) : (Fin 2 → ℂ) → ℂ) =
          (f a : (Fin 2 → ℂ) → ℂ) +
            ((∑ i ∈ s, f i : Complex.MultiBargmannFockSpace 1 2) : (Fin 2 → ℂ) → ℂ) := by
      ext ζ
      rw [Finset.sum_insert ha, Complex.MultiBargmannFockSpace.add_apply, Pi.add_apply]
    rw [hcoe, boseHubbardOp_add γ α (f a).differentiable
      (∑ i ∈ s, f i : Complex.MultiBargmannFockSpace 1 2).differentiable, ih, Finset.sum_insert ha]

/-- `boseHubbardHomogEnd γ α m` agrees pointwise with `boseHubbardOp γ α` on every vector in
`homogSubspace m`. -/
theorem coe_boseHubbardHomogEnd (γ α : ℝ) (m : ℕ) (ψ : homogSubspace m) :
    ((boseHubbardHomogEnd γ α m ψ : Complex.MultiBargmannFockSpace 1 2) : (Fin 2 → ℂ) → ℂ) =
      boseHubbardOp γ α (ψ : Complex.MultiBargmannFockSpace 1 2) := by
  have hrepr : ψ = ∑ k : Fin (m + 1), (homogBasis m).equivFun ψ k • homogBasis m k := by
    simp [Module.Basis.equivFun_apply]
  conv_lhs => rw [hrepr, map_sum]
  conv_rhs => rw [coe_homogSubspace_eq_sum]
  rw [boseHubbardOp_sum]
  ext ζ
  simp only [Submodule.coe_sum, coe_sum_fock, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, Submodule.coe_smul, Complex.MultiBargmannFockSpace.smul_apply]
  have hcoe :
      (((homogBasis m).equivFun ψ k • homogBasisElem m k : Complex.MultiBargmannFockSpace 1 2) :
        (Fin 2 → ℂ) → ℂ) =
        (homogBasis m).equivFun ψ k • (homogBasisElem m k : (Fin 2 → ℂ) → ℂ) :=
    funext fun u ↦ Complex.MultiBargmannFockSpace.smul_apply _ _ u
  rw [hcoe, boseHubbardOp_smul, Pi.smul_apply, smul_eq_mul, boseHubbardOp_homogBasisElem]

/-- In the homogeneous monomial basis `homogBasis m`, the matrix of `boseHubbardHomogEnd γ α m`
equals `boseHubbardMatrix γ α m`. -/
theorem toMatrix_boseHubbardHomogEnd (γ α : ℝ) (m : ℕ) :
    LinearMap.toMatrix (homogBasis m) (homogBasis m) (boseHubbardHomogEnd γ α m) =
      boseHubbardMatrix γ α m := by
  ext i j
  rw [LinearMap.toMatrix_apply, boseHubbardHomogEnd_homogBasis, boseHubbardMatrix_apply,
    map_add, map_add, map_smul, Finsupp.add_apply, Finsupp.add_apply, Finsupp.smul_apply,
    Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul]
  have h0 :
      (homogBasis m).repr
          (if hk0 : 0 < (j : ℕ) then
              bhSup γ ((j : ℕ) - 1) • homogBasis m ⟨(j : ℕ) - 1, by omega⟩
            else 0) i =
        if (i : ℕ) + 1 = (j : ℕ) then bhSup γ i else 0 := by
    split_ifs with hk0 hij hij
    · rw [map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_apply]
      have hidx : (⟨(j : ℕ) - 1, by omega⟩ : Fin (m + 1)) = i := Fin.ext (by simp; omega)
      have hsub : (j : ℕ) - 1 = (i : ℕ) := by omega
      rw [hidx]; simp [hsub]
    · rw [map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_apply]
      have hne : (⟨(j : ℕ) - 1, by omega⟩ : Fin (m + 1)) ≠ i := fun h ↦
        hij (by have := congrArg Fin.val h; simp at this; omega)
      simp [hne]
    · omega
    · simp
  have h1 :
      (homogBasis m).repr
          (if hk1 : (j : ℕ) + 1 < m + 1 then
              bhSub γ m j • homogBasis m ⟨(j : ℕ) + 1, hk1⟩
            else 0) i =
        if (i : ℕ) = (j : ℕ) + 1 then bhSub γ m j else 0 := by
    split_ifs with hk1 hij hij
    · rw [map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_apply]
      have hidx : (⟨(j : ℕ) + 1, hk1⟩ : Fin (m + 1)) = i := Fin.ext (by simp [hij])
      rw [hidx]; simp
    · rw [map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_apply]
      have hne : (⟨(j : ℕ) + 1, hk1⟩ : Fin (m + 1)) ≠ i := fun h ↦
        hij (by have := congrArg Fin.val h; simp at this; omega)
      simp [hne]
    · have := i.isLt; omega
    · simp
  rw [h0, h1]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    have hval : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext h)
    simp only [hval, hji, ↓reduceIte, mul_zero, add_zero]
    split_ifs <;> first | (exfalso; omega) | ring

end TridiagonalMatrixRep

/-! ### 3. Spectral Characterization via Three-Term Recursion -/

section SpectralTheory

/-- Three-term recursion polynomial sequence $P_k(\lambda)$ associated with the degree-$m$
Bose–Hubbard tridiagonal matrix. -/
def boseHubbardRecPoly (γ α : ℝ) (m : ℕ) : ℕ → ℂ[X] :=
  tridiagRecPoly (bhDiag α m) (bhSub γ m) (bhSup γ)

/-- Definitional unfolding of `boseHubbardRecPoly`. -/
theorem boseHubbardRecPoly_def (γ α : ℝ) (m : ℕ) (k : ℕ) :
    boseHubbardRecPoly γ α m k = tridiagRecPoly (bhDiag α m) (bhSub γ m) (bhSup γ) k := by rfl

/-- Candidate eigenstate $\psi_\mu = \sum_{k=0}^m P_k(\mu) f_k$ of the degree-$m$ Bose–Hubbard
endomorphism in `homogSubspace m`. -/
def boseHubbardEigenstate (γ α : ℝ) (m : ℕ) (μ : ℂ) : homogSubspace m :=
  (homogBasis m).equivFun.symm
    (tridiagEigenvector (bhDiag α m) (bhSub γ m) (bhSup γ) (m + 1) μ)

/-- Definitional unfolding of `boseHubbardEigenstate`. -/
theorem boseHubbardEigenstate_def (γ α : ℝ) (m : ℕ) (μ : ℂ) :
    boseHubbardEigenstate γ α m μ =
      (homogBasis m).equivFun.symm
        (tridiagEigenvector (bhDiag α m) (bhSub γ m) (bhSup γ) (m + 1) μ) := by rfl

/-- Basis coordinate vector of `boseHubbardEigenstate γ α m μ`. -/
@[grind =] theorem equivFun_boseHubbardEigenstate (γ α : ℝ) (m : ℕ) (μ : ℂ) :
    (homogBasis m).equivFun (boseHubbardEigenstate γ α m μ) =
      tridiagEigenvector (bhDiag α m) (bhSub γ m) (bhSup γ) (m + 1) μ := by
  rw [boseHubbardEigenstate_def, LinearEquiv.apply_symm_apply]

/-- Coordinate of `boseHubbardEigenstate γ α m μ` in `homogBasis m`. -/
@[simp, grind =] theorem repr_boseHubbardEigenstate_apply (γ α : ℝ) (m : ℕ) (μ : ℂ)
    (k : Fin (m + 1)) :
    (homogBasis m).repr (boseHubbardEigenstate γ α m μ) k =
      (boseHubbardRecPoly γ α m k).eval μ := by
  have h := congrFun (equivFun_boseHubbardEigenstate γ α m μ) k
  simpa [Module.Basis.equivFun_apply, tridiagEigenvector_apply, boseHubbardRecPoly_def] using h

/-- Explicit expansion of `boseHubbardEigenstate γ α m μ` in `Complex.MultiBargmannFockSpace 1 2`.
-/
theorem coe_boseHubbardEigenstate (γ α : ℝ) (m : ℕ) (μ : ℂ) :
    (boseHubbardEigenstate γ α m μ : Complex.MultiBargmannFockSpace 1 2) =
      ∑ k : Fin (m + 1), (boseHubbardRecPoly γ α m k).eval μ • homogBasisElem m k := by
  rw [coe_homogSubspace_eq_sum, equivFun_boseHubbardEigenstate]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [tridiagEigenvector_apply, boseHubbardRecPoly_def]

/-- Pointwise evaluation of `boseHubbardEigenstate γ α m μ` as a homogeneous polynomial in
`ζ 0, ζ 1`. -/
theorem coe_boseHubbardEigenstate_apply (γ α : ℝ) (m : ℕ) (μ : ℂ) (ζ : Fin 2 → ℂ) :
    ((boseHubbardEigenstate γ α m μ : Complex.MultiBargmannFockSpace 1 2) : (Fin 2 → ℂ) → ℂ) ζ =
      ∑ k : Fin (m + 1),
        (boseHubbardRecPoly γ α m k).eval μ * (ζ 0 ^ (m - (k : ℕ)) * ζ 1 ^ (k : ℕ)) := by
  rw [coe_boseHubbardEigenstate, coe_sum_fock]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Complex.MultiBargmannFockSpace.smul_apply, homogBasisElem_apply]

/-- `boseHubbardEigenstate γ α m μ` is always nonzero (its leading `k = 0` coefficient is `1`). -/
theorem boseHubbardEigenstate_ne_zero (γ α : ℝ) (m : ℕ) (μ : ℂ) :
    boseHubbardEigenstate γ α m μ ≠ 0 := by
  intro h0
  have hev : (homogBasis m).equivFun (boseHubbardEigenstate γ α m μ) = 0 := by rw [h0, map_zero]
  rw [equivFun_boseHubbardEigenstate] at hev
  exact tridiagEigenvector_ne_zero (Nat.succ_pos m) μ hev

/-- Intertwining of `boseHubbardHomogEnd γ α m` with `Matrix.toLin' (boseHubbardMatrix γ α m)`
via `(homogBasis m).equivFun`. -/
theorem equivFun_boseHubbardHomogEnd (γ α : ℝ) (m : ℕ) (ψ : homogSubspace m) :
    (homogBasis m).equivFun (boseHubbardHomogEnd γ α m ψ) =
      Matrix.toLin' (boseHubbardMatrix γ α m) ((homogBasis m).equivFun ψ) := by
  rw [Matrix.toLin'_apply, ← toMatrix_boseHubbardHomogEnd, Module.Basis.equivFun_apply,
    Module.Basis.equivFun_apply]
  exact (LinearMap.toMatrix_mulVec_repr (homogBasis m) (homogBasis m)
    (boseHubbardHomogEnd γ α m) ψ).symm

/-- Eigenvector equivalence between `boseHubbardHomogEnd γ α m` and
`Matrix.toLin' (boseHubbardMatrix γ α m)`. -/
theorem hasEigenvector_boseHubbardHomogEnd_iff_matrix (γ α : ℝ) (m : ℕ) (μ : ℂ)
    (ψ : homogSubspace m) :
    Module.End.HasEigenvector (boseHubbardHomogEnd γ α m) μ ψ ↔
      Module.End.HasEigenvector (Matrix.toLin' (boseHubbardMatrix γ α m)) μ
        ((homogBasis m).equivFun ψ) := by
  rw [Module.End.hasEigenvector_iff, Module.End.hasEigenvector_iff,
    Module.End.mem_eigenspace_iff, Module.End.mem_eigenspace_iff]
  constructor
  · rintro ⟨hψ, hne⟩
    refine ⟨?_, fun h0 ↦ hne ((homogBasis m).equivFun.injective (by rwa [map_zero]))⟩
    rw [← equivFun_boseHubbardHomogEnd, hψ, map_smul]
  · rintro ⟨hψ, hne⟩
    refine ⟨(homogBasis m).equivFun.injective ?_, fun h0 ↦ hne (by rw [h0, map_zero])⟩
    rw [equivFun_boseHubbardHomogEnd, hψ, map_smul]

/-- Eigenvalue equivalence between `boseHubbardHomogEnd γ α m` and
`boseHubbardRecPoly γ α m (m + 1)` when `γ ≠ 0`. -/
theorem hasEigenvalue_boseHubbardHomogEnd_iff {γ : ℝ} (hγ : γ ≠ 0) (α : ℝ) (m : ℕ) (μ : ℂ) :
    Module.End.HasEigenvalue (boseHubbardHomogEnd γ α m) μ ↔
      (boseHubbardRecPoly γ α m (m + 1)).IsRoot μ := by
  rw [boseHubbardRecPoly_def,
    ← hasEigenvalue_tridiagonalMatrix_iff_isRoot (b := bhDiag α m) (c := bhSub γ m)
      (bhSup_ne_zero hγ),
    ← boseHubbardMatrix_def]
  constructor
  · intro h
    rcases h.exists_hasEigenvector with ⟨ψ, hψ⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector
      ((hasEigenvector_boseHubbardHomogEnd_iff_matrix γ α m μ ψ).mp hψ)
  · intro h
    rcases h.exists_hasEigenvector with ⟨v, hv⟩
    have hv' : Module.End.HasEigenvector (boseHubbardHomogEnd γ α m) μ
        ((homogBasis m).equivFun.symm v) := by
      rw [hasEigenvector_boseHubbardHomogEnd_iff_matrix, LinearEquiv.apply_symm_apply]
      exact hv
    exact Module.End.hasEigenvalue_of_hasEigenvector hv'

/-- Eigenvalue equivalence between `boseHubbardHomogEnd γ α m` and the characteristic polynomial of
`boseHubbardMatrix γ α m` when `γ ≠ 0`. -/
theorem hasEigenvalue_boseHubbardHomogEnd_iff_isRoot_charpoly {γ : ℝ} (hγ : γ ≠ 0) (α : ℝ)
    (m : ℕ) (μ : ℂ) :
    Module.End.HasEigenvalue (boseHubbardHomogEnd γ α m) μ ↔
      (boseHubbardMatrix γ α m).charpoly.IsRoot μ := by
  rw [hasEigenvalue_boseHubbardHomogEnd_iff hγ, boseHubbardRecPoly_def, boseHubbardMatrix_def,
    isRoot_tridiagRecPoly_iff_isRoot_charpoly (bhSup_ne_zero hγ)]

/-- Eigenvector characterization for `boseHubbardEigenstate γ α m μ` when `γ ≠ 0`. -/
theorem hasEigenvector_boseHubbardEigenstate_iff {γ : ℝ} (hγ : γ ≠ 0) (α : ℝ) (m : ℕ) (μ : ℂ) :
    Module.End.HasEigenvector (boseHubbardHomogEnd γ α m) μ (boseHubbardEigenstate γ α m μ) ↔
      (boseHubbardRecPoly γ α m (m + 1)).IsRoot μ := by
  rw [hasEigenvector_boseHubbardHomogEnd_iff_matrix, equivFun_boseHubbardEigenstate,
    boseHubbardMatrix_def, boseHubbardRecPoly_def]
  exact hasEigenvector_tridiagEigenvector_iff_isRoot (Nat.succ_pos m) (bhSup_ne_zero hγ)

/-- Every eigenspace of `boseHubbardHomogEnd γ α m` at a root `μ` of
`boseHubbardRecPoly γ α m (m + 1)` is spanned by `boseHubbardEigenstate γ α m μ` when `γ ≠ 0`. -/
theorem eigenspace_boseHubbardHomogEnd_eq_span {γ : ℝ} (hγ : γ ≠ 0) (α : ℝ) (m : ℕ) {μ : ℂ}
    (hμ : (boseHubbardRecPoly γ α m (m + 1)).IsRoot μ) :
    Module.End.eigenspace (boseHubbardHomogEnd γ α m) μ =
      Submodule.span ℂ {boseHubbardEigenstate γ α m μ} := by
  refine le_antisymm ?_ ?_
  · intro ψ hψ
    have hv : (homogBasis m).equivFun ψ ∈
        Module.End.eigenspace (Matrix.toLin' (boseHubbardMatrix γ α m)) μ := by
      rw [Module.End.mem_eigenspace_iff] at hψ ⊢
      rw [← equivFun_boseHubbardHomogEnd, hψ, map_smul]
    rw [boseHubbardMatrix_def,
      eigenspace_tridiagonalMatrix_eq_span (Nat.succ_pos m) (fun i _ ↦ bhSup_ne_zero hγ i)
        (by rwa [← boseHubbardRecPoly_def]),
      Submodule.mem_span_singleton] at hv
    rcases hv with ⟨c, hc⟩
    rw [Submodule.mem_span_singleton]
    refine ⟨c, (homogBasis m).equivFun.injective ?_⟩
    rw [map_smul, equivFun_boseHubbardEigenstate, hc]
  · rw [Submodule.span_singleton_le_iff_mem]
    exact ((hasEigenvector_boseHubbardEigenstate_iff hγ α m μ).mpr hμ).1

end SpectralTheory

/-! ### 4. Real Eigenvalues and Partial $\mathcal{PT}$ Symmetry (Even and Odd Degree) -/

section RealEigenstatesAndPartialPT

/-- Real coefficient sequence $a_k(\lambda_0) \in \mathbb{R}$ satisfying
$P_k(\lambda_0) = i^k a_k(\lambda_0)$ for real $\lambda_0$, with $a_0(\lambda_0) = 1$. -/
def boseHubbardRealCoeff (γ α : ℝ) (m : ℕ) (lam₀ : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => -(((0 : ℝ) + 1) * γ)⁻¹ * (lam₀ - ((m : ℝ) + α * (m : ℝ) ^ 2))
  | k + 2 =>
    -((((k + 1 : ℕ) : ℝ) + 1) * γ)⁻¹ *
      ((lam₀ - ((((m : ℤ) - 2 * ((k + 1 : ℕ) : ℤ) : ℤ) : ℝ) +
          α * ((((m : ℤ) - 2 * ((k + 1 : ℕ) : ℤ) : ℤ) : ℝ) ^ 2))) *
        boseHubbardRealCoeff γ α m lam₀ (k + 1) -
        ((m : ℝ) - (k : ℝ)) * γ * boseHubbardRealCoeff γ α m lam₀ k)

/-- Definitional pattern equation for `boseHubbardRealCoeff`. -/
theorem boseHubbardRealCoeff_def (γ α : ℝ) (m : ℕ) (lam₀ : ℝ) (k : ℕ) :
    boseHubbardRealCoeff γ α m lam₀ k =
      match k with
      | 0 => 1
      | 1 => -(((0 : ℝ) + 1) * γ)⁻¹ * (lam₀ - ((m : ℝ) + α * (m : ℝ) ^ 2))
      | n + 2 =>
        -((((n + 1 : ℕ) : ℝ) + 1) * γ)⁻¹ *
          ((lam₀ - ((((m : ℤ) - 2 * ((n + 1 : ℕ) : ℤ) : ℤ) : ℝ) +
              α * ((((m : ℤ) - 2 * ((n + 1 : ℕ) : ℤ) : ℤ) : ℝ) ^ 2))) *
            boseHubbardRealCoeff γ α m lam₀ (n + 1) -
            ((m : ℝ) - (n : ℝ)) * γ * boseHubbardRealCoeff γ α m lam₀ n) := by
  cases k with
  | zero => rfl
  | succ n => cases n <;> rfl

/-- The initial coefficient `boseHubbardRealCoeff γ α m lam₀ 0` equals `1`. -/
@[simp, grind =] theorem boseHubbardRealCoeff_zero (γ α : ℝ) (m : ℕ) (lam₀ : ℝ) :
    boseHubbardRealCoeff γ α m lam₀ 0 = 1 := by rfl

/-- Step-1 formula for `boseHubbardRealCoeff`. -/
theorem boseHubbardRealCoeff_one (γ α : ℝ) (m : ℕ) (lam₀ : ℝ) :
    boseHubbardRealCoeff γ α m lam₀ 1 =
      -(((0 : ℝ) + 1) * γ)⁻¹ * (lam₀ - ((m : ℝ) + α * (m : ℝ) ^ 2)) := by rfl

/-- Two-step recurrence formula for `boseHubbardRealCoeff`. -/
theorem boseHubbardRealCoeff_add_two (γ α : ℝ) (m : ℕ) (lam₀ : ℝ) (k : ℕ) :
    boseHubbardRealCoeff γ α m lam₀ (k + 2) =
      -((((k + 1 : ℕ) : ℝ) + 1) * γ)⁻¹ *
        ((lam₀ - ((((m : ℤ) - 2 * ((k + 1 : ℕ) : ℤ) : ℤ) : ℝ) +
            α * ((((m : ℤ) - 2 * ((k + 1 : ℕ) : ℤ) : ℤ) : ℝ) ^ 2))) *
          boseHubbardRealCoeff γ α m lam₀ (k + 1) -
          ((m : ℝ) - (k : ℝ)) * γ * boseHubbardRealCoeff γ α m lam₀ k) := by rfl

private lemma bhSup_inv_eq (γ : ℝ) (k : ℕ) :
    (bhSup γ k)⁻¹ = Complex.I * ((-((((k : ℝ) + 1) * γ)⁻¹) : ℝ) : ℂ) := by
  rw [bhSup_def, mul_assoc, ← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add,
    ← Complex.ofReal_mul, mul_inv, Complex.inv_I, ← Complex.ofReal_inv]
  push_cast; ring

/-- At any real argument `lam₀ : ℝ`, `boseHubbardRecPoly γ α m k` evaluates to
`I ^ k * boseHubbardRealCoeff γ α m lam₀ k`. -/
theorem eval_boseHubbardRecPoly_ofReal (γ α : ℝ) (m : ℕ) (lam₀ : ℝ) (k : ℕ) :
    (boseHubbardRecPoly γ α m k).eval (lam₀ : ℂ) =
      Complex.I ^ k * (boseHubbardRealCoeff γ α m lam₀ k : ℂ) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero =>
      rw [boseHubbardRecPoly_def, eval_tridiagRecPoly_zero, boseHubbardRealCoeff_zero]; simp
    | succ n =>
      cases n with
      | zero =>
        rw [boseHubbardRecPoly_def, eval_tridiagRecPoly_one, bhSup_inv_eq, bhDiag_def, bhBeta_def,
          boseHubbardRealCoeff_one]
        simp only [Nat.cast_zero, mul_zero, sub_zero, Int.cast_natCast]
        push_cast; ring
      | succ r =>
        rw [boseHubbardRecPoly_def, eval_tridiagRecPoly_add_two,
          ← boseHubbardRecPoly_def, ← boseHubbardRecPoly_def,
          ih (r + 1) (by omega), ih r (by omega), bhSup_inv_eq, bhDiag_def, bhBeta_def,
          bhSub_def, boseHubbardRealCoeff_add_two, pow_succ' Complex.I (r + 1),
          pow_succ' Complex.I r]
        push_cast; ring

/-- Complex conjugation of `(boseHubbardRecPoly γ α m k).eval (lam₀ : ℂ)` multiplies it by
`(-1) ^ k`. -/
theorem conj_eval_boseHubbardRecPoly_ofReal (γ α : ℝ) (m : ℕ) (lam₀ : ℝ) (k : ℕ) :
    conj ((boseHubbardRecPoly γ α m k).eval (lam₀ : ℂ)) =
      (-1 : ℂ) ^ k * (boseHubbardRecPoly γ α m k).eval (lam₀ : ℂ) := by
  rw [eval_boseHubbardRecPoly_ofReal, map_mul, map_pow, Complex.conj_I, Complex.conj_ofReal,
    show (-Complex.I : ℂ) = (-1 : ℂ) * Complex.I by ring, mul_pow]
  ring

/-- Action of `partialPTConjugation 2 0` on a homogeneous basis monomial `homogBasisElem m k`. -/
theorem partialPTConjugation_zero_homogBasisElem (m : ℕ) (k : Fin (m + 1)) :
    partialPTConjugation 2 0 (homogBasisElem m k) =
      ((-1 : ℂ) ^ (m - (k : ℕ))) • homogBasisElem m k := by
  ext ζ
  rw [partialPTConjugation_apply, Complex.MultiBargmannFockSpace.smul_apply,
    homogBasisElem_apply, homogBasisElem_apply]
  simp only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
    map_mul, map_pow, RCLike.conj_conj]
  rw [show (-ζ 0) = (-1 : ℂ) * ζ 0 by ring, mul_pow]
  ring

/-- Action of `partialPTConjugation 2 1` on a homogeneous basis monomial `homogBasisElem m k`. -/
theorem partialPTConjugation_one_homogBasisElem (m : ℕ) (k : Fin (m + 1)) :
    partialPTConjugation 2 1 (homogBasisElem m k) =
      ((-1 : ℂ) ^ (k : ℕ)) • homogBasisElem m k := by
  ext ζ
  rw [partialPTConjugation_apply, Complex.MultiBargmannFockSpace.smul_apply,
    homogBasisElem_apply, homogBasisElem_apply]
  simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1),
    map_mul, map_pow, RCLike.conj_conj]
  rw [show (-ζ 1) = (-1 : ℂ) * ζ 1 by ring, mul_pow]
  ring

/-- Action of `globalPTConjugation 2` on a homogeneous basis monomial `homogBasisElem m k`. -/
theorem globalPTConjugation_homogBasisElem (m : ℕ) (k : Fin (m + 1)) :
    globalPTConjugation 2 (homogBasisElem m k) = ((-1 : ℂ) ^ m) • homogBasisElem m k := by
  ext ζ
  rw [globalPTConjugation_apply, Complex.MultiBargmannFockSpace.smul_apply,
    homogBasisElem_apply, homogBasisElem_apply]
  simp only [map_mul, map_pow, RCLike.conj_conj]
  rw [show (-ζ 0) = (-1 : ℂ) * ζ 0 by ring, show (-ζ 1) = (-1 : ℂ) * ζ 1 by ring, mul_pow,
    mul_pow]
  have hpow : (-1 : ℂ) ^ (m - (k : ℕ)) * (-1 : ℂ) ^ (k : ℕ) = (-1 : ℂ) ^ m := by
    rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt_succ k.isLt)]
  linear_combination (ζ 0 ^ (m - (k : ℕ)) * ζ 1 ^ (k : ℕ)) * hpow

/-- Action of `partialPTConjugation 2 0` on `boseHubbardEigenstate γ α m (lam₀ : ℂ)` for real
`lam₀`: multiplies by `(-1) ^ m`. -/
theorem partialPTConjugation_zero_boseHubbardEigenstate_ofReal (γ α : ℝ) (m : ℕ) (lam₀ : ℝ) :
    partialPTConjugation 2 0
        (boseHubbardEigenstate γ α m (lam₀ : ℂ) : Complex.MultiBargmannFockSpace 1 2) =
      ((-1 : ℂ) ^ m) •
        (boseHubbardEigenstate γ α m (lam₀ : ℂ) : Complex.MultiBargmannFockSpace 1 2) := by
  rw [coe_boseHubbardEigenstate, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smulₛₗ, partialPTConjugation_zero_homogBasisElem, smul_smul, smul_smul,
    conj_eval_boseHubbardRecPoly_ofReal]
  have hpow : (-1 : ℂ) ^ (k : ℕ) * (-1 : ℂ) ^ (m - (k : ℕ)) = (-1 : ℂ) ^ m := by
    rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ k.isLt)]
  congr 1
  linear_combination (boseHubbardRecPoly γ α m k).eval (lam₀ : ℂ) * hpow

/-- Action of `partialPTConjugation 2 1` on `boseHubbardEigenstate γ α m (lam₀ : ℂ)` for real
`lam₀`: fixes the eigenstate for every degree `m`. -/
theorem partialPTConjugation_one_boseHubbardEigenstate_ofReal (γ α : ℝ) (m : ℕ) (lam₀ : ℝ) :
    partialPTConjugation 2 1
        (boseHubbardEigenstate γ α m (lam₀ : ℂ) : Complex.MultiBargmannFockSpace 1 2) =
      (boseHubbardEigenstate γ α m (lam₀ : ℂ) : Complex.MultiBargmannFockSpace 1 2) := by
  rw [coe_boseHubbardEigenstate, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smulₛₗ, partialPTConjugation_one_homogBasisElem, smul_smul,
    conj_eval_boseHubbardRecPoly_ofReal]
  congr 1
  have hsq : (-1 : ℂ) ^ (k : ℕ) * (-1 : ℂ) ^ (k : ℕ) = 1 := by
    rw [← mul_pow]; norm_num
  linear_combination (boseHubbardRecPoly γ α m k).eval (lam₀ : ℂ) * hsq

/-- Even-degree partial $\mathcal{PT}$ symmetry: for every even degree `m = 2 * s` and real
`lam₀ : ℝ`, the eigenstate `boseHubbardEigenstate γ α (2 * s) (lam₀ : ℂ)` is partially
$\mathcal{PT}$-symmetric in both variables. -/
theorem isPartialPTSymmetric_boseHubbardEigenstate_even (γ α : ℝ) (s : ℕ) (lam₀ : ℝ) :
    IsPartialPTSymmetric
      (boseHubbardEigenstate γ α (2 * s) (lam₀ : ℂ) : Complex.MultiBargmannFockSpace 1 2) := by
  rw [isPartialPTSymmetric_iff]
  intro j
  fin_cases j
  · change partialPTConjugation 2 0
        (boseHubbardEigenstate γ α (2 * s) (lam₀ : ℂ) : Complex.MultiBargmannFockSpace 1 2) = _
    rw [partialPTConjugation_zero_boseHubbardEigenstate_ofReal, pow_mul]; norm_num
  · exact partialPTConjugation_one_boseHubbardEigenstate_ofReal γ α (2 * s) lam₀

/-- Odd-degree partial $\mathcal{PT}$ behavior: for every odd degree `2 * s - 1` (`1 ≤ s`) and
real `lam₁ : ℝ`, `boseHubbardEigenstate γ α (2 * s - 1) (lam₁ : ℂ)` is antisymmetric under
`partialPTConjugation 2 0` and symmetric under `partialPTConjugation 2 1`. -/
theorem partialPTConjugation_boseHubbardEigenstate_odd (γ α : ℝ) {s : ℕ} (hs : 1 ≤ s) (lam₁ : ℝ) :
    partialPTConjugation 2 0
        (boseHubbardEigenstate γ α (2 * s - 1) (lam₁ : ℂ) : Complex.MultiBargmannFockSpace 1 2) =
      -(boseHubbardEigenstate γ α (2 * s - 1) (lam₁ : ℂ) : Complex.MultiBargmannFockSpace 1 2) ∧
    partialPTConjugation 2 1
        (boseHubbardEigenstate γ α (2 * s - 1) (lam₁ : ℂ) : Complex.MultiBargmannFockSpace 1 2) =
      (boseHubbardEigenstate γ α (2 * s - 1) (lam₁ : ℂ) : Complex.MultiBargmannFockSpace 1 2) := by
  refine ⟨?_, partialPTConjugation_one_boseHubbardEigenstate_ofReal γ α (2 * s - 1) lam₁⟩
  rw [partialPTConjugation_zero_boseHubbardEigenstate_ofReal]
  have hodd : Odd (2 * s - 1) := ⟨s - 1, by omega⟩
  rw [hodd.neg_one_pow, neg_one_smul]

end RealEigenstatesAndPartialPT

/-! ### 5. Absence of Global $\mathcal{PT}$ Symmetry -/

section NoGlobalPT

private lemma globalPTConjugation_boseHubbardEigenstate_ofReal (γ α : ℝ) (m : ℕ) (lam₀ : ℝ) :
    globalPTConjugation 2
        (boseHubbardEigenstate γ α m (lam₀ : ℂ) : Complex.MultiBargmannFockSpace 1 2) =
      ∑ k : Fin (m + 1),
        ((-1 : ℂ) ^ (m + (k : ℕ)) * (boseHubbardRecPoly γ α m k).eval (lam₀ : ℂ)) •
          homogBasisElem m k := by
  rw [coe_boseHubbardEigenstate, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smulₛₗ, globalPTConjugation_homogBasisElem, smul_smul,
    conj_eval_boseHubbardRecPoly_ofReal, pow_add]
  congr 1; ring

private lemma coeff_eq_of_sum_smul_homogBasisElem_eq {m : ℕ} {c d : Fin (m + 1) → ℂ}
    (h : (∑ k : Fin (m + 1), c k • homogBasisElem m k) =
      ∑ k : Fin (m + 1), d k • homogBasisElem m k) (k : Fin (m + 1)) :
    c k = d k := by
  have hsub : (∑ j : Fin (m + 1), (c j - d j) • homogBasisElem m j) = 0 := by
    simp_rw [sub_smul, Finset.sum_sub_distrib, h, sub_self]
  exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp (linearIndependent_homogBasisElem m)
    (fun j ↦ c j - d j) hsub k)

/-- Absence of global $\mathcal{PT}$ symmetry in the even-degree sector: for `γ ≠ 0`, `1 ≤ s`,
and any real root `lam₀` of `boseHubbardRecPoly γ α (2 * s) (2 * s + 1)`, the corresponding
eigenstate is not globally $\mathcal{PT}$-symmetric. -/
theorem not_isGlobalPTSymmetric_boseHubbardEigenstate_even {γ : ℝ} (hγ : γ ≠ 0) (α : ℝ) {s : ℕ}
    (hs : 1 ≤ s) (lam₀ : ℝ)
    (hroot : (boseHubbardRecPoly γ α (2 * s) (2 * s + 1)).IsRoot (lam₀ : ℂ)) :
    ¬ IsGlobalPTSymmetric
      (boseHubbardEigenstate γ α (2 * s) (lam₀ : ℂ) : Complex.MultiBargmannFockSpace 1 2) := by
  rw [isGlobalPTSymmetric_iff]
  intro hglob
  rw [globalPTConjugation_boseHubbardEigenstate_ofReal, coe_boseHubbardEigenstate] at hglob
  have hodd_zero : ∀ r : ℕ, r < s →
      (boseHubbardRecPoly γ α (2 * s) (2 * r + 1)).eval (lam₀ : ℂ) = 0 := by
    intro r hr
    let k : Fin (2 * s + 1) := ⟨2 * r + 1, by omega⟩
    have hcoeff := coeff_eq_of_sum_smul_homogBasisElem_eq hglob k
    have hodd : Odd (2 * s + (k : ℕ)) := ⟨s + r, by simp [k]; omega⟩
    rw [hodd.neg_one_pow] at hcoeff
    have h2 : (2 : ℂ) * (boseHubbardRecPoly γ α (2 * s) (2 * r + 1)).eval (lam₀ : ℂ) = 0 := by
      linear_combination -hcoeff
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  have hstep : ∀ n : ℕ,
      bhSup γ n * (boseHubbardRecPoly γ α (2 * s) (n + 1)).eval (lam₀ : ℂ) =
        ((lam₀ : ℂ) - bhDiag α (2 * s) n) * (boseHubbardRecPoly γ α (2 * s) n).eval (lam₀ : ℂ) -
          if n = 0 then 0
          else bhSub γ (2 * s) (n - 1) * (boseHubbardRecPoly γ α (2 * s) (n - 1)).eval (lam₀ : ℂ) :=
    fun n ↦ by
      rw [boseHubbardRecPoly_def, eval_tridiagRecPoly_succ, ← mul_assoc,
        mul_inv_cancel₀ (bhSup_ne_zero hγ n), one_mul]
      simp [boseHubbardRecPoly_def]
  have hlam₀_b0 : (lam₀ : ℂ) = bhDiag α (2 * s) 0 := by
    have h0 := hstep 0
    rw [hodd_zero 0 hs, boseHubbardRecPoly_def, eval_tridiagRecPoly_zero] at h0
    simp only [mul_zero, mul_one, ↓reduceIte, sub_zero] at h0
    exact sub_eq_zero.mp h0.symm
  have heven_binom : ∀ r : ℕ, r ≤ s →
      (boseHubbardRecPoly γ α (2 * s) (2 * r)).eval (lam₀ : ℂ) =
        (-1 : ℂ) ^ r * (Nat.choose s r : ℂ) := by
    intro r
    induction r with
    | zero =>
      intro _
      rw [mul_zero, boseHubbardRecPoly_def, eval_tridiagRecPoly_zero]; simp
    | succ r ih =>
      intro hrs
      have hr : r < s := by omega
      have hrec := hstep (2 * r + 1)
      have h2r1 : (2 * r + 1) - 1 = 2 * r := by omega
      have h2r2 : (2 * r + 1) + 1 = 2 * (r + 1) := by omega
      rw [h2r2, hodd_zero r hr, h2r1] at hrec
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, mul_zero,
        zero_sub] at hrec
      rw [ih (by omega), bhSup_def, bhSub_def] at hrec
      have hchoose : (r + 1) * Nat.choose s (r + 1) = (s - r) * Nat.choose s r := by
        have hch := Nat.choose_succ_right_eq s r; linarith
      have hchooseC : ((r + 1 : ℕ) : ℂ) * (Nat.choose s (r + 1) : ℂ) =
          (((s : ℂ) - (r : ℂ)) * (Nat.choose s r : ℂ)) := by
        rw [← Nat.cast_sub (by omega : r ≤ s)]; exact_mod_cast hchoose
      have h2iγ : (2 : ℂ) * Complex.I * (γ : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hγ)
      have hfac :
          ((2 : ℂ) * Complex.I * (γ : ℂ)) * (((r + 1 : ℕ) : ℂ) *
            ((boseHubbardRecPoly γ α (2 * s) (2 * (r + 1))).eval (lam₀ : ℂ) -
              (-1 : ℂ) ^ (r + 1) * (Nat.choose s (r + 1) : ℂ))) = 0 := by
        calc
          ((2 : ℂ) * Complex.I * (γ : ℂ)) * (((r + 1 : ℕ) : ℂ) *
              ((boseHubbardRecPoly γ α (2 * s) (2 * (r + 1))).eval (lam₀ : ℂ) -
                (-1 : ℂ) ^ (r + 1) * (Nat.choose s (r + 1) : ℂ)))
            = Complex.I * ((((2 * r + 1 : ℕ) : ℂ) + 1)) * (γ : ℂ) *
                (boseHubbardRecPoly γ α (2 * s) (2 * (r + 1))).eval (lam₀ : ℂ) -
              ((2 : ℂ) * Complex.I * (γ : ℂ)) * (-1 : ℂ) ^ (r + 1) *
                (((r + 1 : ℕ) : ℂ) * (Nat.choose s (r + 1) : ℂ)) := by push_cast; ring
          _ = -(Complex.I * (((2 * s : ℕ) : ℂ) - ((2 * r : ℕ) : ℂ)) * (γ : ℂ) *
                ((-1 : ℂ) ^ r * (Nat.choose s r : ℂ))) -
              ((2 : ℂ) * Complex.I * (γ : ℂ)) * (-1 : ℂ) ^ (r + 1) *
                (((s : ℂ) - (r : ℂ)) * (Nat.choose s r : ℂ)) := by rw [hrec, hchooseC]
          _ = 0 := by rw [pow_succ]; push_cast; ring
      exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left h2iγ)).resolve_left
        (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)))
  have hlast := hstep (2 * s)
  have h2s_ne : 2 * s ≠ 0 := by omega
  have h2s_pred : 2 * s - 1 = 2 * (s - 1) + 1 := by omega
  rw [Polynomial.IsRoot.def.mp hroot, mul_zero, ite_eq_right_iff.mpr fun h ↦ absurd h h2s_ne,
    h2s_pred, hodd_zero (s - 1) (by omega), mul_zero, sub_zero, heven_binom s le_rfl,
    Nat.choose_self] at hlast
  simp only [Nat.cast_one, mul_one] at hlast
  have hlam₀_b2s : (lam₀ : ℂ) = bhDiag α (2 * s) (2 * s) :=
    sub_eq_zero.mp ((mul_eq_zero.mp hlast.symm).resolve_right (pow_ne_zero s (by norm_num)))
  have hdiag_eq : bhDiag α (2 * s) 0 = bhDiag α (2 * s) (2 * s) := hlam₀_b0.symm.trans hlam₀_b2s
  rw [bhDiag_def, bhDiag_def, bhBeta_def, bhBeta_def] at hdiag_eq
  have h4s : (4 : ℂ) * (s : ℂ) = 0 := by push_cast at hdiag_eq; linear_combination hdiag_eq
  exact (by omega : s ≠ 0) (Nat.cast_eq_zero.mp ((mul_eq_zero.mp h4s).resolve_left (by norm_num)))

/-- Absence of global $\mathcal{PT}$ symmetry in the odd-degree sector: for `1 ≤ s` and any real
`lam₁ : ℝ`, the eigenstate `boseHubbardEigenstate γ α (2 * s - 1) (lam₁ : ℂ)` is not globally
$\mathcal{PT}$-symmetric. -/
theorem not_isGlobalPTSymmetric_boseHubbardEigenstate_odd (γ α : ℝ) {s : ℕ} (hs : 1 ≤ s)
    (lam₁ : ℝ) :
    ¬ IsGlobalPTSymmetric
      (boseHubbardEigenstate γ α (2 * s - 1) (lam₁ : ℂ) : Complex.MultiBargmannFockSpace 1 2) := by
  rw [isGlobalPTSymmetric_iff]
  intro hglob
  rw [globalPTConjugation_boseHubbardEigenstate_ofReal, coe_boseHubbardEigenstate] at hglob
  have hcoeff := coeff_eq_of_sum_smul_homogBasisElem_eq hglob ⟨0, Nat.succ_pos _⟩
  have hodd : Odd (2 * s - 1 + 0) := ⟨s - 1, by omega⟩
  rw [Fin.val_mk, hodd.neg_one_pow, boseHubbardRecPoly_def, eval_tridiagRecPoly_zero] at hcoeff
  norm_num at hcoeff

end NoGlobalPT

/-! ### 6. Partial $\mathcal{PT}$ Symmetry Breaking and $m = 2$ Benchmarks -/

section SymmetryBreakingAndBenchmarks

/-- Scaling-invariant partial $\mathcal{PT}$ symmetry breaking: if `μ.im ≠ 0`, then no nonzero
eigenvector `ψ` in the `μ`-eigenspace of `boseHubbardHomogEnd γ α m` is mapped to any nonzero
scalar multiple of itself by `partialPTConjugation 2 j`. -/
theorem partialPTConjugation_ne_smul_of_eigenspace_im_ne_zero (γ α : ℝ) (m : ℕ) {μ : ℂ}
    (him : μ.im ≠ 0) {ψ : homogSubspace m} (hψ0 : ψ ≠ 0)
    (hψ : ψ ∈ Module.End.eigenspace (boseHubbardHomogEnd γ α m) μ) (j : Fin 2)
    {ω : ℂ} (hω : ω ≠ 0) :
    partialPTConjugation 2 j (ψ : Complex.MultiBargmannFockSpace 1 2) ≠
      ω • (ψ : Complex.MultiBargmannFockSpace 1 2) := by
  intro hfix
  have hψ_eig : boseHubbardOp γ α (ψ : Complex.MultiBargmannFockSpace 1 2) =
      μ • ((ψ : Complex.MultiBargmannFockSpace 1 2) : (Fin 2 → ℂ) → ℂ) := by
    rw [← coe_boseHubbardHomogEnd, Module.End.mem_eigenspace_iff.mp hψ]
    ext ζ; simp [Complex.MultiBargmannFockSpace.smul_apply]
  have hconj_ψ :
      partialPTConjFun 2 j (ψ : Complex.MultiBargmannFockSpace 1 2) =
        ω • ((ψ : Complex.MultiBargmannFockSpace 1 2) : (Fin 2 → ℂ) → ℂ) := by
    rw [← coe_partialPTConjugation, hfix]
    ext ζ; simp [Complex.MultiBargmannFockSpace.smul_apply]
  have hLHS :
      partialPTConjFun 2 j (boseHubbardOp γ α (ψ : Complex.MultiBargmannFockSpace 1 2)) =
        (conj μ * ω) • ((ψ : Complex.MultiBargmannFockSpace 1 2) : (Fin 2 → ℂ) → ℂ) := by
    rw [hψ_eig]
    ext ζ
    have hpt := congrFun hconj_ψ ζ
    simp only [partialPTConjFun_apply, Pi.smul_apply, smul_eq_mul, map_mul] at hpt ⊢
    rw [hpt]; ring
  have hRHS :
      partialPTConjFun 2 j (boseHubbardOp γ α (ψ : Complex.MultiBargmannFockSpace 1 2)) =
        (ω * μ) • ((ψ : Complex.MultiBargmannFockSpace 1 2) : (Fin 2 → ℂ) → ℂ) := by
    have hcomm :=
      congrArg (partialPTConjFun 2 j)
        (partialPTConjFun_boseHubbardOp_partialPTConjFun γ α j
          (ψ : Complex.MultiBargmannFockSpace 1 2).differentiable)
    rw [partialPTConjFun_involutive] at hcomm
    rw [← hcomm, hconj_ψ, boseHubbardOp_smul, hψ_eig, smul_smul]
  have heq := hLHS.symm.trans hRHS
  have hψ_fock_ne : (ψ : Complex.MultiBargmannFockSpace 1 2) ≠ 0 := fun h ↦ hψ0 (Subtype.ext h)
  have hne_fun : ((ψ : Complex.MultiBargmannFockSpace 1 2) : (Fin 2 → ℂ) → ℂ) ≠ 0 := fun h ↦
    hψ_fock_ne (Complex.MultiBargmannFockSpace.ext fun ζ ↦ by simpa using congrFun h ζ)
  obtain ⟨ζ, hζ⟩ : ∃ ζ, (ψ : Complex.MultiBargmannFockSpace 1 2) ζ ≠ 0 := by
    by_contra h; push Not at h; exact hne_fun (funext h)
  have hpt : (conj μ - μ) * ω * (ψ : Complex.MultiBargmannFockSpace 1 2) ζ = 0 := by
    have h := congrFun heq ζ
    simp only [Pi.smul_apply, smul_eq_mul] at h
    linear_combination h
  have hconj_eq : conj μ = μ :=
    sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp hpt).resolve_right hζ)).resolve_right hω)
  have him0 : -μ.im = μ.im := by simpa [Complex.conj_im] using congrArg Complex.im hconj_eq
  exact him (by linarith)

/-- Any nonzero eigenvector `ψ ∈ eigenspace (boseHubbardHomogEnd γ α m) μ` with non-real
eigenvalue `μ.im ≠ 0` breaks partial $\mathcal{PT}$ symmetry. -/
theorem not_isPartialPTSymmetric_of_eigenspace_im_ne_zero (γ α : ℝ) (m : ℕ) {μ : ℂ}
    (him : μ.im ≠ 0) {ψ : homogSubspace m} (hψ0 : ψ ≠ 0)
    (hψ : ψ ∈ Module.End.eigenspace (boseHubbardHomogEnd γ α m) μ) :
    ¬ IsPartialPTSymmetric (ψ : Complex.MultiBargmannFockSpace 1 2) := by
  rw [isPartialPTSymmetric_iff]
  intro hpt
  exact partialPTConjugation_ne_smul_of_eigenspace_im_ne_zero γ α m him hψ0 hψ 0 one_ne_zero
    (by simpa using hpt 0)

/-- Neither `partialPTConjugation 2 0` nor `partialPTConjugation 2 1` fixes
`boseHubbardEigenstate γ α m μ` when `γ ≠ 0`, `1 ≤ m`, and `μ.im ≠ 0`. -/
theorem partialPTConjugation_boseHubbardEigenstate_ne_of_im_ne_zero {γ : ℝ} (hγ : γ ≠ 0) (α : ℝ)
    {m : ℕ} (hm : 1 ≤ m) {μ : ℂ} (him : μ.im ≠ 0) (j : Fin 2) :
    partialPTConjugation 2 j
        (boseHubbardEigenstate γ α m μ : Complex.MultiBargmannFockSpace 1 2) ≠
      (boseHubbardEigenstate γ α m μ : Complex.MultiBargmannFockSpace 1 2) := by
  intro hfix
  have hP1 : (boseHubbardRecPoly γ α m 1).eval μ = (bhSup γ 0)⁻¹ * (μ - bhDiag α m 0) := by
    rw [boseHubbardRecPoly_def, eval_tridiagRecPoly_one]
  have hneg_conj_P1 :
      -conj ((boseHubbardRecPoly γ α m 1).eval μ) = (boseHubbardRecPoly γ α m 1).eval μ →
        False := by
    intro hP1_eq
    rw [hP1, bhSup_inv_eq, bhDiag_def, bhBeta_def] at hP1_eq
    simp only [Nat.cast_zero, zero_add, one_mul, mul_zero, sub_zero, Int.cast_natCast,
      map_mul, Complex.conj_I, map_sub, Complex.conj_ofReal, map_add, map_pow,
      map_natCast] at hP1_eq
    have hγinv : ((γ : ℂ))⁻¹ ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr hγ)
    have hfac : Complex.I * ((γ : ℂ))⁻¹ * (conj μ - μ) = 0 := by
      push_cast at hP1_eq; linear_combination -hP1_eq
    have hconj_eq : conj μ = μ :=
      sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero Complex.I_ne_zero hγinv))
    have him0 : -μ.im = μ.im := by simpa [Complex.conj_im] using congrArg Complex.im hconj_eq
    exact him (by linarith)
  fin_cases j
  · change partialPTConjugation 2 0
        (boseHubbardEigenstate γ α m μ : Complex.MultiBargmannFockSpace 1 2) =
      (boseHubbardEigenstate γ α m μ : Complex.MultiBargmannFockSpace 1 2) at hfix
    have hsum :
        partialPTConjugation 2 0
            (boseHubbardEigenstate γ α m μ : Complex.MultiBargmannFockSpace 1 2) =
          ∑ k : Fin (m + 1),
            (conj ((boseHubbardRecPoly γ α m k).eval μ) * (-1 : ℂ) ^ (m - (k : ℕ))) •
              homogBasisElem m k := by
      rw [coe_boseHubbardEigenstate, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_smulₛₗ, partialPTConjugation_zero_homogBasisElem, smul_smul]
    rw [hsum, coe_boseHubbardEigenstate] at hfix
    rcases Nat.even_or_odd m with ⟨s, rfl⟩ | hodd
    · have hcoeff := coeff_eq_of_sum_smul_homogBasisElem_eq hfix ⟨1, by omega⟩
      have hodd' : Odd (s + s - 1) := ⟨s - 1, by omega⟩
      rw [Fin.val_mk, hodd'.neg_one_pow, mul_neg_one] at hcoeff
      exact hneg_conj_P1 hcoeff
    · have hcoeff := coeff_eq_of_sum_smul_homogBasisElem_eq hfix ⟨0, Nat.succ_pos _⟩
      rw [Fin.val_mk, Nat.sub_zero, hodd.neg_one_pow, boseHubbardRecPoly_def,
        eval_tridiagRecPoly_zero] at hcoeff
      norm_num at hcoeff
  · change partialPTConjugation 2 1
        (boseHubbardEigenstate γ α m μ : Complex.MultiBargmannFockSpace 1 2) =
      (boseHubbardEigenstate γ α m μ : Complex.MultiBargmannFockSpace 1 2) at hfix
    have hsum :
        partialPTConjugation 2 1
            (boseHubbardEigenstate γ α m μ : Complex.MultiBargmannFockSpace 1 2) =
          ∑ k : Fin (m + 1),
            (conj ((boseHubbardRecPoly γ α m k).eval μ) * (-1 : ℂ) ^ (k : ℕ)) •
              homogBasisElem m k := by
      rw [coe_boseHubbardEigenstate, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_smulₛₗ, partialPTConjugation_one_homogBasisElem, smul_smul]
    rw [hsum, coe_boseHubbardEigenstate] at hfix
    have hcoeff := coeff_eq_of_sum_smul_homogBasisElem_eq hfix ⟨1, by omega⟩
    rw [Fin.val_mk, pow_one, mul_neg_one] at hcoeff
    exact hneg_conj_P1 hcoeff

/-- `boseHubbardEigenstate γ α m μ` breaks partial $\mathcal{PT}$ symmetry whenever `γ ≠ 0`,
`1 ≤ m`, and `μ.im ≠ 0`. -/
theorem not_isPartialPTSymmetric_boseHubbardEigenstate_of_im_ne_zero {γ : ℝ} (hγ : γ ≠ 0) (α : ℝ)
    {m : ℕ} (hm : 1 ≤ m) {μ : ℂ} (him : μ.im ≠ 0) :
    ¬ IsPartialPTSymmetric
      (boseHubbardEigenstate γ α m μ : Complex.MultiBargmannFockSpace 1 2) := by
  rw [isPartialPTSymmetric_iff]
  intro hpt
  exact partialPTConjugation_boseHubbardEigenstate_ne_of_im_ne_zero hγ α hm him 1 (hpt 1)

/-- Closed-form characteristic polynomial of the `3 × 3` degree-2 Bose–Hubbard matrix
`boseHubbardMatrix γ α 2`. -/
theorem charpoly_boseHubbardMatrix_two (γ α : ℝ) :
    (boseHubbardMatrix γ α 2).charpoly =
      X * (X - C (4 * (α : ℂ) + 2)) * (X - C (4 * (α : ℂ) - 2)) +
        C (4 * (γ : ℂ) ^ 2) * (X - C (4 * (α : ℂ))) := by
  rw [Matrix.charpoly, boseHubbardMatrix_def, charmatrix_tridiagonalMatrix, Matrix.det_fin_three]
  simp only [Matrix.tridiagonalMatrix_apply, bhDiag_def, bhBeta_def, bhSub_def, bhSup_def]
  have hI2 : (C Complex.I : ℂ[X]) ^ 2 = -1 := by
    rw [← map_pow, Complex.I_sq, map_neg, map_one]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, ↓reduceIte,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_add, sub_zero, mul_zero,
    Nat.reduceAdd, Nat.reduceEqDiff, Int.reduceMul, Int.reduceSub, Int.cast_ofNat,
    Int.cast_zero, Int.cast_neg, map_add, map_sub, map_mul, map_pow, map_neg, map_zero,
    map_one, map_ofNat]
  linear_combination (-4 * C (γ : ℂ) ^ 2 * (X - 4 * C (α : ℂ))) * hI2

private lemma eval_charpoly_boseHubbardMatrix_two (γ α : ℝ) (z : ℂ) :
    (boseHubbardMatrix γ α 2).charpoly.eval z =
      z * (z - (4 * (α : ℂ) + 2)) * (z - (4 * (α : ℂ) - 2)) +
        4 * (γ : ℂ) ^ 2 * (z - 4 * (α : ℂ)) := by
  rw [charpoly_boseHubbardMatrix_two]; simp

private lemma exists_root_Ioo_of_neg_pos {f : ℝ → ℝ} (hf : Continuous f) (a b : ℝ) (hab : a ≤ b)
    (ha : f a < 0) (hb : 0 < f b) : ∃ x : ℝ, a < x ∧ x < b ∧ f x = 0 := by
  rcases intermediate_value_Ioo hab hf.continuousOn ⟨ha, hb⟩ with ⟨x, ⟨hax, hxb⟩, hfx⟩
  exact ⟨x, hax, hxb, hfx⟩

private lemma exists_root_Ioo_of_pos_neg {f : ℝ → ℝ} (hf : Continuous f) (a b : ℝ) (hab : a ≤ b)
    (ha : 0 < f a) (hb : f b < 0) : ∃ x : ℝ, a < x ∧ x < b ∧ f x = 0 := by
  rcases intermediate_value_Ioo' hab hf.continuousOn ⟨hb, ha⟩ with ⟨x, ⟨hax, hxb⟩, hfx⟩
  exact ⟨x, hax, hxb, hfx⟩

private lemma exists_broken_real_root_tight :
    ∃ lam₁ : ℝ, 3.875129 < lam₁ ∧ lam₁ < 3.87513 ∧ lam₁ ^ 3 - 4 * lam₁ ^ 2 + lam₁ - 2 = 0 := by
  let f : ℝ → ℝ := fun x ↦ x ^ 3 - 4 * x ^ 2 + x - 2
  have hf : Continuous f := by unfold f; fun_prop
  exact exists_root_Ioo_of_neg_pos hf 3.875129 3.87513 (by norm_num) (by norm_num [f])
    (by norm_num [f])

/-- Symmetry-breaking benchmark (`γ = 1/2`, `α = 1/2`, `m = 2`): existence of the real eigenvalue
`lam₁ ∈ (3.87512, 3.87513)` whose eigenstate is partially $\mathcal{PT}$-symmetric. -/
theorem exists_real_eigenvalue_boseHubbard_benchmark_broken :
    ∃ lam₁ : ℝ, 3.87512 < lam₁ ∧ lam₁ < 3.87513 ∧
      Module.End.HasEigenvalue (boseHubbardHomogEnd (1 / 2) (1 / 2) 2) (lam₁ : ℂ) ∧
      IsPartialPTSymmetric
        (boseHubbardEigenstate (1 / 2) (1 / 2) 2 (lam₁ : ℂ) :
          Complex.MultiBargmannFockSpace 1 2) := by
  rcases exists_broken_real_root_tight with ⟨lam₁, hlo, hhi, hroot⟩
  refine ⟨lam₁, by linarith, hhi, ?_,
    isPartialPTSymmetric_boseHubbardEigenstate_even (1 / 2) (1 / 2) 1 lam₁⟩
  rw [hasEigenvalue_boseHubbardHomogEnd_iff_isRoot_charpoly (by norm_num), Polynomial.IsRoot.def,
    eval_charpoly_boseHubbardMatrix_two]
  have hrootC : (lam₁ : ℂ) ^ 3 - 4 * (lam₁ : ℂ) ^ 2 + (lam₁ : ℂ) - 2 = 0 := by exact_mod_cast hroot
  push_cast; linear_combination hrootC

/-- Symmetry-breaking benchmark (`γ = 1/2`, `α = 1/2`, `m = 2`): existence of the complex conjugate
eigenvalue pair `lam₂ = star lam₃` with `lam₂.re ∈ (0.06243, 0.06245)` and
`lam₂.im ∈ (0.71568, 0.71570)` whose eigenstates break partial $\mathcal{PT}$ symmetry. -/
theorem exists_complex_eigenvalues_boseHubbard_benchmark_broken :
    ∃ lam₂ lam₃ : ℂ, lam₂ = star lam₃ ∧
      0.06243 < lam₂.re ∧ lam₂.re < 0.06245 ∧
      0.71568 < lam₂.im ∧ lam₂.im < 0.71570 ∧
      Module.End.HasEigenvalue (boseHubbardHomogEnd (1 / 2) (1 / 2) 2) lam₂ ∧
      Module.End.HasEigenvalue (boseHubbardHomogEnd (1 / 2) (1 / 2) 2) lam₃ ∧
      ¬ IsPartialPTSymmetric
          (boseHubbardEigenstate (1 / 2) (1 / 2) 2 lam₂ : Complex.MultiBargmannFockSpace 1 2) ∧
      ¬ IsPartialPTSymmetric
          (boseHubbardEigenstate (1 / 2) (1 / 2) 2 lam₃ : Complex.MultiBargmannFockSpace 1 2) := by
  rcases exists_broken_real_root_tight with ⟨lam₁, hlo, hhi, hroot⟩
  let u : ℝ := (4 - lam₁) / 2
  let d : ℝ := (3 * lam₁ ^ 2 - 8 * lam₁ - 12) / 4
  have hd_lo : (0.71568 : ℝ) ^ 2 < d := by
    have hq : 0 < 3 * (lam₁ - 3.875129) * (lam₁ + 3.875129) - 8 * (lam₁ - 3.875129) := by
      have h1 : 0 < lam₁ - 3.875129 := by linarith
      have h2 : 0 < 3 * (lam₁ + 3.875129) - 8 := by linarith
      nlinarith
    dsimp [d]; nlinarith
  have hd_hi : d < (0.71570 : ℝ) ^ 2 := by
    have hq : 3 * (3.87513 - lam₁) * (3.87513 + lam₁) - 8 * (3.87513 - lam₁) > 0 := by
      have h1 : 0 < 3.87513 - lam₁ := by linarith
      have h2 : 0 < 3 * (3.87513 + lam₁) - 8 := by linarith
      nlinarith
    dsimp [d]; nlinarith
  have hd_pos : 0 < d := lt_trans (by norm_num) hd_lo
  let v : ℝ := Real.sqrt d
  have hv_lo : 0.71568 < v := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 0.71568)]
    exact Real.sqrt_lt_sqrt (by norm_num) hd_lo
  have hv_hi : v < 0.71570 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 0.71570)]
    exact Real.sqrt_lt_sqrt hd_pos.le hd_hi
  have hv_sq : v ^ 2 = d := Real.sq_sqrt hd_pos.le
  let lam₂ : ℂ := ⟨u, v⟩
  let lam₃ : ℂ := ⟨u, -v⟩
  have hquad : ∀ s : ℝ, s ^ 2 = d →
      ((⟨u, s⟩ : ℂ) ^ 3 - 4 * (⟨u, s⟩ : ℂ) ^ 2 + (⟨u, s⟩ : ℂ) - 2) = 0 := by
    intro s hs
    have hfactor :
        (⟨u, s⟩ : ℂ) ^ 2 + ((lam₁ - 4 : ℝ) : ℂ) * (⟨u, s⟩ : ℂ) +
          ((lam₁ ^ 2 - 4 * lam₁ + 1 : ℝ) : ℂ) = 0 := by
      apply Complex.ext
      · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.zero_re, sq]
        dsimp [u, d] at hs ⊢; nlinarith
      · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.zero_im, sq]
        dsimp [u]; ring
    have hrootC : (lam₁ : ℂ) ^ 3 - 4 * (lam₁ : ℂ) ^ 2 + (lam₁ : ℂ) - 2 = 0 := by
      exact_mod_cast hroot
    push_cast at hfactor
    linear_combination ((⟨u, s⟩ : ℂ) - (lam₁ : ℂ)) * hfactor + hrootC
  have heig₂ : Module.End.HasEigenvalue (boseHubbardHomogEnd (1 / 2) (1 / 2) 2) lam₂ := by
    rw [hasEigenvalue_boseHubbardHomogEnd_iff_isRoot_charpoly (by norm_num), Polynomial.IsRoot.def,
      eval_charpoly_boseHubbardMatrix_two]
    push_cast; linear_combination hquad v hv_sq
  have heig₃ : Module.End.HasEigenvalue (boseHubbardHomogEnd (1 / 2) (1 / 2) 2) lam₃ := by
    rw [hasEigenvalue_boseHubbardHomogEnd_iff_isRoot_charpoly (by norm_num), Polynomial.IsRoot.def,
      eval_charpoly_boseHubbardMatrix_two]
    push_cast; linear_combination hquad (-v) (by rw [neg_sq, hv_sq])
  refine ⟨lam₂, lam₃, Complex.ext rfl (by simp [lam₂, lam₃]),
    by simp [lam₂, u]; linarith, by simp [lam₂, u]; linarith,
    hv_lo, hv_hi, heig₂, heig₃,
    not_isPartialPTSymmetric_boseHubbardEigenstate_of_im_ne_zero (by norm_num) (1 / 2)
      (by decide) (by simp [lam₂]; linarith),
    not_isPartialPTSymmetric_boseHubbardEigenstate_of_im_ne_zero (by norm_num) (1 / 2)
      (by decide) (by simp [lam₃]; linarith)⟩

private lemma unbroken_charpoly_eval_ofReal (x : ℝ) :
    (boseHubbardMatrix (1 / 2) 4 2).charpoly.eval (x : ℂ) =
      ((x * (x - 18) * (x - 14) + (x - 16) : ℝ) : ℂ) := by
  rw [eval_charpoly_boseHubbardMatrix_two]; push_cast; ring

/-- Unbroken-symmetry benchmark (`γ = 1/2`, `α = 4`, `m = 2`): existence of three distinct real
eigenvalues in `(0.06375, 0.06376)`, `(13.96387, 13.96388)`, and `(17.97237, 17.97238)`, each with
a partially $\mathcal{PT}$-symmetric eigenstate. -/
theorem exists_three_real_eigenvalues_boseHubbard_benchmark_unbroken :
    ∃ lam₁ lam₂ lam₃ : ℝ,
      0.06375 < lam₁ ∧ lam₁ < 0.06376 ∧
      13.96387 < lam₂ ∧ lam₂ < 13.96388 ∧
      17.97237 < lam₃ ∧ lam₃ < 17.97238 ∧
      Module.End.HasEigenvalue (boseHubbardHomogEnd (1 / 2) 4 2) (lam₁ : ℂ) ∧
      Module.End.HasEigenvalue (boseHubbardHomogEnd (1 / 2) 4 2) (lam₂ : ℂ) ∧
      Module.End.HasEigenvalue (boseHubbardHomogEnd (1 / 2) 4 2) (lam₃ : ℂ) ∧
      IsPartialPTSymmetric
        (boseHubbardEigenstate (1 / 2) 4 2 (lam₁ : ℂ) : Complex.MultiBargmannFockSpace 1 2) ∧
      IsPartialPTSymmetric
        (boseHubbardEigenstate (1 / 2) 4 2 (lam₂ : ℂ) : Complex.MultiBargmannFockSpace 1 2) ∧
      IsPartialPTSymmetric
        (boseHubbardEigenstate (1 / 2) 4 2 (lam₃ : ℂ) : Complex.MultiBargmannFockSpace 1 2) := by
  let g : ℝ → ℝ := fun x ↦ x * (x - 18) * (x - 14) + (x - 16)
  have hg : Continuous g := by unfold g; fun_prop
  rcases exists_root_Ioo_of_neg_pos hg 0.06375 0.06376 (by norm_num) (by norm_num [g])
      (by norm_num [g]) with ⟨lam₁, h1lo, h1hi, h1r⟩
  rcases exists_root_Ioo_of_pos_neg hg 13.96387 13.96388 (by norm_num) (by norm_num [g])
      (by norm_num [g]) with ⟨lam₂, h2lo, h2hi, h2r⟩
  rcases exists_root_Ioo_of_neg_pos hg 17.97237 17.97238 (by norm_num) (by norm_num [g])
      (by norm_num [g]) with ⟨lam₃, h3lo, h3hi, h3r⟩
  have heig : ∀ x : ℝ, g x = 0 →
      Module.End.HasEigenvalue (boseHubbardHomogEnd (1 / 2) 4 2) (x : ℂ) := fun x hx ↦ by
    rw [hasEigenvalue_boseHubbardHomogEnd_iff_isRoot_charpoly (by norm_num), Polynomial.IsRoot.def,
      unbroken_charpoly_eval_ofReal, show x * (x - 18) * (x - 14) + (x - 16) = g x from rfl, hx,
      Complex.ofReal_zero]
  exact ⟨lam₁, lam₂, lam₃, h1lo, h1hi, h2lo, h2hi, h3lo, h3hi,
    heig lam₁ h1r, heig lam₂ h2r, heig lam₃ h3r,
    isPartialPTSymmetric_boseHubbardEigenstate_even (1 / 2) 4 1 lam₁,
    isPartialPTSymmetric_boseHubbardEigenstate_even (1 / 2) 4 1 lam₂,
    isPartialPTSymmetric_boseHubbardEigenstate_even (1 / 2) 4 1 lam₃⟩

/-- Unbroken-symmetry benchmark (`γ = 1/2`, `α = 4`, `m = 2`): every eigenvalue of
`boseHubbardHomogEnd (1 / 2) 4 2` is real and its eigenstate is partially
$\mathcal{PT}$-symmetric. -/
theorem all_eigenstates_isPartialPTSymmetric_boseHubbard_benchmark_unbroken :
    ∀ μ : ℂ, Module.End.HasEigenvalue (boseHubbardHomogEnd (1 / 2) 4 2) μ →
      μ.im = 0 ∧
      IsPartialPTSymmetric
        (boseHubbardEigenstate (1 / 2) 4 2 μ : Complex.MultiBargmannFockSpace 1 2) := by
  classical
  rcases exists_three_real_eigenvalues_boseHubbard_benchmark_unbroken with
    ⟨lam₁, lam₂, lam₃, _, h1hi, h2lo, h2hi, h3lo, _, he1, he2, he3, hp1, hp2, hp3⟩
  let P : ℂ[X] := (boseHubbardMatrix (1 / 2) 4 2).charpoly
  have hP_ne : P ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  have hP_deg : P.natDegree = 3 := by simp [P]
  have hmem : ∀ z : ℂ, Module.End.HasEigenvalue (boseHubbardHomogEnd (1 / 2) 4 2) z →
      z ∈ P.roots := fun z hz ↦
    (Polynomial.mem_roots hP_ne).mpr
      ((hasEigenvalue_boseHubbardHomogEnd_iff_isRoot_charpoly (by norm_num) 4 2 z).mp hz)
  have hne12 : (lam₁ : ℂ) ≠ (lam₂ : ℂ) := fun h ↦ by linarith [Complex.ofReal_injective h]
  have hne13 : (lam₁ : ℂ) ≠ (lam₃ : ℂ) := fun h ↦ by linarith [Complex.ofReal_injective h]
  have hne23 : (lam₂ : ℂ) ≠ (lam₃ : ℂ) := fun h ↦ by linarith [Complex.ofReal_injective h]
  intro μ hμ
  by_cases h1 : μ = (lam₁ : ℂ)
  · subst h1; exact ⟨Complex.ofReal_im lam₁, hp1⟩
  · by_cases h2 : μ = (lam₂ : ℂ)
    · subst h2; exact ⟨Complex.ofReal_im lam₂, hp2⟩
    · by_cases h3 : μ = (lam₃ : ℂ)
      · subst h3; exact ⟨Complex.ofReal_im lam₃, hp3⟩
      · exfalso
        let S : Finset ℂ := {μ, (lam₁ : ℂ), (lam₂ : ℂ), (lam₃ : ℂ)}
        have hS_sub : S ⊆ P.roots.toFinset := by
          intro x hx
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
          rw [Multiset.mem_toFinset]
          rcases hx with rfl | rfl | rfl | rfl
          · exact hmem _ hμ
          · exact hmem _ he1
          · exact hmem _ he2
          · exact hmem _ he3
        have hS_card : S.card = 4 := by simp [S, h1, h2, h3, hne12, hne13, hne23]
        have hcard_le : 4 ≤ 3 := calc
          4 = S.card := hS_card.symm
          _ ≤ P.roots.toFinset.card := Finset.card_le_card hS_sub
          _ ≤ P.roots.card := Multiset.toFinset_card_le P.roots
          _ ≤ P.natDegree := Polynomial.card_roots' P
          _ = 3 := hP_deg
        omega

end SymmetryBreakingAndBenchmarks

end Papers.arxiv_2012_14101
