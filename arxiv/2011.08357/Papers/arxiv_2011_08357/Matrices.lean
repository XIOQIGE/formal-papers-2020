module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dene Lepine, "Explicit formulas for Eigenvalues of Capelli operators for the Lie superalgebra
\frak{osp}(1|2n)", arXiv:2011.08357v1, https://arxiv.org/abs/2011.08357.
Original paper copyright (c) 2020 Dene Lepine, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (CC BY 4.0 Section 5;
see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.LinearAlgebra.Vandermonde
public import Papers.arxiv_2011_08357.Combinatorics

import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.Ring

/-!
# The Matrices `M_d`, `M_d'`, and `N_j` and Their Determinants

Polynomial and scalar eigenvalue matrices `M_d`, `M_d'`, and `N_j`, complete homogeneous symmetric
sums `S_{μ, ν, j}`, integer Vandermonde blocks, column-reduction determinant recurrences, and the
closed-form non-vanishing determinant formula for `M_d'` from Section 3 of Dene Lepine, *Explicit
formulas for Eigenvalues of Capelli operators for the Lie superalgebra `\frak{osp}(1|2n)`*
(`CdCalculation.tex`, `arXiv:2011.08357v1`).

## Main declarations

- **Polynomial and scalar matrix entries**: `lambdaEntryPoly`, `lambdaEntryPolyRat`,
  `eval_lambdaEntryPoly`, `aeval_lambdaEntryPoly`, `eval_lambdaEntryPolyRat`, `scalarEntry`,
  `degree_lambdaEntryPoly_le`, `natDegree_lambdaEntryPoly_le`, `coeff_lambdaEntryPoly_snd`.
- **Ordered eigenvalue matrices and leading-coefficient factorization**: `matrixMd`,
  `matrixMdScalar`, `reindex_lambdaOrderEquiv_matrixMd_apply`,
  `reindex_lambdaOrderEquiv_matrixMdScalar_apply`, `coeff_det_matrixMd_sum_snd`,
  `natDegree_det_matrixMd_of_ne_zero`, `det_matrixMd_eq_det_matrixMdScalar_mul_monic`.
- **Complete homogeneous symmetric sums**: `compHomogSym`, `compHomogSym_append_sub`, `symSumS`,
  `symSumS_zero`, `symSumS_diag`, `symSumS_one`, `symSumS_sub_nuProj`.
- **Vandermonde blocks, reduced matrices `N_j`, and scalar determinant**: `vandermondeNat`,
  `det_vandermondeNat`, `det_vandermondeNat_pos`, `det_vandermondeNat_ne_zero`, `matrixNj`,
  `det_matrixNj_zero`, `det_matrixNj_step`, `det_matrixNj_min`, `det_matrixMdScalar`,
  `det_matrixMdScalar_ne_zero`, `natDegree_det_matrixMd`, `exists_monic_det_matrixMd`.

## Source correspondence

- §3 (`lines 380–404`, `PolyEntries`, `LambdaCoeff`, `Mdmatrix`, `MdScalarMatrix`):
  `lambdaEntryPoly`, `lambdaEntryPolyRat`, `scalarEntry`, `matrixMd`, `matrixMdScalar`,
  `reindex_lambdaOrderEquiv_matrixMd_apply`, `reindex_lambdaOrderEquiv_matrixMdScalar_apply`.
- §3 (`lines 453–463`, `LeadingIsMatrx`, `DegreeRmrk`):
  `coeff_det_matrixMd_sum_snd`, `natDegree_det_matrixMd_of_ne_zero`,
  `det_matrixMd_eq_det_matrixMdScalar_mul_monic`.
- §3 (`lines 496–536`, `StoJ1Lemma`):
  `compHomogSym`, `symSumS`, `symSumS_sub_nuProj`, `matrixNj`.
- §3 (`lines 538–585`, `Njlemma`, `MdScalarThm`):
  `vandermondeNat`, `det_vandermondeNat`, `det_matrixNj_zero`, `det_matrixNj_step`,
  `det_matrixNj_min`, `det_matrixMdScalar`, `det_matrixMdScalar_ne_zero`.

## Formalization notes

See `README.md` (`## Formalization Notes`) and `Errata.lean` for notes on the indexing of
`symSumS` (Definition 3.14(i)) and the lower product limit in `det_matrixMdScalar` (Theorem 3.17).
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2011_08357

/-! ### Polynomial entries `λ_{μ, ν}(x)` and leading-coefficient scalar entries -/

/-- Polynomial entry `λ_{μ, ν}(x) = ((2 x + 1) ℓ_ν - ℓ_ν^2)^{μ.2} (ν.1 + ν.2)^{μ.1 - μ.2}`
in `ℤ[X]`. -/
noncomputable def lambdaEntryPoly (n : ℕ) (μ ν : ℕ × ℕ) : Polynomial ℤ :=
  (((2 * Polynomial.X + 1) * Polynomial.C (ellCoeff n ν : ℤ) -
      Polynomial.C ((ellCoeff n ν : ℤ) ^ 2)) ^ μ.2) *
    Polynomial.C ((ν.1 + ν.2 : ℤ) ^ (μ.1 - μ.2))

theorem lambdaEntryPoly_def (n : ℕ) (μ ν : ℕ × ℕ) :
    lambdaEntryPoly n μ ν =
      (((2 * Polynomial.X + 1) * Polynomial.C (ellCoeff n ν : ℤ) -
          Polynomial.C ((ellCoeff n ν : ℤ) ^ 2)) ^ μ.2) *
        Polynomial.C ((ν.1 + ν.2 : ℤ) ^ (μ.1 - μ.2)) := rfl

@[simp]
theorem eval_lambdaEntryPoly (n : ℕ) (μ ν : ℕ × ℕ) (x : ℤ) :
    (lambdaEntryPoly n μ ν).eval x =
      ((2 * x + 1) * (ellCoeff n ν : ℤ) - (ellCoeff n ν : ℤ) ^ 2) ^ μ.2 *
        (ν.1 + ν.2 : ℤ) ^ (μ.1 - μ.2) := by
  simp [lambdaEntryPoly]

@[simp]
theorem aeval_lambdaEntryPoly {R : Type*} [CommRing R] (n : ℕ) (μ ν : ℕ × ℕ) (x : R) :
    Polynomial.aeval x (lambdaEntryPoly n μ ν) =
      ((2 * x + 1) * (ellCoeff n ν : R) - (ellCoeff n ν : R) ^ 2) ^ μ.2 *
        ((ν.1 : R) + (ν.2 : R)) ^ (μ.1 - μ.2) := by
  simp [lambdaEntryPoly, map_ofNat]

/-- Rational polynomial entry `λ_{μ, ν}(x) ∈ ℚ[X]` obtained by casting coefficients from `ℤ[X]`. -/
noncomputable def lambdaEntryPolyRat (n : ℕ) (μ ν : ℕ × ℕ) : Polynomial ℚ :=
  (lambdaEntryPoly n μ ν).map (Int.castRingHom ℚ)

theorem lambdaEntryPolyRat_def (n : ℕ) (μ ν : ℕ × ℕ) :
    lambdaEntryPolyRat n μ ν = (lambdaEntryPoly n μ ν).map (Int.castRingHom ℚ) := rfl

/-- Explicit polynomial expression for `lambdaEntryPolyRat` in `ℚ[X]`. -/
theorem lambdaEntryPolyRat_eq (n : ℕ) (μ ν : ℕ × ℕ) :
    lambdaEntryPolyRat n μ ν =
      (((2 * Polynomial.X + 1) * Polynomial.C (ellCoeff n ν : ℚ) -
          Polynomial.C ((ellCoeff n ν : ℚ) ^ 2)) ^ μ.2) *
        Polynomial.C (((ν.1 : ℚ) + (ν.2 : ℚ)) ^ (μ.1 - μ.2)) := by
  simp [lambdaEntryPolyRat, lambdaEntryPoly]

@[simp]
theorem eval_lambdaEntryPolyRat (n : ℕ) (μ ν : ℕ × ℕ) (x : ℚ) :
    (lambdaEntryPolyRat n μ ν).eval x =
      ((2 * x + 1) * (ellCoeff n ν : ℚ) - (ellCoeff n ν : ℚ) ^ 2) ^ μ.2 *
        ((ν.1 : ℚ) + (ν.2 : ℚ)) ^ (μ.1 - μ.2) := by
  simp [lambdaEntryPolyRat_eq]

/-- Scalar entry `(2 ℓ_ν)^{μ.2} (ν.1 + ν.2)^{μ.1 - μ.2} ∈ ℤ` equal to the degree-`μ.2`
coefficient of `lambdaEntryPoly n μ ν`. -/
def scalarEntry (n : ℕ) (μ ν : ℕ × ℕ) : ℤ :=
  (2 * (ellCoeff n ν : ℤ)) ^ μ.2 * (ν.1 + ν.2 : ℤ) ^ (μ.1 - μ.2)

theorem scalarEntry_def (n : ℕ) (μ ν : ℕ × ℕ) :
    scalarEntry n μ ν = (2 * (ellCoeff n ν : ℤ)) ^ μ.2 * (ν.1 + ν.2 : ℤ) ^ (μ.1 - μ.2) := rfl

private lemma degree_mul_le_and_coeff_add {p q : Polynomial ℤ} {a b : ℕ}
    (hp : p.degree ≤ (a : WithBot ℕ)) (hq : q.degree ≤ (b : WithBot ℕ)) :
    (p * q).degree ≤ ((a + b : ℕ) : WithBot ℕ) ∧
      (p * q).coeff (a + b) = p.coeff a * q.coeff b := by
  refine ⟨(Polynomial.degree_mul_le p q).trans ?_, ?_⟩
  · push_cast
    exact add_le_add hp hq
  · rw [Polynomial.coeff_mul]
    refine Finset.sum_eq_single (a, b) ?_ ?_
    · rintro ⟨i, j⟩ hij hne
      rw [Finset.mem_antidiagonal] at hij
      by_cases hia : a < i
      · have hzero : p.coeff i = 0 :=
          Polynomial.coeff_eq_zero_of_degree_lt (hp.trans_lt (WithBot.coe_lt_coe.mpr hia))
        rw [hzero, zero_mul]
      · have hjb : b < j := by
          by_contra hnb
          exact hne (Prod.ext (by omega) (by omega))
        have hzero : q.coeff j = 0 :=
          Polynomial.coeff_eq_zero_of_degree_lt (hq.trans_lt (WithBot.coe_lt_coe.mpr hjb))
        rw [hzero, mul_zero]
    · intro hab
      exact absurd (Finset.mem_antidiagonal.mpr rfl : (a, b) ∈ Finset.antidiagonal (a + b)) hab

private lemma degree_pow_le_and_coeff {p : Polynomial ℤ} (hp : p.degree ≤ ((1 : ℕ) : WithBot ℕ))
    (m : ℕ) :
    (p ^ m).degree ≤ (m : WithBot ℕ) ∧ (p ^ m).coeff m = p.coeff 1 ^ m := by
  induction m with
  | zero =>
    simp [Polynomial.degree_one]
  | succ m ih =>
    rw [pow_succ, pow_succ]
    have hstep := degree_mul_le_and_coeff_add (a := m) (b := 1) ih.1 hp
    exact ⟨hstep.1, hstep.2.trans (by rw [ih.2])⟩

private lemma degree_prod_le_and_coeff_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℤ)
    (g : ι → ℕ) (hfg : ∀ i ∈ s, (f i).degree ≤ (g i : WithBot ℕ)) :
    (∏ i ∈ s, f i).degree ≤ ((∑ i ∈ s, g i : ℕ) : WithBot ℕ) ∧
      (∏ i ∈ s, f i).coeff (∑ i ∈ s, g i) = ∏ i ∈ s, (f i).coeff (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [Polynomial.degree_one]
  | insert a s ha ih =>
    have hfa : (f a).degree ≤ (g a : WithBot ℕ) := hfg a (Finset.mem_insert_self a s)
    have hs := ih fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha]
    have hstep := degree_mul_le_and_coeff_add hfa hs.1
    exact ⟨hstep.1, hstep.2.trans (by rw [hs.2])⟩

private lemma linearFactor_eq (n : ℕ) (ν : ℕ × ℕ) :
    (2 * Polynomial.X + 1) * Polynomial.C (ellCoeff n ν : ℤ) -
        Polynomial.C ((ellCoeff n ν : ℤ) ^ 2) =
      Polynomial.C ((ellCoeff n ν : ℤ) - (ellCoeff n ν : ℤ) ^ 2) +
        Polynomial.C (2 * (ellCoeff n ν : ℤ)) * Polynomial.X := by
  simp only [map_sub, map_mul, map_ofNat]
  ring

private lemma degree_linearFactor_le (n : ℕ) (ν : ℕ × ℕ) :
    ((2 * Polynomial.X + 1) * Polynomial.C (ellCoeff n ν : ℤ) -
      Polynomial.C ((ellCoeff n ν : ℤ) ^ 2)).degree ≤ ((1 : ℕ) : WithBot ℕ) := by
  rw [linearFactor_eq]
  refine (Polynomial.degree_add_le _ _).trans (max_le ?_ ?_)
  · exact Polynomial.degree_C_le.trans (by decide)
  · exact Polynomial.degree_C_mul_X_le _

/-- The degree of `lambdaEntryPoly n μ ν` is at most `μ.2`. -/
theorem degree_lambdaEntryPoly_le (n : ℕ) (μ ν : ℕ × ℕ) :
    (lambdaEntryPoly n μ ν).degree ≤ (μ.2 : WithBot ℕ) := by
  have hpow := (degree_pow_le_and_coeff (degree_linearFactor_le n ν) μ.2).1
  have hc : (Polynomial.C ((ν.1 + ν.2 : ℤ) ^ (μ.1 - μ.2))).degree ≤ ((0 : ℕ) : WithBot ℕ) :=
    Polynomial.degree_C_le
  have hmul := (degree_mul_le_and_coeff_add (a := μ.2) (b := 0) hpow hc).1
  simpa only [lambdaEntryPoly, Nat.add_zero] using hmul

/-- The `natDegree` of `lambdaEntryPoly n μ ν` is at most `μ.2`. -/
theorem natDegree_lambdaEntryPoly_le (n : ℕ) (μ ν : ℕ × ℕ) :
    (lambdaEntryPoly n μ ν).natDegree ≤ μ.2 :=
  Polynomial.natDegree_le_of_degree_le (degree_lambdaEntryPoly_le n μ ν)

@[simp]
theorem coeff_lambdaEntryPoly_snd (n : ℕ) (μ ν : ℕ × ℕ) :
    (lambdaEntryPoly n μ ν).coeff μ.2 = scalarEntry n μ ν := by
  have hpow := degree_pow_le_and_coeff (degree_linearFactor_le n ν) μ.2
  have hq_coeff : ((2 * Polynomial.X + 1) * Polynomial.C (ellCoeff n ν : ℤ) -
      Polynomial.C ((ellCoeff n ν : ℤ) ^ 2)).coeff 1 = 2 * (ellCoeff n ν : ℤ) := by
    rw [linearFactor_eq, Polynomial.coeff_add, Polynomial.coeff_C_of_ne_zero one_ne_zero,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one, zero_add]
  have hc : (Polynomial.C ((ν.1 + ν.2 : ℤ) ^ (μ.1 - μ.2))).degree ≤ ((0 : ℕ) : WithBot ℕ) :=
    Polynomial.degree_C_le
  have hmul := (degree_mul_le_and_coeff_add (a := μ.2) (b := 0) hpow.1 hc).2
  rw [Nat.add_zero, Polynomial.coeff_C_zero, hpow.2, hq_coeff] at hmul
  exact hmul

/-- When `scalarEntry n μ ν ≠ 0`, `lambdaEntryPoly n μ ν` has exact `natDegree` equal to `μ.2`. -/
theorem natDegree_lambdaEntryPoly_of_scalarEntry_ne_zero {n : ℕ} {μ ν : ℕ × ℕ}
    (h : scalarEntry n μ ν ≠ 0) : (lambdaEntryPoly n μ ν).natDegree = μ.2 :=
  le_antisymm (natDegree_lambdaEntryPoly_le n μ ν)
    (Polynomial.le_natDegree_of_ne_zero (by simpa using h))

/-- When `scalarEntry n μ ν ≠ 0`, the leading coefficient of `lambdaEntryPoly n μ ν` is
`scalarEntry n μ ν`. -/
theorem leadingCoeff_lambdaEntryPoly_of_scalarEntry_ne_zero {n : ℕ} {μ ν : ℕ × ℕ}
    (h : scalarEntry n μ ν ≠ 0) :
    (lambdaEntryPoly n μ ν).leadingCoeff = scalarEntry n μ ν := by
  rw [Polynomial.leadingCoeff, natDegree_lambdaEntryPoly_of_scalarEntry_ne_zero h,
    coeff_lambdaEntryPoly_snd]

/-! ### Square matrices `M_d` and `M_d'` and leading-coefficient factorization -/

/-- Square polynomial matrix `M_d` over `ℤ[X]`, indexed by `↥(lambdaSet d n)` with columns
paired with `↥(dualLambdaSet d n)` via the order-preserving bijection `lambdaEquivDualLambda`. -/
noncomputable def matrixMd (d n : ℕ) :
    Matrix ↥(lambdaSet d n) ↥(lambdaSet d n) (Polynomial ℤ) :=
  Matrix.of fun μ μ' ↦ lambdaEntryPoly n μ.1 (lambdaEquivDualLambda d n μ').1

theorem matrixMd_def (d n : ℕ) :
    matrixMd d n =
      Matrix.of fun μ μ' ↦ lambdaEntryPoly n μ.1 (lambdaEquivDualLambda d n μ').1 := rfl

@[simp]
theorem matrixMd_apply (d n : ℕ) (μ μ' : ↥(lambdaSet d n)) :
    matrixMd d n μ μ' = lambdaEntryPoly n μ.1 (lambdaEquivDualLambda d n μ').1 := rfl

/-- Entry of `matrixMd` at column `(lambdaEquivDualLambda d n).symm ν`. -/
theorem matrixMd_symm_apply (d n : ℕ) (μ : ↥(lambdaSet d n)) (ν : ↥(dualLambdaSet d n)) :
    matrixMd d n μ ((lambdaEquivDualLambda d n).symm ν) = lambdaEntryPoly n μ.1 ν.1 := by
  simp

/-- Square scalar matrix `M_d'` over `ℤ` of degree-`μ.2` leading coefficients of `M_d`. -/
def matrixMdScalar (d n : ℕ) : Matrix ↥(lambdaSet d n) ↥(lambdaSet d n) ℤ :=
  Matrix.of fun μ μ' ↦ scalarEntry n μ.1 (lambdaEquivDualLambda d n μ').1

theorem matrixMdScalar_def (d n : ℕ) :
    matrixMdScalar d n =
      Matrix.of fun μ μ' ↦ scalarEntry n μ.1 (lambdaEquivDualLambda d n μ').1 := rfl

@[simp]
theorem matrixMdScalar_apply (d n : ℕ) (μ μ' : ↥(lambdaSet d n)) :
    matrixMdScalar d n μ μ' = scalarEntry n μ.1 (lambdaEquivDualLambda d n μ').1 := rfl

/-- Entry of `matrixMdScalar` at column `(lambdaEquivDualLambda d n).symm ν`. -/
theorem matrixMdScalar_symm_apply (d n : ℕ) (μ : ↥(lambdaSet d n)) (ν : ↥(dualLambdaSet d n)) :
    matrixMdScalar d n μ ((lambdaEquivDualLambda d n).symm ν) = scalarEntry n μ.1 ν.1 := by
  simp

private lemma lambdaEquivDualLambda_lambdaOrderEquiv (d n : ℕ)
    (k : Fin (lambdaSet d n).card) :
    lambdaEquivDualLambda d n (lambdaOrderEquiv d n k) =
      dualLambdaOrderEquiv d n (Fin.cast (card_lambdaSet_eq_card_dualLambdaSet d n) k) := by
  let eFin : Fin (dualLambdaSet d n).card ≃ Fin (lambdaSet d n).card :=
    ⟨Fin.cast (card_lambdaSet_eq_card_dualLambdaSet d n).symm,
      Fin.cast (card_lambdaSet_eq_card_dualLambdaSet d n),
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  let g : Fin (lambdaSet d n).card ≃o Fin (lambdaSet d n).card :=
    { toEquiv := (lambdaOrderEquiv d n).trans
        ((lambdaEquivDualLambda d n).trans ((dualLambdaOrderEquiv d n).symm.trans eFin))
      map_rel_iff' := by
        intro i j
        simp only [Equiv.trans_apply, eFin, Equiv.coe_fn_mk, Fin.cast_le_cast]
        rw [← dualLambdaLE_dualLambdaOrderEquiv_iff]
        simp only [Equiv.apply_symm_apply, dualLambdaLE_lambdaEquivDualLambda_iff,
          lambdaLE_lambdaOrderEquiv_iff] }
  have hg : g = OrderIso.refl _ := Subsingleton.elim _ _
  have hgk : eFin ((dualLambdaOrderEquiv d n).symm
      (lambdaEquivDualLambda d n (lambdaOrderEquiv d n k))) = k :=
    congrArg (fun f : Fin (lambdaSet d n).card ≃o _ ↦ f k) hg
  have hcast : (dualLambdaOrderEquiv d n).symm
      (lambdaEquivDualLambda d n (lambdaOrderEquiv d n k)) =
      Fin.cast (card_lambdaSet_eq_card_dualLambdaSet d n) k :=
    eFin.eq_symm_apply.mpr hgk
  exact (dualLambdaOrderEquiv d n).symm_apply_eq.mp hcast

/-- Reindexing `matrixMd d n` along `lambdaOrderEquiv d n` yields the `Fin`-indexed matrix whose
rows and columns are enumerated in increasing `lambdaLE` and `dualLambdaLE` order. -/
theorem reindex_lambdaOrderEquiv_matrixMd_apply (d n : ℕ)
    (i k : Fin (lambdaSet d n).card) :
    Matrix.reindex (lambdaOrderEquiv d n).symm (lambdaOrderEquiv d n).symm (matrixMd d n) i k =
      lambdaEntryPoly n (lambdaOrderEquiv d n i).1
        (dualLambdaOrderEquiv d n (Fin.cast (card_lambdaSet_eq_card_dualLambdaSet d n) k)).1 := by
  simp [lambdaEquivDualLambda_lambdaOrderEquiv]

/-- Reindexing `matrixMdScalar d n` along `lambdaOrderEquiv d n` yields the `Fin`-indexed scalar
matrix ordered by `lambdaLE` and `dualLambdaLE`. -/
theorem reindex_lambdaOrderEquiv_matrixMdScalar_apply (d n : ℕ)
    (i k : Fin (lambdaSet d n).card) :
    Matrix.reindex (lambdaOrderEquiv d n).symm (lambdaOrderEquiv d n).symm
        (matrixMdScalar d n) i k =
      scalarEntry n (lambdaOrderEquiv d n i).1
        (dualLambdaOrderEquiv d n (Fin.cast (card_lambdaSet_eq_card_dualLambdaSet d n) k)).1 := by
  simp [lambdaEquivDualLambda_lambdaOrderEquiv]

private lemma coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℤ) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Polynomial.coeff_add, ih, Finset.sum_insert ha]

/-- The polynomial degree of `(matrixMd d n).det` is at most `∑ μ ∈ lambdaSet d n, μ.2`. -/
theorem degree_det_matrixMd_le (d n : ℕ) :
    (matrixMd d n).det.degree ≤ ((∑ μ ∈ lambdaSet d n, μ.2 : ℕ) : WithBot ℕ) := by
  rw [Matrix.det_apply]
  refine (Polynomial.degree_sum_le _ _).trans (Finset.sup_le fun σ _ ↦ ?_)
  refine (Polynomial.degree_smul_le _ _).trans ?_
  have hsum : ∑ μ : ↥(lambdaSet d n), (σ μ).1.2 = ∑ μ ∈ lambdaSet d n, μ.2 := by
    rw [Equiv.sum_comp σ fun x : ↥(lambdaSet d n) ↦ x.1.2,
      Finset.sum_coe_sort (s := lambdaSet d n) (f := Prod.snd)]
  rw [← hsum]
  exact (degree_prod_le_and_coeff_sum Finset.univ
    (fun μ : ↥(lambdaSet d n) ↦ matrixMd d n (σ μ) μ)
    (fun μ : ↥(lambdaSet d n) ↦ (σ μ).1.2)
    fun μ _ ↦ degree_lambdaEntryPoly_le n (σ μ).1 _).1

/-- The `natDegree` of `(matrixMd d n).det` is at most `∑ μ ∈ lambdaSet d n, μ.2`. -/
theorem natDegree_det_matrixMd_le (d n : ℕ) :
    (matrixMd d n).det.natDegree ≤ ∑ μ ∈ lambdaSet d n, μ.2 :=
  Polynomial.natDegree_le_of_degree_le (degree_det_matrixMd_le d n)

/-- The coefficient of `(matrixMd d n).det` at degree `∑ μ ∈ lambdaSet d n, μ.2` equals
`(matrixMdScalar d n).det`. -/
theorem coeff_det_matrixMd_sum_snd (d n : ℕ) :
    (matrixMd d n).det.coeff (∑ μ ∈ lambdaSet d n, μ.2) = (matrixMdScalar d n).det := by
  rw [Matrix.det_apply, Matrix.det_apply, coeff_finset_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [AddMonoidAlgebra.coeff_smul_apply]
  congr 1
  have hsum : ∑ μ : ↥(lambdaSet d n), (σ μ).1.2 = ∑ μ ∈ lambdaSet d n, μ.2 := by
    rw [Equiv.sum_comp σ fun x : ↥(lambdaSet d n) ↦ x.1.2,
      Finset.sum_coe_sort (s := lambdaSet d n) (f := Prod.snd)]
  rw [← hsum, (degree_prod_le_and_coeff_sum Finset.univ
    (fun μ : ↥(lambdaSet d n) ↦ matrixMd d n (σ μ) μ)
    (fun μ : ↥(lambdaSet d n) ↦ (σ μ).1.2)
    fun μ _ ↦ degree_lambdaEntryPoly_le n (σ μ).1 _).2]
  exact Finset.prod_congr rfl fun μ _ ↦ coeff_lambdaEntryPoly_snd n (σ μ).1 _

/-- If `(matrixMdScalar d n).det ≠ 0`, then `(matrixMd d n).det` has `natDegree` equal to
`∑ μ ∈ lambdaSet d n, μ.2`. -/
theorem natDegree_det_matrixMd_of_ne_zero {d n : ℕ} (hdet : (matrixMdScalar d n).det ≠ 0) :
    (matrixMd d n).det.natDegree = ∑ μ ∈ lambdaSet d n, μ.2 :=
  le_antisymm (natDegree_det_matrixMd_le d n)
    (Polynomial.le_natDegree_of_ne_zero (by rwa [coeff_det_matrixMd_sum_snd]))

/-- If `(matrixMdScalar d n).det ≠ 0`, then the leading coefficient of `(matrixMd d n).det` is
`(matrixMdScalar d n).det`. -/
theorem leadingCoeff_det_matrixMd_of_ne_zero {d n : ℕ} (hdet : (matrixMdScalar d n).det ≠ 0) :
    (matrixMd d n).det.leadingCoeff = (matrixMdScalar d n).det := by
  rw [Polynomial.leadingCoeff, natDegree_det_matrixMd_of_ne_zero hdet, coeff_det_matrixMd_sum_snd]

/-- If `(matrixMdScalar d n).det ≠ 0`, then `(matrixMd d n).det` over `ℚ[X]` factors as
`(matrixMdScalar d n).det * p` for a monic polynomial `p ∈ ℚ[X]` of degree
`∑ μ ∈ lambdaSet d n, μ.2`. -/
theorem det_matrixMd_eq_det_matrixMdScalar_mul_monic {d n : ℕ}
    (hdet : (matrixMdScalar d n).det ≠ 0) :
    ∃ p : Polynomial ℚ, p.Monic ∧ p.natDegree = ∑ μ ∈ lambdaSet d n, μ.2 ∧
      ((matrixMd d n).det).map (Int.castRingHom ℚ) =
        Polynomial.C ((matrixMdScalar d n).det : ℚ) * p := by
  set Q : Polynomial ℚ := ((matrixMd d n).det).map (Int.castRingHom ℚ)
  set c : ℚ := ((matrixMdScalar d n).det : ℚ)
  have hc : c ≠ 0 := Int.cast_ne_zero.mpr hdet
  have hQ_deg : Q.natDegree = ∑ μ ∈ lambdaSet d n, μ.2 := by
    rw [← natDegree_det_matrixMd_of_ne_zero hdet]
    refine Polynomial.natDegree_map_of_leadingCoeff_ne_zero (Int.castRingHom ℚ) ?_
    rw [leadingCoeff_det_matrixMd_of_ne_zero hdet]
    exact hc
  have hQ_lead : Q.leadingCoeff = c := by
    rw [Polynomial.leadingCoeff, hQ_deg, Polynomial.coeff_map, coeff_det_matrixMd_sum_snd]
    rfl
  refine ⟨Polynomial.C c⁻¹ * Q, ?_, ?_, ?_⟩
  · rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hQ_lead,
      inv_mul_cancel₀ hc]
  · rw [Polynomial.natDegree_C_mul (inv_ne_zero hc), hQ_deg]
  · rw [← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hc, Polynomial.C_1, one_mul]

/-! ### Complete homogeneous symmetric sums `S_{μ, ν, j}` -/

/-- Complete homogeneous symmetric polynomial of degree `m` evaluated on a list of integers. -/
def compHomogSym : List ℤ → ℕ → ℤ
  | [], 0 => 1
  | [], _ + 1 => 0
  | x :: xs, m => ∑ k ∈ Finset.range (m + 1), x ^ (m - k) * compHomogSym xs k

@[simp]
theorem compHomogSym_nil_zero : compHomogSym [] 0 = 1 := rfl

@[simp]
theorem compHomogSym_nil_succ (m : ℕ) : compHomogSym [] (m + 1) = 0 := rfl

theorem compHomogSym_cons (x : ℤ) (xs : List ℤ) (m : ℕ) :
    compHomogSym (x :: xs) m = ∑ k ∈ Finset.range (m + 1), x ^ (m - k) * compHomogSym xs k := rfl

@[simp]
theorem compHomogSym_zero (xs : List ℤ) : compHomogSym xs 0 = 1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [compHomogSym_cons, ih]

@[simp]
theorem compHomogSym_singleton (x : ℤ) (m : ℕ) : compHomogSym [x] m = x ^ m := by
  rw [compHomogSym_cons, Finset.sum_range_succ']
  simp

@[simp]
theorem compHomogSym_pair (a b : ℤ) (m : ℕ) :
    compHomogSym [a, b] m = ∑ k ∈ Finset.range (m + 1), a ^ (m - k) * b ^ k := by
  rw [compHomogSym_cons]
  simp only [compHomogSym_singleton]

private lemma pow_sub_pow_eq_sub_mul_compHomogSym (a b : ℤ) (m : ℕ) :
    b ^ (m + 1) - a ^ (m + 1) = (b - a) * compHomogSym [a, b] m := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    have hrec : compHomogSym [a, b] (m + 1) = a * compHomogSym [a, b] m + b ^ (m + 1) := by
      rw [compHomogSym_pair, Finset.sum_range_succ, compHomogSym_pair, Finset.mul_sum]
      simp only [Nat.sub_self, pow_zero, one_mul]
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      have hexp : m + 1 - k = (m - k) + 1 := by omega
      rw [hexp, pow_succ']
      ring
    calc
      b ^ (m + 2) - a ^ (m + 2)
          = a * (b ^ (m + 1) - a ^ (m + 1)) + (b - a) * b ^ (m + 1) := by ring
      _ = a * ((b - a) * compHomogSym [a, b] m) + (b - a) * b ^ (m + 1) := by rw [ih]
      _ = (b - a) * (a * compHomogSym [a, b] m + b ^ (m + 1)) := by ring
      _ = (b - a) * compHomogSym [a, b] (m + 1) := by rw [hrec]

/-- Divided-difference recurrence for `compHomogSym` under replacing the last variable `a`
by `b`. -/
theorem compHomogSym_append_sub (xs : List ℤ) (a b : ℤ) (m : ℕ) :
    compHomogSym (xs ++ [b]) (m + 1) - compHomogSym (xs ++ [a]) (m + 1) =
      (b - a) * compHomogSym (xs ++ [a, b]) m := by
  induction xs generalizing m with
  | nil =>
    simp only [List.nil_append, compHomogSym_singleton]
    exact pow_sub_pow_eq_sub_mul_compHomogSym a b m
  | cons x xs ih =>
    simp only [List.cons_append, compHomogSym_cons]
    rw [Finset.sum_range_succ' _ (m + 1), Finset.sum_range_succ' _ (m + 1)]
    simp only [Nat.sub_zero, compHomogSym_zero, mul_one]
    rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hsub : m + 1 - (r + 1) = m - r := Nat.succ_sub_succ_eq_sub m r
    rw [hsub, ← mul_sub, ih r]
    ring

/-- Symmetric sum `S_{μ, ν, j}` defined as the complete homogeneous symmetric polynomial of degree
`μ.2 - j` in `(ℓ_{ν_{(0)}}, ..., ℓ_{ν_{(j-1)}}, ℓ_ν)` for `j ≤ μ.2` (and `0` for `μ.2 < j`). -/
def symSumS (n : ℕ) (μ ν : ℕ × ℕ) (j : ℕ) : ℤ :=
  if j ≤ μ.2 then
    compHomogSym
      ((List.range j).map (fun r ↦ (ellCoeff n (nuProj ν r) : ℤ)) ++ [(ellCoeff n ν : ℤ)])
      (μ.2 - j)
  else 0

theorem symSumS_def (n : ℕ) (μ ν : ℕ × ℕ) (j : ℕ) :
    symSumS n μ ν j =
      if j ≤ μ.2 then
        compHomogSym
          ((List.range j).map (fun r ↦ (ellCoeff n (nuProj ν r) : ℤ)) ++ [(ellCoeff n ν : ℤ)])
          (μ.2 - j)
      else 0 := rfl

@[simp]
theorem symSumS_zero (n : ℕ) (μ ν : ℕ × ℕ) :
    symSumS n μ ν 0 = (ellCoeff n ν : ℤ) ^ μ.2 := by
  simp [symSumS]

/-- When `μ.2 = j`, `symSumS n μ ν j = 1`. -/
theorem symSumS_of_snd_eq {n : ℕ} {μ ν : ℕ × ℕ} {j : ℕ} (h : μ.2 = j) :
    symSumS n μ ν j = 1 := by
  subst h
  simp [symSumS]

@[simp]
theorem symSumS_diag (n : ℕ) (μ₁ : ℕ) (ν : ℕ × ℕ) (j : ℕ) :
    symSumS n (μ₁, j) ν j = 1 :=
  symSumS_of_snd_eq rfl

/-- When `μ.2 < j`, `symSumS n μ ν j = 0`. -/
theorem symSumS_eq_zero_of_lt {n : ℕ} {μ ν : ℕ × ℕ} {j : ℕ} (h : μ.2 < j) :
    symSumS n μ ν j = 0 := by
  simp [symSumS, Nat.not_le_of_gt h]

/-- Explicit single-sum formula for `symSumS` at `j = 1` when `1 ≤ μ.2`. -/
theorem symSumS_one {n : ℕ} {μ ν : ℕ × ℕ} (h : 1 ≤ μ.2) :
    symSumS n μ ν 1 =
      ∑ t ∈ Finset.range μ.2,
        (ellCoeff n (nuProj ν 0) : ℤ) ^ (μ.2 - 1 - t) * (ellCoeff n ν : ℤ) ^ t := by
  have hrange : μ.2 - 1 + 1 = μ.2 := by omega
  simp [symSumS, h, List.range_one, hrange]

/-- Divided-difference identity
`S_{μ, ν, j} - S_{μ, ν_{(j)}, j} = (ℓ_ν - ℓ_{ν_{(j)}}) S_{μ, ν, j+1}`
whenever `j ≤ (ν.1 + ν.2) / 2`. -/
theorem symSumS_sub_nuProj_of_le (n : ℕ) (μ : ℕ × ℕ) {ν : ℕ × ℕ} {j : ℕ}
    (hj : j ≤ (ν.1 + ν.2) / 2) :
    symSumS n μ ν j - symSumS n μ (nuProj ν j) j =
      ((ellCoeff n ν : ℤ) - (ellCoeff n (nuProj ν j) : ℤ)) * symSumS n μ ν (j + 1) := by
  by_cases hlt : μ.2 < j
  · rw [symSumS_eq_zero_of_lt hlt, symSumS_eq_zero_of_lt hlt,
      symSumS_eq_zero_of_lt (Nat.lt_succ_of_lt hlt), sub_self, mul_zero]
  · by_cases heq : μ.2 = j
    · rw [symSumS_of_snd_eq heq, symSumS_of_snd_eq heq,
        symSumS_eq_zero_of_lt (by omega), sub_self, mul_zero]
    · have hj1 : j + 1 ≤ μ.2 := by omega
      have hj_le : j ≤ μ.2 := by omega
      have hm : μ.2 - j = (μ.2 - (j + 1)) + 1 := by omega
      have hlist : (List.range j).map (fun r ↦ (ellCoeff n (nuProj (nuProj ν j) r) : ℤ)) =
          (List.range j).map (fun r ↦ (ellCoeff n (nuProj ν r) : ℤ)) :=
        List.map_congr_left fun r _ ↦ by rw [nuProj_nuProj hj r]
      have hlist_succ : (List.range (j + 1)).map (fun r ↦ (ellCoeff n (nuProj ν r) : ℤ)) ++
          [(ellCoeff n ν : ℤ)] =
          (List.range j).map (fun r ↦ (ellCoeff n (nuProj ν r) : ℤ)) ++
            [(ellCoeff n (nuProj ν j) : ℤ), (ellCoeff n ν : ℤ)] := by
        rw [List.range_succ, List.map_append, List.map_singleton, List.append_assoc]
        rfl
      simp only [symSumS, hj_le, hj1, ↓reduceIte, hlist, hlist_succ, hm]
      exact compHomogSym_append_sub _ _ _ _

/-- Divided-difference identity
`S_{μ, ν, j} - S_{μ, ν_{(j)}, j} = (ℓ_ν - ℓ_{ν_{(j)}}) S_{μ, ν, j+1}`
for `ν ∈ dualLambdaSub d n j`. -/
theorem symSumS_sub_nuProj {d n j : ℕ} (μ : ℕ × ℕ) {ν : ℕ × ℕ}
    (hν : ν ∈ dualLambdaSub d n j) :
    symSumS n μ ν j - symSumS n μ (nuProj ν j) j =
      ((ellCoeff n ν : ℤ) - (ellCoeff n (nuProj ν j) : ℤ)) * symSumS n μ ν (j + 1) := by
  have hν_le := (mem_dualLambdaSub_iff.mp hν).2
  exact symSumS_sub_nuProj_of_le n μ (by omega)

/-! ### Integer Vandermonde blocks and reduced matrices `N_j` -/

/-- Integer Vandermonde matrix `V(a, a + 1, ..., b)` of size `(b + 1 - a) × (b + 1 - a)` with
`(i, k)`-entry `(a + k)^i` (the transpose of `Matrix.vandermonde`). -/
def vandermondeNat (a b : ℕ) : Matrix (Fin (b + 1 - a)) (Fin (b + 1 - a)) ℤ :=
  (Matrix.vandermonde fun k : Fin (b + 1 - a) ↦ (a + k.val : ℤ))ᵀ

theorem vandermondeNat_def (a b : ℕ) :
    vandermondeNat a b = (Matrix.vandermonde fun k : Fin (b + 1 - a) ↦ (a + k.val : ℤ))ᵀ := rfl

@[simp]
theorem vandermondeNat_apply (a b : ℕ) (i k : Fin (b + 1 - a)) :
    vandermondeNat a b i k = (a + k.val : ℤ) ^ i.val := by
  simp [vandermondeNat]

/-- Product formula for the determinant of `vandermondeNat a b`. -/
theorem det_vandermondeNat (a b : ℕ) :
    (vandermondeNat a b).det =
      ∏ i : Fin (b + 1 - a), ∏ j ∈ Finset.Iio i, ((a + i.val : ℤ) - (a + j.val : ℤ)) := by
  rw [vandermondeNat_def, Matrix.det_transpose, Matrix.det_vandermonde]
  exact Finset.prod_comm' fun j i ↦ by simp

/-- The determinant of `vandermondeNat a b` is strictly positive for all `a, b : ℕ`. -/
theorem det_vandermondeNat_pos (a b : ℕ) : 0 < (vandermondeNat a b).det := by
  rw [det_vandermondeNat]
  refine Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j hj ↦ ?_
  rw [Finset.mem_Iio, Fin.lt_def] at hj
  omega

/-- The determinant of `vandermondeNat a b` is nonzero for all `a, b : ℕ`. -/
theorem det_vandermondeNat_ne_zero (a b : ℕ) : (vandermondeNat a b).det ≠ 0 :=
  (det_vandermondeNat_pos a b).ne'

/-- Reduced square scalar matrix `N_j` over `ℤ` indexed by `↥(lambdaSub d n j)` for
`j ≤ min (d / 2) n`. -/
def matrixNj (d n j : ℕ) (hj : j ≤ min (d / 2) n) :
    Matrix ↥(lambdaSub d n j) ↥(lambdaSub d n j) ℤ :=
  Matrix.of fun μ μ' ↦
    let ν := (lambdaSubEquivDualLambdaSub d n j hj μ').1
    2 ^ (μ.1.2 - j) * (ν.1 + ν.2 : ℤ) ^ (μ.1.1 - μ.1.2) * symSumS n μ.1 ν j

theorem matrixNj_def (d n j : ℕ) (hj : j ≤ min (d / 2) n) :
    matrixNj d n j hj = Matrix.of fun μ μ' ↦
      let ν := (lambdaSubEquivDualLambdaSub d n j hj μ').1
      2 ^ (μ.1.2 - j) * (ν.1 + ν.2 : ℤ) ^ (μ.1.1 - μ.1.2) * symSumS n μ.1 ν j := rfl

@[simp]
theorem matrixNj_apply (d n j : ℕ) (hj : j ≤ min (d / 2) n)
    (μ μ' : ↥(lambdaSub d n j)) :
    matrixNj d n j hj μ μ' =
      2 ^ (μ.1.2 - j) *
        ((lambdaSubEquivDualLambdaSub d n j hj μ').1.1 +
          (lambdaSubEquivDualLambdaSub d n j hj μ').1.2 : ℤ) ^ (μ.1.1 - μ.1.2) *
        symSumS n μ.1 (lambdaSubEquivDualLambdaSub d n j hj μ').1 j := by
  simp [matrixNj]

/-- At `j = 0`, `(matrixNj d n 0 _).det` equals `(matrixMdScalar d n).det`. -/
theorem det_matrixNj_zero (d n : ℕ) :
    (matrixNj d n 0 (Nat.zero_le _)).det = (matrixMdScalar d n).det := by
  let e : ↥(lambdaSub d n 0) ≃ ↥(lambdaSet d n) :=
    Equiv.subtypeEquivRight fun μ ↦ by simp
  have hre : Matrix.reindex e e (matrixNj d n 0 (Nat.zero_le _)) = matrixMdScalar d n := by
    ext μ μ'
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, matrixNj_apply, Nat.sub_zero,
      symSumS_zero, matrixMdScalar_apply, scalarEntry_def]
    have hval := lambdaSubEquivDualLambdaSub_zero_apply_val (e.symm μ')
    have heμ : (e.symm μ).1 = μ.1 := rfl
    have heμ' : ⟨(e.symm μ').1, lambdaSub_subset_lambdaSet d n 0 (e.symm μ').2⟩ = μ' :=
      Subtype.ext rfl
    rw [hval, heμ, heμ', mul_pow]
    ring
  rw [← hre, Matrix.det_reindex_self]

/-- Boundary-first decomposition equivalence
`Fin (d + 1 - 2 * j) ⊕ ↥(lambdaSub d n (j + 1)) ≃ ↥(lambdaSub d n j)` for `j ≤ min (d / 2) n`. -/
private def lambdaSubBlockEquiv (d n j : ℕ) (hj : j ≤ min (d / 2) n) :
    Fin (d + 1 - 2 * j) ⊕ ↥(lambdaSub d n (j + 1)) ≃ ↥(lambdaSub d n j) where
  toFun
    | Sum.inl k =>
      ⟨(j + k.val, j), boundaryLambda_subset_lambdaSub hj (by
        rw [mem_boundaryLambda_iff]
        exact ⟨by omega, by omega, rfl⟩)⟩
    | Sum.inr μ => ⟨μ.1, lambdaSub_succ_subset d n j μ.2⟩
  invFun x :=
    if h : x.1.2 = j then
      Sum.inl ⟨x.1.1 - j, by
        have hx := (mem_lambdaSub_iff.mp x.2).1
        rw [mem_lambdaSet_iff] at hx
        omega⟩
    else
      Sum.inr ⟨x.1, by
        have hx := mem_lambdaSub_iff.mp x.2
        exact mem_lambdaSub_iff.mpr ⟨hx.1, by omega⟩⟩
  left_inv x := by
    rcases x with k | μ
    · simp
    · have hμ := (mem_lambdaSub_iff.mp μ.2).2
      have hne : μ.1.2 ≠ j := by omega
      simp [hne]
  right_inv x := by
    by_cases h : x.1.2 = j
    · simp only [h, ↓reduceDIte]
      have hx := (mem_lambdaSet_iff.mp (mem_lambdaSub_iff.mp x.2).1).1
      apply Subtype.ext
      change (j + (x.1.1 - j), j) = x.1
      exact Prod.ext (by omega) h.symm
    · simp [h]

private lemma lambdaSubEquivDualLambdaSub_inl_val {d n j : ℕ} (hj : j ≤ min (d / 2) n)
    (k : Fin (d + 1 - 2 * j)) :
    (lambdaSubEquivDualLambdaSub d n j hj (lambdaSubBlockEquiv d n j hj (Sum.inl k))).1 =
      nuProj (j + k.val, j) j := by
  have hmem : (j + k.val, j) ∈ boundaryLambda d n j := by
    rw [mem_boundaryLambda_iff]
    exact ⟨by omega, by omega, rfl⟩
  exact lambdaSubEquivDualLambdaSub_boundary_apply_val hj hmem

private lemma lambdaSubEquivDualLambdaSub_inr_val {d n j : ℕ} (hj : j < min (d / 2) n)
    (μ' : ↥(lambdaSub d n (j + 1))) :
    (lambdaSubEquivDualLambdaSub d n j hj.le (lambdaSubBlockEquiv d n j hj.le (Sum.inr μ'))).1 =
      (lambdaSubEquivDualLambdaSub d n (j + 1) hj μ').1 :=
  lambdaSubEquivDualLambdaSub_step_apply_val hj.le μ'.2

/-- Column-reduction determinant recurrence relating `(matrixNj d n j _).det` to
`(vandermondeNat (2 * j) d).det` and `(matrixNj d n (j + 1) _).det` for `j < min (d / 2) n`. -/
theorem det_matrixNj_step {d n j : ℕ} (hj : j < min (d / 2) n) :
    (matrixNj d n j hj.le).det =
      (vandermondeNat (2 * j) d).det * (matrixNj d n (j + 1) hj).det *
        ∏ ν ∈ dualLambdaSub d n (j + 1),
          (2 * ((ellCoeff n ν : ℤ) - (ellCoeff n (nuProj ν j) : ℤ))) := by
  classical
  let e := lambdaSubBlockEquiv d n j hj.le
  let A := Matrix.reindex e.symm e.symm (matrixNj d n j hj.le)
  have hAdet : (matrixNj d n j hj.le).det = A.det := (Matrix.det_reindex_self e.symm _).symm
  let colIdx : ↥(lambdaSub d n (j + 1)) → Fin (d + 1 - 2 * j) := fun μ' ↦
    ⟨(lambdaSubEquivDualLambdaSub d n (j + 1) hj μ').1.1 +
      (lambdaSubEquivDualLambdaSub d n (j + 1) hj μ').1.2 - 2 * j, by
      have hν := (lambdaSubEquivDualLambdaSub d n (j + 1) hj μ').2
      rw [mem_dualLambdaSub_iff_two_mul_le, mem_dualLambdaSet_iff] at hν
      omega⟩
  let E : Matrix (Fin (d + 1 - 2 * j)) ↥(lambdaSub d n (j + 1)) ℤ :=
    Matrix.of fun k μ' ↦ if k = colIdx μ' then 1 else 0
  let U : Matrix (Fin (d + 1 - 2 * j) ⊕ ↥(lambdaSub d n (j + 1)))
      (Fin (d + 1 - 2 * j) ⊕ ↥(lambdaSub d n (j + 1))) ℤ :=
    Matrix.fromBlocks 1 (-E) 0 1
  have hUdet : U.det = 1 := by
    simp [U]
  have hmulE : ∀ {R_idx : Type} (M : Matrix R_idx (Fin (d + 1 - 2 * j)) ℤ),
      M * E = Matrix.of fun r μ' ↦ M r (colIdx μ') := by
    intro R_idx M
    ext r μ'
    simp [Matrix.mul_apply, E]
  have hA₁₁ : A.toBlocks₁₁ = vandermondeNat (2 * j) d := by
    ext i k
    change matrixNj d n j hj.le (e (Sum.inl i)) (e (Sum.inl k)) = _
    rw [matrixNj_apply, lambdaSubEquivDualLambdaSub_inl_val hj.le k]
    have he_row : (e (Sum.inl i)).1 = (j + i.val, j) := rfl
    have hsz : (nuProj (j + k.val, j) j).1 + (nuProj (j + k.val, j) j).2 = 2 * j + k.val := by
      rw [nuProj_partSize (by omega)]
      omega
    have hcast : ((nuProj (j + k.val, j) j).1 : ℤ) + ((nuProj (j + k.val, j) j).2 : ℤ) =
        (2 * j + k.val : ℤ) := by exact_mod_cast hsz
    rw [he_row, hcast]
    simp [vandermondeNat_apply, show j + i.val - j = i.val by omega]
  have htop : A.toBlocks₁₂ - A.toBlocks₁₁ * E = 0 := by
    rw [hmulE, hA₁₁]
    ext i μ'
    simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.zero_apply, vandermondeNat_apply]
    change matrixNj d n j hj.le (e (Sum.inl i)) (e (Sum.inr μ')) -
      (2 * (j : ℤ) + ((colIdx μ').val : ℤ)) ^ i.val = 0
    rw [matrixNj_apply, lambdaSubEquivDualLambdaSub_inr_val hj μ']
    have hν := (lambdaSubEquivDualLambdaSub d n (j + 1) hj μ').2
    set ν := (lambdaSubEquivDualLambdaSub d n (j + 1) hj μ').1
    change ν ∈ dualLambdaSub d n (j + 1) at hν
    rw [mem_dualLambdaSub_iff_two_mul_le, mem_dualLambdaSet_iff] at hν
    have he_row : (e (Sum.inl i)).1 = (j + i.val, j) := rfl
    have hcol : 2 * j + (colIdx μ').val = ν.1 + ν.2 := by
      change 2 * j + (ν.1 + ν.2 - 2 * j) = ν.1 + ν.2
      omega
    have hcast : 2 * (j : ℤ) + ((colIdx μ').val : ℤ) = (ν.1 : ℤ) + (ν.2 : ℤ) := by
      exact_mod_cast hcol
    rw [he_row, hcast]
    simp [show j + i.val - j = i.val by omega]
  let c : ↥(lambdaSub d n (j + 1)) → ℤ := fun μ' ↦
    let ν := (lambdaSubEquivDualLambdaSub d n (j + 1) hj μ').1
    2 * ((ellCoeff n ν : ℤ) - (ellCoeff n (nuProj ν j) : ℤ))
  have hbot : A.toBlocks₂₂ - A.toBlocks₂₁ * E =
      Matrix.of fun μ μ' ↦ c μ' * matrixNj d n (j + 1) hj μ μ' := by
    rw [hmulE]
    ext μ μ'
    simp only [Matrix.sub_apply, Matrix.of_apply]
    change matrixNj d n j hj.le (e (Sum.inr μ)) (e (Sum.inr μ')) -
      matrixNj d n j hj.le (e (Sum.inr μ)) (e (Sum.inl (colIdx μ'))) =
      c μ' * matrixNj d n (j + 1) hj μ μ'
    rw [matrixNj_apply, matrixNj_apply, lambdaSubEquivDualLambdaSub_inr_val hj μ',
      lambdaSubEquivDualLambdaSub_inl_val hj.le (colIdx μ'), matrixNj_apply]
    have hν_mem := (lambdaSubEquivDualLambdaSub d n (j + 1) hj μ').2
    set ν := (lambdaSubEquivDualLambdaSub d n (j + 1) hj μ').1
    change ν ∈ dualLambdaSub d n (j + 1) at hν_mem
    have hν_sub := dualLambdaSub_succ_subset d n j hν_mem
    have hν_ge : 2 * j ≤ ν.1 + ν.2 := by
      rw [mem_dualLambdaSub_iff_two_mul_le] at hν_mem
      omega
    have hproj_eq : nuProj (j + (colIdx μ').val, j) j = nuProj ν j := by
      have hsum_eq : (j + (colIdx μ').val) + j = ν.1 + ν.2 := by
        change (j + (ν.1 + ν.2 - 2 * j)) + j = ν.1 + ν.2
        omega
      rw [nuProj_def, nuProj_def, hsum_eq]
    have hproj_sz : (nuProj ν j).1 + (nuProj ν j).2 = ν.1 + ν.2 :=
      nuProj_partSize (by omega)
    have hproj_cast : ((nuProj ν j).1 : ℤ) + ((nuProj ν j).2 : ℤ) = (ν.1 : ℤ) + (ν.2 : ℤ) := by
      exact_mod_cast hproj_sz
    have he_μ : (e (Sum.inr μ)).1 = μ.1 := rfl
    have hμ_ge : j + 1 ≤ μ.1.2 := (mem_lambdaSub_iff.mp μ.2).2
    have hexp : μ.1.2 - j = (μ.1.2 - (j + 1)) + 1 := by omega
    rw [hproj_eq, hproj_cast, he_μ]
    calc
      2 ^ (μ.1.2 - j) * ((ν.1 : ℤ) + (ν.2 : ℤ)) ^ (μ.1.1 - μ.1.2) * symSumS n μ.1 ν j -
          2 ^ (μ.1.2 - j) * ((ν.1 : ℤ) + (ν.2 : ℤ)) ^ (μ.1.1 - μ.1.2) *
            symSumS n μ.1 (nuProj ν j) j
          = 2 ^ (μ.1.2 - j) * ((ν.1 : ℤ) + (ν.2 : ℤ)) ^ (μ.1.1 - μ.1.2) *
              (symSumS n μ.1 ν j - symSumS n μ.1 (nuProj ν j) j) := by ring
      _ = 2 ^ ((μ.1.2 - (j + 1)) + 1) * ((ν.1 : ℤ) + (ν.2 : ℤ)) ^ (μ.1.1 - μ.1.2) *
            (((ellCoeff n ν : ℤ) - (ellCoeff n (nuProj ν j) : ℤ)) *
              symSumS n μ.1 ν (j + 1)) := by
            rw [hexp, symSumS_sub_nuProj μ.1 hν_sub]
      _ = c μ' * (2 ^ (μ.1.2 - (j + 1)) * ((ν.1 : ℤ) + (ν.2 : ℤ)) ^ (μ.1.1 - μ.1.2) *
            symSumS n μ.1 ν (j + 1)) := by
            change _ = 2 * ((ellCoeff n ν : ℤ) - (ellCoeff n (nuProj ν j) : ℤ)) * _
            rw [pow_succ]
            ring
  have hAU : A * U =
      Matrix.fromBlocks (vandermondeNat (2 * j) d) 0 A.toBlocks₂₁
        (Matrix.of fun μ μ' ↦ c μ' * matrixNj d n (j + 1) hj μ μ') := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks A]
    dsimp only [U]
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_one, Matrix.mul_zero, add_zero, Matrix.mul_neg, ← sub_eq_neg_add]
    rw [htop, hA₁₁, hbot]
  have hprod_c : ∏ μ' : ↥(lambdaSub d n (j + 1)), c μ' =
      ∏ ν ∈ dualLambdaSub d n (j + 1),
        (2 * ((ellCoeff n ν : ℤ) - (ellCoeff n (nuProj ν j) : ℤ))) := by
    dsimp only [c]
    rw [Equiv.prod_comp (lambdaSubEquivDualLambdaSub d n (j + 1) hj)
      (fun x : ↥(dualLambdaSub d n (j + 1)) ↦
        2 * ((ellCoeff n x.1 : ℤ) - (ellCoeff n (nuProj x.1 j) : ℤ))),
      Finset.prod_coe_sort (s := dualLambdaSub d n (j + 1))
        (f := fun ν ↦ 2 * ((ellCoeff n ν : ℤ) - (ellCoeff n (nuProj ν j) : ℤ)))]
  rw [hAdet, ← mul_one A.det, ← hUdet, ← Matrix.det_mul, hAU, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_mul_row, hprod_c]
  ring

/-- At `m = min (d / 2) n`, `(matrixNj d n m le_rfl).det` equals
`(vandermondeNat (2 * m) d).det`. -/
theorem det_matrixNj_min (d n : ℕ) :
    (matrixNj d n (min (d / 2) n) le_rfl).det =
      (vandermondeNat (2 * min (d / 2) n) d).det := by
  classical
  set m := min (d / 2) n
  let e := lambdaSubBlockEquiv d n m le_rfl
  let A := Matrix.reindex e.symm e.symm (matrixNj d n m le_rfl)
  have hAdet : (matrixNj d n m le_rfl).det = A.det := (Matrix.det_reindex_self e.symm _).symm
  have hempty : IsEmpty ↥(lambdaSub d n (m + 1)) := by
    rw [lambdaSub_succ_eq_empty_of_eq_min rfl]
    infer_instance
  have hA₁₁ : A.toBlocks₁₁ = vandermondeNat (2 * m) d := by
    ext i k
    change matrixNj d n m le_rfl (e (Sum.inl i)) (e (Sum.inl k)) = _
    rw [matrixNj_apply, lambdaSubEquivDualLambdaSub_inl_val le_rfl k]
    have he_row : (e (Sum.inl i)).1 = (m + i.val, m) := rfl
    have hsz : (nuProj (m + k.val, m) m).1 + (nuProj (m + k.val, m) m).2 = 2 * m + k.val := by
      rw [nuProj_partSize (by omega)]
      omega
    have hcast : ((nuProj (m + k.val, m) m).1 : ℤ) + ((nuProj (m + k.val, m) m).2 : ℤ) =
        (2 * m + k.val : ℤ) := by exact_mod_cast hsz
    rw [he_row, hcast]
    simp [vandermondeNat_apply, show m + i.val - m = i.val by omega]
  have hA₁₂ : A.toBlocks₁₂ = 0 := Subsingleton.elim _ _
  have hDdet : A.toBlocks₂₂.det = 1 := Matrix.det_isEmpty
  rw [hAdet, ← Matrix.fromBlocks_toBlocks A, hA₁₁, hA₁₂, Matrix.det_fromBlocks_zero₁₂, hDdet,
    mul_one]

/-! ### Closed-form determinant of `M_d'` and non-vanishing corollaries -/

private lemma det_matrixNj_zero_eq_prod_mul (d n k : ℕ) (hk : k ≤ min (d / 2) n) :
    (matrixNj d n 0 (Nat.zero_le _)).det =
      (∏ j ∈ Finset.range k,
        (vandermondeNat (2 * j) d).det *
          ∏ ν ∈ dualLambdaSub d n (j + 1),
            (2 * ((ellCoeff n ν : ℤ) - (ellCoeff n (nuProj ν j) : ℤ)))) *
        (matrixNj d n k hk).det := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have hk_lt : k < min (d / 2) n := hk
    rw [ih hk_lt.le, det_matrixNj_step hk_lt, Finset.prod_range_succ]
    ring

/-- Closed-form determinant formula for `matrixMdScalar d n`, taking the product over
`0 ≤ j < min (d / 2) n`. -/
theorem det_matrixMdScalar (d n : ℕ) :
    (matrixMdScalar d n).det =
      (∏ j ∈ Finset.range (min (d / 2) n),
        (vandermondeNat (2 * j) d).det *
          ∏ ν ∈ dualLambdaSub d n (j + 1),
            (2 * ((ellCoeff n ν : ℤ) - (ellCoeff n (nuProj ν j) : ℤ)))) *
        (vandermondeNat (2 * min (d / 2) n) d).det := by
  rw [← det_matrixNj_zero, det_matrixNj_zero_eq_prod_mul d n (min (d / 2) n) le_rfl,
    det_matrixNj_min]

/-- For all `d, n : ℕ`, the scalar matrix `matrixMdScalar d n` has nonzero determinant. -/
theorem det_matrixMdScalar_ne_zero (d n : ℕ) : (matrixMdScalar d n).det ≠ 0 := by
  rw [det_matrixMdScalar]
  refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ ↦ mul_ne_zero
    (det_vandermondeNat_ne_zero (2 * j) d) (Finset.prod_ne_zero_iff.mpr fun ν hν ↦ ?_))
    (det_vandermondeNat_ne_zero (2 * min (d / 2) n) d)
  refine mul_ne_zero two_ne_zero (sub_ne_zero.mpr ?_)
  exact Int.ofNat_inj.not.mpr (ellCoeff_ne_ellCoeff_nuProj hν)

/-- Unconditional degree formula `(matrixMd d n).det.natDegree = ∑ μ ∈ lambdaSet d n, μ.2`. -/
theorem natDegree_det_matrixMd (d n : ℕ) :
    (matrixMd d n).det.natDegree = ∑ μ ∈ lambdaSet d n, μ.2 :=
  natDegree_det_matrixMd_of_ne_zero (det_matrixMdScalar_ne_zero d n)

/-- Unconditional leading-coefficient identity
`(matrixMd d n).det.leadingCoeff = (matrixMdScalar d n).det`. -/
theorem leadingCoeff_det_matrixMd (d n : ℕ) :
    (matrixMd d n).det.leadingCoeff = (matrixMdScalar d n).det :=
  leadingCoeff_det_matrixMd_of_ne_zero (det_matrixMdScalar_ne_zero d n)

/-- Unconditional monic factorization of `(matrixMd d n).det` over `ℚ[X]`. -/
theorem exists_monic_det_matrixMd (d n : ℕ) :
    ∃ p : Polynomial ℚ, p.Monic ∧ p.natDegree = ∑ μ ∈ lambdaSet d n, μ.2 ∧
      ((matrixMd d n).det).map (Int.castRingHom ℚ) =
        Polynomial.C ((matrixMdScalar d n).det : ℚ) * p :=
  det_matrixMd_eq_det_matrixMdScalar_mul_monic (det_matrixMdScalar_ne_zero d n)

end Papers.arxiv_2011_08357
