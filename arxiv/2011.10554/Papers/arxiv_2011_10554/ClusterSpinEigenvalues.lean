module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Bobrow, Junjia Zhang, Yi Li, "Hund's
   coupling-assisted ferromagnetic percolation transition in a multiorbital flat band",
   arXiv:2011.10554 (v4), https://arxiv.org/abs/2011.10554, DOI:
   https://doi.org/10.1103/PhysRevB.104.064442. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2011_10554.PercolationTheorem
import all Papers.arxiv_2011_10554.FockAlgebra
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Cluster Spin Algebra, Casimir Eigenvalues, and Spin Expectations

Formalizes the cluster spin algebra, Casimir eigenvalues, cross-cluster orthogonality, and exact
spin-squared expectation values (Section III.B and Section III.C, `Eq. (20)`) of
`arXiv:2011.10554v4`:

* Cluster spin vector `clusterSpinComp`, raising `clusterSpinPlus`, `z`-projection `clusterSpinZ`,
  and squared magnitude `clusterSpinSq`, together with the `su(2)` Casimir identity and
  commutation with `clusterSpinMinus`.
* Exact eigenvalues of `clusterSpinZ` and `clusterSpinSq` on `phClusterBasisState` (`|C_c|/2`
  spin per connected cluster, `(|C_c|/2)(|C_c|/2 + 1)`).
* Cross-cluster orthogonality on `phClusterBasisState` and exact normalized spin-squared
  expectation `spinExpectation` on both `phClusterBasisState` and `clusterBasisState`.

## Source correspondence

* `main.tex` (`arXiv:2011.10554v4`): Section III.B (lines 330–355) and Section III.C
  (`Eq. (20)`, lines 452–465), formalized under standard Lean axioms.
-/

namespace Papers.arxiv_2011_10554

open Complex
open scoped ComplexConjugate

public section

/-! ### Subset `su(2)` Spin Algebra and Cluster Spin Operators -/

section ClusterSpinAlgebra

private noncomputable def subSpinComp {M : Type*} [Fintype M] [LinearOrder M] (T : Finset M)
    (i : Fin 3) : FockOp M :=
  ∑ m ∈ T, spinOp m i

private noncomputable def subSpinSq {M : Type*} [Fintype M] [LinearOrder M] (T : Finset M) :
    FockOp M :=
  ∑ i : Fin 3, subSpinComp T i * subSpinComp T i

private noncomputable def subSpinPlus {M : Type*} [Fintype M] [LinearOrder M] (T : Finset M) :
    FockOp M :=
  ∑ m ∈ T, createOp m .up * annihilateOp m .down

private noncomputable def subSpinMinus {M : Type*} [Fintype M] [LinearOrder M] (T : Finset M) :
    FockOp M :=
  ∑ m ∈ T, createOp m .down * annihilateOp m .up

private noncomputable def subSpinZ {M : Type*} [Fintype M] [LinearOrder M] (T : Finset M) :
    FockOp M :=
  subSpinComp T 2

private lemma spinOp_zero {M : Type*} [Fintype M] [LinearOrder M] (m : M) :
    spinOp m 0 = ((1 / 2 : ℝ) : ℂ) •
      (createOp m .up * annihilateOp m .down + createOp m .down * annihilateOp m .up) := by
  change ((1 / 2 : ℝ) : ℂ) • ∑ μ : Spin, ∑ ν : Spin,
    (TauCeti.pauli (Pi.single 0 1) μ.toFin ν.toFin) • (createOp m μ * annihilateOp m ν) = _
  congr 1
  rw [← Equiv.sum_comp spinEquivFinTwo.symm, Fin.sum_univ_two]
  simp only [spinEquivFinTwo_symm_apply, Spin.ofFin_zero, Spin.ofFin_one]
  rw [← Equiv.sum_comp spinEquivFinTwo.symm, ← Equiv.sum_comp spinEquivFinTwo.symm,
    Fin.sum_univ_two]
  simp [TauCeti.pauli_apply]

private lemma spinOp_one {M : Type*} [Fintype M] [LinearOrder M] (m : M) :
    spinOp m 1 = ((1 / 2 : ℝ) : ℂ) •
      ((-I) • (createOp m .up * annihilateOp m .down) +
        I • (createOp m .down * annihilateOp m .up)) := by
  change ((1 / 2 : ℝ) : ℂ) • ∑ μ : Spin, ∑ ν : Spin,
    (TauCeti.pauli (Pi.single 1 1) μ.toFin ν.toFin) • (createOp m μ * annihilateOp m ν) = _
  congr 1
  rw [← Equiv.sum_comp spinEquivFinTwo.symm, Fin.sum_univ_two]
  simp only [spinEquivFinTwo_symm_apply, Spin.ofFin_zero, Spin.ofFin_one]
  rw [← Equiv.sum_comp spinEquivFinTwo.symm, ← Equiv.sum_comp spinEquivFinTwo.symm,
    Fin.sum_univ_two]
  simp [TauCeti.pauli_apply]

private lemma spinOp_two {M : Type*} [Fintype M] [LinearOrder M] (m : M) :
    spinOp m 2 = ((1 / 2 : ℝ) : ℂ) • (numOp m .up - numOp m .down) := by
  change ((1 / 2 : ℝ) : ℂ) • ∑ μ : Spin, ∑ ν : Spin,
    (TauCeti.pauli (Pi.single 2 1) μ.toFin ν.toFin) • (createOp m μ * annihilateOp m ν) = _
  congr 1
  rw [← Equiv.sum_comp spinEquivFinTwo.symm, Fin.sum_univ_two]
  simp only [spinEquivFinTwo_symm_apply, Spin.ofFin_zero, Spin.ofFin_one]
  rw [← Equiv.sum_comp spinEquivFinTwo.symm, ← Equiv.sum_comp spinEquivFinTwo.symm,
    Fin.sum_univ_two]
  simp [TauCeti.pauli_apply, numOp_def, sub_eq_add_neg]

private lemma commute_bilinear_of_ne {M : Type*} [Fintype M] [LinearOrder M] {m₁ m₂ : M}
    (hne : m₁ ≠ m₂) (σ₁ σ₂ τ₁ τ₂ : Spin) :
    Commute (createOp m₁ σ₁ * annihilateOp m₁ σ₂ : FockOp M)
      (createOp m₂ τ₁ * annihilateOp m₂ τ₂) := by
  have hcc : (createOp m₁ σ₁ : FockOp M) * createOp m₂ τ₁ = -(createOp m₂ τ₁ * createOp m₁ σ₁) :=
    eq_neg_of_add_eq_zero_left (createOp_mul_createOp_add_swap m₁ m₂ σ₁ τ₁)
  have haa : (annihilateOp m₁ σ₂ : FockOp M) * annihilateOp m₂ τ₂ =
      -(annihilateOp m₂ τ₂ * annihilateOp m₁ σ₂) :=
    eq_neg_of_add_eq_zero_left (annihilateOp_mul_annihilateOp_add_swap m₁ m₂ σ₂ τ₂)
  have hca1 : (annihilateOp m₁ σ₂ : FockOp M) * createOp m₂ τ₁ =
      -(createOp m₂ τ₁ * annihilateOp m₁ σ₂) := by
    have h := createOp_mul_annihilateOp_add_swap (M := M) m₂ m₁ τ₁ σ₂
    simp only [Prod.mk.injEq, hne.symm, false_and, ↓reduceIte] at h
    exact eq_neg_of_add_eq_zero_right h
  have hca2 : (createOp m₁ σ₁ : FockOp M) * annihilateOp m₂ τ₂ =
      -(annihilateOp m₂ τ₂ * createOp m₁ σ₁) := by
    have h := createOp_mul_annihilateOp_add_swap (M := M) m₁ m₂ σ₁ τ₂
    simp only [Prod.mk.injEq, hne, false_and, ↓reduceIte] at h
    exact eq_neg_of_add_eq_zero_left h
  dsimp [Commute, SemiconjBy]
  calc (createOp m₁ σ₁ * annihilateOp m₁ σ₂) * (createOp m₂ τ₁ * annihilateOp m₂ τ₂)
      = createOp m₁ σ₁ * (annihilateOp m₁ σ₂ * createOp m₂ τ₁) * annihilateOp m₂ τ₂ := by
        simp only [mul_assoc]
    _ = -(createOp m₁ σ₁ * createOp m₂ τ₁ * (annihilateOp m₁ σ₂ * annihilateOp m₂ τ₂)) := by
        rw [hca1]; simp only [mul_neg, neg_mul, mul_assoc]
    _ = -(createOp m₂ τ₁ * (createOp m₁ σ₁ * annihilateOp m₂ τ₂) * annihilateOp m₁ σ₂) := by
        rw [hcc, haa, neg_mul, mul_neg, neg_neg]; simp only [mul_assoc]
    _ = (createOp m₂ τ₁ * annihilateOp m₂ τ₂) * (createOp m₁ σ₁ * annihilateOp m₁ σ₂) := by
        rw [hca2]; simp only [mul_neg, neg_mul, neg_neg, mul_assoc]

private lemma commute_spinOp_bilinear_of_ne {M : Type*} [Fintype M] [LinearOrder M] {m₁ m₂ : M}
    (hne : m₁ ≠ m₂) (i : Fin 3) (τ₁ τ₂ : Spin) :
    Commute (spinOp m₁ i) (createOp m₂ τ₁ * annihilateOp m₂ τ₂) := by
  fin_cases i <;> dsimp
  · rw [spinOp_zero]
    exact Commute.smul_left
      ((commute_bilinear_of_ne hne .up .down τ₁ τ₂).add_left
        (commute_bilinear_of_ne hne .down .up τ₁ τ₂)) _
  · rw [spinOp_one]
    exact Commute.smul_left
      (((commute_bilinear_of_ne hne .up .down τ₁ τ₂).smul_left _).add_left
        ((commute_bilinear_of_ne hne .down .up τ₁ τ₂).smul_left _)) _
  · rw [spinOp_two, numOp_def, numOp_def]
    exact Commute.smul_left
      ((commute_bilinear_of_ne hne .up .up τ₁ τ₂).sub_left
        (commute_bilinear_of_ne hne .down .down τ₁ τ₂)) _

private lemma commute_spinOp_of_ne {M : Type*} [Fintype M] [LinearOrder M] {m₁ m₂ : M}
    (hne : m₁ ≠ m₂) (i j : Fin 3) :
    Commute (spinOp m₁ i) (spinOp m₂ j) := by
  fin_cases j <;> dsimp
  · rw [spinOp_zero]
    exact Commute.smul_right
      ((commute_spinOp_bilinear_of_ne hne i .up .down).add_right
        (commute_spinOp_bilinear_of_ne hne i .down .up)) _
  · rw [spinOp_one]
    exact Commute.smul_right
      (((commute_spinOp_bilinear_of_ne hne i .up .down).smul_right _).add_right
        ((commute_spinOp_bilinear_of_ne hne i .down .up).smul_right _)) _
  · rw [spinOp_two, numOp_def, numOp_def]
    exact Commute.smul_right
      ((commute_spinOp_bilinear_of_ne hne i .up .up).sub_right
        (commute_spinOp_bilinear_of_ne hne i .down .down)) _

private lemma subSpinComp_zero_eq {M : Type*} [Fintype M] [LinearOrder M] (T : Finset M) :
    subSpinComp T 0 = ((1 / 2 : ℝ) : ℂ) • (subSpinPlus T + subSpinMinus T) := by
  simp only [subSpinComp, spinOp_zero, ← Finset.smul_sum, Finset.sum_add_distrib, subSpinPlus,
    subSpinMinus]

private lemma subSpinComp_one_eq {M : Type*} [Fintype M] [LinearOrder M] (T : Finset M) :
    subSpinComp T 1 = ((1 / 2 : ℝ) : ℂ) • ((-I) • subSpinPlus T + I • subSpinMinus T) := by
  simp only [subSpinComp, spinOp_one, ← Finset.smul_sum, Finset.sum_add_distrib, subSpinPlus,
    subSpinMinus]

private lemma subSpinZ_eq {M : Type*} [Fintype M] [LinearOrder M] (T : Finset M) :
    subSpinZ T = ((1 / 2 : ℝ) : ℂ) • ∑ m ∈ T, (numOp m .up - numOp m .down) := by
  simp only [subSpinZ, subSpinComp, spinOp_two, ← Finset.smul_sum]

private lemma subSpinPlus_comm_subSpinMinus {M : Type*} [Fintype M] [LinearOrder M] (T : Finset M) :
    subSpinPlus T * subSpinMinus T - subSpinMinus T * subSpinPlus T = (2 : ℂ) • subSpinZ T := by
  have hsingle (m : M) :
      (createOp m .up * annihilateOp m .down : FockOp M) * (createOp m .down * annihilateOp m .up) -
        (createOp m .down * annihilateOp m .up) * (createOp m .up * annihilateOp m .down) =
      numOp m .up - numOp m .down := by
    have hdu : (annihilateOp m .down : FockOp M) * createOp m .down = 1 - numOp m .down := by
      have h := createOp_mul_annihilateOp_add_swap (M := M) m m .down .down
      simp only [↓reduceIte, ← numOp_def] at h
      exact eq_sub_of_add_eq' h
    have hud : (annihilateOp m .up : FockOp M) * createOp m .up = 1 - numOp m .up := by
      have h := createOp_mul_annihilateOp_add_swap (M := M) m m .up .up
      simp only [↓reduceIte, ← numOp_def] at h
      exact eq_sub_of_add_eq' h
    have hcc : (createOp m .down : FockOp M) * createOp m .up =
        -(createOp m .up * createOp m .down) :=
      eq_neg_of_add_eq_zero_right (createOp_mul_createOp_add_swap m m .up .down)
    have haa : (annihilateOp m .up : FockOp M) * annihilateOp m .down =
        -(annihilateOp m .down * annihilateOp m .up) :=
      eq_neg_of_add_eq_zero_left (annihilateOp_mul_annihilateOp_add_swap m m .up .down)
    have hca1 : (annihilateOp m .down : FockOp M) * createOp m .up =
        -(createOp m .up * annihilateOp m .down) := by
      have h := createOp_mul_annihilateOp_add_swap (M := M) m m .up .down
      simp only [Prod.mk.injEq, reduceCtorEq, and_false, ↓reduceIte] at h
      exact eq_neg_of_add_eq_zero_right h
    have hca2 : (annihilateOp m .up : FockOp M) * createOp m .down =
        -(createOp m .down * annihilateOp m .up) := by
      have h := createOp_mul_annihilateOp_add_swap (M := M) m m .down .up
      simp only [Prod.mk.injEq, reduceCtorEq, and_false, ↓reduceIte] at h
      exact eq_neg_of_add_eq_zero_right h
    have h1 : (createOp m .up * annihilateOp m .down : FockOp M) *
        (createOp m .down * annihilateOp m .up) =
        numOp m .up -
          createOp m .up * createOp m .down * annihilateOp m .down * annihilateOp m .up := by
      calc (createOp m .up * annihilateOp m .down : FockOp M) *
            (createOp m .down * annihilateOp m .up)
          = createOp m .up * (annihilateOp m .down * createOp m .down) *
              annihilateOp m .up := by noncomm_ring
        _ = createOp m .up * (1 - numOp m .down) * annihilateOp m .up := by rw [hdu]
        _ = numOp m .up - createOp m .up * createOp m .down *
              annihilateOp m .down * annihilateOp m .up := by
            rw [numOp_def, numOp_def]; noncomm_ring
    have h2 : (createOp m .down * annihilateOp m .up : FockOp M) *
        (createOp m .up * annihilateOp m .down) =
        numOp m .down -
          createOp m .up * createOp m .down * annihilateOp m .down * annihilateOp m .up := by
      calc (createOp m .down * annihilateOp m .up : FockOp M) *
            (createOp m .up * annihilateOp m .down)
          = createOp m .down * (annihilateOp m .up * createOp m .up) *
              annihilateOp m .down := by noncomm_ring
        _ = createOp m .down * (1 - numOp m .up) * annihilateOp m .down := by rw [hud]
        _ = numOp m .down - (createOp m .down * createOp m .up) *
              (annihilateOp m .up * annihilateOp m .down) := by
            rw [numOp_def, numOp_def]; noncomm_ring
        _ = numOp m .down - createOp m .up * createOp m .down *
              annihilateOp m .down * annihilateOp m .up := by
            rw [hcc, haa]; noncomm_ring
    rw [h1, h2]; abel
  rw [subSpinPlus, subSpinMinus, subSpinZ_eq, smul_smul,
    show (2 : ℂ) * ((1 / 2 : ℝ) : ℂ) = 1 by push_cast; norm_num, one_smul,
    Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  simp_rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Finset.sum_eq_single m
    (fun m' _ hne ↦ sub_eq_zero.mpr (commute_bilinear_of_ne hne.symm ..).eq)
    (fun h ↦ absurd hm h), hsingle m]

private lemma subSpinZ_comm_subSpinMinus {M : Type*} [Fintype M] [LinearOrder M] (T : Finset M) :
    subSpinZ T * subSpinMinus T - subSpinMinus T * subSpinZ T = -subSpinMinus T := by
  have hsingle (m : M) :
      ((numOp m .up - numOp m .down : FockOp M) * (createOp m .down * annihilateOp m .up) -
        (createOp m .down * annihilateOp m .up) * (numOp m .up - numOp m .down)) =
      (-2 : ℂ) • (createOp m .down * annihilateOp m .up) := by
    have hca_ud : (annihilateOp m .up : FockOp M) * createOp m .down =
        -(createOp m .down * annihilateOp m .up) := by
      have h := createOp_mul_annihilateOp_add_swap (M := M) m m .down .up
      simp only [Prod.mk.injEq, reduceCtorEq, and_false, ↓reduceIte] at h
      exact eq_neg_of_add_eq_zero_right h
    have hca_dd : (annihilateOp m .down : FockOp M) * createOp m .down =
        1 - createOp m .down * annihilateOp m .down := by
      have h := createOp_mul_annihilateOp_add_swap (M := M) m m .down .down
      simp only [↓reduceIte] at h
      exact eq_sub_of_add_eq' h
    have hca_uu : (annihilateOp m .up : FockOp M) * createOp m .up =
        1 - createOp m .up * annihilateOp m .up := by
      have h := createOp_mul_annihilateOp_add_swap (M := M) m m .up .up
      simp only [↓reduceIte] at h
      exact eq_sub_of_add_eq' h
    have hnu : (numOp m .up : FockOp M) * (createOp m .down * annihilateOp m .up) = 0 := by
      calc (numOp m .up : FockOp M) * (createOp m .down * annihilateOp m .up)
          = createOp m .up * (annihilateOp m .up * createOp m .down) *
              annihilateOp m .up := by rw [numOp_def]; noncomm_ring
        _ = -(createOp m .up * createOp m .down *
              (annihilateOp m .up * annihilateOp m .up)) := by rw [hca_ud]; noncomm_ring
        _ = 0 := by rw [annihilateOp_mul_self, mul_zero, neg_zero]
    have hnd : (numOp m .down : FockOp M) * (createOp m .down * annihilateOp m .up) =
        createOp m .down * annihilateOp m .up := by
      calc (numOp m .down : FockOp M) * (createOp m .down * annihilateOp m .up)
          = createOp m .down * (annihilateOp m .down * createOp m .down) *
              annihilateOp m .up := by rw [numOp_def]; noncomm_ring
        _ = createOp m .down * (1 - createOp m .down * annihilateOp m .down) *
              annihilateOp m .up := by rw [hca_dd]
        _ = createOp m .down * annihilateOp m .up - (createOp m .down * createOp m .down) *
              (annihilateOp m .down * annihilateOp m .up) := by noncomm_ring
        _ = createOp m .down * annihilateOp m .up := by rw [createOp_mul_self, zero_mul, sub_zero]
    have hnu' : (createOp m .down * annihilateOp m .up : FockOp M) * numOp m .up =
        createOp m .down * annihilateOp m .up := by
      calc (createOp m .down * annihilateOp m .up : FockOp M) * numOp m .up
          = createOp m .down * (annihilateOp m .up * createOp m .up) *
              annihilateOp m .up := by rw [numOp_def]; noncomm_ring
        _ = createOp m .down * (1 - createOp m .up * annihilateOp m .up) *
              annihilateOp m .up := by rw [hca_uu]
        _ = createOp m .down * annihilateOp m .up - createOp m .down * createOp m .up *
              (annihilateOp m .up * annihilateOp m .up) := by noncomm_ring
        _ = createOp m .down * annihilateOp m .up := by
            rw [annihilateOp_mul_self, mul_zero, sub_zero]
    have hnd' : (createOp m .down * annihilateOp m .up : FockOp M) * numOp m .down = 0 := by
      calc (createOp m .down * annihilateOp m .up : FockOp M) * numOp m .down
          = createOp m .down * (annihilateOp m .up * createOp m .down) *
              annihilateOp m .down := by rw [numOp_def]; noncomm_ring
        _ = -((createOp m .down * createOp m .down) *
              (annihilateOp m .up * annihilateOp m .down)) := by rw [hca_ud]; noncomm_ring
        _ = 0 := by rw [createOp_mul_self, zero_mul, neg_zero]
    rw [sub_mul, mul_sub, hnu, hnd, hnu', hnd']
    rw [zero_sub, sub_zero, ← neg_add', ← two_smul ℂ, ← neg_smul]
  rw [subSpinZ_eq, subSpinMinus, smul_mul_assoc, mul_smul_comm, ← smul_sub, Finset.sum_mul,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  simp_rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  rw [Finset.smul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Finset.sum_eq_single m (fun m' _ hne ↦ by
    rw [numOp_def, numOp_def, sub_mul, mul_sub,
      (commute_bilinear_of_ne hne.symm .up .up .down .up).eq,
      (commute_bilinear_of_ne hne.symm .down .down .down .up).eq, sub_self])
    (fun h ↦ absurd hm h), hsingle m, smul_smul]
  rw [show ((1 / 2 : ℝ) : ℂ) * (-2 : ℂ) = -1 by norm_num, neg_one_smul]

private lemma subSpinZ_comm_subSpinPlus {M : Type*} [Fintype M] [LinearOrder M] (T : Finset M) :
    subSpinZ T * subSpinPlus T - subSpinPlus T * subSpinZ T = subSpinPlus T := by
  have hsingle (m : M) :
      ((numOp m .up - numOp m .down : FockOp M) * (createOp m .up * annihilateOp m .down) -
        (createOp m .up * annihilateOp m .down) * (numOp m .up - numOp m .down)) =
      (2 : ℂ) • (createOp m .up * annihilateOp m .down) := by
    have hca_du : (annihilateOp m .down : FockOp M) * createOp m .up =
        -(createOp m .up * annihilateOp m .down) := by
      have h := createOp_mul_annihilateOp_add_swap (M := M) m m .up .down
      simp only [Prod.mk.injEq, reduceCtorEq, and_false, ↓reduceIte] at h
      exact eq_neg_of_add_eq_zero_right h
    have hca_dd : (annihilateOp m .down : FockOp M) * createOp m .down =
        1 - createOp m .down * annihilateOp m .down := by
      have h := createOp_mul_annihilateOp_add_swap (M := M) m m .down .down
      simp only [↓reduceIte] at h
      exact eq_sub_of_add_eq' h
    have hca_uu : (annihilateOp m .up : FockOp M) * createOp m .up =
        1 - createOp m .up * annihilateOp m .up := by
      have h := createOp_mul_annihilateOp_add_swap (M := M) m m .up .up
      simp only [↓reduceIte] at h
      exact eq_sub_of_add_eq' h
    have hnu : (numOp m .up : FockOp M) * (createOp m .up * annihilateOp m .down) =
        createOp m .up * annihilateOp m .down := by
      calc (numOp m .up : FockOp M) * (createOp m .up * annihilateOp m .down)
          = createOp m .up * (annihilateOp m .up * createOp m .up) *
              annihilateOp m .down := by rw [numOp_def]; noncomm_ring
        _ = createOp m .up * (1 - createOp m .up * annihilateOp m .up) *
              annihilateOp m .down := by rw [hca_uu]
        _ = createOp m .up * annihilateOp m .down - (createOp m .up * createOp m .up) *
              (annihilateOp m .up * annihilateOp m .down) := by noncomm_ring
        _ = createOp m .up * annihilateOp m .down := by rw [createOp_mul_self, zero_mul, sub_zero]
    have hnd : (numOp m .down : FockOp M) * (createOp m .up * annihilateOp m .down) = 0 := by
      calc (numOp m .down : FockOp M) * (createOp m .up * annihilateOp m .down)
          = createOp m .down * (annihilateOp m .down * createOp m .up) *
              annihilateOp m .down := by rw [numOp_def]; noncomm_ring
        _ = -(createOp m .down * createOp m .up *
              (annihilateOp m .down * annihilateOp m .down)) := by rw [hca_du]; noncomm_ring
        _ = 0 := by rw [annihilateOp_mul_self, mul_zero, neg_zero]
    have hnu' : (createOp m .up * annihilateOp m .down : FockOp M) * numOp m .up = 0 := by
      calc (createOp m .up * annihilateOp m .down : FockOp M) * numOp m .up
          = createOp m .up * (annihilateOp m .down * createOp m .up) *
              annihilateOp m .up := by rw [numOp_def]; noncomm_ring
        _ = -((createOp m .up * createOp m .up) *
              (annihilateOp m .down * annihilateOp m .up)) := by rw [hca_du]; noncomm_ring
        _ = 0 := by rw [createOp_mul_self, zero_mul, neg_zero]
    have hnd' : (createOp m .up * annihilateOp m .down : FockOp M) * numOp m .down =
        createOp m .up * annihilateOp m .down := by
      calc (createOp m .up * annihilateOp m .down : FockOp M) * numOp m .down
          = createOp m .up * (annihilateOp m .down * createOp m .down) *
              annihilateOp m .down := by rw [numOp_def]; noncomm_ring
        _ = createOp m .up * (1 - createOp m .down * annihilateOp m .down) *
              annihilateOp m .down := by rw [hca_dd]
        _ = createOp m .up * annihilateOp m .down - createOp m .up * createOp m .down *
              (annihilateOp m .down * annihilateOp m .down) := by noncomm_ring
        _ = createOp m .up * annihilateOp m .down := by
            rw [annihilateOp_mul_self, mul_zero, sub_zero]
    rw [sub_mul, mul_sub, hnu, hnd, hnu', hnd']
    rw [sub_zero, zero_sub, sub_neg_eq_add, ← two_smul ℂ]
  rw [subSpinZ_eq, subSpinPlus, smul_mul_assoc, mul_smul_comm, ← smul_sub, Finset.sum_mul,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  simp_rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Finset.sum_eq_single m (fun m' _ hne ↦ by
    rw [numOp_def, numOp_def, sub_mul, mul_sub,
      (commute_bilinear_of_ne hne.symm .up .up .up .down).eq,
      (commute_bilinear_of_ne hne.symm .down .down .up .down).eq, sub_self])
    (fun h ↦ absurd hm h), hsingle m, smul_smul]
  rw [show ((1 / 2 : ℝ) : ℂ) * (2 : ℂ) = 1 by norm_num, one_smul]

private lemma subSpinSq_eq_subSpinMinus_mul_subSpinPlus {M : Type*} [Fintype M] [LinearOrder M]
    (T : Finset M) :
    subSpinSq T = subSpinMinus T * subSpinPlus T + subSpinZ T * (subSpinZ T + 1) := by
  have hxy : subSpinComp T 0 * subSpinComp T 0 + subSpinComp T 1 * subSpinComp T 1 =
      ((1 / 2 : ℝ) : ℂ) • (subSpinPlus T * subSpinMinus T + subSpinMinus T * subSpinPlus T) := by
    rw [subSpinComp_zero_eq, subSpinComp_one_eq]
    set P := subSpinPlus T
    set Q := subSpinMinus T
    have h0 : (((1 / 2 : ℝ) : ℂ) • (P + Q)) * (((1 / 2 : ℝ) : ℂ) • (P + Q)) =
        (1 / 4 : ℂ) • (P * P + P * Q + Q * P + Q * Q) := by
      rw [smul_mul_assoc, mul_smul_comm, smul_smul,
        show ((1 / 2 : ℝ) : ℂ) * ((1 / 2 : ℝ) : ℂ) = (1 / 4 : ℂ) by push_cast; norm_num]
      congr 1; noncomm_ring
    have h1 : (((1 / 2 : ℝ) : ℂ) • ((-I) • P + I • Q)) *
        (((1 / 2 : ℝ) : ℂ) • ((-I) • P + I • Q)) =
        (1 / 4 : ℂ) • (-(P * P) + P * Q + Q * P - Q * Q) := by
      rw [smul_mul_assoc, mul_smul_comm, smul_smul,
        show ((1 / 2 : ℝ) : ℂ) * ((1 / 2 : ℝ) : ℂ) = (1 / 4 : ℂ) by push_cast; norm_num]
      congr 1
      rw [add_mul, mul_add, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul,
        smul_mul_assoc, mul_smul_comm, smul_smul,
        smul_mul_assoc, mul_smul_comm, smul_smul,
        smul_mul_assoc, mul_smul_comm, smul_smul,
        show (-I) * (-I) = (-1 : ℂ) by rw [neg_mul_neg, ← sq, Complex.I_sq],
        show (-I) * I = (1 : ℂ) by rw [neg_mul, ← sq, Complex.I_sq, neg_neg],
        show I * (-I) = (1 : ℂ) by rw [mul_neg, ← sq, Complex.I_sq, neg_neg],
        show I * I = (-1 : ℂ) by rw [← sq, Complex.I_sq]]
      simp only [neg_one_smul, one_smul]
      abel
    rw [h0, h1, ← smul_add,
      show (P * P + P * Q + Q * P + Q * Q) + (-(P * P) + P * Q + Q * P - Q * Q) =
        (2 : ℂ) • (P * Q + Q * P) by rw [two_smul]; abel,
      smul_smul]
    congr 1; push_cast; norm_num
  have hpm : subSpinPlus T * subSpinMinus T =
      subSpinMinus T * subSpinPlus T + (2 : ℂ) • subSpinZ T := by
    rw [← subSpinPlus_comm_subSpinMinus T]; abel
  rw [subSpinSq, Fin.sum_univ_three, ← subSpinZ, hxy, hpm,
    show subSpinMinus T * subSpinPlus T + (2 : ℂ) • subSpinZ T + subSpinMinus T * subSpinPlus T =
      (2 : ℂ) • (subSpinMinus T * subSpinPlus T + subSpinZ T) by
        simp only [two_smul]; abel,
    smul_smul, show ((1 / 2 : ℝ) : ℂ) * (2 : ℂ) = 1 by push_cast; norm_num, one_smul,
    mul_add, mul_one]
  abel

private lemma commute_subSpinSq_subSpinMinus {M : Type*} [Fintype M] [LinearOrder M]
    (T : Finset M) :
    Commute (subSpinSq T) (subSpinMinus T) := by
  refine sub_eq_zero.mp ?_
  rw [subSpinSq_eq_subSpinMinus_mul_subSpinPlus]
  have h1 : subSpinPlus T * subSpinMinus T - subSpinMinus T * subSpinPlus T =
      (2 : ℂ) • subSpinZ T :=
    subSpinPlus_comm_subSpinMinus T
  have h2 : subSpinZ T * subSpinMinus T = subSpinMinus T * subSpinZ T - subSpinMinus T := by
    have h := subSpinZ_comm_subSpinMinus T
    calc subSpinZ T * subSpinMinus T
        = (subSpinZ T * subSpinMinus T - subSpinMinus T * subSpinZ T) +
            subSpinMinus T * subSpinZ T := by abel
      _ = subSpinMinus T * subSpinZ T - subSpinMinus T := by rw [h]; abel
  have hA2 : (subSpinZ T * subSpinZ T) * subSpinMinus T =
      subSpinMinus T * (subSpinZ T * subSpinZ T) - (2 : ℂ) • (subSpinMinus T * subSpinZ T) +
        subSpinMinus T := by
    calc (subSpinZ T * subSpinZ T) * subSpinMinus T
        = subSpinZ T * (subSpinZ T * subSpinMinus T) := mul_assoc _ _ _
      _ = subSpinZ T * (subSpinMinus T * subSpinZ T - subSpinMinus T) := by rw [h2]
      _ = (subSpinZ T * subSpinMinus T) * subSpinZ T - subSpinZ T * subSpinMinus T := by
          noncomm_ring
      _ = (subSpinMinus T * subSpinZ T - subSpinMinus T) * subSpinZ T -
            (subSpinMinus T * subSpinZ T - subSpinMinus T) := by rw [h2]
      _ = subSpinMinus T * (subSpinZ T * subSpinZ T) - (2 : ℂ) • (subSpinMinus T * subSpinZ T) +
            subSpinMinus T := by rw [two_smul]; noncomm_ring
  calc (subSpinMinus T * subSpinPlus T + subSpinZ T * (subSpinZ T + 1)) * subSpinMinus T -
      subSpinMinus T * (subSpinMinus T * subSpinPlus T + subSpinZ T * (subSpinZ T + 1))
      = subSpinMinus T * (subSpinPlus T * subSpinMinus T - subSpinMinus T * subSpinPlus T) +
          ((subSpinZ T * subSpinZ T) * subSpinMinus T -
            subSpinMinus T * (subSpinZ T * subSpinZ T)) +
          (subSpinZ T * subSpinMinus T - subSpinMinus T * subSpinZ T) := by noncomm_ring
    _ = 0 := by
          rw [h1, hA2, subSpinZ_comm_subSpinMinus T, mul_smul_comm]
          module

private lemma totalSpinSq_def_priv (M : Type*) [Fintype M] [LinearOrder M] :
    totalSpinSq M = ∑ i : Fin 3, totalSpinComp M i * totalSpinComp M i := rfl

private lemma fockInner_eq {M : Type*} [Fintype M] (φ ψ : FockSpace M) :
    fockInner φ ψ = ∑ s : Finset (M × Spin), conj (φ s) * ψ s := rfl

private lemma fockInner_createOp_right {M : Type*} [Fintype M] [LinearOrder M] (m : M) (σ : Spin)
    (φ ψ : FockSpace M) :
    fockInner φ (createOp m σ ψ) = fockInner (annihilateOp m σ φ) ψ := by
  calc fockInner φ (createOp m σ ψ)
      = conj (fockInner (createOp m σ ψ) φ) := (fockInner_conj_symm _ _).symm
    _ = conj (fockInner ψ (annihilateOp m σ φ)) := by rw [fockInner_createOp_left]
    _ = fockInner (annihilateOp m σ φ) ψ := fockInner_conj_symm _ _

private lemma fockInner_numOp_left {M : Type*} [Fintype M] [LinearOrder M] (m : M) (σ : Spin)
    (φ ψ : FockSpace M) :
    fockInner (numOp m σ φ) ψ = fockInner φ (numOp m σ ψ) := by
  rw [numOp_def, mul_apply_eq_comp, mul_apply_eq_comp, fockInner_createOp_left,
    fockInner_createOp_right]

private lemma fockInner_subSpinZ_left {M : Type*} [Fintype M] [LinearOrder M] (T : Finset M)
    (φ ψ : FockSpace M) :
    fockInner (subSpinZ T φ) ψ = fockInner φ (subSpinZ T ψ) := by
  rw [subSpinZ_eq]
  have fockInner_smul_l (c : ℂ) (a b : FockSpace M) :
      fockInner (c • a) b = conj c * fockInner a b := by
    rw [fockInner_eq, fockInner_eq]
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum, mul_assoc]
  have fockInner_smul_r (c : ℂ) (a b : FockSpace M) :
      fockInner a (c • b) = c * fockInner a b := by
    rw [fockInner_eq, fockInner_eq]
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm]
  have fockInner_sum_l (f : M → FockSpace M) (b : FockSpace M) :
      fockInner (∑ m ∈ T, f m) b = ∑ m ∈ T, fockInner (f m) b := by
    simp_rw [fockInner_eq, Finset.sum_apply, map_sum, Finset.sum_mul]; exact Finset.sum_comm
  have fockInner_sum_r (a : FockSpace M) (f : M → FockSpace M) :
      fockInner a (∑ m ∈ T, f m) = ∑ m ∈ T, fockInner a (f m) := by
    simp_rw [fockInner_eq, Finset.sum_apply, Finset.mul_sum]; exact Finset.sum_comm
  have fockInner_sub_l (a₁ a₂ b : FockSpace M) :
      fockInner (a₁ - a₂) b = fockInner a₁ b - fockInner a₂ b := by
    rw [fockInner_eq, fockInner_eq, fockInner_eq]
    simp only [Pi.sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib]
  have fockInner_sub_r (a b₁ b₂ : FockSpace M) :
      fockInner a (b₁ - b₂) = fockInner a b₁ - fockInner a b₂ := by
    rw [fockInner_eq, fockInner_eq, fockInner_eq]
    simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.sub_apply, fockInner_smul_l,
    fockInner_smul_r, fockInner_sum_l, fockInner_sum_r, fockInner_sub_l, fockInner_sub_r,
    Complex.conj_ofReal, fockInner_numOp_left]

variable {L₁ L₂ : ℕ} [NeZero L₁] [NeZero L₂]

/-- Cluster spin vector operator `S^i_C = ∑_{m ∈ clusterSupport C} S^i_m` (`i = 0, 1, 2`). -/
noncomputable def clusterSpinComp (t_f t_fp : ℝ) (C : Finset (FCell L₁ L₂)) (i : Fin 3) :
    FockOp (OrbitalSite L₁ L₂) :=
  ∑ m ∈ clusterSupport t_f t_fp C, spinOp m i

/-- Cluster spin-raising operator `S^+_C = ∑_{m ∈ clusterSupport C} c†_{m,↑} c_{m,↓}`. -/
noncomputable def clusterSpinPlus (t_f t_fp : ℝ) (C : Finset (FCell L₁ L₂)) :
    FockOp (OrbitalSite L₁ L₂) :=
  ∑ m ∈ clusterSupport t_f t_fp C, createOp m .up * annihilateOp m .down

/-- Cluster spin-`z` operator `S^z_C = clusterSpinComp t_f t_fp C 2`. -/
noncomputable def clusterSpinZ (t_f t_fp : ℝ) (C : Finset (FCell L₁ L₂)) :
    FockOp (OrbitalSite L₁ L₂) :=
  clusterSpinComp t_f t_fp C 2

/-- Cluster total spin-squared operator `S^2_C = ∑_{i=0}^2 (S^i_C)^2`. -/
noncomputable def clusterSpinSq (t_f t_fp : ℝ) (C : Finset (FCell L₁ L₂)) :
    FockOp (OrbitalSite L₁ L₂) :=
  ∑ i : Fin 3, clusterSpinComp t_f t_fp C i * clusterSpinComp t_f t_fp C i

/-- Definitional expansion of `clusterSpinComp`. -/
lemma clusterSpinComp_def (t_f t_fp : ℝ) (C : Finset (FCell L₁ L₂)) (i : Fin 3) :
    clusterSpinComp t_f t_fp C i = ∑ m ∈ clusterSupport t_f t_fp C, spinOp m i := by
  unfold clusterSpinComp; rfl

/-- Definitional expansion of `clusterSpinPlus`. -/
lemma clusterSpinPlus_def (t_f t_fp : ℝ) (C : Finset (FCell L₁ L₂)) :
    clusterSpinPlus t_f t_fp C =
      ∑ m ∈ clusterSupport t_f t_fp C, createOp m .up * annihilateOp m .down := by
  unfold clusterSpinPlus; rfl

/-- Definitional expansion of `clusterSpinZ`. -/
lemma clusterSpinZ_def (t_f t_fp : ℝ) (C : Finset (FCell L₁ L₂)) :
    clusterSpinZ t_f t_fp C = clusterSpinComp t_f t_fp C 2 := by
  unfold clusterSpinZ; rfl

/-- Definitional expansion of `clusterSpinSq`. -/
lemma clusterSpinSq_def (t_f t_fp : ℝ) (C : Finset (FCell L₁ L₂)) :
    clusterSpinSq t_f t_fp C =
      ∑ i : Fin 3, clusterSpinComp t_f t_fp C i * clusterSpinComp t_f t_fp C i := by
  unfold clusterSpinSq; rfl

private lemma clusterSpinComp_eq_subSpin (t_f t_fp : ℝ) (C : Finset (FCell L₁ L₂)) (i : Fin 3) :
    clusterSpinComp t_f t_fp C i = subSpinComp (clusterSupport t_f t_fp C) i := by
  rw [clusterSpinComp_def]; rfl

private lemma clusterSpinPlus_eq_subSpin (t_f t_fp : ℝ) (C : Finset (FCell L₁ L₂)) :
    clusterSpinPlus t_f t_fp C = subSpinPlus (clusterSupport t_f t_fp C) := by
  rw [clusterSpinPlus_def]; rfl

private lemma clusterSpinMinus_eq_subSpin (t_f t_fp : ℝ) (C : Finset (FCell L₁ L₂)) :
    clusterSpinMinus t_f t_fp C = subSpinMinus (clusterSupport t_f t_fp C) := by
  rw [clusterSpinMinus_def]; rfl

private lemma clusterSpinZ_eq_subSpin (t_f t_fp : ℝ) (C : Finset (FCell L₁ L₂)) :
    clusterSpinZ t_f t_fp C = subSpinZ (clusterSupport t_f t_fp C) := by
  rw [clusterSpinZ_def, clusterSpinComp_eq_subSpin]; rfl

private lemma clusterSpinSq_eq_subSpin (t_f t_fp : ℝ) (C : Finset (FCell L₁ L₂)) :
    clusterSpinSq t_f t_fp C = subSpinSq (clusterSupport t_f t_fp C) := by
  rw [clusterSpinSq_def]
  simp only [clusterSpinComp_eq_subSpin]; rfl

end ClusterSpinAlgebra

/-! ### Cluster Spin Eigenvalues and Half-Filling Ferromagnetism -/

section ClusterSpinEigenvalues

variable {L₁ L₂ : ℕ} [NeZero L₁] [NeZero L₂]

private lemma annihilateOp_down_fmSeedState (t_f t_fp : ℝ) (A : Finset (FCell L₁ L₂))
    (m : OrbitalSite L₁ L₂) :
    annihilateOp m .down (fmSeedState t_f t_fp A) = 0 := by
  rw [fmSeedState_def, prodSpinState_def, prodSpinCreate_def]
  induction (A.sort fCellLE) with
  | nil =>
    simp only [List.foldr_nil, one_apply_eq_self]
    convert annihilateOp_vacuumState (M := OrbitalSite L₁ L₂) m .down
  | cons R xs ih =>
    rw [List.foldr_cons, mul_apply_eq_comp]
    have hcar : annihilateOp m .down * localizedCreate t_f t_fp R .up =
        -(localizedCreate t_f t_fp R .up * annihilateOp m .down) := by
      refine eq_neg_of_add_eq_zero_left ?_
      rw [localizedCreate_def, Finset.mul_sum, Finset.sum_mul]
      simp_rw [mul_smul_comm, smul_mul_assoc, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun m' _ ↦ ?_
      have h0 := createOp_mul_annihilateOp_add_swap (M := OrbitalSite L₁ L₂) m' m .up .down
      simp only [Prod.mk.injEq, reduceCtorEq, and_false, ↓reduceIte] at h0
      rw [← smul_add, add_comm, h0, smul_zero]
    rw [← mul_apply_eq_comp, hcar, LinearMap.neg_apply, mul_apply_eq_comp, ih, map_zero, neg_zero]

private lemma clusterSpinZ_comm_localizedCreate_up_mem (t_f t_fp : ℝ)
    {C : Finset (FCell L₁ L₂)} {R : FCell L₁ L₂} (hR : R ∈ C) :
    clusterSpinZ t_f t_fp C * localizedCreate t_f t_fp R .up -
        localizedCreate t_f t_fp R .up * clusterSpinZ t_f t_fp C =
      ((1 / 2 : ℝ) : ℂ) • localizedCreate t_f t_fp R .up := by
  have hcm : ∀ (m m' : OrbitalSite L₁ L₂),
      (numOp m .up - numOp m .down) * createOp m' .up -
        createOp m' .up * (numOp m .up - numOp m .down) =
      if m = m' then createOp m' .up else 0 := fun m m' ↦ by
    have hcu : numOp m .up * createOp m' .up - createOp m' .up * numOp m .up =
        if m = m' then createOp m' .up else 0 := by
      have h1 := createOp_mul_createOp_add_swap (M := OrbitalSite L₁ L₂) m m' .up .up
      have h2 := createOp_mul_annihilateOp_add_swap (M := OrbitalSite L₁ L₂) m' m .up .up
      have hhd : numOp m .up * createOp m' .up - createOp m' .up * numOp m .up =
          createOp m .up * (annihilateOp m .up * createOp m' .up +
            createOp m' .up * annihilateOp m .up) -
          (createOp m .up * createOp m' .up + createOp m' .up * createOp m .up) *
            annihilateOp m .up := by rw [numOp_def]; noncomm_ring
      rw [hhd, h1, zero_mul, sub_zero, add_comm (annihilateOp m .up * createOp m' .up), h2]
      by_cases hmm : m = m'
      · subst hmm; simp
      · simp [hmm, Ne.symm hmm]
    have hcd : numOp m .down * createOp m' .up - createOp m' .up * numOp m .down = 0 := by
      have h1 := createOp_mul_createOp_add_swap (M := OrbitalSite L₁ L₂) m m' .down .up
      have h2 := createOp_mul_annihilateOp_add_swap (M := OrbitalSite L₁ L₂) m' m .up .down
      have hhd : numOp m .down * createOp m' .up - createOp m' .up * numOp m .down =
          createOp m .down * (annihilateOp m .down * createOp m' .up +
            createOp m' .up * annihilateOp m .down) -
          (createOp m .down * createOp m' .up + createOp m' .up * createOp m .down) *
            annihilateOp m .down := by rw [numOp_def]; noncomm_ring
      simp only [Prod.mk.injEq, reduceCtorEq, and_false, ↓reduceIte] at h2
      rw [hhd, h1, add_comm (annihilateOp m .down * createOp m' .up), h2,
        zero_mul, mul_zero, sub_zero]
    calc (numOp m .up - numOp m .down) * createOp m' .up -
          createOp m' .up * (numOp m .up - numOp m .down)
        = (numOp m .up * createOp m' .up - createOp m' .up * numOp m .up) -
            (numOp m .down * createOp m' .up - createOp m' .up * numOp m .down) := by
          noncomm_ring
      _ = if m = m' then createOp m' .up else 0 := by rw [hcu, hcd, sub_zero]
  rw [clusterSpinZ_eq_subSpin, subSpinZ_eq, localizedCreate_def, smul_mul_assoc, mul_smul_comm,
    ← smul_sub, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  simp_rw [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, ← Finset.sum_sub_distrib,
    ← smul_sub, hcm]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun m' _ ↦ ?_
  by_cases hm' : m' ∈ clusterSupport t_f t_fp C
  · rw [Finset.sum_eq_single m' (fun m _ hne ↦ by simp [hne]) (fun h ↦ absurd hm' h)]
    simp
  · have hw : localizedWavefn t_f t_fp R m' = 0 := by
      by_contra hne; exact hm' (mem_clusterSupport.mpr ⟨R, hR, hne⟩)
    simp [hw]

private lemma clusterSpinZ_comm_localizedCreate_up_of_disjoint (t_f t_fp : ℝ)
    (C : Finset (FCell L₁ L₂)) (R : FCell L₁ L₂)
    (hdisj : ∀ m ∈ clusterSupport t_f t_fp C, localizedWavefn t_f t_fp R m = 0) :
    clusterSpinZ t_f t_fp C * localizedCreate t_f t_fp R .up =
      localizedCreate t_f t_fp R .up * clusterSpinZ t_f t_fp C := by
  have hcm : ∀ (m m' : OrbitalSite L₁ L₂),
      (numOp m .up - numOp m .down) * createOp m' .up -
        createOp m' .up * (numOp m .up - numOp m .down) =
      if m = m' then createOp m' .up else 0 := fun m m' ↦ by
    have hcu : numOp m .up * createOp m' .up - createOp m' .up * numOp m .up =
        if m = m' then createOp m' .up else 0 := by
      have h1 := createOp_mul_createOp_add_swap (M := OrbitalSite L₁ L₂) m m' .up .up
      have h2 := createOp_mul_annihilateOp_add_swap (M := OrbitalSite L₁ L₂) m' m .up .up
      have hhd : numOp m .up * createOp m' .up - createOp m' .up * numOp m .up =
          createOp m .up * (annihilateOp m .up * createOp m' .up +
            createOp m' .up * annihilateOp m .up) -
          (createOp m .up * createOp m' .up + createOp m' .up * createOp m .up) *
            annihilateOp m .up := by rw [numOp_def]; noncomm_ring
      rw [hhd, h1, zero_mul, sub_zero, add_comm (annihilateOp m .up * createOp m' .up), h2]
      by_cases hmm : m = m'
      · subst hmm; simp
      · simp [hmm, Ne.symm hmm]
    have hcd : numOp m .down * createOp m' .up - createOp m' .up * numOp m .down = 0 := by
      have h1 := createOp_mul_createOp_add_swap (M := OrbitalSite L₁ L₂) m m' .down .up
      have h2 := createOp_mul_annihilateOp_add_swap (M := OrbitalSite L₁ L₂) m' m .up .down
      have hhd : numOp m .down * createOp m' .up - createOp m' .up * numOp m .down =
          createOp m .down * (annihilateOp m .down * createOp m' .up +
            createOp m' .up * annihilateOp m .down) -
          (createOp m .down * createOp m' .up + createOp m' .up * createOp m .down) *
            annihilateOp m .down := by rw [numOp_def]; noncomm_ring
      simp only [Prod.mk.injEq, reduceCtorEq, and_false, ↓reduceIte] at h2
      rw [hhd, h1, add_comm (annihilateOp m .down * createOp m' .up), h2,
        zero_mul, mul_zero, sub_zero]
    calc (numOp m .up - numOp m .down) * createOp m' .up -
          createOp m' .up * (numOp m .up - numOp m .down)
        = (numOp m .up * createOp m' .up - createOp m' .up * numOp m .up) -
            (numOp m .down * createOp m' .up - createOp m' .up * numOp m .down) := by
          noncomm_ring
      _ = if m = m' then createOp m' .up else 0 := by rw [hcu, hcd, sub_zero]
  refine sub_eq_zero.mp ?_
  rw [clusterSpinZ_eq_subSpin, subSpinZ_eq, localizedCreate_def, smul_mul_assoc, mul_smul_comm,
    ← smul_sub,
    Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine smul_eq_zero.mpr (.inr (Finset.sum_eq_zero fun m hm ↦ ?_))
  simp_rw [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, ← Finset.sum_sub_distrib,
    ← smul_sub, hcm]
  refine Finset.sum_eq_zero fun m' _ ↦ ?_
  split_ifs with h
  · rw [← h, hdisj m hm, ofReal_zero, zero_smul]
  · simp

private lemma clusterSpinZ_fmSeedState (t_f t_fp : ℝ) (A : Finset (FCell L₁ L₂))
    (c : ((overlapGraph L₁ L₂).induce (A : Set (FCell L₁ L₂))).ConnectedComponent) :
    clusterSpinZ t_f t_fp (clusterCellFinset A c) (fmSeedState t_f t_fp A) =
      (((clusterCellFinset A c).card / 2 : ℝ) : ℂ) • fmSeedState t_f t_fp A := by
  classical
  let C := clusterCellFinset A c
  have hind : ∀ l : List (FCell L₁ L₂), (∀ R ∈ l, R ∈ A) →
      clusterSpinZ t_f t_fp C ((l.foldr (fun R acc ↦ localizedCreate t_f t_fp R .up * acc) 1)
        vacuumState) =
      (((l.countP (fun R ↦ decide (R ∈ C)) : ℕ) / 2 : ℝ) : ℂ) •
        ((l.foldr (fun R acc ↦ localizedCreate t_f t_fp R .up * acc) 1) vacuumState) := by
    intro l hl
    induction l with
    | nil =>
      simp only [List.foldr_nil, one_apply_eq_self, List.countP_nil, Nat.cast_zero, zero_div,
        ofReal_zero, zero_smul]
      rw [clusterSpinZ_eq_subSpin, subSpinZ_eq, LinearMap.smul_apply, LinearMap.sum_apply,
        Finset.sum_eq_zero fun m _ ↦ ?_, smul_zero]
      simp only [LinearMap.sub_apply, numOp_def, mul_apply_eq_comp]
      rw [show annihilateOp m .up (vacuumState : FockSpace (OrbitalSite L₁ L₂)) = 0 from by
          convert annihilateOp_vacuumState (M := OrbitalSite L₁ L₂) m .up,
        show annihilateOp m .down (vacuumState : FockSpace (OrbitalSite L₁ L₂)) = 0 from by
          convert annihilateOp_vacuumState (M := OrbitalSite L₁ L₂) m .down,
        map_zero, map_zero, sub_zero]
    | cons R xs ih =>
      have hRA : R ∈ A := hl R List.mem_cons_self
      have ih' := ih fun Q hQ ↦ hl Q (List.mem_cons_of_mem R hQ)
      rw [List.foldr_cons, mul_apply_eq_comp]
      by_cases hRC : R ∈ C
      · have hcomm : clusterSpinZ t_f t_fp C * localizedCreate t_f t_fp R .up =
            localizedCreate t_f t_fp R .up * clusterSpinZ t_f t_fp C +
              ((1 / 2 : ℝ) : ℂ) • localizedCreate t_f t_fp R .up := by
          rw [← clusterSpinZ_comm_localizedCreate_up_mem t_f t_fp hRC]; abel
        rw [← mul_apply_eq_comp, hcomm, LinearMap.add_apply, LinearMap.smul_apply,
          mul_apply_eq_comp, ih', map_smul, List.countP_cons]
        simp only [decide_eq_true hRC, ↓reduceIte, ← add_smul]
        congr 1; push_cast; ring
      · have hcomm : clusterSpinZ t_f t_fp C * localizedCreate t_f t_fp R .up =
            localizedCreate t_f t_fp R .up * clusterSpinZ t_f t_fp C := by
          refine clusterSpinZ_comm_localizedCreate_up_of_disjoint t_f t_fp C R
            fun m hm ↦ by_contra fun hw ↦ ?_
          let c' := ((overlapGraph L₁ L₂).induce (A : Set (FCell L₁ L₂))).connectedComponentMk
            ⟨R, hRA⟩
          have hne : c ≠ c' := fun heq ↦ hRC (mem_clusterCellFinset.mpr ⟨hRA, heq.symm⟩)
          exact Finset.disjoint_left.mp (disjoint_clusterSupport t_f t_fp A hne) hm
            (mem_clusterSupport.mpr ⟨R, mem_clusterCellFinset.mpr ⟨hRA, rfl⟩, hw⟩)
        rw [← mul_apply_eq_comp, hcomm, mul_apply_eq_comp, ih', map_smul, List.countP_cons]
        simp only [decide_eq_false hRC, Bool.false_eq_true, ↓reduceIte, add_zero]
  have hcnt : ((A.sort fCellLE).countP (fun R ↦ decide (R ∈ C))) = C.card := by
    rw [List.countP_eq_length_filter]
    have hperm : ((A.sort fCellLE).filter (fun R ↦ decide (R ∈ C))).Nodup :=
      (A.sort_nodup fCellLE).filter _
    rw [← List.toFinset_card_of_nodup hperm]
    congr 1; ext R
    simp only [List.mem_toFinset, List.mem_filter, Finset.mem_sort, decide_eq_true_eq]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨clusterCellFinset_subset h, h⟩⟩
  rw [fmSeedState_def, prodSpinState_def, prodSpinCreate_def]
  simpa [hcnt] using hind (A.sort fCellLE) fun R hR ↦ (Finset.mem_sort fCellLE).mp hR

private lemma pow_comm_sub_right {R : Type*} [Ring R] (a b c : R)
    (h : a * b = b * (a - c)) (hbc : Commute b c) :
    ∀ k : ℕ, a * b ^ k = b ^ k * (a - k • c)
  | 0 => by simp
  | k + 1 => by
    conv_lhs => rw [pow_succ, ← mul_assoc, pow_comm_sub_right a b c h hbc k]
    calc b ^ k * (a - k • c) * b
        = b ^ k * (a * b - (k • c) * b) := by noncomm_ring
      _ = b ^ k * (b * (a - c) - b * (k • c)) := by
          rw [h, smul_mul_assoc, hbc.symm.eq, ← mul_smul_comm]
      _ = b ^ k * (b * (a - c - k • c)) := by noncomm_ring
      _ = (b ^ k * b) * (a - (k + 1) • c) := by rw [succ_nsmul]; noncomm_ring
      _ = b ^ (k + 1) * (a - (k + 1) • c) := by rw [← pow_succ]

private lemma clusterSpinZ_comm_clusterSpinMinus_pow (t_f t_fp : ℝ) (C : Finset (FCell L₁ L₂))
    (k : ℕ) :
    clusterSpinZ t_f t_fp C * clusterSpinMinus t_f t_fp C ^ k =
      clusterSpinMinus t_f t_fp C ^ k * (clusterSpinZ t_f t_fp C - (k : ℂ) • 1) := by
  have h1 : clusterSpinZ t_f t_fp C * clusterSpinMinus t_f t_fp C =
      clusterSpinMinus t_f t_fp C * (clusterSpinZ t_f t_fp C - 1) := by
    have h := subSpinZ_comm_subSpinMinus (clusterSupport t_f t_fp C)
    rw [← clusterSpinZ_eq_subSpin, ← clusterSpinMinus_eq_subSpin] at h
    calc clusterSpinZ t_f t_fp C * clusterSpinMinus t_f t_fp C
        = (clusterSpinZ t_f t_fp C * clusterSpinMinus t_f t_fp C -
            clusterSpinMinus t_f t_fp C * clusterSpinZ t_f t_fp C) +
            clusterSpinMinus t_f t_fp C * clusterSpinZ t_f t_fp C := by abel
      _ = -clusterSpinMinus t_f t_fp C +
            clusterSpinMinus t_f t_fp C * clusterSpinZ t_f t_fp C := by rw [h]
      _ = clusterSpinMinus t_f t_fp C * (clusterSpinZ t_f t_fp C - 1) := by noncomm_ring
  have hpow := pow_comm_sub_right (clusterSpinZ t_f t_fp C) (clusterSpinMinus t_f t_fp C) 1 h1
    (Commute.one_right _) k
  simpa only [Nat.cast_smul_eq_nsmul] using hpow

private lemma commute_clusterSpinComp_of_disjoint (t_f t_fp : ℝ) (C₁ C₂ : Finset (FCell L₁ L₂))
    (hdisj : Disjoint (clusterSupport t_f t_fp C₁) (clusterSupport t_f t_fp C₂)) (i j : Fin 3) :
    Commute (clusterSpinComp t_f t_fp C₁ i) (clusterSpinComp t_f t_fp C₂ j) := by
  rw [clusterSpinComp_def, clusterSpinComp_def]
  exact Commute.sum_left _ _ _ fun m₁ hm₁ ↦ Commute.sum_right _ _ _ fun m₂ hm₂ ↦
    commute_spinOp_of_ne (fun heq ↦ by subst heq; exact Finset.disjoint_left.mp hdisj hm₁ hm₂) i j

private lemma commute_clusterSpinComp_clusterSpinMinus_of_disjoint (t_f t_fp : ℝ)
    (C₁ C₂ : Finset (FCell L₁ L₂))
    (hdisj : Disjoint (clusterSupport t_f t_fp C₁) (clusterSupport t_f t_fp C₂)) (i : Fin 3) :
    Commute (clusterSpinComp t_f t_fp C₁ i) (clusterSpinMinus t_f t_fp C₂) := by
  rw [clusterSpinComp_def, clusterSpinMinus_def]
  exact Commute.sum_left _ _ _ fun m₁ hm₁ ↦ Commute.sum_right _ _ _ fun m₂ hm₂ ↦
    commute_spinOp_bilinear_of_ne
      (fun heq ↦ by subst heq; exact Finset.disjoint_left.mp hdisj hm₁ hm₂) i .down .up

private lemma commute_clusterSpinSq_clusterSpinMinus (t_f t_fp : ℝ) (A : Finset (FCell L₁ L₂))
    (c c' : ((overlapGraph L₁ L₂).induce (A : Set (FCell L₁ L₂))).ConnectedComponent) :
    Commute (clusterSpinSq t_f t_fp (clusterCellFinset A c))
      (clusterSpinMinus t_f t_fp (clusterCellFinset A c')) := by
  by_cases h : c = c'
  · subst h; rw [clusterSpinSq_def, clusterSpinMinus_def]
    exact commute_subSpinSq_subSpinMinus (clusterSupport t_f t_fp (clusterCellFinset A c))
  · rw [clusterSpinSq_def]
    refine Commute.sum_left _ _ _ fun i _ ↦ ?_
    have hc := commute_clusterSpinComp_clusterSpinMinus_of_disjoint t_f t_fp
      (clusterCellFinset A c) (clusterCellFinset A c') (disjoint_clusterSupport t_f t_fp A h) i
    exact hc.mul_left hc

private lemma noncommProd_erase_mul_left {M ι : Type*} [Monoid M] [DecidableEq ι]
    (s : Finset ι) (f : ι → M) (hf : (s : Set ι).Pairwise (Function.onFun Commute f))
    {a : ι} (ha : a ∈ s) :
    s.noncommProd f hf =
      f a * (s.erase a).noncommProd f (hf.mono (Finset.erase_subset a s)) := by
  classical
  have h1 : s.noncommProd f hf = (insert a (s.erase a)).noncommProd f (by
      rwa [Finset.insert_erase ha]) := by
    refine Finset.noncommProd_congr (Finset.insert_erase ha).symm (fun _ _ ↦ rfl) _
  rw [h1, Finset.noncommProd_insert_of_notMem _ _ _ _ (Finset.notMem_erase a s)]

/-- Eigenvalue of `clusterSpinZ` on `phClusterBasisState t_f t_fp A r`. -/
theorem clusterSpinZ_phClusterBasisState (t_f t_fp : ℝ) (A : Finset (FCell L₁ L₂))
    (r : ((overlapGraph L₁ L₂).induce (A : Set (FCell L₁ L₂))).ConnectedComponent → ℕ)
    (c : ((overlapGraph L₁ L₂).induce (A : Set (FCell L₁ L₂))).ConnectedComponent) :
    clusterSpinZ t_f t_fp (clusterCellFinset A c) (phClusterBasisState t_f t_fp A r) =
      ((((clusterCellFinset A c).card : ℝ) / 2 - (r c : ℝ) : ℝ) : ℂ) •
        phClusterBasisState t_f t_fp A r := by
  classical
  let fop := fun c' ↦ clusterSpinMinus t_f t_fp (clusterCellFinset A c') ^ r c'
  have hfop : ((clusterComponents A : Set _)).Pairwise (Function.onFun Commute fop) :=
    fun _ _ _ _ _ ↦ (commute_clusterSpinMinus t_f t_fp _ _).pow_left _ |>.pow_right _
  let restOp := ((clusterComponents A).erase c).noncommProd fop
    (hfop.mono (Finset.erase_subset c _))
  have hsplit : phClusterBasisState t_f t_fp A r =
      fop c (restOp (fmSeedState t_f t_fp A)) := by
    rw [phClusterBasisState_def, noncommProd_erase_mul_left (clusterComponents A) fop hfop
      (mem_clusterComponents A c), mul_apply_eq_comp]
  have hcomm_rest : Commute (clusterSpinZ t_f t_fp (clusterCellFinset A c)) restOp := by
    refine Finset.noncommProd_induction _ _ _ (fun x ↦
        Commute (clusterSpinZ t_f t_fp (clusterCellFinset A c)) x)
      (fun _ _ ha hb ↦ ha.mul_right hb) (Commute.one_right _) (fun c' hc' ↦ Commute.pow_right ?_ _)
    have hne : c ≠ c' := (Finset.mem_erase.mp hc').1.symm
    exact commute_clusterSpinComp_clusterSpinMinus_of_disjoint t_f t_fp
      (clusterCellFinset A c) (clusterCellFinset A c') (disjoint_clusterSupport t_f t_fp A hne) 2
  rw [hsplit, ← mul_apply_eq_comp, clusterSpinZ_comm_clusterSpinMinus_pow,
    mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
    ← mul_apply_eq_comp, hcomm_rest.eq, mul_apply_eq_comp, clusterSpinZ_fmSeedState, map_smul,
    ← sub_smul, map_smul]
  congr 1; push_cast; ring

/-- Eigenvalue of `clusterSpinSq` on `phClusterBasisState t_f t_fp A r`. -/
theorem clusterSpinSq_phClusterBasisState (t_f t_fp : ℝ) (A : Finset (FCell L₁ L₂))
    (r : ((overlapGraph L₁ L₂).induce (A : Set (FCell L₁ L₂))).ConnectedComponent → ℕ)
    (c : ((overlapGraph L₁ L₂).induce (A : Set (FCell L₁ L₂))).ConnectedComponent) :
    clusterSpinSq t_f t_fp (clusterCellFinset A c) (phClusterBasisState t_f t_fp A r) =
      ((((clusterCellFinset A c).card / 2 : ℝ) * ((clusterCellFinset A c).card / 2 + 1) : ℝ) : ℂ) •
        phClusterBasisState t_f t_fp A r := by
  have hcomm : Commute (clusterSpinSq t_f t_fp (clusterCellFinset A c))
      ((clusterComponents A).noncommProd
        (fun c' ↦ clusterSpinMinus t_f t_fp (clusterCellFinset A c') ^ r c')
        (fun _ _ _ _ _ ↦ (commute_clusterSpinMinus t_f t_fp _ _).pow_left _ |>.pow_right _)) :=
    Finset.noncommProd_induction _ _ _ (fun x ↦
        Commute (clusterSpinSq t_f t_fp (clusterCellFinset A c)) x)
      (fun _ _ ha hb ↦ ha.mul_right hb) (Commute.one_right _)
      (fun c' _ ↦ (commute_clusterSpinSq_clusterSpinMinus t_f t_fp A c c').pow_right _)
  have hseed : clusterSpinSq t_f t_fp (clusterCellFinset A c) (fmSeedState t_f t_fp A) =
      ((((clusterCellFinset A c).card / 2 : ℝ) * ((clusterCellFinset A c).card / 2 + 1) : ℝ) : ℂ) •
        fmSeedState t_f t_fp A := by
    rw [clusterSpinSq_eq_subSpin, subSpinSq_eq_subSpinMinus_mul_subSpinPlus,
      LinearMap.add_apply, mul_apply_eq_comp]
    have hplus : subSpinPlus (clusterSupport t_f t_fp (clusterCellFinset A c))
        (fmSeedState t_f t_fp A) = 0 := by
      rw [subSpinPlus, LinearMap.sum_apply]
      exact Finset.sum_eq_zero fun m _ ↦ by
        rw [mul_apply_eq_comp, annihilateOp_down_fmSeedState, map_zero]
    rw [hplus, map_zero, zero_add, mul_apply_eq_comp, LinearMap.add_apply, one_apply_eq_self,
      ← clusterSpinZ_eq_subSpin, clusterSpinZ_fmSeedState]
    nth_rw 2 [← one_smul ℂ (fmSeedState t_f t_fp A)]
    rw [← add_smul, map_smul, clusterSpinZ_fmSeedState, smul_smul]
    congr 1; push_cast; ring
  rw [phClusterBasisState_def, ← mul_apply_eq_comp, hcomm.eq, mul_apply_eq_comp, hseed, map_smul]

private lemma annihilateOp_prodSpinState_of_not_mem_support (t_f t_fp : ℝ)
    (A : Finset (FCell L₁ L₂)) (m : OrbitalSite L₁ L₂) (σ : Spin)
    (hnot : m ∉ clusterSupport t_f t_fp A) (τ : A → Spin) :
    annihilateOp m σ (prodSpinState t_f t_fp A (extendSpin τ)) = 0 := by
  have hw : ∀ R ∈ A, localizedWavefn t_f t_fp R m = 0 := fun R hR ↦ by
    by_contra hne; exact hnot (mem_clusterSupport.mpr ⟨R, hR, hne⟩)
  rw [prodSpinState_def, prodSpinCreate_def]
  have hind : ∀ l : List (FCell L₁ L₂), (∀ R ∈ l, R ∈ A) →
      annihilateOp m σ
        ((l.foldr (fun R acc ↦ localizedCreate t_f t_fp R (extendSpin τ R) * acc) 1)
          vacuumState) = 0 := by
    intro l hl
    induction l with
    | nil =>
      simp only [List.foldr_nil, one_apply_eq_self]
      convert annihilateOp_vacuumState (M := OrbitalSite L₁ L₂) m σ
    | cons R xs ih =>
      rw [List.foldr_cons, mul_apply_eq_comp]
      have hcar : annihilateOp m σ * localizedCreate t_f t_fp R (extendSpin τ R) =
          -(localizedCreate t_f t_fp R (extendSpin τ R) * annihilateOp m σ) := by
        refine eq_neg_of_add_eq_zero_left ?_
        rw [localizedCreate_def, Finset.mul_sum, Finset.sum_mul]
        simp_rw [mul_smul_comm, smul_mul_assoc, ← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun m' _ ↦ ?_
        rw [← smul_add, add_comm, createOp_mul_annihilateOp_add_swap]
        split_ifs with h
        · rw [(Prod.mk.injEq .. |>.mp h).1, hw R (hl R List.mem_cons_self), ofReal_zero,
            zero_smul]
        · simp
      rw [← mul_apply_eq_comp, hcar, LinearMap.neg_apply, mul_apply_eq_comp,
        ih (fun Q hQ ↦ hl Q (List.mem_cons_of_mem R hQ)), map_zero, neg_zero]
  exact hind (A.sort fCellLE) fun R hR ↦ (Finset.mem_sort fCellLE).mp hR

private lemma annihilateOp_phClusterBasisState_of_not_mem_support (t_f t_fp : ℝ)
    (A : Finset (FCell L₁ L₂))
    (r : ((overlapGraph L₁ L₂).induce (A : Set (FCell L₁ L₂))).ConnectedComponent → ℕ)
    {m : OrbitalSite L₁ L₂} (hnot : m ∉ clusterSupport t_f t_fp A) (σ : Spin) :
    annihilateOp m σ (phClusterBasisState t_f t_fp A r) = 0 := by
  rw [phClusterBasisState_eq_factorial_smul_sum, map_smul, map_sum,
    Finset.sum_eq_zero fun τ _ ↦
      annihilateOp_prodSpinState_of_not_mem_support t_f t_fp A m σ hnot τ,
    smul_zero]

private lemma spinOp_phClusterBasisState_of_not_mem_support (t_f t_fp : ℝ)
    (A : Finset (FCell L₁ L₂))
    (r : ((overlapGraph L₁ L₂).induce (A : Set (FCell L₁ L₂))).ConnectedComponent → ℕ)
    {m : OrbitalSite L₁ L₂} (hnot : m ∉ clusterSupport t_f t_fp A) (i : Fin 3) :
    spinOp m i (phClusterBasisState t_f t_fp A r) = 0 := by
  change (((1 / 2 : ℝ) : ℂ) • ∑ μ : Spin, ∑ ν : Spin,
    (TauCeti.pauli (Pi.single i 1) μ.toFin ν.toFin) • (createOp m μ * annihilateOp m ν))
    (phClusterBasisState t_f t_fp A r) = 0
  rw [LinearMap.smul_apply, LinearMap.sum_apply, Finset.sum_eq_zero fun μ _ ↦ by
    rw [LinearMap.sum_apply, Finset.sum_eq_zero fun ν _ ↦ by
      rw [LinearMap.smul_apply, mul_apply_eq_comp,
        annihilateOp_phClusterBasisState_of_not_mem_support t_f t_fp A r hnot ν, map_zero,
        smul_zero]], smul_zero]

private lemma clusterSupport_biUnion (t_f t_fp : ℝ) (A : Finset (FCell L₁ L₂)) :
    (clusterComponents A).biUnion (fun c ↦ clusterSupport t_f t_fp (clusterCellFinset A c)) =
      clusterSupport t_f t_fp A := by
  ext m
  simp only [Finset.mem_biUnion, mem_clusterComponents, true_and, mem_clusterSupport,
    mem_clusterCellFinset]
  constructor
  · rintro ⟨c, R, ⟨hRA, _⟩, hw⟩; exact ⟨R, hRA, hw⟩
  · rintro ⟨R, hRA, hw⟩; exact ⟨_, R, ⟨hRA, rfl⟩, hw⟩

/-- Decomposition of `totalSpinSq` on `phClusterBasisState` into intra-cluster `clusterSpinSq`
terms and cross-cluster `c₁ ≠ c₂` bilinear terms. -/
lemma totalSpinSq_phClusterBasisState_decomp (t_f t_fp : ℝ)
    (A : Finset (FCell L₁ L₂))
    (r : ((overlapGraph L₁ L₂).induce (A : Set (FCell L₁ L₂))).ConnectedComponent → ℕ) :
    totalSpinSq (OrbitalSite L₁ L₂) (phClusterBasisState t_f t_fp A r) =
      (∑ c ∈ clusterComponents A,
        clusterSpinSq t_f t_fp (clusterCellFinset A c) (phClusterBasisState t_f t_fp A r)) +
      ∑ c₁ ∈ clusterComponents A,
        ∑ c₂ ∈ @Finset.erase _ (Classical.decEq _) (clusterComponents A) c₁,
          (∑ i : Fin 3, clusterSpinComp t_f t_fp (clusterCellFinset A c₁) i *
            clusterSpinComp t_f t_fp (clusterCellFinset A c₂) i)
            (phClusterBasisState t_f t_fp A r) := by
  classical
  set φ := phClusterBasisState t_f t_fp A r
  let S_in (i : Fin 3) : FockOp (OrbitalSite L₁ L₂) :=
    ∑ c ∈ clusterComponents A, clusterSpinComp t_f t_fp (clusterCellFinset A c) i
  let S_out (i : Fin 3) : FockOp (OrbitalSite L₁ L₂) :=
    ∑ m ∈ Finset.univ \ clusterSupport t_f t_fp A, spinOp m i
  have hsplit_i (i : Fin 3) : totalSpinComp (OrbitalSite L₁ L₂) i = S_in i + S_out i := by
    have h1 : S_in i = ∑ m ∈ clusterSupport t_f t_fp A, spinOp m i := by
      simp only [S_in, clusterSpinComp_def]
      rw [← clusterSupport_biUnion, Finset.sum_biUnion]
      exact fun c₁ _ c₂ _ hne ↦ disjoint_clusterSupport t_f t_fp A hne
    change ∑ m : OrbitalSite L₁ L₂, spinOp m i = S_in i + S_out i
    rw [h1, add_comm]
    exact (Finset.sum_sdiff (Finset.subset_univ (clusterSupport t_f t_fp A))).symm
  have hOut (i : Fin 3) : S_out i φ = 0 := by
    rw [LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    exact spinOp_phClusterBasisState_of_not_mem_support t_f t_fp A r
      (Finset.mem_sdiff.mp hm).2 i
  have hcomm (i : Fin 3) : Commute (S_out i) (S_in i) := by
    refine Commute.sum_left _ _ _ fun m hm ↦ Commute.sum_right _ _ _ fun c _ ↦ ?_
    rw [clusterSpinComp_def]
    refine Commute.sum_right _ _ _ fun m' hm' ↦ ?_
    have hm_not : m ∉ clusterSupport t_f t_fp A := (Finset.mem_sdiff.mp hm).2
    have hm'_in : m' ∈ clusterSupport t_f t_fp A := by
      rw [← clusterSupport_biUnion]
      exact Finset.mem_biUnion.mpr ⟨c, mem_clusterComponents A c, hm'⟩
    exact commute_spinOp_of_ne (fun heq ↦ by subst heq; exact hm_not hm'_in) i i
  have hsq_i (i : Fin 3) :
      (totalSpinComp (OrbitalSite L₁ L₂) i * totalSpinComp (OrbitalSite L₁ L₂) i) φ =
        (S_in i * S_in i) φ := by
    rw [hsplit_i i, add_mul, mul_add, mul_add, LinearMap.add_apply, LinearMap.add_apply,
      LinearMap.add_apply, mul_apply_eq_comp (S_in i) (S_out i), hOut i, map_zero, add_zero,
      mul_apply_eq_comp (S_out i) (S_out i), hOut i, map_zero, add_zero,
      (hcomm i).eq, mul_apply_eq_comp (S_in i) (S_out i), hOut i, map_zero, add_zero]
  have hS_in_sq (i : Fin 3) : S_in i * S_in i =
      (∑ c ∈ clusterComponents A,
        clusterSpinComp t_f t_fp (clusterCellFinset A c) i *
          clusterSpinComp t_f t_fp (clusterCellFinset A c) i) +
      ∑ c₁ ∈ clusterComponents A,
        ∑ c₂ ∈ @Finset.erase _ (Classical.decEq _) (clusterComponents A) c₁,
          clusterSpinComp t_f t_fp (clusterCellFinset A c₁) i *
            clusterSpinComp t_f t_fp (clusterCellFinset A c₂) i := by
    simp only [S_in]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c₁ hc₁ ↦ ?_
    exact (@Finset.add_sum_erase _ _ _ (Classical.decEq _) (clusterComponents A)
      (fun c₂ ↦ clusterSpinComp t_f t_fp (clusterCellFinset A c₁) i *
        clusterSpinComp t_f t_fp (clusterCellFinset A c₂) i) _ hc₁).symm
  rw [totalSpinSq_def_priv, LinearMap.sum_apply]
  simp_rw [hsq_i, hS_in_sq, LinearMap.add_apply, LinearMap.sum_apply, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [clusterSpinSq_def, LinearMap.sum_apply]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c₁ _ ↦ ?_
    rw [Finset.sum_comm]

private lemma fockInner_smul_left' {M : Type*} [Fintype M] (c : ℂ) (φ ψ : FockSpace M) :
    fockInner (c • φ) ψ = conj c * fockInner φ ψ := by
  rw [fockInner_eq, fockInner_eq]
  simp only [Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum, mul_assoc]

private lemma fockInner_smul_right' {M : Type*} [Fintype M] (c : ℂ) (φ ψ : FockSpace M) :
    fockInner φ (c • ψ) = c * fockInner φ ψ := by
  rw [fockInner_eq, fockInner_eq]
  simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm]

private lemma fockInner_add_right' {M : Type*} [Fintype M] (φ ψ₁ ψ₂ : FockSpace M) :
    fockInner φ (ψ₁ + ψ₂) = fockInner φ ψ₁ + fockInner φ ψ₂ := by
  rw [fockInner_eq, fockInner_eq, fockInner_eq]
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]

private lemma fockInner_sum_right' {M : Type*} [Fintype M] {ι : Type*} (φ : FockSpace M)
    (s : Finset ι) (f : ι → FockSpace M) :
    fockInner φ (∑ i ∈ s, f i) = ∑ i ∈ s, fockInner φ (f i) := by
  simp_rw [fockInner_eq, Finset.sum_apply, Finset.mul_sum]; exact Finset.sum_comm

private lemma fockInner_clusterSpinPlus_zero (t_f t_fp : ℝ) (A : Finset (FCell L₁ L₂))
    (r : ((overlapGraph L₁ L₂).induce (A : Set (FCell L₁ L₂))).ConnectedComponent → ℕ)
    {c₁ c₂ : ((overlapGraph L₁ L₂).induce (A : Set (FCell L₁ L₂))).ConnectedComponent}
    (hne : c₁ ≠ c₂) (i : Fin 3) :
    fockInner (phClusterBasisState t_f t_fp A r)
      ((clusterSpinPlus t_f t_fp (clusterCellFinset A c₁) *
        clusterSpinComp t_f t_fp (clusterCellFinset A c₂) i)
          (phClusterBasisState t_f t_fp A r)) = 0 := by
  let φ := phClusterBasisState t_f t_fp A r
  let C₁ := clusterCellFinset A c₁
  let C₂ := clusterCellFinset A c₂
  let ξ := clusterSpinComp t_f t_fp C₂ i φ
  let m₁ : ℝ := (C₁.card : ℝ) / 2 - (r c₁ : ℝ)
  have hcomm : Commute (clusterSpinZ t_f t_fp C₁) (clusterSpinComp t_f t_fp C₂ i) :=
    commute_clusterSpinComp_of_disjoint t_f t_fp C₁ C₂ (disjoint_clusterSupport t_f t_fp A hne) 2 i
  have hξ : clusterSpinZ t_f t_fp C₁ ξ = (m₁ : ℂ) • ξ := by
    dsimp only [ξ]
    rw [← mul_apply_eq_comp, hcomm.eq, mul_apply_eq_comp, clusterSpinZ_phClusterBasisState,
      map_smul]
  have hcomm_p : subSpinZ (clusterSupport t_f t_fp C₁) * subSpinPlus (clusterSupport t_f t_fp C₁) =
      subSpinPlus (clusterSupport t_f t_fp C₁) * (subSpinZ (clusterSupport t_f t_fp C₁) + 1) := by
    have h := subSpinZ_comm_subSpinPlus (clusterSupport t_f t_fp C₁)
    calc subSpinZ (clusterSupport t_f t_fp C₁) * subSpinPlus (clusterSupport t_f t_fp C₁)
        = (subSpinZ (clusterSupport t_f t_fp C₁) * subSpinPlus (clusterSupport t_f t_fp C₁) -
            subSpinPlus (clusterSupport t_f t_fp C₁) * subSpinZ (clusterSupport t_f t_fp C₁)) +
            subSpinPlus (clusterSupport t_f t_fp C₁) * subSpinZ (clusterSupport t_f t_fp C₁) := by
          abel
      _ = subSpinPlus (clusterSupport t_f t_fp C₁) *
            (subSpinZ (clusterSupport t_f t_fp C₁) + 1) := by rw [h]; noncomm_ring
  have hraised : clusterSpinZ t_f t_fp C₁ (clusterSpinPlus t_f t_fp C₁ ξ) =
      ((m₁ : ℂ) + 1) • clusterSpinPlus t_f t_fp C₁ ξ := by
    rw [clusterSpinZ_eq_subSpin, clusterSpinPlus_eq_subSpin, ← mul_apply_eq_comp, hcomm_p,
      mul_apply_eq_comp, LinearMap.add_apply, one_apply_eq_self, ← clusterSpinZ_eq_subSpin,
      ← clusterSpinPlus_eq_subSpin, hξ]
    nth_rw 2 [← one_smul ℂ ξ]
    rw [← add_smul, map_smul]
  have heq : fockInner (clusterSpinZ t_f t_fp C₁ φ) (clusterSpinPlus t_f t_fp C₁ ξ) =
      fockInner φ (clusterSpinZ t_f t_fp C₁ (clusterSpinPlus t_f t_fp C₁ ξ)) :=
    fockInner_subSpinZ_left (clusterSupport t_f t_fp C₁) φ _
  rw [clusterSpinZ_phClusterBasisState, hraised, fockInner_smul_left', fockInner_smul_right',
    conj_ofReal] at heq
  change (m₁ : ℂ) * fockInner φ ((clusterSpinPlus t_f t_fp C₁ *
      clusterSpinComp t_f t_fp C₂ i) φ) =
    ((m₁ : ℂ) + 1) * fockInner φ ((clusterSpinPlus t_f t_fp C₁ *
      clusterSpinComp t_f t_fp C₂ i) φ) at heq
  linear_combination -heq

private lemma fockInner_clusterSpinMinus_zero (t_f t_fp : ℝ) (A : Finset (FCell L₁ L₂))
    (r : ((overlapGraph L₁ L₂).induce (A : Set (FCell L₁ L₂))).ConnectedComponent → ℕ)
    {c₁ c₂ : ((overlapGraph L₁ L₂).induce (A : Set (FCell L₁ L₂))).ConnectedComponent}
    (hne : c₁ ≠ c₂) (i : Fin 3) :
    fockInner (phClusterBasisState t_f t_fp A r)
      ((clusterSpinMinus t_f t_fp (clusterCellFinset A c₁) *
        clusterSpinComp t_f t_fp (clusterCellFinset A c₂) i)
          (phClusterBasisState t_f t_fp A r)) = 0 := by
  let φ := phClusterBasisState t_f t_fp A r
  let C₁ := clusterCellFinset A c₁
  let C₂ := clusterCellFinset A c₂
  let ξ := clusterSpinComp t_f t_fp C₂ i φ
  let m₁ : ℝ := (C₁.card : ℝ) / 2 - (r c₁ : ℝ)
  have hcomm : Commute (clusterSpinZ t_f t_fp C₁) (clusterSpinComp t_f t_fp C₂ i) :=
    commute_clusterSpinComp_of_disjoint t_f t_fp C₁ C₂ (disjoint_clusterSupport t_f t_fp A hne) 2 i
  have hξ : clusterSpinZ t_f t_fp C₁ ξ = (m₁ : ℂ) • ξ := by
    dsimp only [ξ]
    rw [← mul_apply_eq_comp, hcomm.eq, mul_apply_eq_comp, clusterSpinZ_phClusterBasisState,
      map_smul]
  have hcomm_m := clusterSpinZ_comm_clusterSpinMinus_pow t_f t_fp C₁ 1
  rw [pow_one] at hcomm_m
  have hlowered : clusterSpinZ t_f t_fp C₁ (clusterSpinMinus t_f t_fp C₁ ξ) =
      ((m₁ : ℂ) - 1) • clusterSpinMinus t_f t_fp C₁ ξ := by
    rw [← mul_apply_eq_comp, hcomm_m, mul_apply_eq_comp, LinearMap.sub_apply,
      LinearMap.smul_apply, one_apply_eq_self, hξ, map_sub, map_smul, map_smul, ← sub_smul]
    simp
  have heq : fockInner (clusterSpinZ t_f t_fp C₁ φ) (clusterSpinMinus t_f t_fp C₁ ξ) =
      fockInner φ (clusterSpinZ t_f t_fp C₁ (clusterSpinMinus t_f t_fp C₁ ξ)) :=
    fockInner_subSpinZ_left (clusterSupport t_f t_fp C₁) φ _
  rw [clusterSpinZ_phClusterBasisState, hlowered, fockInner_smul_left', fockInner_smul_right',
    conj_ofReal] at heq
  change (m₁ : ℂ) * fockInner φ ((clusterSpinMinus t_f t_fp C₁ *
      clusterSpinComp t_f t_fp C₂ i) φ) =
    ((m₁ : ℂ) - 1) * fockInner φ ((clusterSpinMinus t_f t_fp C₁ *
      clusterSpinComp t_f t_fp C₂ i) φ) at heq
  linear_combination heq

private lemma fockInner_crossCluster_eq (t_f t_fp : ℝ) (A : Finset (FCell L₁ L₂))
    (r : ((overlapGraph L₁ L₂).induce (A : Set (FCell L₁ L₂))).ConnectedComponent → ℕ)
    {c₁ c₂ : ((overlapGraph L₁ L₂).induce (A : Set (FCell L₁ L₂))).ConnectedComponent}
    (hne : c₁ ≠ c₂) :
    fockInner (phClusterBasisState t_f t_fp A r)
      ((∑ i : Fin 3, clusterSpinComp t_f t_fp (clusterCellFinset A c₁) i *
        clusterSpinComp t_f t_fp (clusterCellFinset A c₂) i)
          (phClusterBasisState t_f t_fp A r)) =
      ((((clusterCellFinset A c₁).card : ℝ) / 2 - (r c₁ : ℝ) : ℝ) *
        (((clusterCellFinset A c₂).card : ℝ) / 2 - (r c₂ : ℝ) : ℝ) : ℂ) *
      fockInner (phClusterBasisState t_f t_fp A r) (phClusterBasisState t_f t_fp A r) := by
  let φ := phClusterBasisState t_f t_fp A r
  let C₁ := clusterCellFinset A c₁
  let C₂ := clusterCellFinset A c₂
  have h0 : fockInner φ ((clusterSpinComp t_f t_fp C₁ 0 *
      clusterSpinComp t_f t_fp C₂ 0) φ) = 0 := by
    rw [clusterSpinComp_eq_subSpin, subSpinComp_zero_eq, ← clusterSpinPlus_eq_subSpin,
      ← clusterSpinMinus_eq_subSpin, smul_mul_assoc, add_mul, LinearMap.smul_apply,
      LinearMap.add_apply, fockInner_smul_right', fockInner_add_right',
      fockInner_clusterSpinPlus_zero t_f t_fp A r hne 0,
      fockInner_clusterSpinMinus_zero t_f t_fp A r hne 0, add_zero, mul_zero]
  have h1 : fockInner φ ((clusterSpinComp t_f t_fp C₁ 1 *
      clusterSpinComp t_f t_fp C₂ 1) φ) = 0 := by
    rw [clusterSpinComp_eq_subSpin, subSpinComp_one_eq, ← clusterSpinPlus_eq_subSpin,
      ← clusterSpinMinus_eq_subSpin, smul_mul_assoc, add_mul, smul_mul_assoc, smul_mul_assoc,
      LinearMap.smul_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
      fockInner_smul_right', fockInner_add_right', fockInner_smul_right', fockInner_smul_right',
      fockInner_clusterSpinPlus_zero t_f t_fp A r hne 1,
      fockInner_clusterSpinMinus_zero t_f t_fp A r hne 1, mul_zero, mul_zero, add_zero, mul_zero]
  have h2 : fockInner φ ((clusterSpinComp t_f t_fp C₁ 2 * clusterSpinComp t_f t_fp C₂ 2) φ) =
      (((C₁.card : ℝ) / 2 - (r c₁ : ℝ) : ℝ) * ((C₂.card : ℝ) / 2 - (r c₂ : ℝ) : ℝ) : ℂ) *
        fockInner φ φ := by
    rw [← clusterSpinZ_def, ← clusterSpinZ_def]
    rw [mul_apply_eq_comp, clusterSpinZ_phClusterBasisState, map_smul,
      clusterSpinZ_phClusterBasisState, smul_smul, fockInner_smul_right']
    congr 1; push_cast; ring
  rw [LinearMap.sum_apply, fockInner_sum_right', Fin.sum_univ_three, h0, h1, h2, zero_add,
    zero_add]

/-- Normalized spin-squared expectation value `⟪ψ, S²_tot ψ⟫ / ⟪ψ, ψ⟫`. -/
noncomputable def spinExpectation (ψ : FockSpace (OrbitalSite L₁ L₂)) : ℝ :=
  (fockInner ψ (totalSpinSq (OrbitalSite L₁ L₂) ψ) / fockInner ψ ψ).re

/-- Definitional expansion of `spinExpectation`. -/
lemma spinExpectation_def (ψ : FockSpace (OrbitalSite L₁ L₂)) :
    spinExpectation ψ = (fockInner ψ (totalSpinSq (OrbitalSite L₁ L₂) ψ) / fockInner ψ ψ).re := by
  unfold spinExpectation; rfl

/-- Exact complex Rayleigh quotient `⟪φ, S²_tot φ⟫ / ⟪φ, φ⟫` on `phClusterBasisState`. -/
theorem fockInner_totalSpinSq_div_phClusterBasisState {t_f t_fp : ℝ} (ht_fp : t_fp ≠ 0)
    (A : Finset (FCell L₁ L₂))
    {r : ((overlapGraph L₁ L₂).induce (A : Set (FCell L₁ L₂))).ConnectedComponent → ℕ}
    (hr : ∀ c, r c ≤ (clusterCellFinset A c).card) :
    fockInner (phClusterBasisState t_f t_fp A r)
        (totalSpinSq (OrbitalSite L₁ L₂) (phClusterBasisState t_f t_fp A r)) /
      fockInner (phClusterBasisState t_f t_fp A r) (phClusterBasisState t_f t_fp A r) =
    (((∑ c ∈ clusterComponents A,
        (((clusterCellFinset A c).card : ℝ) / 2) *
          (((clusterCellFinset A c).card : ℝ) / 2 + 1)) +
      ∑ c₁ ∈ clusterComponents A,
        ∑ c₂ ∈ @Finset.erase _ (Classical.decEq _) (clusterComponents A) c₁,
          (((clusterCellFinset A c₁).card : ℝ) / 2 - (r c₁ : ℝ)) *
            (((clusterCellFinset A c₂).card : ℝ) / 2 - (r c₂ : ℝ)) : ℝ) : ℂ) := by
  set φ := phClusterBasisState t_f t_fp A r
  have hne : fockInner φ φ ≠ 0 :=
    (fockInner_self_eq_zero_iff φ).not.mpr (phClusterBasisState_ne_zero ht_fp A hr)
  have hnum : fockInner φ (totalSpinSq (OrbitalSite L₁ L₂) φ) =
      (((∑ c ∈ clusterComponents A,
          (((clusterCellFinset A c).card : ℝ) / 2) *
            (((clusterCellFinset A c).card : ℝ) / 2 + 1)) +
        ∑ c₁ ∈ clusterComponents A,
          ∑ c₂ ∈ @Finset.erase _ (Classical.decEq _) (clusterComponents A) c₁,
            (((clusterCellFinset A c₁).card : ℝ) / 2 - (r c₁ : ℝ)) *
              (((clusterCellFinset A c₂).card : ℝ) / 2 - (r c₂ : ℝ)) : ℝ) : ℂ) *
        fockInner φ φ := by
    rw [totalSpinSq_phClusterBasisState_decomp, fockInner_add_right', fockInner_sum_right',
      fockInner_sum_right']
    simp_rw [clusterSpinSq_phClusterBasisState, fockInner_smul_right', fockInner_sum_right']
    have hcr : (∑ c₁ ∈ clusterComponents A,
          ∑ c₂ ∈ @Finset.erase _ (Classical.decEq _) (clusterComponents A) c₁,
            fockInner φ ((∑ i : Fin 3, clusterSpinComp t_f t_fp (clusterCellFinset A c₁) i *
              clusterSpinComp t_f t_fp (clusterCellFinset A c₂) i) φ)) =
        ∑ c₁ ∈ clusterComponents A,
          ∑ c₂ ∈ @Finset.erase _ (Classical.decEq _) (clusterComponents A) c₁,
            ((((clusterCellFinset A c₁).card : ℝ) / 2 - (r c₁ : ℝ) : ℝ) *
              (((clusterCellFinset A c₂).card : ℝ) / 2 - (r c₂ : ℝ) : ℝ) : ℂ) *
            fockInner φ φ := by
      refine Finset.sum_congr rfl fun c₁ _ ↦ Finset.sum_congr rfl fun c₂ hc₂ ↦ ?_
      exact fockInner_crossCluster_eq t_f t_fp A r
        (@Finset.ne_of_mem_erase _ (Classical.decEq _) _ _ _ hc₂).symm
    rw [hcr]
    dsimp only [φ]
    simp_rw [← Finset.sum_mul]
    rw [← add_mul]
    congr 1
    push_cast
    rfl
  rw [hnum, mul_div_cancel_right₀ _ hne]

private lemma fockInner_phEquiv_totalSpinSq (φ : FockSpace (OrbitalSite L₁ L₂)) :
    fockInner (phEquiv (OrbitalSite L₁ L₂) φ)
        (totalSpinSq (OrbitalSite L₁ L₂) (phEquiv (OrbitalSite L₁ L₂) φ)) =
      fockInner φ (totalSpinSq (OrbitalSite L₁ L₂) φ) := by
  have heq : phEquiv (OrbitalSite L₁ L₂) (totalSpinSq (OrbitalSite L₁ L₂) φ) =
      totalSpinSq (OrbitalSite L₁ L₂) (phEquiv (OrbitalSite L₁ L₂) φ) := by
    have hconj := LinearMap.congr_fun (phConj_totalSpinSq (M := OrbitalSite L₁ L₂))
      (phEquiv (OrbitalSite L₁ L₂) φ)
    rw [phConj_apply, LinearEquiv.symm_apply_apply] at hconj
    exact hconj
  rw [← heq, fockInner_phEquiv]

/-- Exact complex Rayleigh quotient `⟪Φ, S²_tot Φ⟫ / ⟪Φ, Φ⟫` on `clusterBasisState`. -/
theorem fockInner_totalSpinSq_div_clusterBasisState {t_f t_fp : ℝ} (ht_fp : t_fp ≠ 0)
    (A : Finset (FCell L₁ L₂))
    {r : ((overlapGraph L₁ L₂).induce (A : Set (FCell L₁ L₂))).ConnectedComponent → ℕ}
    (hr : ∀ c, r c ≤ (clusterCellFinset A c).card) :
    fockInner (clusterBasisState t_f t_fp A r)
        (totalSpinSq (OrbitalSite L₁ L₂) (clusterBasisState t_f t_fp A r)) /
      fockInner (clusterBasisState t_f t_fp A r) (clusterBasisState t_f t_fp A r) =
    (((∑ c ∈ clusterComponents A,
        (((clusterCellFinset A c).card : ℝ) / 2) *
          (((clusterCellFinset A c).card : ℝ) / 2 + 1)) +
      ∑ c₁ ∈ clusterComponents A,
        ∑ c₂ ∈ @Finset.erase _ (Classical.decEq _) (clusterComponents A) c₁,
          (((clusterCellFinset A c₁).card : ℝ) / 2 - (r c₁ : ℝ)) *
            (((clusterCellFinset A c₂).card : ℝ) / 2 - (r c₂ : ℝ)) : ℝ) : ℂ) := by
  rw [← phEquiv_phClusterBasisState, fockInner_phEquiv_totalSpinSq, fockInner_phEquiv]
  exact fockInner_totalSpinSq_div_phClusterBasisState ht_fp A hr

/-- Normalized real spin-squared expectation value of `phClusterBasisState`. -/
theorem spinExpectation_phClusterBasisState {t_f t_fp : ℝ} (ht_fp : t_fp ≠ 0)
    (A : Finset (FCell L₁ L₂))
    {r : ((overlapGraph L₁ L₂).induce (A : Set (FCell L₁ L₂))).ConnectedComponent → ℕ}
    (hr : ∀ c, r c ≤ (clusterCellFinset A c).card) :
    spinExpectation (phClusterBasisState t_f t_fp A r) =
      (∑ c ∈ clusterComponents A,
        (((clusterCellFinset A c).card : ℝ) / 2) *
          (((clusterCellFinset A c).card : ℝ) / 2 + 1)) +
      ∑ c₁ ∈ clusterComponents A,
        ∑ c₂ ∈ @Finset.erase _ (Classical.decEq _) (clusterComponents A) c₁,
          (((clusterCellFinset A c₁).card : ℝ) / 2 - (r c₁ : ℝ)) *
            (((clusterCellFinset A c₂).card : ℝ) / 2 - (r c₂ : ℝ)) := by
  rw [spinExpectation_def, fockInner_totalSpinSq_div_phClusterBasisState ht_fp A hr, ofReal_re]

/-- Normalized real spin-squared expectation value of `clusterBasisState`. -/
theorem spinExpectation_clusterBasisState {t_f t_fp : ℝ} (ht_fp : t_fp ≠ 0)
    (A : Finset (FCell L₁ L₂))
    {r : ((overlapGraph L₁ L₂).induce (A : Set (FCell L₁ L₂))).ConnectedComponent → ℕ}
    (hr : ∀ c, r c ≤ (clusterCellFinset A c).card) :
    spinExpectation (clusterBasisState t_f t_fp A r) =
      (∑ c ∈ clusterComponents A,
        (((clusterCellFinset A c).card : ℝ) / 2) *
          (((clusterCellFinset A c).card : ℝ) / 2 + 1)) +
      ∑ c₁ ∈ clusterComponents A,
        ∑ c₂ ∈ @Finset.erase _ (Classical.decEq _) (clusterComponents A) c₁,
          (((clusterCellFinset A c₁).card : ℝ) / 2 - (r c₁ : ℝ)) *
            (((clusterCellFinset A c₂).card : ℝ) / 2 - (r c₂ : ℝ)) := by
  rw [spinExpectation_def, fockInner_totalSpinSq_div_clusterBasisState ht_fp A hr, ofReal_re]

end ClusterSpinEigenvalues

end

end Papers.arxiv_2011_10554
