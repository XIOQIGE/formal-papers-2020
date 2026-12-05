module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohit Mishra, Rene Schoof, Lawrence C.
   Washington, "Class groups of real cyclotomic fields", arXiv:2011.07409v1,
   https://arxiv.org/abs/2011.07409, DOI: https://doi.org/10.1007/s00605-020-01499-0. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Galois.Abelian
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.RingTheory.ClassGroup.Basic
public import TauCeti.NumberTheory.NumberField.RamifiedPrimes

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Data.Nat.ModEq
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.Ideal.Basic
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.NumberTheory.RamificationInertia.Inertia
import Mathlib.NumberTheory.RamificationInertia.Ramification
import Mathlib.NumberTheory.RamificationInertia.Unramified
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Localization.NormTrace
import Mathlib.RingTheory.Norm.Defs
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic
import TauCeti.NumberTheory.NumberField.Units.Dirichlet
import TauCeti.NumberTheory.NumberField.Units.ElementaryTwoQuotient

/-!
# Uchida's Theorem on $2^k$-Torsion in Cyclic Cubic Class Groups

This module formalizes Uchida's theorem (1974), cited in Section 3 (`line 159`) of
Mishra–Schoof–Washington (*Class groups of real cyclotomic fields*, `arXiv:2011.07409v1`): for every
$k \ge 1$ and every finite set $S$ of primes, there exist a cyclic cubic number field $K /
\mathbb{Q}$, a prime $q_{\mathrm{fresh}} \notin S$ ramified in $K$, and an ideal class $c \in
\mathrm{Cl}(\mathcal{O}_K)$ of exact order $2^k$.

## Main declarations

* `Papers.arxiv_2011_07409.exists_infinitely_many_cyclicCubic_classGroup_element_order_pow_two`:
  constructs infinitely many cyclic cubic fields (distinguished by fresh ramified primes
  $q_{\mathrm{fresh}} \notin S$) whose class groups contain an element of exact order $2^k$.

## Source correspondence

* `main.tex`:
  * Section 3 (`line 159`): citation of Uchida (*Class numbers of cubic cyclic fields*, J. Math.
    Soc. Japan **26** (1974), 447–453) for cyclic cubic fields whose class groups contain
    elements of order $2^k$.
-/

public section

open IntermediateField IsDedekindDomain NumberField Polynomial
open scoped NumberField nonZeroDivisors

namespace Papers.arxiv_2011_07409

/-! ### Part 1: Shanks's Simplest Cubic Polynomials and Fields -/

section ShanksCubic

/-- Shanks's simplest cubic polynomial $f_a(X) = X^3 - a X^2 - (a + 3) X - 1 \in \mathbb{Z}[X]$. -/
private noncomputable def shanksPolyInt (a : ℤ) : ℤ[X] :=
  X ^ 3 - C a * X ^ 2 - C (a + 3) * X - 1

/-- Shanks's simplest cubic polynomial $f_a(X) \in \mathbb{Q}[X]$. -/
private noncomputable def shanksPoly (a : ℤ) : ℚ[X] :=
  (shanksPolyInt a).map (algebraMap ℤ ℚ)

private lemma shanksPolyInt_monic (a : ℤ) : (shanksPolyInt a).Monic := by
  dsimp only [shanksPolyInt]; monicity!

private lemma natDegree_shanksPolyInt (a : ℤ) : (shanksPolyInt a).natDegree = 3 := by
  dsimp only [shanksPolyInt]; compute_degree!

private lemma shanksPoly_monic (a : ℤ) : (shanksPoly a).Monic :=
  (shanksPolyInt_monic a).map _

private lemma natDegree_shanksPoly (a : ℤ) : (shanksPoly a).natDegree = 3 := by
  dsimp only [shanksPoly]; rw [(shanksPolyInt_monic a).natDegree_map, natDegree_shanksPolyInt]

/-- For every $a \in \mathbb{Z}$, $f_a(X)$ has no roots mod $2$ and is therefore irreducible over
$\mathbb{Q}$. -/
private lemma irreducible_shanksPoly (a : ℤ) : Irreducible (shanksPoly a) := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    (by rw [natDegree_shanksPoly]; decide) fun r hr ↦ ?_
  have hr' : (shanksPolyInt a).eval₂ (algebraMap ℤ ℚ) r = 0 := by
    dsimp only [shanksPoly] at hr; rwa [Polynomial.IsRoot, Polynomial.eval_map] at hr
  obtain ⟨m, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    (⟨shanksPolyInt a, shanksPolyInt_monic a, hr'⟩ : IsIntegral ℤ r)
  have hm : (shanksPolyInt a).eval m = 0 := Int.cast_injective (α := ℚ) (by
    rw [Int.cast_zero, ← hr', eq_intCast]
    exact ((shanksPolyInt a).eval₂_at_apply (Int.castRingHom ℚ) m).symm)
  have h2 := congrArg (Int.cast : ℤ → ZMod 2) hm
  simp only [shanksPolyInt, eval_sub, eval_pow, eval_X, eval_mul, eval_C, eval_one,
    Int.cast_sub, Int.cast_pow, Int.cast_mul, Int.cast_add, Int.cast_ofNat, Int.cast_one,
    Int.cast_zero] at h2
  generalize (a : ZMod 2) = a2, (m : ZMod 2) = y at h2; revert a2 y; decide

/-- Shanks's cubic field $K_a = \mathbb{Q}[X] / (f_a(X))$. -/
private abbrev ShanksField (a : ℤ) : Type := AdjoinRoot (shanksPoly a)

private instance fact_irreducible_shanksPoly (a : ℤ) : Fact (Irreducible (shanksPoly a)) :=
  ⟨irreducible_shanksPoly a⟩

private lemma finrank_shanksField (a : ℤ) : Module.finrank ℚ (ShanksField a) = 3 := by
  rw [(AdjoinRoot.powerBasis (shanksPoly_monic a).ne_zero).finrank,
    AdjoinRoot.powerBasis_dim, natDegree_shanksPoly]

private instance finiteDimensional_shanksField (a : ℤ) : FiniteDimensional ℚ (ShanksField a) :=
  Module.finite_of_finrank_pos (by rw [finrank_shanksField]; decide)

private instance numberField_shanksField (a : ℤ) : NumberField (ShanksField a) where

/-- The canonical root $\theta_a$ of $f_a(X)$ in $K_a$. -/
private noncomputable def shanksRoot (a : ℤ) : ShanksField a := AdjoinRoot.root (shanksPoly a)

private lemma shanksRoot_aeval_zero (a : ℤ) : aeval (shanksRoot a) (shanksPoly a) = 0 := by
  have h1 := AdjoinRoot.aeval_eq (f := shanksPoly a) (shanksPoly a)
  rwa [AdjoinRoot.mk_self] at h1

private lemma minpoly_shanksRoot (a : ℤ) : minpoly ℚ (shanksRoot a) = shanksPoly a :=
  (minpoly.eq_of_irreducible_of_monic (irreducible_shanksPoly a) (shanksRoot_aeval_zero a)
    (shanksPoly_monic a)).symm

private lemma shanksRoot_eq (a : ℤ) :
    (shanksRoot a) ^ 3 = (a : ShanksField a) * (shanksRoot a) ^ 2 +
        ((a : ShanksField a) + 3) * shanksRoot a + 1 := by
  have h0 := shanksRoot_aeval_zero a
  dsimp only [shanksPoly] at h0
  rw [Polynomial.aeval_map_algebraMap, shanksPolyInt] at h0
  simp only [map_sub, map_pow, aeval_X, map_mul, map_one, map_add, map_ofNat, eq_intCast,
    map_intCast] at h0
  linear_combination h0

private lemma shanksRoot_ne_zero (a : ℤ) : shanksRoot a ≠ 0 := fun h0 ↦ by
  have h := shanksRoot_eq a; rw [h0] at h; norm_num at h

private lemma shanksRoot_add_one_ne_zero (a : ℤ) : 1 + shanksRoot a ≠ 0 := fun h0 ↦ by
  have h := shanksRoot_eq a
  rw [show shanksRoot a = -1 by linear_combination h0] at h
  exact one_ne_zero (by linear_combination h : (1 : ShanksField a) = 0)

/-- The $\mathbb{Q}$-algebra endomorphism $\sigma(\theta_a) = -1 / (1 + \theta_a)$ of $K_a$. -/
private noncomputable def shanksAutoHom (a : ℤ) : ShanksField a →ₐ[ℚ] ShanksField a :=
  AdjoinRoot.liftAlgHom (shanksPoly a) (Algebra.ofId ℚ (ShanksField a))
    (-1 / (1 + shanksRoot a)) (by
      have h1 := shanksRoot_add_one_ne_zero a
      change aeval (-1 / (1 + shanksRoot a)) (shanksPoly a) = 0
      dsimp only [shanksPoly]; rw [Polynomial.aeval_map_algebraMap, shanksPolyInt]
      simp only [map_sub, map_pow, aeval_X, map_mul, map_one, map_add, map_ofNat, eq_intCast,
        map_intCast]
      have hroot := shanksRoot_eq a; field_simp [h1]; linear_combination -hroot)

@[simp]
private lemma shanksAutoHom_root (a : ℤ) :
    shanksAutoHom a (shanksRoot a) = -1 / (1 + shanksRoot a) := AdjoinRoot.liftAlgHom_root _ _ _ _

private lemma shanksAutoHom_sq_root (a : ℤ) :
    (shanksAutoHom a ^ 2) (shanksRoot a) = -1 - 1 / shanksRoot a := by
  rw [sq, AlgHom.mul_apply, shanksAutoHom_root, map_div₀, map_neg, map_one, map_add, map_one,
    shanksAutoHom_root]
  have h0 := shanksRoot_ne_zero a; have h1 := shanksRoot_add_one_ne_zero a
  field_simp [h0, h1]; ring

private lemma shanksAutoHom_pow_three (a : ℤ) : shanksAutoHom a ^ 3 = 1 := by
  apply AdjoinRoot.algHom_ext
  change (shanksAutoHom a ^ 3) (shanksRoot a) =
    (1 : ShanksField a →ₐ[ℚ] ShanksField a) (shanksRoot a)
  rw [pow_succ', AlgHom.mul_apply, shanksAutoHom_sq_root, map_sub, map_neg, map_one, map_div₀,
    map_one, shanksAutoHom_root, AlgHom.one_apply]
  have h0 := shanksRoot_ne_zero a; have h1 := shanksRoot_add_one_ne_zero a
  field_simp [h0, h1]; ring

private noncomputable def shanksAuto (a : ℤ) : ShanksField a ≃ₐ[ℚ] ShanksField a :=
  AlgEquiv.ofAlgHom (shanksAutoHom a) (shanksAutoHom a ^ 2)
    (by change shanksAutoHom a * shanksAutoHom a ^ 2 = 1; rw [← pow_succ', shanksAutoHom_pow_three])
    (by change shanksAutoHom a ^ 2 * shanksAutoHom a = 1; rw [← pow_succ, shanksAutoHom_pow_three])

@[simp]
private lemma shanksAuto_root (a : ℤ) :
    shanksAuto a (shanksRoot a) = -1 / (1 + shanksRoot a) := shanksAutoHom_root a

private lemma shanksAuto_sq_root (a : ℤ) :
    (shanksAuto a ^ 2) (shanksRoot a) = -1 - 1 / shanksRoot a := shanksAutoHom_sq_root a

private lemma shanksRoot_not_primCubeRoot (a : ℤ)
    (hquad : (shanksRoot a) ^ 2 + shanksRoot a + 1 = 0) : False := by
  have hcube := shanksRoot_eq a
  have hlin : (a : ShanksField a) - 3 * shanksRoot a = 0 := by
    linear_combination hcube - (shanksRoot a - ((a : ShanksField a) + 1)) * hquad
  have h9 : ((a ^ 2 + 3 * a + 9 : ℤ) : ShanksField a) = 0 := by
    push_cast
    linear_combination 9 * hquad + (3 * shanksRoot a + (a : ShanksField a) + 3) * hlin
  have h9z : a ^ 2 + 3 * a + 9 = 0 := Int.cast_injective (h9.trans Int.cast_zero.symm)
  nlinarith

private lemma shanksAuto_ne_one (a : ℤ) : shanksAuto a ≠ 1 := fun h1 ↦ by
  have h := congrArg (fun f : ShanksField a ≃ₐ[ℚ] ShanksField a ↦ f (shanksRoot a)) h1
  simp only [shanksAuto_root, AlgEquiv.one_apply] at h
  have h10 := shanksRoot_add_one_ne_zero a
  apply shanksRoot_not_primCubeRoot a
  have hmul := congrArg (· * (1 + shanksRoot a)) h
  field_simp [h10] at hmul; linear_combination -hmul

private lemma shanksAuto_sq_ne_one (a : ℤ) : shanksAuto a ^ 2 ≠ 1 := fun h2 ↦ by
  have h := congrArg (fun f : ShanksField a ≃ₐ[ℚ] ShanksField a ↦ f (shanksRoot a)) h2
  rw [shanksAuto_sq_root, AlgEquiv.one_apply] at h
  have h0 := shanksRoot_ne_zero a
  apply shanksRoot_not_primCubeRoot a
  have hmul := congrArg (· * shanksRoot a) h
  field_simp [h0] at hmul; linear_combination -hmul

/-- $K_a / \mathbb{Q}$ is an abelian Galois extension of degree $3$. -/
private lemma isAbelianGalois_shanksField (a : ℤ) : IsAbelianGalois ℚ (ShanksField a) := by
  have hcard_le : Nat.card (ShanksField a ≃ₐ[ℚ] ShanksField a) ≤ 3 := by
    rw [Nat.card_eq_fintype_card]
    calc Fintype.card (ShanksField a ≃ₐ[ℚ] ShanksField a)
        ≤ Fintype.card (ShanksField a →ₐ[ℚ] ShanksField a) :=
          Fintype.card_le_of_injective _ AlgEquiv.coe_toAlgHom_injective
      _ ≤ Module.finrank ℚ (ShanksField a) := AlgHom.card_le
      _ = 3 := finrank_shanksField a
  have hcard_ge : 3 ≤ Nat.card (ShanksField a ≃ₐ[ℚ] ShanksField a) := by
    rw [Nat.card_eq_fintype_card]
    have hinj : Function.Injective (fun i : Fin 3 ↦ shanksAuto a ^ (i : ℕ)) := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        pow_zero, pow_one] at hij ⊢
      · exact absurd hij.symm (shanksAuto_ne_one a)
      · exact absurd hij.symm (shanksAuto_sq_ne_one a)
      · exact absurd hij (shanksAuto_ne_one a)
      · exact absurd (mul_left_cancel (a := shanksAuto a) (by rw [mul_one, ← sq]; exact hij.symm))
          (shanksAuto_ne_one a)
      · exact absurd hij (shanksAuto_sq_ne_one a)
      · exact absurd (mul_left_cancel (a := shanksAuto a) (by rw [mul_one, ← sq]; exact hij))
          (shanksAuto_ne_one a)
    simpa using Fintype.card_le_of_injective _ hinj
  have hcard : Nat.card (ShanksField a ≃ₐ[ℚ] ShanksField a) = 3 := Nat.le_antisymm hcard_le hcard_ge
  have : IsGalois ℚ (ShanksField a) :=
    IsGalois.of_card_aut_eq_finrank ℚ (ShanksField a) (by rw [hcard, finrank_shanksField])
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : IsCyclic (ShanksField a ≃ₐ[ℚ] ShanksField a) := isCyclic_of_prime_card hcard
  exact IsAbelianGalois.mk

/-- The algebraic integer $\theta_a \in \mathcal{O}_{K_a}$. -/
private noncomputable def shanksRootInt (a : ℤ) : 𝓞 (ShanksField a) :=
  ⟨shanksRoot a, ⟨shanksPolyInt a, shanksPolyInt_monic a, by
    have h0 := shanksRoot_aeval_zero a
    dsimp only [shanksPoly] at h0; rwa [Polynomial.aeval_map_algebraMap] at h0⟩⟩

end ShanksCubic

/-! ### Part 2: Basis, Discriminant, and Totally Real Structure of $K_a$ -/

section BasisAndDiscriminant

private noncomputable def shanksBasis (a : ℤ) : Module.Basis (Fin 3) ℚ (ShanksField a) :=
  (AdjoinRoot.powerBasis (shanksPoly_monic a).ne_zero).basis.reindex
    (finCongr (by rw [AdjoinRoot.powerBasis_dim, natDegree_shanksPoly]))

private lemma shanksBasis_apply (a : ℤ) (i : Fin 3) :
    shanksBasis a i = shanksRoot a ^ (i : ℕ) := by
  dsimp only [shanksBasis]
  rw [Module.Basis.reindex_apply, PowerBasis.basis_eq_pow, AdjoinRoot.powerBasis_gen]
  rfl

private lemma leftMulMatrix_shanksRoot (a : ℤ) :
    Algebra.leftMulMatrix (shanksBasis a) (shanksRoot a) =
      Matrix.of ![![0, 0, 1], ![1, 0, (a : ℚ) + 3], ![0, 1, (a : ℚ)]] := by
  ext i j
  rw [Algebra.leftMulMatrix_eq_repr_mul, shanksBasis_apply, Matrix.of_apply]
  have hb0 : shanksBasis a 0 = 1 := by simp [shanksBasis_apply]
  have hb1 : shanksBasis a 1 = shanksRoot a := by simp [shanksBasis_apply]
  have hb2 : shanksBasis a 2 = shanksRoot a ^ 2 := by simp [shanksBasis_apply]
  fin_cases j
  · have hmul : shanksRoot a * shanksRoot a ^ 0 = shanksBasis a 1 := by simp [hb1]
    rw [Fin.zero_eta, Fin.val_zero, hmul, (shanksBasis a).repr_self]
    fin_cases i <;> simp
  · have hmul : shanksRoot a * shanksRoot a ^ 1 = shanksBasis a 2 := by
      simp [hb2, pow_two]
    rw [Fin.mk_one, Fin.val_one, hmul, (shanksBasis a).repr_self]
    fin_cases i <;> simp
  · have hmul : shanksRoot a * shanksRoot a ^ 2 =
        (1 : ℚ) • shanksBasis a 0 + ((a : ℚ) + 3) • shanksBasis a 1 +
          (a : ℚ) • shanksBasis a 2 := by
      rw [hb0, hb1, hb2]
      have hc := shanksRoot_eq a
      simp only [Algebra.smul_def, map_one, map_add, map_intCast, map_ofNat]
      linear_combination hc
    change ((shanksBasis a).repr (shanksRoot a * shanksRoot a ^ 2)) i =
      (![![0, 0, 1], ![1, 0, (a : ℚ) + 3], ![0, 1, (a : ℚ)]]) i 2
    rw [hmul, map_add, map_add, map_smul, map_smul, map_smul,
      (shanksBasis a).repr_self, (shanksBasis a).repr_self, (shanksBasis a).repr_self]
    fin_cases i <;> simp

private lemma trace_shanksRoot_pow_zero (a : ℤ) :
    Algebra.trace ℚ (ShanksField a) (shanksRoot a ^ 0) = 3 := by
  rw [pow_zero, Algebra.trace_eq_matrix_trace (shanksBasis a), map_one, Matrix.trace_one,
    Fintype.card_fin]
  norm_num

private lemma trace_shanksRoot_pow_one (a : ℤ) :
    Algebra.trace ℚ (ShanksField a) (shanksRoot a ^ 1) = (a : ℚ) := by
  rw [pow_one, Algebra.trace_eq_matrix_trace (shanksBasis a), leftMulMatrix_shanksRoot,
    Matrix.trace_fin_three]
  simp [Matrix.of_apply]

private lemma trace_shanksRoot_pow_two (a : ℤ) :
    Algebra.trace ℚ (ShanksField a) (shanksRoot a ^ 2) = (a : ℚ) ^ 2 + 2 * (a : ℚ) + 6 := by
  rw [Algebra.trace_eq_matrix_trace (shanksBasis a), map_pow, pow_two, leftMulMatrix_shanksRoot,
    Matrix.trace_fin_three]
  simp only [Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue]
  ring

private lemma trace_shanksRoot_pow_three (a : ℤ) :
    Algebra.trace ℚ (ShanksField a) (shanksRoot a ^ 3) =
      (a : ℚ) ^ 3 + 3 * (a : ℚ) ^ 2 + 9 * (a : ℚ) + 3 := by
  have h : shanksRoot a ^ 3 =
      (a : ℚ) • shanksRoot a ^ 2 + ((a : ℚ) + 3) • shanksRoot a ^ 1 +
        (1 : ℚ) • shanksRoot a ^ 0 := by
    have hc := shanksRoot_eq a
    simp only [Algebra.smul_def, map_intCast, map_add, map_ofNat, map_one, pow_one, pow_zero]
    linear_combination hc
  rw [h, map_add, map_add, map_smul, map_smul, map_smul, trace_shanksRoot_pow_two,
    trace_shanksRoot_pow_one, trace_shanksRoot_pow_zero]
  simp only [smul_eq_mul]
  ring

private lemma trace_shanksRoot_pow_four (a : ℤ) :
    Algebra.trace ℚ (ShanksField a) (shanksRoot a ^ 4) =
      (a : ℚ) ^ 4 + 4 * (a : ℚ) ^ 3 + 14 * (a : ℚ) ^ 2 + 16 * (a : ℚ) + 18 := by
  have h : shanksRoot a ^ 4 =
      (a : ℚ) • shanksRoot a ^ 3 + ((a : ℚ) + 3) • shanksRoot a ^ 2 +
        (1 : ℚ) • shanksRoot a ^ 1 := by
    have hc := shanksRoot_eq a
    simp only [Algebra.smul_def, map_intCast, map_add, map_ofNat, map_one, pow_one]
    linear_combination shanksRoot a * hc
  rw [h, map_add, map_add, map_smul, map_smul, map_smul, trace_shanksRoot_pow_three,
    trace_shanksRoot_pow_two, trace_shanksRoot_pow_one]
  simp only [smul_eq_mul]
  ring

private lemma discr_shanksBasis_int (a : ℤ) :
    Algebra.discr ℤ (fun i : Fin 3 ↦ shanksRootInt a ^ (i : ℕ)) = (a ^ 2 + 3 * a + 9) ^ 2 := by
  apply Int.cast_injective (α := ℚ)
  rw [Algebra.discr_def]
  change (Int.castRingHom ℚ)
      (Algebra.traceMatrix ℤ (fun i : Fin 3 ↦ shanksRootInt a ^ (i : ℕ))).det = _
  rw [RingHom.map_det]
  have htr : ∀ x : 𝓞 (ShanksField a),
      ((Algebra.trace ℤ (𝓞 (ShanksField a)) x : ℤ) : ℚ) =
        Algebra.trace ℚ (ShanksField a) (x : ShanksField a) := fun x ↦
    (Algebra.trace_localization ℤ (nonZeroDivisors ℤ) x).symm
  have hmat :
      (Int.castRingHom ℚ).mapMatrix
          (Algebra.traceMatrix ℤ (fun i : Fin 3 ↦ shanksRootInt a ^ (i : ℕ))) =
        Algebra.traceMatrix ℚ (shanksBasis a) := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Int.coe_castRingHom,
      Algebra.traceMatrix_apply, Algebra.traceForm_apply, htr, shanksBasis_apply]
    congr 1
  rw [hmat, Matrix.det_fin_three]
  have htr_val : ∀ i j : Fin 3,
      Algebra.traceMatrix ℚ (shanksBasis a) i j =
        Algebra.trace ℚ (ShanksField a) (shanksRoot a ^ ((i : ℕ) + (j : ℕ))) := by
    intro i j
    rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply, shanksBasis_apply, shanksBasis_apply,
      ← pow_add]
  simp only [htr_val, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num only
  rw [trace_shanksRoot_pow_zero, trace_shanksRoot_pow_one, trace_shanksRoot_pow_two,
    trace_shanksRoot_pow_three, trace_shanksRoot_pow_four]
  push_cast
  ring

private lemma discr_shanksField_mul_sq (a : ℤ) :
    ∃ d : ℤ, d ^ 2 * NumberField.discr (ShanksField a) = (a ^ 2 + 3 * a + 9) ^ 2 := by
  let B := NumberField.RingOfIntegers.basis (ShanksField a)
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 (ShanksField a))) = 3 := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, NumberField.RingOfIntegers.rank,
      finrank_shanksField]
  let B3 : Module.Basis (Fin 3) ℤ (𝓞 (ShanksField a)) :=
    B.reindex (Fintype.equivFinOfCardEq hcard)
  let bZ : Fin 3 → 𝓞 (ShanksField a) := fun i ↦ shanksRootInt a ^ (i : ℕ)
  let P : Matrix (Fin 3) (Fin 3) ℤ := fun i j ↦ B3.repr (bZ j) i
  have hvec : Matrix.vecMul B3 (P.map (algebraMap ℤ (𝓞 (ShanksField a)))) = bZ := by
    funext j
    conv_rhs => rw [← B3.sum_repr (bZ j)]
    change ∑ i : Fin 3, B3 i * algebraMap ℤ (𝓞 (ShanksField a)) (P i j) =
      ∑ i : Fin 3, B3.repr (bZ j) i • B3 i
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Algebra.smul_def, mul_comm]
  have hdiscr := Algebra.discr_of_matrix_vecMul (A := ℤ) B3 P
  rw [hvec, discr_shanksBasis_int, NumberField.discr_eq_discr (ShanksField a) B3] at hdiscr
  exact ⟨P.det, hdiscr.symm⟩

private lemma discr_shanksField_dvd (a : ℤ) :
    NumberField.discr (ShanksField a) ∣ (a ^ 2 + 3 * a + 9) ^ 2 := by
  obtain ⟨d, hd⟩ := discr_shanksField_mul_sq a
  exact ⟨d ^ 2, by linarith⟩

private lemma discr_shanksField_pos (a : ℤ) : 0 < NumberField.discr (ShanksField a) := by
  obtain ⟨d, hd⟩ := discr_shanksField_mul_sq a
  have hpos1 : (0 : ℤ) < a ^ 2 + 3 * a + 9 := by nlinarith [sq_nonneg (2 * a + 3)]
  have hpos : (0 : ℤ) < (a ^ 2 + 3 * a + 9) ^ 2 := by nlinarith
  have hd2 : (0 : ℤ) ≤ d ^ 2 := sq_nonneg d
  nlinarith

private lemma shanksField_isTotallyReal (a : ℤ) : NumberField.IsTotallyReal (ShanksField a) :=
  NumberField.IsTotallyReal.of_zero_lt_discr (discr_shanksField_pos a)
    (by rw [finrank_shanksField]; decide)

private lemma rank_shanksField (a : ℤ) : NumberField.Units.rank (ShanksField a) = 2 := by
  have : NumberField.IsTotallyReal (ShanksField a) := shanksField_isTotallyReal a
  have h := NumberField.Units.rank_add_nrComplexPlaces_add_one (ShanksField a)
  rw [NumberField.IsTotallyReal.nrComplexPlaces_eq_zero, finrank_shanksField] at h
  omega

end BasisAndDiscriminant

/-! ### Part 3: Real Roots, Unit Signatures, and Ramification in $K_a$ -/

section RealRootsAndUnits

private lemma eval_shanksPoly_real (a : ℤ) (x : ℝ) :
    ((shanksPoly a).map (algebraMap ℚ ℝ)).eval x =
      x ^ 3 - (a : ℝ) * x ^ 2 - ((a : ℝ) + 3) * x - 1 := by
  dsimp only [shanksPoly, shanksPolyInt]
  rw [Polynomial.eval_map, Polynomial.eval₂_map, eval₂_sub, eval₂_sub, eval₂_sub, eval₂_pow,
    eval₂_mul, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C, eval₂_C, eval₂_one]
  simp only [eq_intCast, Int.cast_add, Int.cast_ofNat]

private lemma exists_three_real_roots {a : ℤ} (ha : 3 ≤ a) :
    ∃ r₁ ∈ Set.Ioo (-2 : ℝ) (-1), ∃ r₂ ∈ Set.Ioo (-1 : ℝ) 0, ∃ r₃ ∈ Set.Ioo (1 : ℝ) (a + 2),
      ((shanksPoly a).map (algebraMap ℚ ℝ)).IsRoot r₁ ∧
      ((shanksPoly a).map (algebraMap ℚ ℝ)).IsRoot r₂ ∧
      ((shanksPoly a).map (algebraMap ℚ ℝ)).IsRoot r₃ := by
  set P : ℝ[X] := (shanksPoly a).map (algebraMap ℚ ℝ)
  have hcont : Continuous (fun x : ℝ ↦ P.eval x) := P.continuous
  have haR : (3 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hm2 : P.eval (-2) < 0 := by rw [eval_shanksPoly_real]; linarith
  have hm1 : 0 < P.eval (-1) := by rw [eval_shanksPoly_real]; linarith
  have h0 : P.eval 0 < 0 := by rw [eval_shanksPoly_real]; linarith
  have h1 : P.eval 1 < 0 := by rw [eval_shanksPoly_real]; linarith
  have ha2 : 0 < P.eval ((a : ℝ) + 2) := by
    rw [eval_shanksPoly_real]
    nlinarith
  have hroot1 : (0 : ℝ) ∈ Set.Ioo (P.eval (-2)) (P.eval (-1)) := ⟨hm2, hm1⟩
  have hroot2 : (0 : ℝ) ∈ Set.Ioo (P.eval 0) (P.eval (-1)) := ⟨h0, hm1⟩
  have hroot3 : (0 : ℝ) ∈ Set.Ioo (P.eval 1) (P.eval ((a : ℝ) + 2)) := ⟨h1, ha2⟩
  obtain ⟨r₁, hr₁, hr₁e⟩ :=
    intermediate_value_Ioo (by norm_num : (-2 : ℝ) ≤ -1) hcont.continuousOn hroot1
  obtain ⟨r₂, hr₂, hr₂e⟩ :=
    intermediate_value_Ioo' (by norm_num : (-1 : ℝ) ≤ 0) hcont.continuousOn hroot2
  obtain ⟨r₃, hr₃, hr₃e⟩ :=
    intermediate_value_Ioo (by linarith : (1 : ℝ) ≤ (a : ℝ) + 2) hcont.continuousOn hroot3
  exact ⟨r₁, hr₁, r₂, hr₂, r₃, hr₃, hr₁e, hr₂e, hr₃e⟩

private noncomputable def realHomOfRoot (a : ℤ) (r : ℝ)
    (hr : ((shanksPoly a).map (algebraMap ℚ ℝ)).IsRoot r) : ShanksField a →ₐ[ℚ] ℝ :=
  AdjoinRoot.liftAlgHom (shanksPoly a) (Algebra.ofId ℚ ℝ) r (by
    rw [Polynomial.IsRoot, Polynomial.eval_map] at hr
    exact hr)

@[simp]
private lemma realHomOfRoot_root (a : ℤ) (r : ℝ)
    (hr : ((shanksPoly a).map (algebraMap ℚ ℝ)).IsRoot r) :
    realHomOfRoot a r hr (shanksRoot a) = r :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

private noncomputable def realSign {K : Type*} [Field K] (τ : Fin 3 → K →+* ℝ) (x : Kˣ) :
    Fin 3 → ZMod 2 :=
  fun i ↦ if τ i (x : K) < 0 then 1 else 0

private lemma realSign_mul {K : Type*} [Field K] (τ : Fin 3 → K →+* ℝ) (x y : Kˣ) :
    realSign τ (x * y) = realSign τ x + realSign τ y := by
  ext i
  simp only [realSign, Units.val_mul, map_mul, Pi.add_apply]
  have hx : τ i (x : K) ≠ 0 := (map_ne_zero_iff (τ i) (RingHom.injective _)).mpr x.ne_zero
  have hy : τ i (y : K) ≠ 0 := (map_ne_zero_iff (τ i) (RingHom.injective _)).mpr y.ne_zero
  rcases lt_trichotomy (τ i (x : K)) 0 with hxlt | hxeq | hxgt <;>
    rcases lt_trichotomy (τ i (y : K)) 0 with hylt | hyeq | hygt
  · simp only [hxlt, hylt, ↓reduceIte, not_lt.mpr (mul_pos_of_neg_of_neg hxlt hylt).le]; decide
  · exact absurd hyeq hy
  · simp only [hxlt, not_lt.mpr hygt.le, mul_neg_of_neg_of_pos hxlt hygt, ↓reduceIte, add_zero]
  · exact absurd hxeq hx
  · exact absurd hxeq hx
  · exact absurd hxeq hx
  · simp only [not_lt.mpr hxgt.le, hylt, mul_neg_of_pos_of_neg hxgt hylt, ↓reduceIte, zero_add]
  · exact absurd hyeq hy
  · simp only [not_lt.mpr hxgt.le, not_lt.mpr hygt.le, not_lt.mpr (mul_pos hxgt hygt).le,
      ↓reduceIte, add_zero]

private noncomputable def unitSignHom {K : Type*} [Field K]
    (τ : Fin 3 → K →+* ℝ) : (𝓞 K)ˣ →* Multiplicative (Fin 3 → ZMod 2) where
  toFun u := Multiplicative.ofAdd (realSign τ ((Units.map (algebraMap (𝓞 K) K).toMonoidHom) u))
  map_one' := by
    ext i
    simp [realSign]
  map_mul' u v := by
    simp only [map_mul, realSign_mul, ofAdd_add]

private lemma shanksRootInt_isUnit (a : ℤ) : IsUnit (shanksRootInt a) := by
  rw [NumberField.isUnit_iff_norm]
  have hnorm : Algebra.norm ℚ (shanksRoot a) = 1 := by
    rw [Algebra.norm_eq_matrix_det (shanksBasis a), leftMulMatrix_shanksRoot, Matrix.det_fin_three]
    simp [Matrix.of_apply]
  change |Algebra.norm ℚ (shanksRoot a)| = 1
  rw [hnorm]
  norm_num

private noncomputable def shanksRootUnit (a : ℤ) : (𝓞 (ShanksField a))ˣ :=
  (shanksRootInt_isUnit a).unit

private noncomputable def shanksConjUnit (a : ℤ) : (𝓞 (ShanksField a))ˣ :=
  Units.map (RingOfIntegers.mapRingEquiv (shanksAuto a).toRingEquiv).toMonoidHom
    (shanksRootUnit a)

private lemma coe_shanksRootUnit (a : ℤ) :
    ((shanksRootUnit a : 𝓞 (ShanksField a)) : ShanksField a) = shanksRoot a := rfl

private lemma coe_shanksConjUnit (a : ℤ) :
    ((shanksConjUnit a : 𝓞 (ShanksField a)) : ShanksField a) = -1 / (1 + shanksRoot a) := by
  change (RingOfIntegers.mapRingEquiv (shanksAuto a).toRingEquiv (shanksRootUnit a : _) :
    ShanksField a) = -1 / (1 + shanksRoot a)
  rw [RingOfIntegers.mapRingEquiv_apply, coe_shanksRootUnit]
  exact shanksAuto_root a

private lemma neg_one_sub_shanksRoot_is_neg_theta_sq {a : ℤ} (ha : 3 ≤ a)
    {u : (𝓞 (ShanksField a))ˣ} {η : 𝓞 (ShanksField a)}
    (hu : (1 - shanksRootInt a) = (u : 𝓞 (ShanksField a)) * η ^ 2) :
    ∃ ξ : 𝓞 (ShanksField a),
      1 - shanksRootInt a = -(shanksRootUnit a : 𝓞 (ShanksField a)) * ξ ^ 2 := by
  obtain ⟨r₁, hr₁, r₂, hr₂, r₃, hr₃, hrt₁, hrt₂, hrt₃⟩ := exists_three_real_roots ha
  let τ : Fin 3 → ShanksField a →+* ℝ := ![
    (realHomOfRoot a r₁ hrt₁).toRingHom,
    (realHomOfRoot a r₂ hrt₂).toRingHom,
    (realHomOfRoot a r₃ hrt₃).toRingHom
  ]
  let f : (𝓞 (ShanksField a))ˣ →* Multiplicative (Fin 3 → ZMod 2) := unitSignHom τ
  let φ : Additive (𝓞 (ShanksField a))ˣ →+ (Fin 3 → ZMod 2) :=
    { toFun := fun g ↦ Multiplicative.toAdd (f (Additive.toMul g))
      map_zero' := by simp [f]
      map_add' := fun x y ↦ by simp [f] }
  have hφ : ∀ g : Additive (𝓞 (ShanksField a))ˣ, 2 • φ g = 0 := fun g ↦ by
    ext i
    simp [φ, CharTwo.two_eq_zero]
  let fQ : TauCeti.ElementaryTwoQuotient (𝓞 (ShanksField a))ˣ →ₗ[ZMod 2] (Fin 3 → ZMod 2) :=
    TauCeti.elementaryTwoQuotientLinearLiftEquiv.symm ⟨φ, hφ⟩
  have hfQ_mk : ∀ g : (𝓞 (ShanksField a))ˣ,
      fQ (TauCeti.elementaryTwoQuotientMk g) =
        realSign τ ((Units.map (algebraMap (𝓞 (ShanksField a)) (ShanksField a)).toMonoidHom) g) :=
    fun g ↦ by
      simp [fQ, φ, f, unitSignHom]
  have hsurj : Function.Surjective fQ := by
    have hv1 : fQ (TauCeti.elementaryTwoQuotientMk (-1)) = ![1, 1, 1] := by
      rw [hfQ_mk]
      ext i; fin_cases i <;> simp [realSign]
    have hv2 : fQ (TauCeti.elementaryTwoQuotientMk (shanksRootUnit a)) = ![1, 1, 0] := by
      rw [hfQ_mk]
      ext i; fin_cases i
      · change (if realHomOfRoot a r₁ hrt₁ (shanksRoot a) < 0 then 1 else 0) = (1 : ZMod 2)
        rw [realHomOfRoot_root]
        exact ite_eq_left_iff.mpr fun h ↦ absurd (hr₁.2.trans (by norm_num : (-1 : ℝ) < 0)) h
      · change (if realHomOfRoot a r₂ hrt₂ (shanksRoot a) < 0 then 1 else 0) = (1 : ZMod 2)
        rw [realHomOfRoot_root]
        exact ite_eq_left_iff.mpr fun h ↦ absurd hr₂.2 h
      · change (if realHomOfRoot a r₃ hrt₃ (shanksRoot a) < 0 then 1 else 0) = (0 : ZMod 2)
        rw [realHomOfRoot_root]
        exact ite_eq_right_iff.mpr fun h ↦ by linarith [hr₃.1]
    have hv3 : fQ (TauCeti.elementaryTwoQuotientMk (shanksConjUnit a)) = ![0, 1, 1] := by
      rw [hfQ_mk]
      ext i; fin_cases i
      · change (if realHomOfRoot a r₁ hrt₁ ((shanksConjUnit a : 𝓞 (ShanksField a)) : ShanksField a)
            < 0 then 1 else 0) = (0 : ZMod 2)
        rw [coe_shanksConjUnit, map_div₀, map_neg, map_one, map_add, map_one, realHomOfRoot_root]
        exact ite_eq_right_iff.mpr fun h ↦
          absurd h (not_lt.mpr (div_pos_of_neg_of_neg (by norm_num) (by linarith [hr₁.2])).le)
      · change (if realHomOfRoot a r₂ hrt₂ ((shanksConjUnit a : 𝓞 (ShanksField a)) : ShanksField a)
            < 0 then 1 else 0) = (1 : ZMod 2)
        rw [coe_shanksConjUnit, map_div₀, map_neg, map_one, map_add, map_one, realHomOfRoot_root]
        exact ite_eq_left_iff.mpr fun h ↦
          absurd (div_neg_of_neg_of_pos (by norm_num) (by linarith [hr₂.1])) h
      · change (if realHomOfRoot a r₃ hrt₃ ((shanksConjUnit a : 𝓞 (ShanksField a)) : ShanksField a)
            < 0 then 1 else 0) = (1 : ZMod 2)
        rw [coe_shanksConjUnit, map_div₀, map_neg, map_one, map_add, map_one, realHomOfRoot_root]
        exact ite_eq_left_iff.mpr fun h ↦
          absurd (div_neg_of_neg_of_pos (by norm_num) (by linarith [hr₃.1])) h
    intro y
    have hy : y = (y 0 + y 1 + y 2) • ![1, 1, 1] + (y 1 + y 2) • ![1, 1, 0] +
        (y 0 + y 1) • ![0, 1, 1] := by
      ext i
      have h2 : (2 : ZMod 2) = 0 := CharTwo.two_eq_zero
      fin_cases i
      · change y 0 = (y 0 + y 1 + y 2) * 1 + (y 1 + y 2) * 1 + (y 0 + y 1) * 0
        linear_combination -(y 1 + y 2) * h2
      · change y 1 = (y 0 + y 1 + y 2) * 1 + (y 1 + y 2) * 1 + (y 0 + y 1) * 1
        linear_combination -(y 0 + y 1 + y 2) * h2
      · change y 2 = (y 0 + y 1 + y 2) * 1 + (y 1 + y 2) * 0 + (y 0 + y 1) * 1
        linear_combination -(y 0 + y 1) * h2
    refine ⟨(y 0 + y 1 + y 2) • TauCeti.elementaryTwoQuotientMk (-1) +
        (y 1 + y 2) • TauCeti.elementaryTwoQuotientMk (shanksRootUnit a) +
        (y 0 + y 1) • TauCeti.elementaryTwoQuotientMk (shanksConjUnit a), ?_⟩
    rw [map_add, map_add, map_smul, map_smul, map_smul, hv1, hv2, hv3, ← hy]
  let _ : Fintype (TauCeti.ElementaryTwoQuotient (𝓞 (ShanksField a))ˣ) :=
    Fintype.ofFinite _
  have hcard1 : Fintype.card (TauCeti.ElementaryTwoQuotient (𝓞 (ShanksField a))ˣ) = 8 := by
    rw [← Nat.card_eq_fintype_card, NumberField.card_elementaryTwoQuotient_units, rank_shanksField]
    norm_num
  have hcard2 : Fintype.card (Fin 3 → ZMod 2) = 8 := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    decide
  have hbij : Function.Bijective fQ :=
    (Fintype.bijective_iff_surjective_and_card fQ).mpr ⟨hsurj, by rw [hcard1, hcard2]⟩
  have hη0 : η ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero, mul_zero] at hu
    have h1r : shanksRoot a = 1 := by
      have := congrArg (algebraMap (𝓞 (ShanksField a)) (ShanksField a)) hu
      simp only [map_sub, map_one, map_zero] at this
      change 1 - shanksRoot a = 0 at this
      linear_combination -this
    have hcube := shanksRoot_eq a
    rw [h1r] at hcube
    have h2 : ((2 * a + 3 : ℤ) : ShanksField a) = 0 := by
      push_cast
      linear_combination -hcube
    have h2z : 2 * a + 3 = 0 := Int.cast_injective (h2.trans Int.cast_zero.symm)
    omega
  have heq : fQ (TauCeti.elementaryTwoQuotientMk u) =
      fQ (TauCeti.elementaryTwoQuotientMk (-shanksRootUnit a)) := by
    rw [hfQ_mk, hfQ_mk]
    ext i
    have hu' := congrArg (fun z : 𝓞 (ShanksField a) ↦
        τ i (algebraMap (𝓞 (ShanksField a)) (ShanksField a) z)) hu
    simp only [map_sub, map_one, map_mul, map_pow] at hu'
    have hηi : τ i (η : ShanksField a) ≠ 0 :=
      (map_ne_zero_iff (τ i) (RingHom.injective _)).mpr (by exact_mod_cast hη0)
    have hsq : 0 < τ i (η : ShanksField a) ^ 2 := sq_pos_of_ne_zero hηi
    have hsub : 1 - τ i (shanksRoot a) =
        τ i ((u : 𝓞 (ShanksField a)) : ShanksField a) * τ i (η : ShanksField a) ^ 2 := hu'
    have hsign_u : (τ i ((u : 𝓞 (ShanksField a)) : ShanksField a) < 0) ↔
        (-(τ i (shanksRoot a)) < 0) := by
      have hsign1 : (τ i ((u : 𝓞 (ShanksField a)) : ShanksField a) < 0) ↔
          1 - τ i (shanksRoot a) < 0 := by
        rw [hsub]
        constructor
        · intro h; exact mul_neg_of_neg_of_pos h hsq
        · intro h
          rcases mul_neg_iff.mp h with ⟨_, hpos⟩ | ⟨hneg, _⟩
          · exact absurd hpos (not_lt.mpr hsq.le)
          · exact hneg
      rw [hsign1]
      fin_cases i
      · change (1 - realHomOfRoot a r₁ hrt₁ (shanksRoot a) < 0) ↔
          -(realHomOfRoot a r₁ hrt₁ (shanksRoot a)) < 0
        rw [realHomOfRoot_root]
        constructor <;> intro <;> linarith [hr₁.2]
      · change (1 - realHomOfRoot a r₂ hrt₂ (shanksRoot a) < 0) ↔
          -(realHomOfRoot a r₂ hrt₂ (shanksRoot a)) < 0
        rw [realHomOfRoot_root]
        constructor <;> intro <;> linarith [hr₂.2]
      · change (1 - realHomOfRoot a r₃ hrt₃ (shanksRoot a) < 0) ↔
          -(realHomOfRoot a r₃ hrt₃ (shanksRoot a)) < 0
        rw [realHomOfRoot_root]
        constructor <;> intro <;> linarith [hr₃.1]
    simp only [realSign, Units.coe_map, Units.val_neg]
    change (if τ i ((u : 𝓞 (ShanksField a)) : ShanksField a) < 0 then 1 else 0) =
      if τ i (-((shanksRootUnit a : 𝓞 (ShanksField a)) : ShanksField a)) < 0 then 1 else 0
    rw [map_neg, coe_shanksRootUnit]
    simp only [hsign_u]
  have hmk : TauCeti.elementaryTwoQuotientMk u =
      TauCeti.elementaryTwoQuotientMk (-shanksRootUnit a) := hbij.1 heq
  rw [TauCeti.elementaryTwoQuotientMk_eq_iff] at hmk
  obtain ⟨w, hw⟩ := hmk
  refine ⟨η * w, ?_⟩
  have huw : u = -shanksRootUnit a * w ^ 2 := by
    rw [div_eq_iff_eq_mul] at hw
    rw [hw, pow_two, mul_comm]
  rw [hu, huw]
  push_cast
  ring

private lemma not_mem_ramifiedPrimes_of_not_dvd {a : ℤ} {p : ℕ} (hp : p.Prime)
    (hdvd : ¬ (p : ℤ) ∣ a ^ 2 + 3 * a + 9) :
    p ∉ NumberField.ramifiedPrimes (ShanksField a) := by
  rw [NumberField.mem_ramifiedPrimes_iff_dvd_discr hp]
  intro hpdvd
  exact hdvd (Int.Prime.dvd_pow' hp (hpdvd.trans (discr_shanksField_dvd a)))

private lemma ramifiedPrime_of_padicVal_eq_one {a : ℤ} {q : ℕ} (hq : q.Prime)
    (hq3 : q ≠ 3) (hqdvd : (q : ℤ) ∣ a ^ 2 + 3 * a + 9)
    (hqsq : ¬ (q : ℤ) ^ 2 ∣ a ^ 2 + 3 * a + 9) :
    q ∈ NumberField.ramifiedPrimes (ShanksField a) := by
  rw [NumberField.mem_ramifiedPrimes_iff]
  refine ⟨hq, fun hunr ↦ ?_⟩
  have hcop3q : IsCoprime (3 : ℤ) (q : ℤ) := by
    have hnat : Nat.Coprime 3 q := (Nat.prime_three.coprime_iff_not_dvd).mpr fun hd ↦
      hq3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp hd).symm
    exact_mod_cast hnat
  have hcop3q2 : IsCoprime (3 : ℤ) ((q : ℤ) ^ 2) := hcop3q.pow_right
  obtain ⟨s, t, hst⟩ := hcop3q2
  let u : ℤ := a * s
  let c₂ : ℤ := 3 * u - a
  let c₁ : ℤ := 3 * u ^ 2 - 2 * a * u - (a + 3)
  let c₀ : ℤ := u ^ 3 - a * u ^ 2 - (a + 3) * u - 1
  have hc₂_sq : (q : ℤ) ^ 2 ∣ c₂ := ⟨-(a * t), by dsimp only [c₂, u]; linear_combination a * hst⟩
  have hc₂ : (q : ℤ) ∣ c₂ := dvd_trans (dvd_pow_self _ two_ne_zero) hc₂_sq
  have hc₁ : (q : ℤ) ∣ c₁ := by
    have hid : 3 * c₁ = c₂ ^ 2 - (a ^ 2 + 3 * a + 9) := by dsimp only [c₁, c₂]; ring
    exact hcop3q.symm.dvd_of_dvd_mul_left (hid ▸ dvd_sub (dvd_pow hc₂ two_ne_zero) hqdvd)
  have hid₀ : 27 * c₀ =
      c₂ ^ 3 - 3 * (a ^ 2 + 3 * a + 9) * c₂ - (2 * a + 3) * (a ^ 2 + 3 * a + 9) := by
    dsimp only [c₀, c₂]; ring
  have hcopq27 : IsCoprime (q : ℤ) 27 := by
    simpa [show (27 : ℤ) = 3 ^ 3 by norm_num] using hcop3q.symm.pow_right (n := 3)
  have hc₀ : (q : ℤ) ∣ c₀ := hcopq27.dvd_of_dvd_mul_left (hid₀ ▸
    dvd_sub (dvd_sub (dvd_pow hc₂ (by decide)) (dvd_mul_of_dvd_right hc₂ _))
      (dvd_mul_of_dvd_right hqdvd _))
  have hq_int_prime : Prime (q : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hq)
  have hc₀_nsq : ¬ (q : ℤ) ^ 2 ∣ c₀ := fun hsq ↦ by
    have hdprod : (q : ℤ) ^ 2 ∣ (2 * a + 3) * (a ^ 2 + 3 * a + 9) := by
      have heq : (2 * a + 3) * (a ^ 2 + 3 * a + 9) =
          c₂ ^ 3 - 3 * (a ^ 2 + 3 * a + 9) * c₂ - 27 * c₀ := by linear_combination -hid₀
      exact heq ▸ dvd_sub (dvd_sub (dvd_trans hc₂_sq (dvd_pow_self c₂ (by decide)))
        (dvd_mul_of_dvd_right hc₂_sq _)) (dvd_mul_of_dvd_right hsq 27)
    obtain ⟨m, hm⟩ := hqdvd
    have hm_ndvd : ¬ (q : ℤ) ∣ m := fun ⟨k, hk⟩ ↦ hqsq ⟨k, by rw [hm, hk]; ring⟩
    have hq_dvd_prod : (q : ℤ) ∣ (2 * a + 3) * m := by
      obtain ⟨k, hk⟩ := hdprod
      refine ⟨k, mul_left_cancel₀ (Nat.cast_ne_zero.mpr hq.ne_zero) ?_⟩
      linear_combination hk - (2 * a + 3) * hm
    have hq_dvd_2a3 : (q : ℤ) ∣ 2 * a + 3 :=
      (hq_int_prime.dvd_or_dvd hq_dvd_prod).resolve_right hm_ndvd
    have hq_dvd_27 : (q : ℤ) ∣ 27 :=
      (show (27 : ℤ) = 4 * (a ^ 2 + 3 * a + 9) - (2 * a + 3) ^ 2 by ring) ▸
        dvd_sub (dvd_mul_of_dvd_right ⟨m, hm⟩ 4) (dvd_pow hq_dvd_2a3 two_ne_zero)
    exact hq_int_prime.not_isUnit (isUnit_of_dvd_one (hcopq27.dvd_of_dvd_mul_right
      (by simpa using hq_dvd_27)))
  have _ : (Ideal.span {(q : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible hq_int_prime.irreducible
  obtain ⟨𝔮, h𝔮_max, h𝔮_over⟩ :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 (ShanksField a))
      (Ideal.span {(q : ℤ)})
  have _ : 𝔮.IsPrime := h𝔮_max.isPrime
  have hcomap_eq : Ideal.comap (algebraMap ℤ (𝓞 (ShanksField a))) 𝔮 = Ideal.span {(q : ℤ)} := by
    rw [← Ideal.under_def, ← h𝔮_over.over]
  have hmap_le : Ideal.map (algebraMap ℤ (𝓞 (ShanksField a))) (Ideal.span {(q : ℤ)}) ≤ 𝔮 := by
    rw [Ideal.map_le_iff_le_comap, hcomap_eq]
  have hq_mem : ((q : ℤ) : 𝓞 (ShanksField a)) ∈ 𝔮 :=
    hmap_le (Ideal.mem_map_of_mem _ (Ideal.subset_span rfl))
  have hmem_of_dvd : ∀ z : ℤ, (q : ℤ) ∣ z → (z : 𝓞 (ShanksField a)) ∈ 𝔮 := by
    rintro z ⟨k, rfl⟩; push_cast; exact 𝔮.mul_mem_right _ hq_mem
  let y : 𝓞 (ShanksField a) := shanksRootInt a - (u : 𝓞 (ShanksField a))
  have hy_poly : y ^ 3 + (c₂ : 𝓞 (ShanksField a)) * y ^ 2 +
      (c₁ : 𝓞 (ShanksField a)) * y + (c₀ : 𝓞 (ShanksField a)) = 0 := by
    apply Subtype.ext
    have hc := shanksRoot_eq a
    dsimp only [y, c₂, c₁, c₀]
    change (shanksRoot a - (u : ShanksField a)) ^ 3 +
      ((3 * u - a : ℤ) : ShanksField a) * (shanksRoot a - (u : ShanksField a)) ^ 2 +
      ((3 * u ^ 2 - 2 * a * u - (a + 3) : ℤ) : ShanksField a) *
        (shanksRoot a - (u : ShanksField a)) +
      ((u ^ 3 - a * u ^ 2 - (a + 3) * u - 1 : ℤ) : ShanksField a) = 0
    push_cast; linear_combination hc
  have hy_mem : y ∈ 𝔮 := h𝔮_max.isPrime.mem_of_pow_mem 3 (by
    have heq : y ^ 3 = -((c₂ : 𝓞 (ShanksField a)) * y ^ 2 +
        (c₁ : 𝓞 (ShanksField a)) * y + (c₀ : 𝓞 (ShanksField a))) := by linear_combination hy_poly
    exact heq ▸ 𝔮.neg_mem (𝔮.add_mem (𝔮.add_mem (𝔮.mul_mem_right _ (hmem_of_dvd c₂ hc₂))
      (𝔮.mul_mem_right _ (hmem_of_dvd c₁ hc₁))) (hmem_of_dvd c₀ hc₀)))
  have hy2_mem : y ^ 2 ∈ 𝔮 ^ 2 := by rw [pow_two, pow_two]; exact Ideal.mul_mem_mul hy_mem hy_mem
  have hc₀_mem_sq : (c₀ : 𝓞 (ShanksField a)) ∈ 𝔮 ^ 2 := by
    have heq : (c₀ : 𝓞 (ShanksField a)) = -(y * y ^ 2 +
        (c₂ : 𝓞 (ShanksField a)) * y ^ 2 + (c₁ : 𝓞 (ShanksField a)) * y) := by
      linear_combination hy_poly
    rw [heq]
    refine (𝔮 ^ 2).neg_mem ((𝔮 ^ 2).add_mem ((𝔮 ^ 2).add_mem
      ((𝔮 ^ 2).mul_mem_left _ hy2_mem) ((𝔮 ^ 2).mul_mem_left _ hy2_mem)) ?_)
    rw [pow_two]; exact Ideal.mul_mem_mul (hmem_of_dvd c₁ hc₁) hy_mem
  obtain ⟨r, hr⟩ := hc₀
  have hr_not_mem : (r : 𝓞 (ShanksField a)) ∉ 𝔮 := fun hrm ↦ by
    have hr_comap : r ∈ Ideal.comap (algebraMap ℤ (𝓞 (ShanksField a))) 𝔮 := hrm
    rw [hcomap_eq, Ideal.mem_span_singleton] at hr_comap
    obtain ⟨k, hk⟩ := hr_comap
    exact hc₀_nsq ⟨k, by rw [hr, hk]; ring⟩
  have hcop : IsCoprime (𝔮 ^ 2) (Ideal.span {(r : 𝓞 (ShanksField a))}) := IsCoprime.pow_left (by
    rw [Ideal.isCoprime_iff_sup_eq]
    by_contra hne
    exact hr_not_mem (h𝔮_max.eq_of_le hne le_sup_left ▸
      (le_sup_right : Ideal.span {(r : 𝓞 (ShanksField a))} ≤ _) (Ideal.subset_span rfl)))
  have hdvd_prod : 𝔮 ^ 2 ∣ Ideal.span {((q : ℤ) : 𝓞 (ShanksField a))} *
      Ideal.span {(r : 𝓞 (ShanksField a))} := by
    rw [Ideal.span_singleton_mul_span_singleton, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
    simpa [hr] using hc₀_mem_sq
  have hle_sq : Ideal.map (algebraMap ℤ (𝓞 (ShanksField a))) (Ideal.span {(q : ℤ)}) ≤ 𝔮 ^ 2 := by
    rw [Ideal.map_span, Set.image_singleton, ← Ideal.dvd_iff_le]
    exact hcop.dvd_of_dvd_mul_right hdvd_prod
  have hne1 : (Ideal.span {(q : ℤ)}).ramificationIdx' 𝔮 ≠ 1 :=
    (Ideal.ramificationIdx'_ne_one_iff hmap_le).mpr hle_sq
  have heq1 : (Ideal.span {(q : ℤ)}).ramificationIdx' 𝔮 = 1 := by
    rw [Ideal.ramificationIdx'_eq_ramificationIdx _ _ (by simp [hq.ne_zero])]
    exact hunr.ramificationIdx_eq_one h𝔮_over
  exact hne1 heq1

end RealRootsAndUnits

/-! ### Part 4: Uchida's Theorem -/

section UchidaTheorem

private lemma add_pow_sub_linear_dvd_sq (x q : ℤ) :
    ∀ n : ℕ, q ^ 2 ∣ (x + q) ^ (n + 1) - (x ^ (n + 1) + ((n + 1 : ℕ) : ℤ) * x ^ n * q)
  | 0 => by simp
  | n + 1 => by
    obtain ⟨k, hk⟩ := add_pow_sub_linear_dvd_sq x q n
    refine ⟨(x + q) * k + ((n + 1 : ℕ) : ℤ) * x ^ n, ?_⟩
    push_cast at hk ⊢
    linear_combination (x + q) * hk

private lemma exists_mul_eq_one_add {a r : ℕ} (hcop : a.Coprime r) (hr : 1 < r) :
    ∃ e t : ℕ, a * e = 1 + r * t := by
  have : NeZero r := ⟨by omega⟩
  let u := ZMod.unitOfCoprime a hcop
  let e : ℕ := ((u⁻¹ : (ZMod r)ˣ) : ZMod r).val
  have he : a * e ≡ 1 [MOD r] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    simp [e, u, ZMod.coe_unitOfCoprime]
  have hge : 1 ≤ a * e := by
    by_contra h0
    have hz : a * e = 0 := by omega
    rw [hz, Nat.ModEq, Nat.zero_mod] at he
    have := Nat.le_of_dvd one_pos (Nat.dvd_of_mod_eq_zero he.symm)
    omega
  obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' hge).mp he.symm
  exact ⟨e, t, by omega⟩

private lemma exists_fresh_prime_and_root_mod_sq (k : ℕ) (S : Finset ℕ) :
    ∃ q : ℕ, q.Prime ∧ q ∉ S ∧ 11 < q ∧
      ∃ x₁ : ℕ,
        (q : ℤ) ∣ (x₁ : ℤ) ^ (2 ^ (k + 1)) + 27 ∧
        ¬ (q : ℤ) ^ 2 ∣ (x₁ : ℤ) ^ (2 ^ (k + 1)) + 27 := by
  obtain ⟨q, hq_gt, hq_prime, hq_mod12⟩ :=
    Nat.forall_exists_prime_gt_and_eq_mod (by decide : IsUnit (7 : ZMod 12)) (max (S.sup id) 11)
  have hqS : q ∉ S := fun hmem ↦ by
    have hle : q ≤ S.sup id := Finset.le_sup (f := id) hmem
    omega
  have hq11 : 11 < q := lt_of_le_of_lt (le_max_right _ _) hq_gt
  have hq_rem : q % 12 = 7 := by
    have hval := congrArg ZMod.val hq_mod12
    rw [ZMod.val_natCast, show (7 : ZMod 12).val = 7 by decide] at hval
    exact hval
  have : Fact q.Prime := ⟨hq_prime⟩
  have hcard : Fintype.card (ZMod q)ˣ = q - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hq_prime]
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨ω, hω_ord⟩ := exists_prime_orderOf_dvd_card 3 (by rw [hcard]; omega)
  have hω3 : (ω : ZMod q) ^ 3 = 1 := by
    have h := pow_orderOf_eq_one ω
    rw [hω_ord] at h
    simpa using congrArg Units.val h
  have hω_ne1 : (ω : ZMod q) ≠ 1 := fun h1 ↦ by
    have hω1 : ω = 1 := Units.ext h1
    rw [hω1, orderOf_one] at hω_ord
    omega
  have hω_quad : (ω : ZMod q) ^ 2 + (ω : ZMod q) + 1 = 0 :=
    (mul_eq_zero.mp (by linear_combination hω3 :
      ((ω : ZMod q) - 1) * ((ω : ZMod q) ^ 2 + (ω : ZMod q) + 1) = 0)).resolve_left
      (sub_ne_zero.mpr hω_ne1)
  let y : ZMod q := 3 * (2 * (ω : ZMod q) + 1)
  have hy2 : y ^ 2 = -27 := by dsimp only [y]; linear_combination 36 * hω_quad
  have h27_ne : (27 : ZMod q) ≠ 0 := fun h0 ↦ by
    have hd : q ∣ 3 ^ 3 := (ZMod.natCast_eq_zero_iff 27 q).mp h0
    have hq_eq : q = 3 :=
      (Nat.prime_dvd_prime_iff_eq hq_prime Nat.prime_three).mp (hq_prime.dvd_of_dvd_pow hd)
    omega
  have hy_ne : y ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow two_ne_zero] at hy2
    exact h27_ne (by linear_combination hy2)
  let u : (ZMod q)ˣ := Units.mk0 y hy_ne
  let v : (ZMod q)ˣ := u ^ 2
  have hv_val : (v : ZMod q) = -27 := hy2
  set r : ℕ := (q - 1) / 2
  have hvr : v ^ r = 1 := by
    change (u ^ 2) ^ r = 1
    rw [← pow_mul, show 2 * r = q - 1 by omega, ← hcard, pow_card_eq_one]
  have hcop_pow : Nat.Coprime (2 ^ (k + 1)) r :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).pow_left (k + 1)
  obtain ⟨e, t, ht⟩ := exists_mul_eq_one_add hcop_pow (by omega)
  let x₀ : ℕ := ((v ^ e : (ZMod q)ˣ) : ZMod q).val
  have hx₀_cast : (x₀ : ZMod q) = (v ^ e : (ZMod q)ˣ) := ZMod.natCast_zmod_val _
  have hx₀_pow : (x₀ : ZMod q) ^ (2 ^ (k + 1)) + 27 = 0 := by
    rw [hx₀_cast]
    have hpow : (v ^ e) ^ (2 ^ (k + 1)) = v := by
      rw [← pow_mul, mul_comm, ht, pow_add, pow_one, pow_mul, hvr, one_pow, mul_one]
    have hval : ((v ^ e : (ZMod q)ˣ) : ZMod q) ^ (2 ^ (k + 1)) = (v : ZMod q) := by
      simpa using congrArg Units.val hpow
    rw [hval, hv_val]
    ring
  have hx₀_dvd : (q : ℤ) ∣ (x₀ : ℤ) ^ (2 ^ (k + 1)) + 27 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp (by push_cast; exact hx₀_pow)
  have hx₀_ndvd : ¬ (q : ℤ) ∣ (x₀ : ℤ) := fun hd ↦ by
    have hz : (x₀ : ZMod q) = 0 := by
      simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd (x₀ : ℤ) q).mpr hd
    rw [hx₀_cast] at hz
    exact Units.ne_zero _ hz
  refine ⟨q, hq_prime, hqS, hq11, ?_⟩
  by_cases hsq : (q : ℤ) ^ 2 ∣ (x₀ : ℤ) ^ (2 ^ (k + 1)) + 27
  · set N := 2 ^ (k + 1) - 1
    have hN : N + 1 = 2 ^ (k + 1) := Nat.sub_add_cancel Nat.one_le_two_pow
    have hexp : (q : ℤ) ^ 2 ∣ ((x₀ : ℤ) + q) ^ (2 ^ (k + 1)) -
        ((x₀ : ℤ) ^ (2 ^ (k + 1)) + (2 ^ (k + 1) : ℤ) * (x₀ : ℤ) ^ N * q) := by
      have h := add_pow_sub_linear_dvd_sq (x₀ : ℤ) (q : ℤ) N
      simpa [hN] using h
    refine ⟨x₀ + q, ?_, ?_⟩
    · have hsum : (q : ℤ) ∣ ((x₀ : ℤ) + q) ^ (2 ^ (k + 1)) + 27 := by
        have hid : ((x₀ : ℤ) + q) ^ (2 ^ (k + 1)) + 27 =
            (((x₀ : ℤ) + q) ^ (2 ^ (k + 1)) -
              ((x₀ : ℤ) ^ (2 ^ (k + 1)) + (2 ^ (k + 1) : ℤ) * (x₀ : ℤ) ^ N * q)) +
            ((x₀ : ℤ) ^ (2 ^ (k + 1)) + 27) + (2 ^ (k + 1) : ℤ) * (x₀ : ℤ) ^ N * q := by ring
        rw [hid]
        exact dvd_add (dvd_add (dvd_trans (dvd_pow_self _ two_ne_zero) hexp) hx₀_dvd)
          (dvd_mul_left _ _)
      simpa using hsum
    · intro hsq'
      have hsq'' : (q : ℤ) ^ 2 ∣ ((x₀ : ℤ) + q) ^ (2 ^ (k + 1)) + 27 := by simpa using hsq'
      have hlin : (q : ℤ) ^ 2 ∣ (2 ^ (k + 1) : ℤ) * (x₀ : ℤ) ^ N * q := by
        have hid : (2 ^ (k + 1) : ℤ) * (x₀ : ℤ) ^ N * q =
            (((x₀ : ℤ) + q) ^ (2 ^ (k + 1)) + 27) - ((x₀ : ℤ) ^ (2 ^ (k + 1)) + 27) -
            (((x₀ : ℤ) + q) ^ (2 ^ (k + 1)) -
              ((x₀ : ℤ) ^ (2 ^ (k + 1)) + (2 ^ (k + 1) : ℤ) * (x₀ : ℤ) ^ N * q)) := by ring
        rw [hid]
        exact dvd_sub (dvd_sub hsq'' hsq) hexp
      have hq_dvd_prod : (q : ℤ) ∣ (2 ^ (k + 1) : ℤ) * (x₀ : ℤ) ^ N := by
        obtain ⟨c, hc⟩ := hlin
        refine ⟨c, mul_left_cancel₀ (Nat.cast_ne_zero.mpr hq_prime.ne_zero) ?_⟩
        linear_combination hc
      have hqp : Prime (q : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hq_prime)
      rcases hqp.dvd_or_dvd hq_dvd_prod with h2 | hx
      · have : q ≤ 2 := Nat.le_of_dvd (by decide) (Int.ofNat_dvd.mp (hqp.dvd_of_dvd_pow h2))
        omega
      · exact hx₀_ndvd (hqp.dvd_of_dvd_pow hx)
  · exact ⟨x₀, hx₀_dvd, hsq⟩

private lemma exists_uchida_param (k : ℕ) (hk : 1 ≤ k) (S : Finset ℕ) :
    ∃ (m : ℕ) (a : ℤ) (q : ℕ),
      3 ≤ a ∧
      2 * a + 3 = (m : ℤ) ^ (2 ^ k) ∧
      ¬ (3 : ℤ) ∣ (m : ℤ) ∧
      (a : ZMod 11) = 6 ∧
      q.Prime ∧ q ∉ S ∧
      q ∈ NumberField.ramifiedPrimes (ShanksField a) ∧
      (∀ p ∈ S, p ∉ NumberField.ramifiedPrimes (ShanksField a)) := by
  obtain ⟨q, hq_prime, hqS, hq11, x₁, hx₁_dvd, hx₁_nsq⟩ :=
    exists_fresh_prime_and_root_mod_sq k S
  obtain ⟨e₅, t₅, ht₅⟩ :=
    exists_mul_eq_one_add ((by decide : Nat.Coprime 2 5).pow_left k) (by decide)
  let m₀ : ℕ := ((4 : ZMod 11) ^ e₅).val
  have hm₀_pow : (m₀ : ZMod 11) ^ (2 ^ k) = 4 := by
    rw [ZMod.natCast_zmod_val, ← pow_mul, mul_comm, ht₅, pow_add, pow_one, pow_mul,
      show (4 : ZMod 11) ^ 5 = 1 by decide, one_pow, mul_one]
  let S' : Finset ℕ := S.filter (fun p ↦ p.Prime ∧ p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 11)
  let P_S : ℕ := ∏ p ∈ S', p
  have hP_S_pos : 0 < P_S := Finset.prod_pos fun p hp ↦ (Finset.mem_filter.mp hp).2.1.pos
  have hcop66_q2 : Nat.Coprime 66 (q ^ 2) := by
    refine (Nat.Coprime.symm (hq_prime.coprime_iff_not_dvd.mpr fun hd ↦ ?_)).pow_right 2
    have : q ≤ 66 := Nat.le_of_dvd (by decide) hd
    have hfac : q ∣ 2 * (3 * 11) := hd
    rcases hq_prime.dvd_mul.mp hfac with h2 | h33
    · have := Nat.le_of_dvd (by decide) h2; omega
    · rcases hq_prime.dvd_mul.mp h33 with h3 | h11
      · have := Nat.le_of_dvd (by decide) h3; omega
      · have := Nat.le_of_dvd (by decide) h11; omega
  have hcop_66q2_PS : Nat.Coprime (66 * q ^ 2) P_S := by
    refine Nat.Coprime.prod_right fun p hp ↦ ?_
    obtain ⟨hpS, hp_prime, hp2, hp3, hp11⟩ := Finset.mem_filter.mp hp
    have hpq : p ≠ q := fun h ↦ hqS (h ▸ hpS)
    refine Nat.Coprime.symm (hp_prime.coprime_iff_not_dvd.mpr fun hd ↦ ?_)
    rcases hp_prime.dvd_mul.mp hd with h66 | hq2
    · rcases hp_prime.dvd_mul.mp (show p ∣ 2 * (3 * 11) from h66) with h2 | h33
      · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp_prime Nat.prime_two).mp h2)
      · rcases hp_prime.dvd_mul.mp h33 with h3 | h11
        · exact hp3 ((Nat.prime_dvd_prime_iff_eq hp_prime Nat.prime_three).mp h3)
        · exact hp11 ((Nat.prime_dvd_prime_iff_eq hp_prime (by decide)).mp h11)
    · exact hpq ((Nat.prime_dvd_prime_iff_eq hp_prime hq_prime).mp (hp_prime.dvd_of_dvd_pow hq2))
  let c₁ := Nat.chineseRemainder (by decide : Nat.Coprime 6 11) 1 m₀
  let c₂ := Nat.chineseRemainder hcop66_q2 c₁.val x₁
  let c₃ := Nat.chineseRemainder hcop_66q2_PS c₂.val 0
  let M : ℕ := 66 * q ^ 2 * P_S
  let m : ℕ := c₃.val + M
  have hm_ge3 : 3 ≤ m := by
    have hq2_pos : 1 ≤ q ^ 2 := by nlinarith
    have : 66 ≤ M := by dsimp only [M]; nlinarith
    omega
  have hm_mod66 : m ≡ c₂.val [MOD 66 * q ^ 2] :=
    (show m ≡ c₃.val [MOD 66 * q ^ 2] by
      dsimp only [m, M]; rw [Nat.ModEq, Nat.add_mul_mod_self_left]).trans c₃.property.1
  have hm_mod6 : m ≡ 1 [MOD 6] :=
    ((hm_mod66.of_dvd (dvd_mul_right 66 (q ^ 2))).trans c₂.property.1).of_dvd
      (by decide : 6 ∣ 66) |>.trans c₁.property.1
  have hm_mod11 : m ≡ m₀ [MOD 11] :=
    ((hm_mod66.of_dvd (dvd_mul_right 66 (q ^ 2))).trans c₂.property.1).of_dvd
      (by decide : 11 ∣ 66) |>.trans c₁.property.2
  have hm_modq2 : m ≡ x₁ [MOD q ^ 2] :=
    (hm_mod66.of_dvd (dvd_mul_left (q ^ 2) 66)).trans c₂.property.2
  have hm_modPS : m ≡ 0 [MOD P_S] :=
    (show m ≡ c₃.val [MOD P_S] by
      dsimp only [m, M]; rw [Nat.ModEq, Nat.add_mul_mod_self_right]).trans c₃.property.2
  have hm_odd : m % 2 = 1 := by simpa [Nat.ModEq] using hm_mod6.of_dvd (by decide : 2 ∣ 6)
  have hm_mod3 : m % 3 = 1 := by simpa [Nat.ModEq] using hm_mod6.of_dvd (by decide : 3 ∣ 6)
  have hpow_odd : m ^ (2 ^ k) % 2 = 1 := by rw [Nat.pow_mod, hm_odd, one_pow]; rfl
  have hpow_ge9 : 9 ≤ m ^ (2 ^ k) :=
    calc 9 = 3 ^ 2 := by norm_num
      _ ≤ 3 ^ (2 ^ k) := Nat.pow_le_pow_right (by decide) (by
          simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hk)
      _ ≤ m ^ (2 ^ k) := Nat.pow_le_pow_left hm_ge3 _
  let a : ℤ := ((m : ℤ) ^ (2 ^ k) - 3) / 2
  have h2a3 : 2 * a + 3 = (m : ℤ) ^ (2 ^ k) := by
    have hmod : ((m ^ (2 ^ k) : ℕ) : ℤ) % 2 = 1 := by exact_mod_cast hpow_odd
    push_cast at hmod
    have hdiv := Int.mul_ediv_cancel' (show (2 : ℤ) ∣ (m : ℤ) ^ (2 ^ k) - 3 by omega)
    dsimp only [a]; linarith
  have ha3 : 3 ≤ a := by
    have h9 : (9 : ℤ) ≤ (m : ℤ) ^ (2 ^ k) := by exact_mod_cast hpow_ge9
    linarith
  have hm_ndvd3 : ¬ (3 : ℤ) ∣ (m : ℤ) := by omega
  have ha_mod11 : (a : ZMod 11) = 6 := by
    have hm11 : (m : ZMod 11) = (m₀ : ZMod 11) := (ZMod.natCast_eq_natCast_iff m m₀ 11).mpr hm_mod11
    have h2a3_11 : ((2 * a + 3 : ℤ) : ZMod 11) = 4 := by
      rw [h2a3]; push_cast; rw [hm11, hm₀_pow]
    push_cast at h2a3_11
    have hinv : (2 : ZMod 11) * 6 = 1 := by decide
    linear_combination 6 * h2a3_11 - (a : ZMod 11) * hinv
  have h4disc : 4 * (a ^ 2 + 3 * a + 9) = (m : ℤ) ^ (2 ^ (k + 1)) + 27 := by
    have hsq : ((m : ℤ) ^ (2 ^ k)) ^ 2 = (m : ℤ) ^ (2 ^ (k + 1)) := by rw [← pow_mul, ← pow_succ]
    linear_combination (2 * a + 3 + (m : ℤ) ^ (2 ^ k)) * h2a3 + hsq
  have hm_zmod_q2 : (m : ZMod (q ^ 2)) = (x₁ : ZMod (q ^ 2)) :=
    (ZMod.natCast_eq_natCast_iff m x₁ (q ^ 2)).mpr hm_modq2
  have hq2_diff : (q : ℤ) ^ 2 ∣ (m : ℤ) ^ (2 ^ (k + 1)) - (x₁ : ℤ) ^ (2 ^ (k + 1)) := by
    rw [show (q : ℤ) ^ 2 = ((q ^ 2 : ℕ) : ℤ) by push_cast; rfl,
      ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hm_zmod_q2, sub_self]
  have hcop4q : IsCoprime (4 : ℤ) (q : ℤ) := by
    have h2q : Nat.Coprime 2 q := (Nat.prime_two.coprime_iff_not_dvd).mpr fun hd ↦ by
      have : q = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq_prime).mp hd).symm
      omega
    exact_mod_cast h2q.pow_left 2
  have hq_dvd_disc : (q : ℤ) ∣ a ^ 2 + 3 * a + 9 := by
    have hd4 : (q : ℤ) ∣ 4 * (a ^ 2 + 3 * a + 9) := by
      rw [h4disc]
      have hid : (m : ℤ) ^ (2 ^ (k + 1)) + 27 =
          ((m : ℤ) ^ (2 ^ (k + 1)) - (x₁ : ℤ) ^ (2 ^ (k + 1))) +
            ((x₁ : ℤ) ^ (2 ^ (k + 1)) + 27) := by ring
      rw [hid]
      exact dvd_add (dvd_trans (dvd_pow_self _ two_ne_zero) hq2_diff) hx₁_dvd
    exact hcop4q.symm.dvd_of_dvd_mul_left hd4
  have hq_nsq_disc : ¬ (q : ℤ) ^ 2 ∣ a ^ 2 + 3 * a + 9 := fun hsq ↦ by
    have hd4 : (q : ℤ) ^ 2 ∣ (m : ℤ) ^ (2 ^ (k + 1)) + 27 :=
      h4disc ▸ dvd_mul_of_dvd_right hsq 4
    have hid : (x₁ : ℤ) ^ (2 ^ (k + 1)) + 27 =
        ((m : ℤ) ^ (2 ^ (k + 1)) + 27) -
          ((m : ℤ) ^ (2 ^ (k + 1)) - (x₁ : ℤ) ^ (2 ^ (k + 1))) := by ring
    exact hx₁_nsq (hid ▸ dvd_sub hd4 hq2_diff)
  refine ⟨m, a, q, ha3, h2a3, hm_ndvd3, ha_mod11, hq_prime, hqS,
    ramifiedPrime_of_padicVal_eq_one hq_prime (by omega) hq_dvd_disc hq_nsq_disc, ?_⟩
  intro p hpS
  by_cases hp_prime : p.Prime
  · refine not_mem_ramifiedPrimes_of_not_dvd hp_prime ?_
    by_cases hp2 : p = 2
    · subst hp2; intro hd
      have hz : ((a ^ 2 + 3 * a + 9 : ℤ) : ZMod 2) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr hd
      push_cast at hz; generalize (a : ZMod 2) = a2 at hz; revert a2; decide
    · by_cases hp3 : p = 3
      · subst hp3; intro hd
        have hd4 : (3 : ℤ) ∣ (m : ℤ) ^ (2 ^ (k + 1)) + 27 :=
          h4disc ▸ dvd_mul_of_dvd_right hd 4
        have hd_pow : (3 : ℤ) ∣ (m : ℤ) ^ (2 ^ (k + 1)) := by
          have hid : (m : ℤ) ^ (2 ^ (k + 1)) = ((m : ℤ) ^ (2 ^ (k + 1)) + 27) - 27 := by ring
          exact hid ▸ dvd_sub hd4 (by norm_num)
        exact hm_ndvd3 ((Int.prime_iff_natAbs_prime.mpr (by decide)).dvd_of_dvd_pow hd_pow)
      · by_cases hp11 : p = 11
        · subst hp11; intro hd
          have hz : ((a ^ 2 + 3 * a + 9 : ℤ) : ZMod 11) = 0 :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).mpr hd
          push_cast at hz; rw [ha_mod11] at hz; revert hz; decide
        · intro hd
          have hp_dvd_m : p ∣ m := Nat.dvd_of_mod_eq_zero (by
            simpa [Nat.ModEq] using hm_modPS.of_dvd
              (Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨hpS, hp_prime, hp2, hp3, hp11⟩)))
          have hp_dvd_27 : (p : ℤ) ∣ 27 := by
            have hid : (27 : ℤ) = 4 * (a ^ 2 + 3 * a + 9) - (m : ℤ) ^ (2 ^ (k + 1)) := by
              linear_combination -h4disc
            exact hid ▸ dvd_sub (dvd_mul_of_dvd_right hd 4)
              (dvd_pow (Int.ofNat_dvd.mpr hp_dvd_m) (by positivity))
          have hnat27 : p ∣ 3 ^ 3 := Int.ofNat_dvd.mp (by simpa using hp_dvd_27)
          exact hp3 ((Nat.prime_dvd_prime_iff_eq hp_prime Nat.prime_three).mp
            (hp_prime.dvd_of_dvd_pow hnat27))
  · exact fun hmem ↦ hp_prime (NumberField.prime_of_mem_ramifiedPrimes hmem)

private lemma exists_ideal_pow_eq_span_one_sub_shanksRoot {a : ℤ} {m k : ℕ}
    (ha : 3 ≤ a) (h2a3 : 2 * a + 3 = (m : ℤ) ^ (2 ^ k)) (hm3 : ¬ (3 : ℤ) ∣ (m : ℤ)) :
    ∃ 𝔞 : Ideal (𝓞 (ShanksField a)), 𝔞 ≠ ⊥ ∧
      𝔞 ^ (2 ^ k) = Ideal.span {1 - shanksRootInt a} := by
  let K := ShanksField a
  let θ : 𝓞 K := shanksRootInt a
  let σ : 𝓞 K ≃+* 𝓞 K := RingOfIntegers.mapRingEquiv (shanksAuto a).toRingEquiv
  let ι : 𝓞 K →+* K := algebraMap (𝓞 K) K
  have hι_inj : Function.Injective ι := Subtype.val_injective
  have hσ_coe : ∀ x : 𝓞 K, ι (σ x) = shanksAuto a (ι x) := fun x ↦
    RingOfIntegers.mapRingEquiv_apply _ x
  have hιθ : ι θ = shanksRoot a := rfl
  have hσθ : ι (σ θ) = -1 / (1 + shanksRoot a) := by rw [hσ_coe, hιθ]; exact shanksAuto_root a
  have hσ2θ : ι (σ (σ θ)) = -1 - 1 / shanksRoot a := by
    rw [hσ_coe, hσ_coe, hιθ]; exact shanksAuto_sq_root a
  have hσ3 : ∀ x : 𝓞 K, σ (σ (σ x)) = x := fun x ↦ hι_inj (by
    rw [hσ_coe, hσ_coe, hσ_coe]
    change (shanksAutoHom a ^ 3) (ι x) = ι x
    rw [shanksAutoHom_pow_three, AlgHom.one_apply])
  have hprod : (1 - θ) * σ (1 - θ) * σ (σ (1 - θ)) = -((2 * a + 3 : ℤ) : 𝓞 K) := hι_inj (by
    simp only [map_mul, map_sub, map_one, map_neg, map_intCast, hιθ, hσθ, hσ2θ]
    have h0 := shanksRoot_ne_zero a
    have h1 := shanksRoot_add_one_ne_zero a
    have hc := shanksRoot_eq a
    push_cast; field_simp [h0, h1]; linear_combination -2 * hc)
  have hlin3 : (1 - θ) + (1 + θ) * σ (1 - θ) = (3 : 𝓞 K) := hι_inj (by
    simp only [map_add, map_mul, map_sub, map_one, map_ofNat, hιθ, hσθ]
    have h1 := shanksRoot_add_one_ne_zero a
    field_simp [h1]; ring)
  have hcop3_2a3 : IsCoprime (3 : ℤ) (2 * a + 3) := by
    rw [h2a3]
    have hnat : Nat.Coprime 3 m := Nat.prime_three.coprime_iff_not_dvd.mpr fun hd ↦
      hm3 (Int.ofNat_dvd.mpr hd)
    have h3m : IsCoprime (3 : ℤ) (m : ℤ) := by exact_mod_cast hnat
    exact h3m.pow_right
  let I₀ : Ideal (𝓞 K) := Ideal.span {1 - θ}
  let I₁ : Ideal (𝓞 K) := Ideal.span {σ (1 - θ)}
  let I₂ : Ideal (𝓞 K) := Ideal.span {σ (σ (1 - θ))}
  have hcop01 : IsCoprime I₀ I₁ := by
    rw [Ideal.isCoprime_iff_sup_eq]
    by_contra hne
    obtain ⟨𝔭, h𝔭_max, hle⟩ := Ideal.exists_le_maximal (I₀ ⊔ I₁) hne
    have h0_mem : 1 - θ ∈ 𝔭 := hle ((le_sup_left : I₀ ≤ _) (Ideal.subset_span rfl))
    have h1_mem : σ (1 - θ) ∈ 𝔭 := hle ((le_sup_right : I₁ ≤ _) (Ideal.subset_span rfl))
    have h3_mem : (3 : 𝓞 K) ∈ 𝔭 := hlin3 ▸ 𝔭.add_mem h0_mem (𝔭.mul_mem_left _ h1_mem)
    have h2a3_mem : ((2 * a + 3 : ℤ) : 𝓞 K) ∈ 𝔭 := by
      have hneg : -((2 * a + 3 : ℤ) : 𝓞 K) ∈ 𝔭 :=
        hprod ▸ 𝔭.mul_mem_right _ (𝔭.mul_mem_right _ h0_mem)
      simpa using 𝔭.neg_mem hneg
    obtain ⟨s, t, hst⟩ := hcop3_2a3
    have h1_in : (1 : 𝓞 K) ∈ 𝔭 := by
      have hcast : (s : 𝓞 K) * 3 + (t : 𝓞 K) * ((2 * a + 3 : ℤ) : 𝓞 K) = 1 := by
        exact_mod_cast hst
      exact hcast ▸ 𝔭.add_mem (𝔭.mul_mem_left _ h3_mem) (𝔭.mul_mem_left _ h2a3_mem)
    exact h𝔭_max.ne_top (Ideal.eq_top_of_isUnit_mem 𝔭 h1_in isUnit_one)
  have hmap_span : ∀ x : 𝓞 K, Ideal.map (σ : 𝓞 K →+* 𝓞 K) (Ideal.span {x}) = Ideal.span {σ x} :=
    fun x ↦ by rw [Ideal.map_span, Set.image_singleton]; rfl
  have hcop12 : IsCoprime I₁ I₂ := by
    rw [Ideal.isCoprime_iff_sup_eq] at hcop01 ⊢
    have h := congrArg (Ideal.map (σ : 𝓞 K →+* 𝓞 K)) hcop01
    rw [Ideal.map_sup, Ideal.map_top, hmap_span, hmap_span] at h
    exact h
  have hcop20 : IsCoprime I₂ I₀ := by
    rw [Ideal.isCoprime_iff_sup_eq] at hcop12 ⊢
    have h := congrArg (Ideal.map (σ : 𝓞 K →+* 𝓞 K)) hcop12
    rw [Ideal.map_sup, Ideal.map_top, hmap_span, hmap_span, hσ3] at h
    exact h
  have hcop0_12 : IsCoprime I₀ (I₁ * I₂) := hcop01.mul_right hcop20.symm
  have hprod_ideals : I₀ * (I₁ * I₂) = (Ideal.span {(m : 𝓞 K)}) ^ (2 ^ k) := by
    rw [← mul_assoc, Ideal.span_singleton_mul_span_singleton,
      Ideal.span_singleton_mul_span_singleton, hprod, Ideal.span_singleton_neg, h2a3,
      Ideal.span_singleton_pow]
    congr 1; push_cast; rfl
  classical
  let _ : NormalizedGCDMonoid (Ideal (𝓞 K)) :=
    UniqueFactorizationMonoid.toNormalizedGCDMonoid (Ideal (𝓞 K))
  have hgcd : IsUnit (gcd I₀ (I₁ * I₂)) := by
    rw [Ideal.isUnit_iff]
    exact top_le_iff.mp ((Ideal.isCoprime_iff_sup_eq.mp hcop0_12).symm ▸
      sup_le (Ideal.dvd_iff_le.mp (gcd_dvd_left _ _)) (Ideal.dvd_iff_le.mp (gcd_dvd_right _ _)))
  obtain ⟨𝔞, h𝔞⟩ := exists_eq_pow_of_mul_eq_pow hgcd hprod_ideals
  have hI0_ne : I₀ ≠ ⊥ := fun hbot ↦ by
    have h1θ : 1 - θ = 0 := Ideal.mem_bot.mp (hbot ▸ Ideal.subset_span rfl)
    rw [h1θ, zero_mul, zero_mul] at hprod
    have hcast : ((2 * a + 3 : ℤ) : 𝓞 K) = 0 := by linear_combination hprod
    have h2a3_0 : 2 * a + 3 = 0 := Int.cast_injective (α := K) (by
      have h := congrArg ι hcast
      rw [map_intCast, map_zero] at h
      exact h.trans Int.cast_zero.symm)
    omega
  have h𝔞_ne : 𝔞 ≠ ⊥ := fun hbot ↦ by
    rw [hbot, ← Ideal.zero_eq_bot, zero_pow (by positivity), Ideal.zero_eq_bot] at h𝔞
    exact hI0_ne h𝔞
  exact ⟨𝔞, h𝔞_ne, h𝔞.symm⟩

private lemma exists_modElevenHom {a : ℤ} (ha11 : (a : ZMod 11) = 6) :
    ∃ φ : 𝓞 (ShanksField a) →+* ZMod 11, φ (shanksRootInt a) = 3 := by
  let K := ShanksField a
  let ι : 𝓞 K →+* K := algebraMap (𝓞 K) K
  let D : ℤ := (a ^ 2 + 3 * a + 9) ^ 2
  let M : Matrix (Fin 3) (Fin 3) ℤ :=
    Algebra.traceMatrix ℤ (fun i : Fin 3 ↦ shanksRootInt a ^ (i : ℕ))
  have hM_det : M.det = D := discr_shanksBasis_int a
  have hD11 : (D : ZMod 11) = 9 := by dsimp only [D]; push_cast; rw [ha11]; decide
  have hD11_inv : (5 : ZMod 11) * (D : ZMod 11) = 1 := by rw [hD11]; decide
  let coord : 𝓞 K → (Fin 3 → ℤ) := fun x ↦
    M.adjugate.mulVec
      (fun j : Fin 3 ↦ Algebra.trace ℤ (𝓞 K) (x * shanksRootInt a ^ (j : ℕ)))
  have htr : ∀ x : 𝓞 K, ((Algebra.trace ℤ (𝓞 K) x : ℤ) : ℚ) = Algebra.trace ℚ K (ι x) :=
    fun x ↦ (Algebra.trace_localization ℤ (nonZeroDivisors ℤ) x).symm
  have hmul_coord : ∀ x : 𝓞 K,
      (D : 𝓞 K) * x = ∑ i : Fin 3, (coord x i : 𝓞 K) * shanksRootInt a ^ (i : ℕ) := by
    intro x
    apply Subtype.val_injective
    change ι ((D : 𝓞 K) * x) = ι (∑ i : Fin 3, (coord x i : 𝓞 K) * shanksRootInt a ^ (i : ℕ))
    let v : Fin 3 → ℚ := (shanksBasis a).repr (ι x)
    have hx_sum : ι x = ∑ i : Fin 3, v i • shanksRoot a ^ (i : ℕ) := by
      conv_lhs => rw [← (shanksBasis a).sum_repr (ι x)]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [shanksBasis_apply]
    have hMv : (M.map (Int.castRingHom ℚ)).mulVec v =
        fun j : Fin 3 ↦ ((Algebra.trace ℤ (𝓞 K) (x * shanksRootInt a ^ (j : ℕ)) : ℤ) : ℚ) := by
      funext j
      rw [htr, map_mul, map_pow]
      change (∑ i : Fin 3, ((M j i : ℤ) : ℚ) * v i) =
        Algebra.trace ℚ K (ι x * shanksRoot a ^ (j : ℕ))
      conv_rhs => rw [hx_sum, Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Algebra.smul_mul_assoc, map_smul, smul_eq_mul, mul_comm (v i)]
      congr 1
      dsimp only [M]
      rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply, htr, map_mul, map_pow, map_pow,
        mul_comm]
      rfl
    have hmap_adj : (M.adjugate.map (Int.castRingHom ℚ)) * (M.map (Int.castRingHom ℚ)) =
        (D : ℚ) • (1 : Matrix (Fin 3) (Fin 3) ℚ) := by
      change (Int.castRingHom ℚ).mapMatrix M.adjugate * (Int.castRingHom ℚ).mapMatrix M = _
      rw [← map_mul, Matrix.adjugate_mul, hM_det]
      ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, mul_ite, mul_one, mul_zero]
      split_ifs <;> simp
    have hcoord_q : ∀ i : Fin 3, ((coord x i : ℤ) : ℚ) = (D : ℚ) * v i := fun i ↦ by
      have h1 : ((coord x i : ℤ) : ℚ) =
          ((M.adjugate.map (Int.castRingHom ℚ)).mulVec
            (fun j : Fin 3 ↦
              ((Algebra.trace ℤ (𝓞 K) (x * shanksRootInt a ^ (j : ℕ)) : ℤ) : ℚ))) i := by
        simp only [coord, Matrix.mulVec, dotProduct, Matrix.map_apply, Int.coe_castRingHom]
        push_cast; rfl
      rw [h1, ← hMv, Matrix.mulVec_mulVec, hmap_adj, Matrix.smul_mulVec, Matrix.one_mulVec,
        Pi.smul_apply, smul_eq_mul]
    simp only [map_mul, map_intCast, map_sum, map_pow]
    conv_lhs => rw [hx_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (D : K) * (v i • shanksRoot a ^ (i : ℕ)) =
      ((coord x i : ℤ) : K) * shanksRoot a ^ (i : ℕ)
    rw [Algebra.smul_def, ← mul_assoc]
    congr 1
    have hq : (((D : ℚ) * v i : ℚ) : K) = ((coord x i : ℤ) : K) := by
      rw [← hcoord_q i]; push_cast; rfl
    simpa [Algebra.smul_def] using hq
  have hcoord_unique : ∀ (x : 𝓞 K) (c : Fin 3 → ℤ),
      (D : 𝓞 K) * x = ∑ i : Fin 3, (c i : 𝓞 K) * shanksRootInt a ^ (i : ℕ) →
      c = coord x := by
    intro x c hc
    have hθK : ι (shanksRootInt a) = shanksRoot a := rfl
    have heq : (∑ i : Fin 3, ((c i : ℤ) : ℚ) • shanksBasis a i) =
        ∑ i : Fin 3, ((coord x i : ℤ) : ℚ) • shanksBasis a i := by
      have hsub := congrArg ι (hc.symm.trans (hmul_coord x))
      simp only [map_sum, map_mul, map_intCast, map_pow, hθK] at hsub
      simpa only [shanksBasis_apply, Algebra.smul_def, map_intCast] using hsub
    have hlin := Fintype.linearIndependent_iff.mp (shanksBasis a).linearIndependent
      (fun i ↦ ((c i : ℤ) : ℚ) - ((coord x i : ℤ) : ℚ))
      (by simp only [sub_smul, Finset.sum_sub_distrib, sub_eq_zero]; exact heq)
    funext i
    exact Int.cast_injective (sub_eq_zero.mp (hlin i))
  let eval3 : (Fin 3 → ℤ) → ZMod 11 := fun c ↦
    (c 0 : ZMod 11) + 3 * (c 1 : ZMod 11) + 9 * (c 2 : ZMod 11)
  let quadPoly : (Fin 3 → ℤ) → ℤ[X] := fun c ↦ C (c 0) + C (c 1) * X + C (c 2) * X ^ 2
  have hquad_eval : ∀ c : Fin 3 → ℤ,
      aeval (shanksRootInt a) (quadPoly c) =
        ∑ i : Fin 3, (c i : 𝓞 K) * shanksRootInt a ^ (i : ℕ) := fun c ↦ by
    rw [Fin.sum_univ_three]; dsimp only [quadPoly]; simp [pow_zero, pow_one]
  have hquad11 : ∀ c : Fin 3 → ℤ,
      ((quadPoly c).map (Int.castRingHom (ZMod 11))).eval 3 = eval3 c := fun c ↦ by
    dsimp only [quadPoly, eval3]
    rw [Polynomial.eval_map, eval₂_add, eval₂_add, eval₂_mul, eval₂_mul, eval₂_pow, eval₂_X,
      eval₂_C, eval₂_C, eval₂_C]
    simp only [Int.coe_castRingHom]; ring
  have hpoly11 : ((shanksPolyInt a).map (Int.castRingHom (ZMod 11))).eval 3 = 0 := by
    dsimp only [shanksPolyInt]
    rw [Polynomial.eval_map, eval₂_sub, eval₂_sub, eval₂_sub, eval₂_pow, eval₂_mul, eval₂_mul,
      eval₂_pow, eval₂_X, eval₂_C, eval₂_C, eval₂_one]
    simp only [Int.coe_castRingHom, Int.cast_add, Int.cast_ofNat, ha11]; decide
  have heval_poly : ∀ (p : ℤ[X]) (c : Fin 3 → ℤ),
      aeval (shanksRootInt a) p = ∑ i : Fin 3, (c i : 𝓞 K) * shanksRootInt a ^ (i : ℕ) →
      (p.map (Int.castRingHom (ZMod 11))).eval 3 = eval3 c := by
    intro p c hp
    let q : ℤ[X] := p - quadPoly c
    have hq_root : aeval (shanksRoot a) (q.map (algebraMap ℤ ℚ)) = 0 := by
      have h0 : aeval (shanksRootInt a) q = 0 := by
        dsimp only [q]; rw [map_sub, hp, hquad_eval, sub_self]
      have h1 := congrArg ι h0
      rw [map_zero] at h1
      rw [Polynomial.aeval_map_algebraMap, ← h1]
      simp [Polynomial.aeval_def, Polynomial.hom_eval₂]; rfl
    have hdiv := Polynomial.modByMonic_add_div q (shanksPolyInt a)
    let r : ℤ[X] := q %ₘ shanksPolyInt a
    have hr_deg : r.degree < (shanksPolyInt a).degree :=
      Polynomial.degree_modByMonic_lt q (shanksPolyInt_monic a)
    have hr_root : aeval (shanksRoot a) (r.map (algebraMap ℤ ℚ)) = 0 := by
      have haev := congrArg (aeval (shanksRoot a))
        (congrArg (Polynomial.map (algebraMap ℤ ℚ)) hdiv)
      simp only [Polynomial.map_add, Polynomial.map_mul, map_add, map_mul, hq_root] at haev
      change aeval (shanksRoot a) (r.map (algebraMap ℤ ℚ)) +
          aeval (shanksRoot a) (shanksPoly a) * _ = 0 at haev
      rw [shanksRoot_aeval_zero, zero_mul, add_zero] at haev
      exact haev
    have hr_zero : r = 0 := by
      by_contra hrne
      have hrQ_ne : r.map (algebraMap ℤ ℚ) ≠ 0 := fun h0 ↦ hrne (by
        ext n
        have := congrArg (fun f : ℚ[X] ↦ f.coeff n) h0
        simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at this
        exact Int.cast_injective this)
      have hle_deg := Polynomial.degree_le_of_dvd
        (minpoly_shanksRoot a ▸ minpoly.dvd ℚ (shanksRoot a) hr_root) hrQ_ne
      rw [show (shanksPoly a).degree = (shanksPolyInt a).degree from
        (shanksPolyInt_monic a).degree_map _] at hle_deg
      exact not_lt_of_ge (hle_deg.trans Polynomial.degree_map_le) hr_deg
    have hq_eq : q = shanksPolyInt a * (q /ₘ shanksPolyInt a) := by
      have h0 : r + shanksPolyInt a * (q /ₘ shanksPolyInt a) = q := hdiv
      rw [hr_zero, zero_add] at h0; exact h0.symm
    have hq11 : (q.map (Int.castRingHom (ZMod 11))).eval 3 = 0 := by
      rw [hq_eq, Polynomial.map_mul, Polynomial.eval_mul, hpoly11, zero_mul]
    dsimp only [q] at hq11
    rw [Polynomial.map_sub, Polynomial.eval_sub, hquad11] at hq11
    exact sub_eq_zero.mp hq11
  refine ⟨
    { toFun := fun x ↦ 5 * eval3 (coord x)
      map_one' := by
        have hc1 : coord 1 = ![D, 0, 0] := (hcoord_unique 1 ![D, 0, 0] (by
          rw [Fin.sum_univ_three]; simp [pow_zero])).symm
        rw [hc1]; simp [eval3, hD11_inv]
      map_mul' := fun x y ↦ by
        have hPxy : aeval (shanksRootInt a) (quadPoly (coord x) * quadPoly (coord y)) =
            ∑ i : Fin 3, ((D * coord (x * y) i : ℤ) : 𝓞 K) * shanksRootInt a ^ (i : ℕ) := by
          rw [map_mul, hquad_eval, hquad_eval, ← hmul_coord x, ← hmul_coord y]
          have hmul : (D : 𝓞 K) * x * ((D : 𝓞 K) * y) =
              (D : 𝓞 K) * ((D : 𝓞 K) * (x * y)) := by ring
          rw [hmul, hmul_coord (x * y), Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by push_cast; ring
        have hev := heval_poly _ (fun i ↦ D * coord (x * y) i) hPxy
        rw [Polynomial.map_mul, Polynomial.eval_mul, hquad11, hquad11] at hev
        have hevD : eval3 (fun i ↦ D * coord (x * y) i) =
            (D : ZMod 11) * eval3 (coord (x * y)) := by dsimp only [eval3]; push_cast; ring
        rw [hevD] at hev
        calc (5 : ZMod 11) * eval3 (coord (x * y))
            = 5 * (5 * (D : ZMod 11) * eval3 (coord (x * y))) := by rw [hD11_inv, one_mul]
          _ = 5 * (5 * (eval3 (coord x) * eval3 (coord y))) := by rw [mul_assoc, ← hev]
          _ = 5 * eval3 (coord x) * (5 * eval3 (coord y)) := by ring
      map_zero' := by
        have hc0 : coord 0 = ![0, 0, 0] := (hcoord_unique 0 ![0, 0, 0] (by
          rw [Fin.sum_univ_three]; simp)).symm
        rw [hc0]; simp [eval3]
      map_add' := fun x y ↦ by
        have hca : coord (x + y) = coord x + coord y :=
          (hcoord_unique (x + y) (coord x + coord y) (by
            rw [mul_add, hmul_coord x, hmul_coord y, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ ↦ by
              simp only [Pi.add_apply, Int.cast_add, add_mul])).symm
        rw [hca]; dsimp only [eval3]; simp only [Pi.add_apply, Int.cast_add]; ring }, ?_⟩
  change (5 : ZMod 11) * eval3 (coord (shanksRootInt a)) = 3
  have hcθ : coord (shanksRootInt a) = ![0, D, 0] :=
    (hcoord_unique (shanksRootInt a) ![0, D, 0] (by
      rw [Fin.sum_univ_three]; simp [pow_one])).symm
  rw [hcθ]; dsimp only [eval3]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Int.cast_zero, zero_add, mul_zero, add_zero]
  linear_combination 3 * hD11_inv

/-- Uchida's theorem: for every $k \ge 1$ and every finite set $S$ of natural numbers, there
exists a totally real cyclic cubic number field $K / \mathbb{Q}$, unramified at all primes in $S$
and ramified at some fresh prime $q \notin S$, whose ideal class group contains an element of
exact order $2^k$. -/
theorem exists_infinitely_many_cyclicCubic_classGroup_element_order_pow_two
    (k : ℕ) (hk : 1 ≤ k) (S : Finset ℕ) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : IsAbelianGalois ℚ K),
      Module.finrank ℚ K = 3 ∧ NumberField.IsTotallyReal K ∧
      (∃ q : ℕ, q.Prime ∧ q ∉ S ∧ q ∈ NumberField.ramifiedPrimes K) ∧
      (∀ p ∈ S, p ∉ NumberField.ramifiedPrimes K) ∧
      (∃ c : ClassGroup (𝓞 K), orderOf c = 2 ^ k) := by
  obtain ⟨m, a, q, ha3, h2a3, hm3, ha11, hq_prime, hqS, hq_ram, hS_unr⟩ :=
    exists_uchida_param k hk S
  refine ⟨ShanksField a, inferInstance, inferInstance, isAbelianGalois_shanksField a,
    finrank_shanksField a, shanksField_isTotallyReal a, ⟨q, hq_prime, hqS, hq_ram⟩, hS_unr, ?_⟩
  obtain ⟨𝔞, h𝔞_ne, h𝔞_pow⟩ := exists_ideal_pow_eq_span_one_sub_shanksRoot ha3 h2a3 hm3
  have h𝔞_mem : 𝔞 ∈ (Ideal (𝓞 (ShanksField a)))⁰ := mem_nonZeroDivisors_iff_ne_zero.mpr h𝔞_ne
  let c : ClassGroup (𝓞 (ShanksField a)) := ClassGroup.mk0 ⟨𝔞, h𝔞_mem⟩
  have hpow_mk0 : ∀ n : ℕ, c ^ n = ClassGroup.mk0 ⟨𝔞 ^ n, pow_mem h𝔞_mem n⟩ := fun n ↦ by
    change ClassGroup.mk0 (⟨𝔞, h𝔞_mem⟩ : (Ideal (𝓞 (ShanksField a)))⁰) ^ n = _
    rw [← map_pow]; congr 1
  refine ⟨c, ?_⟩
  have hpow_one : c ^ (2 ^ k) = 1 := by
    rw [hpow_mk0, ClassGroup.mk0_eq_one_iff, h𝔞_pow]; exact ⟨⟨1 - shanksRootInt a, rfl⟩⟩
  have hpow_half_ne : c ^ (2 ^ (k - 1)) ≠ 1 := fun h1 ↦ by
    rw [hpow_mk0, ClassGroup.mk0_eq_one_iff] at h1
    obtain ⟨η, hη⟩ := h1
    have hspan_sq : Ideal.span {1 - shanksRootInt a} = Ideal.span {η ^ 2} := by
      have h2k : 2 ^ (k - 1) * 2 = 2 ^ k := by rw [← pow_succ, Nat.sub_add_cancel hk]
      rw [← h𝔞_pow, ← h2k, pow_mul, hη, Ideal.span_singleton_pow]
    obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp hspan_sq.symm
    obtain ⟨ξ, hξ⟩ := neg_one_sub_shanksRoot_is_neg_theta_sq ha3 (by rw [← hu, mul_comm])
    obtain ⟨φ, hroot⟩ := exists_modElevenHom ha11
    have hφξ := congrArg φ hξ
    simp only [map_sub, map_one, map_mul, map_neg, map_pow] at hφξ
    rw [show (shanksRootUnit a : 𝓞 (ShanksField a)) = shanksRootInt a from rfl, hroot] at hφξ
    generalize φ ξ = z at hφξ; revert z; decide
  have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
  rw [hk_eq]
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact orderOf_eq_prime_pow (p := 2) (n := k - 1) hpow_half_ne (by rwa [← hk_eq])

end UchidaTheorem

end Papers.arxiv_2011_07409

