module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakub Kabat, Beata Strycharz-Szemberg,
   "Diminished Fermat-type arrangements and unexpected curves", arXiv:2003.02596v1,
   https://arxiv.org/abs/2003.02596v1, DOI: https://doi.org/10.5802/crmath.77. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.ProjectiveSpace.UnexpectedHypersurface.FatPoints
public import Papers.arxiv_2003_02596.Arrangements
public import Papers.arxiv_2003_02596.VanishingIdeals

import Mathlib.Tactic.FinCases

/-!
# Dual Linear Systems and Second-Order Vanishing for Diminished Fermat Arrangements

This file proves base-point-freeness, linear independence, BMSS dual linear-system decomposition,
second-order partial-derivative vanishing, fat-point membership, and unexpected triple-point
properties for the dual linear system `Λ_m` of degree `2 * m - 1` (and `Λ = Λ_3` of degree `5`)
associated to diminished Fermat-type arrangements in Kabat and Strycharz-Szemberg's paper
*Diminished Fermat-type arrangements and unexpected curves* (`arXiv:2003.02596v1`, 2020-03-05;
DOI `10.5802/crmath.77`, 2020-09-14).

## Main declarations

- `isBasePointFreeHomogeneous_dualGenPoly`, `linearIndependent_dualGenPoly`,
  `dualLinearSystem`, `finrank_dualLinearSystem`, `bmssDualPoly_mem_dualLinearSystem`.
- `eval_pderiv_pderiv_unexpectedCurvePoly_eq_zero`, `eval_pderiv_pderiv_bmssDualPoly_eq_zero`,
  `unexpectedCurvePoly_mem_fatPointIdeal`, `bmssDualPoly_mem_fatPointIdeal`.
- `admitsUnexpectedMember_dualLinearSystem`, `admitsUnexpectedMember_dualLinearSystem_three`,
  `dualLinearSystem_basePointFree`, `dualLinearSystem_three_basePointFree`,
  `idealZeroLocus_dualLinearSystem`, `idealZeroLocus_dualLinearSystem_three`.

## Source correspondence

- `bmssDualPoly_mem_fatPointIdeal`, `dualLinearSystem_three_basePointFree`,
  `idealZeroLocus_dualLinearSystem_three`, `admitsUnexpectedMember_dualLinearSystem_three`:
  Section 2.1 and Lemma 5.
- `bmssDualPoly_eq_sum_zGenPoly_mul_dualGenPoly`, `dualLinearSystem_basePointFree`,
  `idealZeroLocus_dualLinearSystem`, `admitsUnexpectedMember_dualLinearSystem`:
  Section 3.1 and Lemma 9.

## Formalization notes

- Section 3.1 and Lemma 9 (`Diminished_Fermat.tex:362-382`) omit the requirement `2 ≤ m`; for
  `m = 1`, `Λ₁` has base point `[1 : 1 : 1]`, `bmssDualPoly 1 w = 0`, and `dualLinearSystem 1`
  admits no triple-point member (`Papers.arxiv_2003_02596.Errata`).

All definitions and theorems are verified under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2003_02596

open MvPolynomial
open PaperLib
open scoped LinearAlgebra.Projectivization

attribute [local instance] MvPolynomial.gradedAlgebra

/-! ### 1. Base-point-freeness and linear independence of `dualGenPoly` and `zGenPoly` -/

/-- For every `m ≥ 2`, the six degree-`(2 * m - 1)` dual generators `u₁, ..., u₆` form a
base-point-free homogeneous family over `ℂ`. -/
theorem isBasePointFreeHomogeneous_dualGenPoly {m : ℕ} (hm : 2 ≤ m) :
    MvPolynomial.IsBasePointFreeHomogeneous (2 * m - 1) (dualGenPoly m) := by
  rw [MvPolynomial.isBasePointFreeHomogeneous_iff]
  refine ⟨dualGenPoly_isHomogeneous m, fun v hv h0 ↦ hv (funext fun i ↦ ?_)⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hk : ∀ j : Fin 6, eval v (dualGenPoly (k + 2) j) = 0 := congrFun h0
  have hc1 : ((2 * (k + 2) - 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hc2 : ((2 * k + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h5 := hk 5
  have h2 := hk 2
  have h1 := hk 1
  have h0' := hk 0
  rw [dualGenPoly_apply, dualGenPolyR_def] at h5 h2 h1 h0'
  dsimp at h5 h2 h1 h0'
  simp only [map_mul, map_sub, map_pow, eval_C, eval_X] at h5 h2 h1 h0'
  have h5' : v 0 ^ (k + 1) = 0 ∨ v 2 ^ (k + 2) - v 1 ^ (k + 2) = 0 := by
    rcases mul_eq_zero.mp h5 with h5a | h5b
    · exact Or.inl ((mul_eq_zero.mp h5a).resolve_left hc1)
    · exact Or.inr h5b
  have hv012 : v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0 := by
    rcases h5' with hv0p | h21
    · have hv0 : v 0 = 0 := eq_zero_of_pow_eq_zero hv0p
      rw [hv0, zero_pow (by omega), mul_zero, sub_zero] at h2
      have hv2 : v 2 = 0 := eq_zero_of_pow_eq_zero (show v 2 ^ (k + 1 + (k + 2)) = 0 by
        rw [pow_add]; simpa [Nat.add_sub_cancel] using h2)
      rw [hv2, zero_pow (by omega), mul_zero, sub_zero] at h1
      have hv1 : v 1 = 0 := eq_zero_of_pow_eq_zero (show v 1 ^ (k + 1 + (k + 2)) = 0 by
        rw [pow_add]; simpa [Nat.add_sub_cancel] using h1)
      exact ⟨hv0, hv1, hv2⟩
    · have h21' : v 2 ^ (k + 2) = v 1 ^ (k + 2) := sub_eq_zero.mp h21
      rw [h21'] at h1
      have hcoef : (1 : ℂ) - ((2 * (k + 2) - 1 : ℕ) : ℂ) = -(((2 * k + 2 : ℕ) : ℂ)) := by
        rw [show 2 * (k + 2) - 1 = (2 * k + 2) + 1 by omega]; push_cast; ring
      have h1' : -(((2 * k + 2 : ℕ) : ℂ)) * v 1 ^ (k + 1 + (k + 2)) = 0 := by
        calc -(((2 * k + 2 : ℕ) : ℂ)) * v 1 ^ (k + 1 + (k + 2))
            = v 1 ^ (k + 1) * ((1 - ((2 * (k + 2) - 1 : ℕ) : ℂ)) * v 1 ^ (k + 2)) := by
                rw [hcoef, pow_add]; ring
          _ = v 1 ^ (k + 1) * (v 1 ^ (k + 2) - ((2 * (k + 2) - 1 : ℕ) : ℂ) * v 1 ^ (k + 2)) := by
                ring
          _ = 0 := by simpa [Nat.add_sub_cancel] using h1
      have hv1 : v 1 = 0 := eq_zero_of_pow_eq_zero
        ((mul_eq_zero.mp h1').resolve_left (neg_ne_zero.mpr hc2))
      have hv2 : v 2 = 0 := eq_zero_of_pow_eq_zero (by rw [h21', hv1, zero_pow (by omega)])
      rw [hv2, zero_pow (by omega), mul_zero, zero_sub, mul_neg, neg_eq_zero] at h0'
      have hv0 : v 0 = 0 := eq_zero_of_pow_eq_zero (show v 0 ^ (k + 1 + (k + 2)) = 0 by
        rw [pow_add]; simpa [Nat.add_sub_cancel] using h0')
      exact ⟨hv0, hv1, hv2⟩
  fin_cases i
  · exact hv012.1
  · exact hv012.2.1
  · exact hv012.2.2

/-- In the degree-`5` case (`m = 3`), the six dual generators `u₁, ..., u₆` are base-point-free
homogeneous of degree `5`. -/
theorem isBasePointFreeHomogeneous_dualGenPoly_three :
    MvPolynomial.IsBasePointFreeHomogeneous 5 (dualGenPoly 3) := by
  simpa using isBasePointFreeHomogeneous_dualGenPoly (by decide : 2 ≤ 3)

/-- For every `m ≥ 2`, the common projective zero locus of the six dual generators `u₁, ..., u₆`
is empty. -/
theorem idealZeroLocus_dualGenPoly {m : ℕ} (hm : 2 ≤ m) :
    Projectivization.idealZeroLocus (Ideal.span (Set.range (dualGenPoly m))) = ∅ := by
  ext P
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hP
  have hI : (Ideal.span (Set.range (dualGenPoly m))).IsHomogeneous
      (MvPolynomial.homogeneousSubmodule (Fin 3) ℂ) :=
    MvPolynomial.isHomogeneous_span_range_of_isHomogeneous (dualGenPoly_isHomogeneous m)
  rw [Projectivization.mem_idealZeroLocus_iff_eval_rep hI] at hP
  exact (isBasePointFreeHomogeneous_dualGenPoly hm).eval_ne_zero P.rep_ne_zero
    (funext fun k ↦ hP (dualGenPoly m k) (Ideal.subset_span ⟨k, rfl⟩))

private noncomputable def mon3 (a b c : ℕ) : MvPolynomial (Fin 3) ℂ :=
  X 0 ^ a * X 1 ^ b * X 2 ^ c

private noncomputable def exp3 (a b c : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![a, b, c]

private lemma mon3_eq_monomial (a b c : ℕ) : mon3 a b c = monomial (exp3 a b c) (1 : ℂ) := by
  have hsum : Finsupp.single (0 : Fin 3) a + Finsupp.single 1 b + Finsupp.single 2 c =
      exp3 a b c := by
    ext i; fin_cases i <;> simp [exp3]
  rw [mon3, X_pow_eq_monomial, X_pow_eq_monomial, X_pow_eq_monomial,
    monomial_mul_monomial, monomial_mul_monomial, mul_one, mul_one, hsum]

private lemma coeff_exp3_C_mul_mon3 (r : ℂ) (a' b' c' a b c : ℕ) :
    (C r * mon3 a b c).coeff (exp3 a' b' c') =
      if a = a' ∧ b = b' ∧ c = c' then r else 0 := by
  rw [mon3_eq_monomial, C_mul_monomial, mul_one, coeff_monomial]
  have heq : exp3 a b c = exp3 a' b' c' ↔ a = a' ∧ b = b' ∧ c = c' := by
    refine ⟨fun h ↦ ⟨?_, ?_, ?_⟩, fun ⟨ha, hb, hc⟩ ↦ by subst ha hb hc; rfl⟩
    · simpa [exp3] using congrArg (fun f : Fin 3 →₀ ℕ ↦ f 0) h
    · simpa [exp3] using congrArg (fun f : Fin 3 →₀ ℕ ↦ f 1) h
    · simpa [exp3] using congrArg (fun f : Fin 3 →₀ ℕ ↦ f 2) h
  simp [heq]

private lemma coeff_exp3_mon3 (a' b' c' a b c : ℕ) :
    (mon3 a b c).coeff (exp3 a' b' c') =
      if a = a' ∧ b = b' ∧ c = c' then 1 else 0 := by
  simpa using coeff_exp3_C_mul_mon3 1 a' b' c' a b c

/-- For every `m ≥ 2`, the six dual generators `dualGenPoly m` are `ℂ`-linearly independent. -/
theorem linearIndependent_dualGenPoly {m : ℕ} (hm : 2 ≤ m) :
    LinearIndependent ℂ (dualGenPoly m) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  let c23 : ℂ := ((2 * k + 3 : ℕ) : ℂ)
  have hc23 : c23 ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h23 : 2 * (k + 2) - 1 = 2 * k + 3 := by omega
  have hd0 : dualGenPoly (k + 2) 0 = C c23 * mon3 (k + 1) 0 (k + 2) - mon3 (2 * k + 3) 0 0 := by
    rw [dualGenPoly_apply, dualGenPolyR_def]; dsimp [mon3, c23]; rw [h23]
    rw [show 2 * k + 3 = (k + 1) + (k + 2) by omega, pow_add]; ring
  have hd1 : dualGenPoly (k + 2) 1 = mon3 0 (2 * k + 3) 0 - C c23 * mon3 0 (k + 1) (k + 2) := by
    rw [dualGenPoly_apply, dualGenPolyR_def]; dsimp [mon3, c23]; rw [h23]
    rw [show 2 * k + 3 = (k + 1) + (k + 2) by omega, pow_add]; ring
  have hd2 : dualGenPoly (k + 2) 2 = mon3 0 0 (2 * k + 3) - C c23 * mon3 (k + 2) 0 (k + 1) := by
    rw [dualGenPoly_apply, dualGenPolyR_def]; dsimp [mon3, c23]; rw [h23]
    rw [show 2 * k + 3 = (k + 1) + (k + 2) by omega, pow_add]; ring
  have hd3 : dualGenPoly (k + 2) 3 = C c23 * mon3 0 (k + 2) (k + 1) - mon3 0 0 (2 * k + 3) := by
    rw [dualGenPoly_apply, dualGenPolyR_def]; dsimp [mon3, c23]; rw [h23]
    rw [show 2 * k + 3 = (k + 1) + (k + 2) by omega, pow_add]; ring
  have hd4 : dualGenPoly (k + 2) 4 =
      C c23 * mon3 (k + 2) (k + 1) 0 - C c23 * mon3 0 (k + 1) (k + 2) := by
    rw [dualGenPoly_apply, dualGenPolyR_def]; dsimp [mon3, c23]; rw [h23]; ring
  have hd5 : dualGenPoly (k + 2) 5 =
      C c23 * mon3 (k + 1) 0 (k + 2) - C c23 * mon3 (k + 1) (k + 2) 0 := by
    rw [dualGenPoly_apply, dualGenPolyR_def]; dsimp [mon3, c23]; rw [h23]; ring
  let probe : Fin 6 → Fin 3 →₀ ℕ := fun
    | 0 => exp3 (2 * k + 3) 0 0
    | 1 => exp3 0 (2 * k + 3) 0
    | 2 => exp3 (k + 2) 0 (k + 1)
    | 3 => exp3 0 (k + 2) (k + 1)
    | 4 => exp3 (k + 2) (k + 1) 0
    | 5 => exp3 (k + 1) (k + 2) 0
  have h0k1 : (0 : ℕ) ≠ k + 1 := by omega
  have h0k2 : (0 : ℕ) ≠ k + 2 := by omega
  have h023 : (0 : ℕ) ≠ 2 * k + 3 := by omega
  have hk12 : k + 1 ≠ k + 2 := by omega
  have hk123 : k + 1 ≠ 2 * k + 3 := by omega
  have hk223 : k + 2 ≠ 2 * k + 3 := by omega
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have hck := congrArg (fun p : MvPolynomial (Fin 3) ℂ ↦ p.coeff (probe j)) hc
  rw [coeff_sum, Fin.sum_univ_six] at hck
  simp only [coeff_smul, smul_eq_mul,
    show (0 : MvPolynomial (Fin 3) ℂ).coeff (probe j) = 0 from rfl] at hck
  fin_cases j <;>
  · dsimp at hck ⊢
    simp only [probe, hd0, hd1, hd2, hd3, hd4, hd5, coeff_exp3_C_mul_mon3, coeff_exp3_mon3,
      AddMonoidAlgebra.coeff_sub, Finsupp.coe_sub, Pi.sub_apply,
      h0k1, h0k1.symm, h0k2, h0k2.symm, h023, h023.symm,
      hk12, hk12.symm, hk123, hk123.symm, hk223, hk223.symm,
      and_true, and_false, ↓reduceIte, sub_zero, zero_sub, mul_zero, mul_one, mul_neg,
      add_zero, zero_add] at hck
    first
    | exact neg_eq_zero.mp hck
    | exact hck
    | exact (mul_eq_zero.mp hck).resolve_right hc23
    | exact (mul_eq_zero.mp (neg_eq_zero.mp hck)).resolve_right hc23

/-! ### 2. BMSS dual linear-system expansion, nonvanishing, and Hessian vanishing -/

/-- Over any commutative ring `R` and `1 ≤ m`, `bmssDualPolyR R m w` equals the linear
combination `∑ k, zGenPolyR R m k w * dualGenPolyR R m k`. -/
theorem bmssDualPolyR_eq_sum_zGenPolyR_mul_dualGenPolyR {R : Type*} [CommRing R]
    {m : ℕ} (hm : 1 ≤ m) (w : Fin 3 → R) :
    bmssDualPolyR R m w =
      ∑ k : Fin 6, MvPolynomial.C (MvPolynomial.eval w (zGenPolyR R m k)) * dualGenPolyR R m k := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [bmssDualPolyR_def, Fin.sum_univ_six]
  simp only [zGenPolyR_def, dualGenPolyR_def, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  have hm1 : (k + 1) - 1 = k := by omega
  have h2m1 : 2 * (k + 1) - 1 = k + (k + 1) := by omega
  have h2m : 2 * (k + 1) = (k + 1) + (k + 1) := by omega
  rw [hm1, h2m1, h2m]
  simp only [map_add, map_sub, map_mul, map_pow, eval_X]
  simp only [pow_add]
  ring

/-- Over `ℂ` and `1 ≤ m`, `bmssDualPoly m w` equals
`∑ k, C (eval w (zGenPoly m k)) * dualGenPoly m k`. -/
theorem bmssDualPoly_eq_sum_zGenPoly_mul_dualGenPoly {m : ℕ} (hm : 1 ≤ m) (w : Fin 3 → ℂ) :
    bmssDualPoly m w =
      ∑ k : Fin 6, MvPolynomial.C (MvPolynomial.eval w (zGenPoly m k)) * dualGenPoly m k := by
  rw [bmssDualPoly_def, bmssDualPolyR_eq_sum_zGenPolyR_mul_dualGenPolyR hm w]
  simp only [zGenPoly_apply, dualGenPoly_apply]

/-- For every `m ≥ 2` and every `P : ℙ²(ℂ)`, the unexpected curve polynomial
`unexpectedCurvePoly m P.rep` is nonzero. -/
theorem unexpectedCurvePoly_ne_zero {m : ℕ} (hm : 2 ≤ m) (P : ℙ ℂ (Fin 3 → ℂ)) :
    unexpectedCurvePoly m P.rep ≠ 0 := by
  intro h0
  rw [unexpectedCurvePoly_def] at h0
  have hcoeff := Fintype.linearIndependent_iff.mp (linearIndependent_zGenPoly hm)
    (fun k ↦ eval P.rep (dualGenPoly m k)) (by simpa [smul_eq_C_mul] using h0)
  exact (isBasePointFreeHomogeneous_dualGenPoly hm).eval_ne_zero P.rep_ne_zero (funext hcoeff)

/-- For `m ≥ 1`, a point `Q : ℙ²(ℂ)` lies in `diminishedPoints m` if and only if all six
generators `zGenPoly m k` vanish at `Q.rep`. -/
theorem forall_eval_zGenPoly_eq_zero_iff {m : ℕ} (hm : 1 ≤ m) (Q : ℙ ℂ (Fin 3 → ℂ)) :
    (∀ k : Fin 6, MvPolynomial.eval Q.rep (zGenPoly m k) = 0) ↔ Q ∈ diminishedPoints m := by
  have hm0 : m ≠ 0 := by omega
  have h2m0 : 2 * m ≠ 0 := by omega
  rw [mem_diminishedPoints_iff, mem_diminishedGrid_iff, mem_fermatGrid_iff, mem_fermatGrid_iff,
    mem_coordPoints_iff]
  constructor
  · intro hk
    have h0 := hk 0
    have h1 := hk 1
    have h5 := hk 5
    rw [zGenPoly_apply, zGenPolyR_def] at h0 h1 h5
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h5
    simp only [map_mul, map_add, map_sub, map_pow, eval_X] at h0 h1 h5
    have hmk : ∀ {v : Fin 3 → ℂ} (hv : v ≠ 0) (i j l : Fin 3),
        v i = 1 → v j = 0 → v l = 0 → Q.rep i ≠ 0 → Q.rep j = 0 → Q.rep l = 0 →
        (∀ t : Fin 3, t = i ∨ t = j ∨ t = l) → Q = Projectivization.mk ℂ v hv := by
      intro v hv i j l hvi hvj hvl hqi hqj hql hfin
      rw [← Q.mk_rep, Projectivization.mk_eq_mk_iff]
      refine ⟨Units.mk0 (Q.rep i) hqi, funext fun t ↦ ?_⟩
      rcases hfin t with rfl | rfl | rfl <;> simp [Units.smul_def, hvi, hvj, hvl, hqj, hql]
    by_cases hx : Q.rep 0 = 0
    · rw [hx, zero_pow h2m0, zero_sub, mul_neg, neg_eq_zero, mul_eq_zero] at h1
      rcases h1 with hy | hzpow
      · have hz : Q.rep 2 ≠ 0 := fun hz ↦ Q.rep_ne_zero (funext fun i ↦ by
          fin_cases i <;> assumption)
        exact Or.inr (Or.inr (Or.inr (by
          rw [X3_def (fun h ↦ one_ne_zero (congrFun h 2))]
          exact hmk _ 2 0 1 rfl rfl rfl hz hx hy fun t ↦ by fin_cases t <;> tauto)))
      · have hz : Q.rep 2 = 0 := eq_zero_of_pow_eq_zero hzpow
        have hy : Q.rep 1 ≠ 0 := fun hy ↦ Q.rep_ne_zero (funext fun i ↦ by
          fin_cases i <;> assumption)
        exact Or.inr (Or.inr (Or.inl (by
          rw [X2_def (fun h ↦ one_ne_zero (congrFun h 1))]
          exact hmk _ 1 0 2 rfl rfl rfl hy hx hz fun t ↦ by fin_cases t <;> tauto)))
    · by_cases hy : Q.rep 1 = 0
      · rw [hy, zero_pow h2m0, zero_sub, mul_neg, neg_eq_zero, mul_eq_zero] at h0
        rcases h0 with hx0 | hzpow
        · exact absurd hx0 hx
        · have hz : Q.rep 2 = 0 := eq_zero_of_pow_eq_zero hzpow
          exact Or.inr (Or.inl (by
            rw [X1_def (fun h ↦ one_ne_zero (congrFun h 0))]
            exact hmk _ 0 1 2 rfl rfl rfl hx hy hz fun t ↦ by fin_cases t <;> tauto))
      · by_cases hz : Q.rep 2 = 0
        · rw [hz, zero_pow hm0, add_zero, add_zero] at h5
          rcases mul_eq_zero.mp h5 with h5a | h5b
          · rcases mul_eq_zero.mp h5a with hx0 | hxm
            · exact absurd hx0 hx
            · exact absurd (eq_zero_of_pow_eq_zero hxm) hx
          · exact absurd (eq_zero_of_pow_eq_zero h5b) hy
        · have h2m01 : Q.rep 0 ^ (2 * m) = Q.rep 1 ^ (2 * m) := by
            have hyz := sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hx)
            have hxz := sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hy)
            exact hxz.trans hyz.symm
          have h2m02 : Q.rep 0 ^ (2 * m) = Q.rep 2 ^ (2 * m) :=
            sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hy)
          have hnotm : ¬ (Q.rep 0 ^ m = Q.rep 1 ^ m ∧ Q.rep 0 ^ m = Q.rep 2 ^ m) := by
            intro ⟨hm01, hm02⟩
            rw [mul_assoc] at h5
            have hsum0 : (Q.rep 0 ^ m + Q.rep 2 ^ m) * (Q.rep 1 ^ m + Q.rep 2 ^ m) = 0 :=
              (mul_eq_zero.mp h5).resolve_left hx
            rcases mul_eq_zero.mp hsum0 with h02 | h12
            · have hz2 : 2 * Q.rep 2 ^ m = 0 := by linear_combination h02 - hm02
              exact hz (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hz2).resolve_left (by norm_num)))
            · have hz2 : 2 * Q.rep 2 ^ m = 0 := by linear_combination h12 - (hm01.symm.trans hm02)
              exact hz (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hz2).resolve_left (by norm_num)))
          exact Or.inl ⟨⟨h2m01, h2m02⟩, hnotm⟩
  · rintro (⟨⟨h2m01, h2m02⟩, hnotm⟩ | hX) k
    · have h2m12 : Q.rep 1 ^ (2 * m) = Q.rep 2 ^ (2 * m) := h2m01.symm.trans h2m02
      have hfact : ∀ a b : ℂ, a ^ (2 * m) = b ^ (2 * m) → a ^ m = b ^ m ∨ a ^ m + b ^ m = 0 :=
        fun a b h ↦ by
          have hsq : (a ^ m - b ^ m) * (a ^ m + b ^ m) = 0 := by
            calc (a ^ m - b ^ m) * (a ^ m + b ^ m) = (a ^ m) ^ 2 - (b ^ m) ^ 2 := by ring
              _ = a ^ (2 * m) - b ^ (2 * m) := by rw [← pow_mul, ← pow_mul, mul_comm m 2]
              _ = 0 := sub_eq_zero.mpr h
          exact (mul_eq_zero.mp hsq).imp sub_eq_zero.mp id
      have hs01 : Q.rep 0 ^ m = Q.rep 1 ^ m ∨ Q.rep 0 ^ m + Q.rep 1 ^ m = 0 := hfact _ _ h2m01
      have hs02 : Q.rep 0 ^ m = Q.rep 2 ^ m ∨ Q.rep 0 ^ m + Q.rep 2 ^ m = 0 := hfact _ _ h2m02
      have hs12 : Q.rep 1 ^ m = Q.rep 2 ^ m ∨ Q.rep 1 ^ m + Q.rep 2 ^ m = 0 := hfact _ _ h2m12
      rw [zGenPoly_apply, zGenPolyR_def]
      fin_cases k <;>
        dsimp <;>
        simp only [map_mul, map_add, map_sub, map_pow, eval_X]
      · rw [h2m12, sub_self, mul_zero]
      · rw [h2m02, sub_self, mul_zero]
      · rcases hs01 with h01 | h01
        · have h02 : Q.rep 0 ^ m + Q.rep 2 ^ m = 0 :=
            hs02.resolve_left fun h ↦ hnotm ⟨h01, h⟩
          have h12 : Q.rep 1 ^ m + Q.rep 2 ^ m = 0 := by linear_combination h02 - h01
          rw [h12, mul_zero]
        · rw [h01, mul_zero, zero_mul]
      · rcases hs01 with h01 | h01
        · have h02 : Q.rep 0 ^ m + Q.rep 2 ^ m = 0 :=
            hs02.resolve_left fun h ↦ hnotm ⟨h01, h⟩
          rw [h02, mul_zero]
        · rw [h01, mul_zero, zero_mul]
      · rcases hs02 with h02 | h02
        · have h12 : Q.rep 1 ^ m + Q.rep 2 ^ m = 0 :=
            hs12.resolve_left fun h ↦ hnotm ⟨h02.trans h.symm, h02⟩
          rw [h12, mul_zero]
        · rw [h02, mul_zero, zero_mul]
      · rcases hs02 with h02 | h02
        · have h12 : Q.rep 1 ^ m + Q.rep 2 ^ m = 0 :=
            hs12.resolve_left fun h ↦ hnotm ⟨h02.trans h.symm, h02⟩
          rw [h12, mul_zero]
        · rw [h02, mul_zero, zero_mul]
    · have hzero : ∀ {v : Fin 3 → ℂ} (hv : v ≠ 0) (i j l : Fin 3),
          v i = 1 → v j = 0 → v l = 0 → Q = Projectivization.mk ℂ v hv →
          Q.rep j = 0 ∧ Q.rep l = 0 := fun {v} hv i j l _ hvj hvl hQ ↦ by
        rw [hQ]
        obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v hv
        exact ⟨by simpa [hvj] using (congrFun hc j).symm,
          by simpa [hvl] using (congrFun hc l).symm⟩
      rcases hX with rfl | rfl | rfl
      · obtain ⟨h1, h2⟩ := hzero (fun h ↦ one_ne_zero (congrFun h 0)) 0 1 2 rfl rfl rfl (X1_def _)
        rw [zGenPoly_apply, zGenPolyR_def]
        fin_cases k <;> simp [h1, h2, hm0, h2m0]
      · obtain ⟨h0, h2⟩ := hzero (fun h ↦ one_ne_zero (congrFun h 1)) 1 0 2 rfl rfl rfl (X2_def _)
        rw [zGenPoly_apply, zGenPolyR_def]
        fin_cases k <;> simp [h0, h2, hm0, h2m0]
      · obtain ⟨h0, h1⟩ := hzero (fun h ↦ one_ne_zero (congrFun h 2)) 2 0 1 rfl rfl rfl (X3_def _)
        rw [zGenPoly_apply, zGenPolyR_def]
        fin_cases k <;> simp [h0, h1, hm0, h2m0]

/-- For `m ≥ 2`, `bmssDualPoly m Q.rep = 0` if and only if `Q ∈ diminishedPoints m`. -/
theorem bmssDualPoly_eq_zero_iff_mem_diminishedPoints {m : ℕ} (hm : 2 ≤ m)
    (Q : ℙ ℂ (Fin 3 → ℂ)) :
    bmssDualPoly m Q.rep = 0 ↔ Q ∈ diminishedPoints m := by
  rw [bmssDualPoly_eq_sum_zGenPoly_mul_dualGenPoly (by omega) Q.rep,
    ← forall_eval_zGenPoly_eq_zero_iff (by omega) Q]
  refine ⟨fun h ↦ Fintype.linearIndependent_iff.mp (linearIndependent_dualGenPoly hm)
      (fun k ↦ eval Q.rep (zGenPoly m k)) (by simpa [smul_eq_C_mul] using h),
    fun h ↦ Finset.sum_eq_zero fun k _ ↦ by rw [h k, map_zero, zero_mul]⟩

/-- For `m ≥ 2` and `Q ∉ diminishedPoints m`, `bmssDualPoly m Q.rep ≠ 0`. -/
theorem bmssDualPoly_ne_zero_of_notMem_diminishedPoints {m : ℕ} (hm : 2 ≤ m)
    {Q : ℙ ℂ (Fin 3 → ℂ)} (hQ : Q ∉ diminishedPoints m) :
    bmssDualPoly m Q.rep ≠ 0 :=
  (bmssDualPoly_eq_zero_iff_mem_diminishedPoints hm Q).not.mpr hQ

private lemma pderiv_X_pow {R : Type*} [CommRing R] (i a : Fin 3) (n : ℕ) :
    pderiv i ((X a : MvPolynomial (Fin 3) R) ^ n) =
      if i = a then C (n : R) * X a ^ (n - 1) else 0 := by
  rw [pderiv_pow, pderiv_X, Pi.single_apply]
  by_cases h : i = a
  · subst h; simp [mul_comm]
  · simp [h, Ne.symm h]

private lemma pderiv_C_mul_X_pow {R : Type*} [CommRing R] (c : R) (i a : Fin 3) (n : ℕ) :
    pderiv i (C c * (X a : MvPolynomial (Fin 3) R) ^ n) =
      if i = a then C (c * n) * X a ^ (n - 1) else 0 := by
  rw [pderiv_C_mul, pderiv_X_pow]
  split_ifs
  · rw [map_mul, mul_assoc]
  · rw [mul_zero]

private lemma pderiv_C_mul_X_pow_mul_X_pow {R : Type*} [CommRing R] (c : R) (i a b : Fin 3)
    (p q : ℕ) :
    pderiv i (C c * (X a : MvPolynomial (Fin 3) R) ^ p * X b ^ q) =
      (if i = a then C (c * p) * X a ^ (p - 1) * X b ^ q else 0) +
        (if i = b then C (c * q) * X a ^ p * X b ^ (q - 1) else 0) := by
  rw [pderiv_mul, pderiv_C_mul_X_pow, pderiv_X_pow]
  congr 1
  · split_ifs <;> simp
  · split_ifs
    · rw [← mul_assoc, mul_comm (C c * X a ^ p) (C (q : R)), ← mul_assoc,
        mul_comm (C (q : R)) (C c), ← map_mul, mul_assoc]
    · simp

private lemma pderiv_pderiv_C_mul_X_pow_eval {R : Type*} [CommRing R] (w : Fin 3 → R) (c : R)
    (i j a : Fin 3) (p : ℕ) :
    eval w (pderiv i (pderiv j (C c * (X a : MvPolynomial (Fin 3) R) ^ p))) =
      if j = a ∧ i = a then c * (p : R) * ((p - 1 : ℕ) : R) * w a ^ (p - 2) else 0 := by
  rw [pderiv_C_mul_X_pow]
  by_cases hj : j = a
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h hj).elim), pderiv_C_mul_X_pow]
    by_cases hi : i = a
    · simp [hj, hi, Nat.sub_sub, mul_assoc]
    · simp [hj, hi]
  · simp [hj]

private lemma pderiv_pderiv_C_mul_X_pow_mul_X_pow_eval {R : Type*} [CommRing R] (w : Fin 3 → R)
    (c : R) (i j a b : Fin 3) (p q : ℕ) :
    eval w (pderiv i (pderiv j (C c * (X a : MvPolynomial (Fin 3) R) ^ p * X b ^ q))) =
      (if j = a ∧ i = a then c * p * ((p - 1 : ℕ) : R) * w a ^ (p - 2) * w b ^ q else 0) +
      (if j = a ∧ i = b then c * p * q * w a ^ (p - 1) * w b ^ (q - 1) else 0) +
      (if j = b ∧ i = a then c * q * p * w a ^ (p - 1) * w b ^ (q - 1) else 0) +
      (if j = b ∧ i = b then c * q * ((q - 1 : ℕ) : R) * w a ^ p * w b ^ (q - 2) else 0) := by
  rw [pderiv_C_mul_X_pow_mul_X_pow, map_add, eval_add]
  have h1 : eval w (pderiv i (if j = a then C (c * p) * X a ^ (p - 1) * X b ^ q else 0)) =
      (if j = a ∧ i = a then c * p * ((p - 1 : ℕ) : R) * w a ^ (p - 2) * w b ^ q else 0) +
      (if j = a ∧ i = b then c * p * q * w a ^ (p - 1) * w b ^ (q - 1) else 0) := by
    by_cases hj : j = a
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h hj).elim), pderiv_C_mul_X_pow_mul_X_pow, map_add]
      by_cases hi1 : i = a <;> by_cases hi2 : i = b
      · subst hi1; subst hi2; simp [hj, Nat.sub_sub, mul_assoc]
      · subst hi1; simp [hj, hi2, Nat.sub_sub, mul_assoc]
      · subst hi2; simp [hj, hi1, mul_assoc]
      · simp [hj, hi1, hi2]
    · simp [hj]
  have h2 : eval w (pderiv i (if j = b then C (c * q) * X a ^ p * X b ^ (q - 1) else 0)) =
      (if j = b ∧ i = a then c * q * p * w a ^ (p - 1) * w b ^ (q - 1) else 0) +
      (if j = b ∧ i = b then c * q * ((q - 1 : ℕ) : R) * w a ^ p * w b ^ (q - 2) else 0) := by
    by_cases hj : j = b
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h hj).elim), pderiv_C_mul_X_pow_mul_X_pow, map_add]
      by_cases hi1 : i = a <;> by_cases hi2 : i = b
      · subst hi1; subst hi2; simp [hj, Nat.sub_sub, mul_assoc]
      · subst hi1; simp [hj, hi2, mul_assoc]
      · subst hi2; simp [hj, hi1, Nat.sub_sub, mul_assoc]
      · simp [hj, hi1, hi2]
    · simp [hj]
  rw [h1, h2]
  ring

private lemma pderiv_X012 {R : Type*} [CommRing R] (i : Fin 3) (a b c : ℕ) :
    pderiv i ((X 0 : MvPolynomial (Fin 3) R) ^ a * X 1 ^ b * X 2 ^ c) =
      ![C (a : R) * (X 0 ^ (a - 1) * X 1 ^ b * X 2 ^ c),
        C (b : R) * (X 0 ^ a * X 1 ^ (b - 1) * X 2 ^ c),
        C (c : R) * (X 0 ^ a * X 1 ^ b * X 2 ^ (c - 1))] i := by
  rw [pderiv_mul, pderiv_mul, pderiv_X_pow, pderiv_X_pow, pderiv_X_pow]
  fin_cases i <;> simp <;> ring

private lemma pderiv_pderiv_X012_eval {R : Type*} [CommRing R] (w : Fin 3 → R)
    (i j : Fin 3) (a b c : ℕ) :
    eval w (pderiv i (pderiv j ((X 0 : MvPolynomial (Fin 3) R) ^ a * X 1 ^ b * X 2 ^ c))) =
      match j, i with
      | 0, 0 => a * (a - 1 : ℕ) * w 0 ^ (a - 2) * w 1 ^ b * w 2 ^ c
      | 0, 1 => a * b * w 0 ^ (a - 1) * w 1 ^ (b - 1) * w 2 ^ c
      | 0, 2 => a * c * w 0 ^ (a - 1) * w 1 ^ b * w 2 ^ (c - 1)
      | 1, 0 => b * a * w 0 ^ (a - 1) * w 1 ^ (b - 1) * w 2 ^ c
      | 1, 1 => b * (b - 1 : ℕ) * w 0 ^ a * w 1 ^ (b - 2) * w 2 ^ c
      | 1, 2 => b * c * w 0 ^ a * w 1 ^ (b - 1) * w 2 ^ (c - 1)
      | 2, 0 => c * a * w 0 ^ (a - 1) * w 1 ^ b * w 2 ^ (c - 1)
      | 2, 1 => c * b * w 0 ^ a * w 1 ^ (b - 1) * w 2 ^ (c - 1)
      | 2, 2 => c * (c - 1 : ℕ) * w 0 ^ a * w 1 ^ b * w 2 ^ (c - 2) := by
  fin_cases j <;> rw [pderiv_X012] <;> dsimp <;> rw [pderiv_C_mul, pderiv_X012] <;>
    fin_cases i <;> simp [Nat.sub_sub] <;> ring

/-- For every `m ≥ 2` and every `v : Fin 3 → ℂ`, all second-order partial derivatives of
`unexpectedCurvePoly m v` vanish at `v`. -/
theorem eval_pderiv_pderiv_unexpectedCurvePoly_eq_zero {m : ℕ} (hm : 2 ≤ m)
    (v : Fin 3 → ℂ) (i j : Fin 3) :
    MvPolynomial.eval v
        (MvPolynomial.pderiv i (MvPolynomial.pderiv j (unexpectedCurvePoly m v))) = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hz0 : zGenPoly (k + 2) 0 =
      (X 0 : MvPolynomial (Fin 3) ℂ) ^ 1 * X 1 ^ (2 * k + 4) * X 2 ^ 0 -
      (X 0 : MvPolynomial (Fin 3) ℂ) ^ 1 * X 1 ^ 0 * X 2 ^ (2 * k + 4) := by
    rw [zGenPoly_apply, zGenPolyR_def]; dsimp
    rw [show 2 * (k + 2) = 2 * k + 4 by omega]; simp [mul_sub]
  have hz1 : zGenPoly (k + 2) 1 =
      (X 0 : MvPolynomial (Fin 3) ℂ) ^ (2 * k + 4) * X 1 ^ 1 * X 2 ^ 0 -
      (X 0 : MvPolynomial (Fin 3) ℂ) ^ 0 * X 1 ^ 1 * X 2 ^ (2 * k + 4) := by
    rw [zGenPoly_apply, zGenPolyR_def]; dsimp
    rw [show 2 * (k + 2) = 2 * k + 4 by omega]; simp [mul_sub, mul_comm]
  have hz2 : zGenPoly (k + 2) 2 =
      (X 0 : MvPolynomial (Fin 3) ℂ) ^ (k + 2) * X 1 ^ (k + 2) * X 2 ^ 1 +
      (X 0 : MvPolynomial (Fin 3) ℂ) ^ (k + 2) * X 1 ^ 0 * X 2 ^ (k + 3) +
      (X 0 : MvPolynomial (Fin 3) ℂ) ^ 0 * X 1 ^ (2 * k + 4) * X 2 ^ 1 +
      (X 0 : MvPolynomial (Fin 3) ℂ) ^ 0 * X 1 ^ (k + 2) * X 2 ^ (k + 3) := by
    rw [zGenPoly_apply, zGenPolyR_def]; dsimp
    rw [show 2 * k + 4 = (k + 2) + (k + 2) by omega, show k + 3 = (k + 2) + 1 by omega,
      pow_add, pow_add]
    simp only [pow_zero, pow_one, one_mul]; ring
  have hz3 : zGenPoly (k + 2) 3 =
      (X 0 : MvPolynomial (Fin 3) ℂ) ^ (2 * k + 4) * X 1 ^ 0 * X 2 ^ 1 +
      (X 0 : MvPolynomial (Fin 3) ℂ) ^ (k + 2) * X 1 ^ 0 * X 2 ^ (k + 3) +
      (X 0 : MvPolynomial (Fin 3) ℂ) ^ (k + 2) * X 1 ^ (k + 2) * X 2 ^ 1 +
      (X 0 : MvPolynomial (Fin 3) ℂ) ^ 0 * X 1 ^ (k + 2) * X 2 ^ (k + 3) := by
    rw [zGenPoly_apply, zGenPolyR_def]; dsimp
    rw [show 2 * k + 4 = (k + 2) + (k + 2) by omega, show k + 3 = (k + 2) + 1 by omega,
      pow_add, pow_add]
    simp only [pow_zero, pow_one, one_mul]; ring
  have hz4 : zGenPoly (k + 2) 4 =
      (X 0 : MvPolynomial (Fin 3) ℂ) ^ (k + 2) * X 1 ^ (k + 3) * X 2 ^ 0 +
      (X 0 : MvPolynomial (Fin 3) ℂ) ^ (k + 2) * X 1 ^ 1 * X 2 ^ (k + 2) +
      (X 0 : MvPolynomial (Fin 3) ℂ) ^ 0 * X 1 ^ (k + 3) * X 2 ^ (k + 2) +
      (X 0 : MvPolynomial (Fin 3) ℂ) ^ 0 * X 1 ^ 1 * X 2 ^ (2 * k + 4) := by
    rw [zGenPoly_apply, zGenPolyR_def]; dsimp
    rw [show 2 * k + 4 = (k + 2) + (k + 2) by omega, show k + 3 = (k + 2) + 1 by omega,
      pow_add, pow_add]
    simp only [pow_zero, pow_one, one_mul, mul_one]; ring
  have hz5 : zGenPoly (k + 2) 5 =
      (X 0 : MvPolynomial (Fin 3) ℂ) ^ (k + 3) * X 1 ^ (k + 2) * X 2 ^ 0 +
      (X 0 : MvPolynomial (Fin 3) ℂ) ^ (k + 3) * X 1 ^ 0 * X 2 ^ (k + 2) +
      (X 0 : MvPolynomial (Fin 3) ℂ) ^ 1 * X 1 ^ (k + 2) * X 2 ^ (k + 2) +
      (X 0 : MvPolynomial (Fin 3) ℂ) ^ 1 * X 1 ^ 0 * X 2 ^ (2 * k + 4) := by
    rw [zGenPoly_apply, zGenPolyR_def]; dsimp
    rw [show 2 * k + 4 = (k + 2) + (k + 2) by omega, show k + 3 = (k + 2) + 1 by omega,
      pow_add, pow_add]
    simp only [pow_zero, pow_one, mul_one]; ring
  rw [unexpectedCurvePoly_def, Fin.sum_univ_six]
  simp only [map_add, pderiv_C_mul, eval_mul, eval_C]
  rw [hz0, hz1, hz2, hz3, hz4, hz5]
  simp only [map_add, map_sub, pderiv_pderiv_X012_eval]
  simp_rw [dualGenPoly_apply, dualGenPolyR_def]
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  simp only [map_mul, map_sub, map_pow, eval_C, eval_X]
  rw [show 2 * (k + 2) - 1 = 2 * k + 3 by omega, show (k + 2) - 1 = k + 1 by omega]
  have h24 : ∀ x : ℂ, x ^ (2 * k + 4) = (x ^ k) ^ 2 * x ^ 4 :=
    fun x ↦ by rw [← pow_mul, ← pow_add, mul_comm k 2]
  have h23 : ∀ x : ℂ, x ^ (2 * k + 3) = (x ^ k) ^ 2 * x ^ 3 :=
    fun x ↦ by rw [← pow_mul, ← pow_add, mul_comm k 2]
  have h22 : ∀ x : ℂ, x ^ (2 * k + 2) = (x ^ k) ^ 2 * x ^ 2 :=
    fun x ↦ by rw [← pow_mul, ← pow_add, mul_comm k 2]
  have hk3 : ∀ x : ℂ, x ^ (k + 3) = x ^ k * x ^ 3 := fun x ↦ by rw [pow_add]
  have hk2 : ∀ x : ℂ, x ^ (k + 2) = x ^ k * x ^ 2 := fun x ↦ by rw [pow_add]
  have hk1 : ∀ x : ℂ, x ^ (k + 1) = x ^ k * x := fun x ↦ by rw [pow_add, pow_one]
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
  rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
    dsimp only <;>
    simp only [show 2 * k + 4 - 1 = 2 * k + 3 by omega,
      show 2 * k + 4 - 2 = 2 * k + 2 by omega,
      show (k + 3) - 1 = k + 2 by omega, show (k + 3) - 2 = k + 1 by omega,
      show (k + 2) - 2 = k by omega,
      Nat.sub_self, pow_zero, pow_one, mul_one, one_mul, Nat.cast_zero, zero_mul, mul_zero,
      Nat.cast_one, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
      h24, h23, h22, hk3, hk2, hk1] <;>
    ring

/-- For every `m ≥ 2` and every `w : Fin 3 → ℂ`, all second-order partial derivatives of
`bmssDualPoly m w` vanish at `w`. -/
theorem eval_pderiv_pderiv_bmssDualPoly_eq_zero {m : ℕ} (hm : 2 ≤ m)
    (w : Fin 3 → ℂ) (i j : Fin 3) :
    MvPolynomial.eval w (MvPolynomial.pderiv i (MvPolynomial.pderiv j (bmssDualPoly m w))) = 0 := by
  rcases Nat.eq_or_lt_of_le hm with rfl | hm3
  · rw [bmssDualPoly_def, bmssDualPolyR_def]
    simp only [map_add, map_sub,
      pderiv_pderiv_C_mul_X_pow_eval, pderiv_pderiv_C_mul_X_pow_mul_X_pow_eval]
    fin_cases i <;> fin_cases j <;> simp <;> ring
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 3 ≤ m)
    rw [bmssDualPoly_def, bmssDualPolyR_def]
    rw [show (k + 3) - 1 = k + 2 by omega, show 2 * (k + 3) - 1 = 2 * k + 5 by omega,
      show 2 * (k + 3) = 2 * k + 6 by omega]
    simp only [map_add, map_sub,
      pderiv_pderiv_C_mul_X_pow_eval, pderiv_pderiv_C_mul_X_pow_mul_X_pow_eval]
    have h26 : ∀ x : ℂ, x ^ (2 * k + 6) = (x ^ k) ^ 2 * x ^ 6 :=
      fun x ↦ by rw [← pow_mul, ← pow_add, mul_comm k 2]
    have h23 : ∀ x : ℂ, x ^ (2 * k + 3) = (x ^ k) ^ 2 * x ^ 3 :=
      fun x ↦ by rw [← pow_mul, ← pow_add, mul_comm k 2]
    have hk3 : ∀ x : ℂ, x ^ (k + 3) = x ^ k * x ^ 3 := fun x ↦ by rw [pow_add]
    have hk2 : ∀ x : ℂ, x ^ (k + 2) = x ^ k * x ^ 2 := fun x ↦ by rw [pow_add]
    have hk1 : ∀ x : ℂ, x ^ (k + 1) = x ^ k * x := fun x ↦ by rw [pow_add, pow_one]
    simp only [show 2 * k + 5 - 1 = 2 * k + 4 by omega,
      show 2 * k + 5 - 2 = 2 * k + 3 by omega,
      show (k + 3) - 1 = k + 2 by omega,
      show (k + 3) - 2 = k + 1 by omega,
      show (k + 2) - 1 = k + 1 by omega,
      show (k + 2) - 2 = k by omega,
      Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
      h26, h23, hk3, hk2, hk1]
    fin_cases i <;> fin_cases j <;> simp <;> ring

/-- For every `m ≥ 2` and every `P : ℙ²(ℂ)`, `unexpectedCurvePoly m P.rep` vanishes to order at
least `3` at `P`. -/
theorem unexpectedCurvePoly_mem_fatPointIdeal {m : ℕ} (hm : 2 ≤ m) (P : ℙ ℂ (Fin 3 → ℂ)) :
    unexpectedCurvePoly m P.rep ∈ Projectivization.fatPointIdeal P 3 :=
  (Projectivization.mem_fatPointIdeal_three_iff_pderiv_pderiv_eval_eq_zero
    (by omega : 2 ≤ 2 * m + 1) P (unexpectedCurvePoly_isHomogeneous m P.rep)).mpr
    (eval_pderiv_pderiv_unexpectedCurvePoly_eq_zero hm P.rep)

/-- For every `m ≥ 2` and every `Q : ℙ²(ℂ)`, `bmssDualPoly m Q.rep` vanishes to order at least `3`
at `Q`. -/
theorem bmssDualPoly_mem_fatPointIdeal {m : ℕ} (hm : 2 ≤ m) (Q : ℙ ℂ (Fin 3 → ℂ)) :
    bmssDualPoly m Q.rep ∈ Projectivization.fatPointIdeal Q 3 :=
  (Projectivization.mem_fatPointIdeal_three_iff_pderiv_pderiv_eval_eq_zero
    (by omega : 2 ≤ 2 * m - 1) Q (bmssDualPoly_isHomogeneous m Q.rep)).mpr
    (eval_pderiv_pderiv_bmssDualPoly_eq_zero hm Q.rep)

/-! ### 3. Dual linear system `Λ_m`, dimension, and unexpected triple-point members -/

/-- The dual linear system `Λ_m` of degree-`(2 * m - 1)` forms spanned by `u₁, ..., u₆`. -/
noncomputable def dualLinearSystem (m : ℕ) :
    Submodule ℂ (MvPolynomial.homogeneousSubmodule (Fin 3) ℂ (2 * m - 1)) :=
  Submodule.span ℂ (Set.range fun k : Fin 6 ↦
    (⟨dualGenPoly m k, dualGenPoly_isHomogeneous m k⟩ :
      MvPolynomial.homogeneousSubmodule (Fin 3) ℂ (2 * m - 1)))

/-- Definitional equation for `dualLinearSystem`. -/
theorem dualLinearSystem_def (m : ℕ) :
    dualLinearSystem m =
      Submodule.span ℂ (Set.range fun k : Fin 6 ↦
        (⟨dualGenPoly m k, dualGenPoly_isHomogeneous m k⟩ :
          MvPolynomial.homogeneousSubmodule (Fin 3) ℂ (2 * m - 1))) := by rfl

/-- Each generator `dualGenPoly m k` lies in `dualLinearSystem m`. -/
theorem dualGenPoly_mem_dualLinearSystem (m : ℕ) (k : Fin 6) :
    (⟨dualGenPoly m k, dualGenPoly_isHomogeneous m k⟩ :
        MvPolynomial.homogeneousSubmodule (Fin 3) ℂ (2 * m - 1)) ∈
      dualLinearSystem m :=
  Submodule.subset_span ⟨k, rfl⟩

/-- Characterization of membership in `dualLinearSystem m` as `ℂ`-linear combinations of
`dualGenPoly m`. -/
theorem mem_dualLinearSystem_iff_of_isHomogeneous {m : ℕ}
    {F : MvPolynomial (Fin 3) ℂ} (hF : F.IsHomogeneous (2 * m - 1)) :
    (⟨F, hF⟩ : MvPolynomial.homogeneousSubmodule (Fin 3) ℂ (2 * m - 1)) ∈
        dualLinearSystem m ↔
      ∃ c : Fin 6 → ℂ, F = ∑ k : Fin 6, MvPolynomial.C (c k) * dualGenPoly m k := by
  rw [dualLinearSystem_def, Submodule.mem_span_range_iff_exists_fun]
  refine exists_congr fun c ↦ ?_
  rw [Subtype.ext_iff, Submodule.coe_sum]
  simp only [SetLike.val_smul, MvPolynomial.smul_eq_C_mul]
  exact eq_comm

/-- For `m ≥ 1` and `w : Fin 3 → ℂ`, `bmssDualPoly m w` lies in `dualLinearSystem m`. -/
theorem bmssDualPoly_mem_dualLinearSystem {m : ℕ} (hm : 1 ≤ m) (w : Fin 3 → ℂ) :
    (⟨bmssDualPoly m w, bmssDualPoly_isHomogeneous m w⟩ :
        MvPolynomial.homogeneousSubmodule (Fin 3) ℂ (2 * m - 1)) ∈
      dualLinearSystem m :=
  (mem_dualLinearSystem_iff_of_isHomogeneous (bmssDualPoly_isHomogeneous m w)).mpr
    ⟨fun k ↦ MvPolynomial.eval w (zGenPoly m k),
      bmssDualPoly_eq_sum_zGenPoly_mul_dualGenPoly hm w⟩

/-- For every `m ≥ 2`, `dualLinearSystem m` has `ℂ`-dimension `6`. -/
theorem finrank_dualLinearSystem {m : ℕ} (hm : 2 ≤ m) :
    Module.finrank ℂ (dualLinearSystem m) = 6 := by
  let v : Fin 6 → MvPolynomial.homogeneousSubmodule (Fin 3) ℂ (2 * m - 1) :=
    fun k ↦ ⟨dualGenPoly m k, dualGenPoly_isHomogeneous m k⟩
  have hli : LinearIndependent ℂ v :=
    LinearIndependent.of_comp
      (MvPolynomial.homogeneousSubmodule (Fin 3) ℂ (2 * m - 1)).subtype
      (linearIndependent_dualGenPoly hm)
  rw [dualLinearSystem_def, finrank_span_eq_card hli, Fintype.card_fin]

/-- For every `m ≥ 2`, the base-point-free linear system `dualLinearSystem m` of degree
`2 * m - 1` admits an unexpected member of multiplicity `3` at a general point of `ℙ²(ℂ)`. -/
theorem admitsUnexpectedMember_dualLinearSystem {m : ℕ} (hm : 2 ≤ m) :
    Projectivization.AdmitsUnexpectedMember (dualLinearSystem m) 3 := by
  let U : Set (ℙ ℂ (Fin 3 → ℂ)) :=
    (Projectivization.idealZeroLocus (Ideal.span {zGenPoly m 0}))ᶜ
  have hU_open : Projectivization.IsZariskiOpen U :=
    Projectivization.isZariskiOpen_compl_idealZeroLocus_span_singleton
      (zGenPoly_isHomogeneous m 0)
  have hne_pt : (![(1 : ℂ), 1, 0] : Fin 3 → ℂ) ≠ 0 :=
    fun h ↦ one_ne_zero (congrFun h 0)
  have hev_pt : MvPolynomial.eval (![(1 : ℂ), 1, 0]) (zGenPoly m 0) ≠ 0 := by
    rw [zGenPoly_apply, zGenPolyR_def]
    simp [show 2 * m ≠ 0 by omega]
  have hU_ne : U.Nonempty :=
    ⟨Projectivization.mk ℂ ![1, 1, 0] hne_pt,
      (Projectivization.mem_compl_idealZeroLocus_span_singleton_mk_iff
        (zGenPoly_isHomogeneous m 0) hne_pt).mpr hev_pt⟩
  refine Projectivization.admitsUnexpectedMember_of_linearIndependent (dualLinearSystem m)
    (le_of_eq (by rw [finrank_dualLinearSystem hm, Projectivization.fatPointConditions_two_three]))
    (dualGenPoly m)
    (fun k ↦ ⟨dualGenPoly_isHomogeneous m k, dualGenPoly_mem_dualLinearSystem m k⟩)
    (linearIndependent_dualGenPoly hm) (zGenPoly m) U hU_open hU_ne
    (fun P hP h0 ↦ ?_) (fun P _ ↦ ?_)
  · have hP0 : MvPolynomial.eval P.rep (zGenPoly m 0) ≠ 0 :=
      (Projectivization.mem_compl_idealZeroLocus_span_singleton_iff
        (zGenPoly_isHomogeneous m 0) P).mp hP
    exact hP0 (congrFun h0 0)
  · rw [← bmssDualPoly_eq_sum_zGenPoly_mul_dualGenPoly (by omega) P.rep]
    exact bmssDualPoly_mem_fatPointIdeal hm P

/-- In the degree-`5` case (`m = 3`), the base-point-free linear system `dualLinearSystem 3`
admits an unexpected member of multiplicity `3` at a general point of `ℙ²(ℂ)`. -/
theorem admitsUnexpectedMember_dualLinearSystem_three :
    Projectivization.AdmitsUnexpectedMember (dualLinearSystem 3) 3 :=
  admitsUnexpectedMember_dualLinearSystem (by decide : 2 ≤ 3)

/-- For every `m ≥ 2`, `dualLinearSystem m` is base point free. -/
theorem dualLinearSystem_basePointFree {m : ℕ} (hm : 2 ≤ m) (P : ℙ ℂ (Fin 3 → ℂ)) :
    ∃ F ∈ dualLinearSystem m, MvPolynomial.eval P.rep (F : MvPolynomial (Fin 3) ℂ) ≠ 0 := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp
    ((isBasePointFreeHomogeneous_dualGenPoly hm).eval_ne_zero P.rep_ne_zero)
  exact ⟨_, dualGenPoly_mem_dualLinearSystem m k, hk⟩

/-- The degree-`5` linear system `Λ = dualLinearSystem 3` is base point free. -/
theorem dualLinearSystem_three_basePointFree (P : ℙ ℂ (Fin 3 → ℂ)) :
    ∃ F ∈ dualLinearSystem 3, MvPolynomial.eval P.rep (F : MvPolynomial (Fin 3) ℂ) ≠ 0 :=
  dualLinearSystem_basePointFree (by decide : 2 ≤ 3) P

/-- For every `m ≥ 2`, the common projective base locus of `dualLinearSystem m` is empty. -/
theorem idealZeroLocus_dualLinearSystem {m : ℕ} (hm : 2 ≤ m) :
    Projectivization.idealZeroLocus
      (Ideal.span (Subtype.val '' (dualLinearSystem m :
        Set (MvPolynomial.homogeneousSubmodule (Fin 3) ℂ (2 * m - 1))))) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro P hP
  obtain ⟨F, hF_mem, hF_ne⟩ := dualLinearSystem_basePointFree hm P
  exact hF_ne ((Projectivization.mem_idealZeroLocus_iff_eval_rep
    (Ideal.homogeneous_span (MvPolynomial.homogeneousSubmodule (Fin 3) ℂ) _
      fun p hp ↦ by rcases hp with ⟨g, _, rfl⟩; exact ⟨2 * m - 1, g.2⟩) P).mp hP
      F.1 (Ideal.subset_span ⟨F, hF_mem, rfl⟩))

/-- The common projective base locus of `Λ = dualLinearSystem 3` is empty. -/
theorem idealZeroLocus_dualLinearSystem_three :
    Projectivization.idealZeroLocus
      (Ideal.span (Subtype.val '' (dualLinearSystem 3 :
        Set (MvPolynomial.homogeneousSubmodule (Fin 3) ℂ 5)))) = ∅ := by
  simpa using idealZeroLocus_dualLinearSystem (by decide : 2 ≤ 3)

end Papers.arxiv_2003_02596
