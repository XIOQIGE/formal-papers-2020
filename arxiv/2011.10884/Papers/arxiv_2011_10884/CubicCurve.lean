/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Fasondini, Sheehan Olver, Yuan Xu,
   "Orthogonal Polynomials on Planar Cubic Curves", arXiv:2011.10884v1,
   https://arxiv.org/abs/2011.10884v1, DOI: https://doi.org/10.1007/s10208-021-09540-w. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
public import Mathlib.FieldTheory.IsRealClosed.Real
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

import TauCeti.Algebra.Polynomial.Cubic.Basic
import TauCeti.Algebra.Polynomial.OddDegreeFactor
import TauCeti.Algebra.Polynomial.RealClosed.Quadratic
import TauCeti.FieldTheory.RealClosure.AlgebraicClosed
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

/-!
# Planar Cubic Curves $y^2 = \phi(x)$

Formalizes planar cubic curves $y^2 = \phi(x)$ from Section 2.1 of Fasondini, Olver, and Xu,
*Orthogonal polynomials on planar cubic curves*
(`paper_OPs_cubic.tex`).

## Main declarations

- **Basics**: `posDomain`, `nonnegDomain`, `locus`, `IsPosCubic`, `curvePoly`,
  `isPosCubic_comp_neg_X`, `exists_snd_mem_locus_iff_mem_nonnegDomain`,
  `exists_snd_ne_zero_mem_locus_iff_mem_posDomain`.
- **Classification**: `discr_C_mul_linear_mul_quadratic`, `discr_C_mul_prod_three_roots`,
  `exists_factor_of_natDegree_eq_three`, `exists_factor_of_isPosCubic`,
  `discr_lt_zero_iff_card_roots_eq_one`, `discr_pos_iff_card_roots_eq_three_nodup`,
  `discr_eq_zero_iff_exists_two_le_rootMultiplicity`, `posDomain_trichotomy_of_isPosCubic`,
  `posDomain_eq_caseII_iff_discr_pos`, `posDomain_eq_caseIII_iff`,
  `posDomain_eq_caseI_of_discr_lt_zero`.
- **Elliptic & shifted forms**: `shortWeierstrassPoly`, `shortWeierstrassCurve`,
  `shortWeierstrass_forall_nonsingular_iff_Δ_ne_zero`, `posDomain_shortWeierstrass_of_Δ_neg`,
  `posDomain_shortWeierstrass_of_Δ_pos`, `shiftedCubicPoly`, `shortWeierstrassPoly_eq_shifted`,
  `discriminant_shifted`, `posDomain_shifted_of_pos`, `posDomain_shifted_of_neg`,
  `shifted_neg_nonElliptic_counterexample`.
- **Concrete curve witnesses**: `ellipticOneComp_witness`, `ellipticTwoComp_witness`,
  `nodalCubic_witness`, `teardropCubic_mem_unitDisk`, `cuspidalCubic_witness`,
  `acnodeCubic_witness`.

## Source correspondence

- `paper_OPs_cubic.tex` §2.1:
  - Eq. (2.1): `IsPosCubic`, `locus`, `posDomain`, `isPosCubic_comp_neg_X`.
  - Cases (I)–(III) (ll. 257–263): `posDomain_trichotomy_of_isPosCubic`,
    `posDomain_eq_caseI_of_discr_lt_zero`, `posDomain_eq_caseII_iff_discr_pos`,
    `posDomain_eq_caseIII_iff`.
  - Eq. (2.2): `shortWeierstrassPoly`, `shortWeierstrassCurve`,
    `shortWeierstrassCurve_Δ`, `shortWeierstrass_forall_nonsingular_iff_Δ_ne_zero`.
  - Eq. (2.3): `shiftedCubicPoly`, `shortWeierstrassPoly_eq_shifted`,
    `discriminant_shifted`, `posDomain_shifted_of_pos`, `posDomain_shifted_of_neg`.
  - §2.1 examples (ll. 285, 307–324): `ellipticOneComp_witness`, `ellipticTwoComp_witness`,
    `nodalCubic_witness`, `teardropCubic_mem_unitDisk`, `cuspidalCubic_witness`,
    `acnodeCubic_witness`.

## Formalization notes

- `paper_OPs_cubic.tex` ll. 260–263 write Case (III) as `(A, B) ∪ (B, ∞)` with $A < B$ tacitly
  understood (formalized explicitly as $A < B$; for $B < A$, $\Omega_\gamma = (A, \infty)$ is
  Case (I) with isolated point $(B, 0)$).
- `paper_OPs_cubic.tex` l. 303 writes $(x - A)(x + A / 2)^2 + c$ without outer parentheses around
  the quadratic factor from Eq. (2.3); l. 304 states $c < 0$ for the two-component elliptic
  case under the standing nonsingularity condition $\Delta_E \neq 0$ (which excludes
  $c = -\frac{9}{4} A^2$, as verified by `shifted_neg_nonElliptic_counterexample`).
-/

@[expose] public section

open Polynomial
open scoped Polynomial.Bivariate

namespace Papers.arxiv_2011_10884

/-! ### 1. Defining Polynomials, Real Locus, and Positive Domain -/

section CurveBasics
variable {R : Type*}

section Semiring
variable [CommSemiring R]
/-- The positive domain $\Omega_\gamma = \{x \mid \phi(x) > 0\}$. -/
def posDomain [Preorder R] (φ : R[X]) : Set R := {x | 0 < φ.eval x}
lemma posDomain_def [Preorder R] (φ : R[X]) : posDomain φ = {x | 0 < φ.eval x} := rfl
@[simp, grind =] lemma mem_posDomain_iff [Preorder R] {φ : R[X]} {x : R} :
    x ∈ posDomain φ ↔ 0 < φ.eval x := Iff.rfl
/-- The nonnegative domain $\{x \mid 0 \le \phi(x)\}$. -/
def nonnegDomain [Preorder R] (φ : R[X]) : Set R := {x | 0 ≤ φ.eval x}
lemma nonnegDomain_def [Preorder R] (φ : R[X]) : nonnegDomain φ = {x | 0 ≤ φ.eval x} := rfl
@[simp, grind =] lemma mem_nonnegDomain_iff [Preorder R] {φ : R[X]} {x : R} :
    x ∈ nonnegDomain φ ↔ 0 ≤ φ.eval x := Iff.rfl
/-- The affine planar locus $\gamma = \{(x, y) \mid y^2 = \phi(x)\}$. -/
def locus (φ : R[X]) : Set (R × R) := {p | p.2 ^ 2 = φ.eval p.1}
lemma locus_def (φ : R[X]) : locus φ = {p | p.2 ^ 2 = φ.eval p.1} := rfl
@[simp, grind =] lemma mem_locus_iff {φ : R[X]} {p : R × R} :
    p ∈ locus φ ↔ p.2 ^ 2 = φ.eval p.1 := Iff.rfl
/-- Predicate expressing that `φ` is cubic with positive leading coefficient. -/
def IsPosCubic [Preorder R] (φ : R[X]) : Prop := φ.natDegree = 3 ∧ 0 < φ.leadingCoeff
lemma isPosCubic_def [Preorder R] (φ : R[X]) :
    IsPosCubic φ ↔ φ.natDegree = 3 ∧ 0 < φ.leadingCoeff := Iff.rfl
@[simp, grind =] lemma isPosCubic_iff [Preorder R] {φ : R[X]} :
    IsPosCubic φ ↔ φ.natDegree = 3 ∧ 0 < φ.leadingCoeff := Iff.rfl
lemma IsPosCubic.natDegree_eq [Preorder R] {φ : R[X]} (hφ : IsPosCubic φ) : φ.natDegree = 3 := hφ.1
lemma IsPosCubic.leadingCoeff_pos [Preorder R] {φ : R[X]} (hφ : IsPosCubic φ) :
    0 < φ.leadingCoeff := hφ.2
lemma IsPosCubic.ne_zero [Preorder R] {φ : R[X]} (hφ : IsPosCubic φ) : φ ≠ 0 :=
  fun h0 ↦ by have := hφ.1; simp [h0] at this
lemma IsPosCubic.leadingCoeff_ne_zero [Preorder R] {φ : R[X]} (hφ : IsPosCubic φ) :
    φ.leadingCoeff ≠ 0 := hφ.2.ne'
lemma posDomain_subset_nonnegDomain [Preorder R] (φ : R[X]) : posDomain φ ⊆ nonnegDomain φ :=
  fun _ hx ↦ le_of_lt hx

end Semiring

section CommRing
variable [CommRing R]
/-- The bivariate defining polynomial $Y^2 - \phi(X) \in R[X][Y]$. -/
noncomputable def curvePoly (φ : R[X]) : R[X][Y] := Y ^ 2 - C φ
lemma curvePoly_def (φ : R[X]) : curvePoly φ = Y ^ 2 - C φ := rfl
@[simp] lemma monic_curvePoly (φ : R[X]) : (curvePoly φ).Monic :=
  curvePoly_def φ ▸ monic_X_pow_sub_C φ two_ne_zero
@[simp] lemma natDegree_curvePoly [Nontrivial R] (φ : R[X]) : (curvePoly φ).natDegree = 2 :=
  curvePoly_def φ ▸ natDegree_X_pow_sub_C φ
@[simp, grind =] lemma evalEval_curvePoly (φ : R[X]) (x y : R) :
    (curvePoly φ).evalEval x y = y ^ 2 - φ.eval x := by simp [curvePoly, evalEval]
/-- `(x, y)` lies on `locus φ` iff `(curvePoly φ).evalEval x y = 0`. -/
lemma mem_locus_iff_evalEval_curvePoly {φ : R[X]} {x y : R} :
    (x, y) ∈ locus φ ↔ (curvePoly φ).evalEval x y = 0 := by simp [sub_eq_zero]
/-- Vertical reflection symmetry `(x, -y) ∈ locus φ ↔ (x, y) ∈ locus φ`. -/
lemma mem_locus_neg_iff {φ : R[X]} {x y : R} :
    (x, -y) ∈ locus φ ↔ (x, y) ∈ locus φ := by simp
/-- WLOG reduction of a negative leading coefficient via $x \mapsto -x$. -/
lemma isPosCubic_comp_neg_X [LinearOrder R] [IsStrictOrderedRing R] {φ : R[X]}
    (hdeg : φ.natDegree = 3) (hlc : φ.leadingCoeff < 0) :
    IsPosCubic (φ.comp (-X)) ∧ ∀ x y : R, (x, y) ∈ locus φ ↔ (-x, y) ∈ locus (φ.comp (-X)) := by
  have hd : (φ.comp (-X)).natDegree = 3 := by
    rw [natDegree_comp, hdeg, show (-X : R[X]).natDegree = 1 by simp, mul_one]
  have hl : (φ.comp (-X)).leadingCoeff = -φ.leadingCoeff := by
    rw [leadingCoeff_comp (by simp), hdeg, show (-X : R[X]).leadingCoeff = -1 by simp]; norm_num
  exact ⟨⟨hd, by rw [hl]; exact neg_pos.mpr hlc⟩, fun x y ↦ by simp [eval_comp]⟩

end CommRing

section RealClosedDomain
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
/-- `x` projects a point `(x, y) ∈ locus φ` iff `x ∈ nonnegDomain φ`. -/
theorem exists_snd_mem_locus_iff_mem_nonnegDomain (φ : R[X]) (x : R) :
    (∃ y : R, (x, y) ∈ locus φ) ↔ x ∈ nonnegDomain φ := by
  refine ⟨fun ⟨y, hy⟩ ↦ by rw [mem_nonnegDomain_iff, ← (mem_locus_iff.mp hy)]; exact sq_nonneg y,
    fun hx ↦ ?_⟩
  obtain ⟨y, hy⟩ := IsRealClosed.nonneg_iff_isSquare.mp (mem_nonnegDomain_iff.mp hx)
  exact ⟨y, by rw [mem_locus_iff, sq, ← hy]⟩
/-- `x` admits `(x, y) ∈ locus φ` with `y ≠ 0` iff `x ∈ posDomain φ`. -/
theorem exists_snd_ne_zero_mem_locus_iff_mem_posDomain (φ : R[X]) (x : R) :
    (∃ y : R, (x, y) ∈ locus φ ∧ y ≠ 0) ↔ x ∈ posDomain φ := by
  refine ⟨fun ⟨y, hy, hy0⟩ ↦ by
    rw [mem_posDomain_iff, ← (mem_locus_iff.mp hy)]; exact sq_pos_iff.mpr hy0, fun hx ↦ ?_⟩
  obtain ⟨y, hy⟩ := IsRealClosed.nonneg_iff_isSquare.mp (mem_posDomain_iff.mp hx).le
  exact ⟨y, by rw [mem_locus_iff, sq, ← hy],
    fun h0 ↦ (mem_posDomain_iff.mp hx).ne (by rw [h0, mul_zero] at hy; exact hy.symm)⟩

end RealClosedDomain
end CurveBasics

/-! ### 2. Three-Case Classification of Cubic Curves over Ordered Real Closed Fields -/

section Classification
/-- Discriminant of `a₀ (X - A)(X² + b X + c)`. -/
theorem discr_C_mul_linear_mul_quadratic {R : Type*} [CommRing R] {a₀ : R} (ha₀ : a₀ ≠ 0)
    (A b c : R) :
    (C a₀ * (X - C A) * (X ^ 2 + C b * X + C c)).discr =
      a₀ ^ 4 * (b ^ 2 - 4 * c) * (A ^ 2 + b * A + c) ^ 2 := by
  have hp : C a₀ * (X - C A) * (X ^ 2 + C b * X + C c) =
      (Cubic.mk a₀ (a₀ * (b - A)) (a₀ * (c - A * b)) (-(a₀ * A * c))).toPoly := by
    simp only [Cubic.toPoly, C_neg, C_sub, C_mul]; ring
  rw [hp, Cubic.toPoly_discr ha₀, Cubic.discr]; ring
/-- Discriminant of a split cubic `a₀ (X - r₁)(X - r₂)(X - r₃)`. -/
theorem discr_C_mul_prod_three_roots {R : Type*} [CommRing R] {a₀ : R} (ha₀ : a₀ ≠ 0)
    (r₁ r₂ r₃ : R) :
    (C a₀ * (X - C r₁) * (X - C r₂) * (X - C r₃)).discr =
      a₀ ^ 4 * ((r₁ - r₂) * (r₁ - r₃) * (r₂ - r₃)) ^ 2 := by
  have hp : C a₀ * (X - C r₁) * (X - C r₂) * (X - C r₃) =
      (Cubic.mk a₀ (a₀ * -(r₁ + r₂ + r₃)) (a₀ * (r₁ * r₂ + r₁ * r₃ + r₂ * r₃))
        (a₀ * -(r₁ * r₂ * r₃))).toPoly := Cubic.C_mul_prod_X_sub_C_eq
  rw [hp, Cubic.toPoly_discr ha₀, Cubic.discr]; ring
private lemma sort_three {R : Type*} [LinearOrder R] (a b c : R) :
    ∃ r₁ r₂ r₃ : R, r₁ ≤ r₂ ∧ r₂ ≤ r₃ ∧ ({a, b, c} : Multiset R) = {r₁, r₂, r₃} := by
  have s1 (x y z : R) : ({x, y, z} : Multiset R) = {y, x, z} := by
    rw [Multiset.insert_eq_cons, Multiset.insert_eq_cons, Multiset.insert_eq_cons,
      Multiset.insert_eq_cons, Multiset.cons_swap]
  have s2 (x y z : R) : ({x, y, z} : Multiset R) = {x, z, y} :=
    congrArg (insert x) (Multiset.pair_comm y z)
  rcases le_total a b with hab | hba
  · rcases le_total b c with hbc | hcb
    · exact ⟨a, b, c, hab, hbc, rfl⟩
    · rcases le_total a c with hac | hca <;>
        [exact ⟨a, c, b, hac, hcb, s2 a b c⟩;
         exact ⟨c, a, b, hca, hab, (s2 a b c).trans (s1 a c b)⟩]
  · rcases le_total a c with hac | hca
    · exact ⟨b, a, c, hba, hac, s1 a b c⟩
    · rcases le_total b c with hbc | hcb <;>
        [exact ⟨b, c, a, hbc, hca, (s1 a b c).trans (s2 b a c)⟩;
         exact ⟨c, b, a, hcb, hba, ((s1 a b c).trans (s2 b a c)).trans (s1 b c a)⟩]
private lemma prod_three_eq_of_multiset_eq {R : Type*} [CommRing R] {a b c r₁ r₂ r₃ : R}
    (h : ({a, b, c} : Multiset R) = {r₁, r₂, r₃}) :
    (X - C a) * (X - C b) * (X - C c) = (X - C r₁) * (X - C r₂) * (X - C r₃) := by
  simpa [Multiset.insert_eq_cons, mul_assoc] using
    congrArg (fun m : Multiset R ↦ (m.map fun r ↦ X - C r).prod) h
private lemma roots_of_prod_three {R : Type*} [CommRing R] [IsDomain R] {a₀ : R} (ha₀ : a₀ ≠ 0)
    (r₁ r₂ r₃ : R) : (C a₀ * (X - C r₁) * (X - C r₂) * (X - C r₃)).roots = {r₁, r₂, r₃} := by
  have h1 : C a₀ * (X - C r₁) ≠ 0 := mul_ne_zero (C_ne_zero.mpr ha₀) (X_sub_C_ne_zero r₁)
  have h2 : C a₀ * (X - C r₁) * (X - C r₂) ≠ 0 := mul_ne_zero h1 (X_sub_C_ne_zero r₂)
  rw [roots_mul (mul_ne_zero h2 (X_sub_C_ne_zero r₃)), roots_mul (mul_ne_zero h1
    (X_sub_C_ne_zero r₂)), roots_C_mul _ ha₀, roots_X_sub_C, roots_X_sub_C, roots_X_sub_C]
  change {r₁} + {r₂} + {r₃} = r₁ ::ₘ r₂ ::ₘ {r₃}; simp

section OrderedPosDomainHelpers
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
private lemma posDomain_of_distinct_three_roots {a₀ r₁ r₂ r₃ : R} (ha₀ : 0 < a₀)
    (h₁₂ : r₁ < r₂) (h₂₃ : r₂ < r₃) :
    posDomain (C a₀ * (X - C r₁) * (X - C r₂) * (X - C r₃)) = Set.Ioo r₁ r₂ ∪ Set.Ioi r₃ ∧
      nonnegDomain (C a₀ * (X - C r₁) * (X - C r₂) * (X - C r₃)) = Set.Icc r₁ r₂ ∪ Set.Ici r₃ := by
  have hev (x : R) : (C a₀ * (X - C r₁) * (X - C r₂) * (X - C r₃)).eval x =
      a₀ * ((x - r₁) * (x - r₂) * (x - r₃)) := by
    simp only [eval_mul, eval_sub, eval_C, eval_X]; ring
  constructor <;> ext x <;> simp only [mem_posDomain_iff, mem_nonnegDomain_iff, hev,
      Set.mem_union, Set.mem_Ioo, Set.mem_Ioi, Set.mem_Icc, Set.mem_Ici]
  · rw [mul_pos_iff_of_pos_left ha₀]; refine ⟨fun hx ↦ ?_, fun h ↦ ?_⟩
    · rcases lt_trichotomy x r₂ with h2 | rfl | h2
      · refine Or.inl ⟨?_, h2⟩; by_contra hle; exact hx.not_ge (mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (not_lt.mp hle)) (sub_neg.mpr h2).le)
          (by linarith))
      · simp at hx
      · refine Or.inr ?_; by_contra hle; exact hx.not_ge (mul_nonpos_of_nonneg_of_nonpos
          (mul_pos (by linarith) (sub_pos.mpr h2)).le (sub_nonpos.mpr (not_lt.mp hle)))
    · rcases h with ⟨h1, h2⟩ | h3
      · exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (sub_pos.mpr h1) (sub_neg.mpr h2))
          (by linarith)
      · exact mul_pos (mul_pos (by linarith) (by linarith)) (sub_pos.mpr h3)
  · rw [mul_nonneg_iff_right_nonneg_of_pos ha₀]; refine ⟨fun hx ↦ ?_, fun h ↦ ?_⟩
    · rcases le_or_gt x r₂ with h2 | h2
      · refine Or.inl ⟨?_, h2⟩; by_contra hlt; exact hx.not_gt (mul_neg_of_pos_of_neg
          (mul_pos_of_neg_of_neg (sub_neg.mpr (not_le.mp hlt)) (by linarith)) (by linarith))
      · refine Or.inr ?_; by_contra hlt; exact hx.not_gt (mul_neg_of_pos_of_neg
          (mul_pos (by linarith) (sub_pos.mpr h2)) (sub_neg.mpr (not_le.mp hlt)))
    · rcases h with ⟨h1, h2⟩ | h3
      · exact mul_nonneg_of_nonpos_of_nonpos
          (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h1) (sub_nonpos.mpr h2)) (by linarith)
      · exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (sub_nonneg.mpr h3)
private lemma posDomain_of_simple_lt_double {a₀ A B : R} (ha₀ : 0 < a₀) (hAB : A < B) :
    posDomain (C a₀ * (X - C A) * (X - C B) ^ 2) = Set.Ioo A B ∪ Set.Ioi B ∧
      nonnegDomain (C a₀ * (X - C A) * (X - C B) ^ 2) = Set.Ici A := by
  constructor <;> ext x <;> simp only [mem_posDomain_iff, mem_nonnegDomain_iff, eval_mul,
      eval_sub, eval_pow, eval_C, eval_X, Set.mem_union, Set.mem_Ioo, Set.mem_Ioi, Set.mem_Ici]
  · rw [mul_pos_iff]; refine ⟨?_, ?_⟩
    · rintro (⟨h1, h2⟩ | ⟨_, h2⟩)
      · have hxA : A < x := by rw [mul_pos_iff_of_pos_left ha₀] at h1; linarith
        rcases lt_or_gt_of_ne (by simpa [sq_pos_iff, sub_eq_zero] using h2) with h | h <;>
          [exact Or.inl ⟨hxA, h⟩; exact Or.inr h]
      · exact False.elim (h2.not_ge (sq_nonneg _))
    · rintro (⟨hA, hB⟩ | hB)
      · exact Or.inl ⟨mul_pos ha₀ (sub_pos.mpr hA), sq_pos_of_neg (sub_neg.mpr hB)⟩
      · exact Or.inl ⟨mul_pos ha₀ (by linarith), sq_pos_of_pos (sub_pos.mpr hB)⟩
  · refine ⟨fun hx ↦ ?_, fun hx ↦ mul_nonneg (mul_nonneg ha₀.le (sub_nonneg.mpr hx)) (sq_nonneg _)⟩
    by_contra hlt; have hne : x ≠ B := fun h ↦ by linarith [not_le.mp hlt]
    exact hx.not_gt (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg ha₀
      (sub_neg.mpr (not_le.mp hlt))) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)))
private lemma posDomain_of_double_lt_simple {a₀ B A : R} (ha₀ : 0 < a₀) (hBA : B < A) :
    posDomain (C a₀ * (X - C B) ^ 2 * (X - C A)) = Set.Ioi A ∧
      nonnegDomain (C a₀ * (X - C B) ^ 2 * (X - C A)) = insert B (Set.Ici A) := by
  constructor <;> ext x <;> simp only [mem_posDomain_iff, mem_nonnegDomain_iff, eval_mul,
      eval_sub, eval_pow, eval_C, eval_X, Set.mem_Ioi, Set.mem_insert_iff, Set.mem_Ici]
  · refine ⟨fun hx ↦ ?_, fun hx ↦
      mul_pos (mul_pos ha₀ (sq_pos_of_ne_zero (sub_ne_zero.mpr (by linarith)))) (sub_pos.mpr hx)⟩
    by_contra hle; exact hx.not_ge (mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg ha₀.le (sq_nonneg _)) (sub_nonpos.mpr (not_lt.mp hle)))
  · refine ⟨fun hx ↦ ?_, fun h ↦ ?_⟩
    · by_cases hxB : x = B
      · exact Or.inl hxB
      · right; by_contra hlt; exact hx.not_gt (mul_neg_of_pos_of_neg
          (mul_pos ha₀ (sq_pos_of_ne_zero (sub_ne_zero.mpr hxB))) (sub_neg.mpr (not_le.mp hlt)))
    · rcases h with rfl | hx
      · simp
      · exact mul_nonneg (mul_nonneg ha₀.le (sq_nonneg _)) (sub_nonneg.mpr hx)
private lemma posDomain_of_triple_root {a₀ A : R} (ha₀ : 0 < a₀) :
    posDomain (C a₀ * (X - C A) ^ 3) = Set.Ioi A ∧
      nonnegDomain (C a₀ * (X - C A) ^ 3) = Set.Ici A := by
  constructor <;> ext x <;> simp only [mem_posDomain_iff, mem_nonnegDomain_iff, eval_mul,
      eval_sub, eval_pow, eval_C, eval_X, Set.mem_Ioi, Set.mem_Ici]
  · refine ⟨fun hx ↦ ?_, fun hx ↦ mul_pos ha₀ (pow_pos (sub_pos.mpr hx) 3)⟩
    by_contra hle; exact hx.not_ge (mul_nonpos_of_nonneg_of_nonpos ha₀.le
      (Odd.pow_nonpos (by decide) (sub_nonpos.mpr (not_lt.mp hle))))
  · refine ⟨fun hx ↦ ?_, fun hx ↦ mul_nonneg ha₀.le (pow_nonneg (sub_nonneg.mpr hx) 3)⟩
    by_contra hlt; exact hx.not_gt (mul_neg_of_pos_of_neg ha₀
      (Odd.pow_neg (by decide) (sub_neg.mpr (not_le.mp hlt))))
/-- Cases (I) and (II) of $\Omega_\gamma$ are mutually exclusive. -/
theorem not_caseI_and_caseII {S : Set R} (h1 : ∃ A : R, S = Set.Ioi A)
    (h2 : ∃ A₁ B₁ A₂ : R, A₁ < B₁ ∧ B₁ < A₂ ∧ S = Set.Ioo A₁ B₁ ∪ Set.Ioi A₂) : False := by
  obtain ⟨A, rfl⟩ := h1; obtain ⟨A₁, B₁, A₂, _, _, hS⟩ := h2
  have h1 : (A₁ + B₁) / 2 ∈ Set.Ioi A := by rw [hS]; exact Or.inl ⟨by linarith, by linarith⟩
  have h2 : (B₁ + A₂) / 2 ∈ Set.Ioi A := by simp only [Set.mem_Ioi] at h1 ⊢; linarith
  rw [hS] at h2; simp only [Set.mem_union, Set.mem_Ioo, Set.mem_Ioi] at h2
  rcases h2 with ⟨_, _⟩ | _ <;> linarith
/-- Cases (I) and (III) of $\Omega_\gamma$ are mutually exclusive. -/
theorem not_caseI_and_caseIII {S : Set R} (h1 : ∃ A : R, S = Set.Ioi A)
    (h3 : ∃ A B : R, A < B ∧ S = Set.Ioo A B ∪ Set.Ioi B) : False := by
  obtain ⟨A, rfl⟩ := h1; obtain ⟨A₀, B₀, _, hS⟩ := h3
  have hm : (A₀ + B₀) / 2 ∈ Set.Ioi A := by rw [hS]; exact Or.inl ⟨by linarith, by linarith⟩
  have hB : B₀ ∈ Set.Ioi A := by simp only [Set.mem_Ioi] at hm ⊢; linarith
  rw [hS] at hB; simp only [Set.mem_union, Set.mem_Ioo, Set.mem_Ioi] at hB
  rcases hB with ⟨_, _⟩ | _ <;> linarith
/-- Cases (II) and (III) of $\Omega_\gamma$ are mutually exclusive. -/
theorem not_caseII_and_caseIII {S : Set R}
    (h2 : ∃ A₁ B₁ A₂ : R, A₁ < B₁ ∧ B₁ < A₂ ∧ S = Set.Ioo A₁ B₁ ∪ Set.Ioi A₂)
    (h3 : ∃ A B : R, A < B ∧ S = Set.Ioo A B ∪ Set.Ioi B) : False := by
  obtain ⟨A₁, B₁, A₂, _, _, rfl⟩ := h2; obtain ⟨A₀, B₀, _, hS⟩ := h3
  have hm0 : (A₁ + B₁) / 2 ∈ Set.Ioo A₀ B₀ ∪ Set.Ioi B₀ := by
    rw [← hS]; exact Or.inl ⟨by linarith, by linarith⟩
  simp only [Set.mem_union, Set.mem_Ioo, Set.mem_Ioi] at hm0
  have hp1 : A₀ < (2 * B₁ + A₂) / 3 := by rcases hm0 with ⟨_, _⟩ | _ <;> linarith
  have hp2 : A₀ < (B₁ + 2 * A₂) / 3 := by rcases hm0 with ⟨_, _⟩ | _ <;> linarith
  have hm1 : (2 * B₁ + A₂) / 3 ∉ Set.Ioo A₁ B₁ ∪ Set.Ioi A₂ := by
    simp only [Set.mem_union, Set.mem_Ioo, Set.mem_Ioi]; rintro (⟨_, _⟩ | _) <;> linarith
  have hm2 : (B₁ + 2 * A₂) / 3 ∉ Set.Ioo A₁ B₁ ∪ Set.Ioi A₂ := by
    simp only [Set.mem_union, Set.mem_Ioo, Set.mem_Ioi]; rintro (⟨_, _⟩ | _) <;> linarith
  rw [hS] at hm1 hm2
  have e1 : (2 * B₁ + A₂) / 3 = B₀ := by
    by_contra hn; rcases lt_or_gt_of_ne hn with h | h <;>
      [exact hm1 (Or.inl ⟨hp1, h⟩); exact hm1 (Or.inr h)]
  have e2 : (B₁ + 2 * A₂) / 3 = B₀ := by
    by_contra hn; rcases lt_or_gt_of_ne hn with h | h <;>
      [exact hm2 (Or.inl ⟨hp2, h⟩); exact hm2 (Or.inr h)]
  linarith

end OrderedPosDomainHelpers

section RealClosedClassification
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
private lemma exists_root_of_isCubic_natDegree {φ : R[X]} (hdeg : φ.natDegree = 3) :
    ∃ A : R, φ.IsRoot A := by
  obtain ⟨q, hq_irr, hq_odd, hq_dvd⟩ :=
    Polynomial.exists_irreducible_factor_of_odd_natDegree (hdeg ▸ (by decide : Odd 3))
  have hq_le : q.natDegree ≤ 2 := Polynomial.natDegree_le_two_of_irreducible q hq_irr
  have hq_deg1 : q.natDegree = 1 := by obtain ⟨k, hk⟩ := hq_odd; omega
  obtain ⟨A, hA⟩ := Polynomial.exists_root_of_degree_eq_one
    ((Polynomial.degree_eq_iff_natDegree_eq_of_pos one_pos).mpr hq_deg1)
  obtain ⟨c, rfl⟩ := hq_dvd; rw [IsRoot] at hA; exact ⟨A, by simp [IsRoot, hA]⟩
/-- Factorization of a cubic polynomial over an ordered real closed field. -/
theorem exists_factor_of_natDegree_eq_three {φ : R[X]} (hdeg : φ.natDegree = 3) :
    (∃ A b c : R, discrim (1 : R) b c < 0 ∧
        φ = C φ.leadingCoeff * (X - C A) * (X ^ 2 + C b * X + C c)) ∨
      (∃ r₁ r₂ r₃ : R, r₁ ≤ r₂ ∧ r₂ ≤ r₃ ∧
        φ = C φ.leadingCoeff * (X - C r₁) * (X - C r₂) * (X - C r₃)) := by
  have hφ0 : φ ≠ 0 := fun h0 ↦ by simp [h0] at hdeg
  set a₀ : R := φ.leadingCoeff; have ha₀ : a₀ ≠ 0 := leadingCoeff_ne_zero.mpr hφ0
  obtain ⟨A, hA⟩ := exists_root_of_isCubic_natDegree hdeg; obtain ⟨g, hg⟩ := dvd_iff_isRoot.mpr hA
  have hg0 : g ≠ 0 := fun h0 ↦ hφ0 (by simp [hg, h0])
  have hg_deg : g.natDegree = 2 := by
    have hm := congrArg natDegree hg
    rw [natDegree_mul (X_sub_C_ne_zero A) hg0, natDegree_X_sub_C, hdeg] at hm; omega
  have hg_lc : g.leadingCoeff = a₀ := by
    have hm := congrArg leadingCoeff hg
    rw [leadingCoeff_mul, (monic_X_sub_C A).leadingCoeff, one_mul] at hm; exact hm.symm
  have hg_eq : g = C (g.coeff 2) * X ^ 2 + C (g.coeff 1) * X + C (g.coeff 0) := by
    simpa [coeff_eq_zero_of_natDegree_lt (show g.natDegree < 3 by omega)] using
      eq_cubic_of_natDegree_le_three (show g.natDegree ≤ 3 by omega)
  have hc2 : g.coeff 2 = a₀ := by simpa [leadingCoeff, hg_deg] using hg_lc
  set b := g.coeff 1 / a₀; set c := g.coeff 0 / a₀
  have hg_fac : g = C a₀ * (X ^ 2 + C b * X + C c) := by
    rw [hg_eq, hc2, ← mul_div_cancel₀ (g.coeff 1) ha₀, ← mul_div_cancel₀ (g.coeff 0) ha₀]
    simp only [C_mul]; ring
  have hφ_fac : φ = C a₀ * (X - C A) * (X ^ 2 + C b * X + C c) := by rw [hg, hg_fac]; ring
  rcases lt_or_ge (discrim (1 : R) b c) 0 with hd | hd
  · exact Or.inl ⟨A, b, c, hd, hφ_fac⟩
  · obtain ⟨s, hs⟩ := IsRealClosed.nonneg_iff_isSquare.mp hd
    obtain ⟨r₂, hr₂⟩ := exists_quadratic_eq_zero (one_ne_zero : (1 : R) ≠ 0) ⟨s, hs⟩
    have hr₂' : r₂ ^ 2 + b * r₂ + c = 0 := by linear_combination hr₂
    set r₃ := -b - r₂
    have hq_split : X ^ 2 + C b * X + C c = (X - C r₂) * (X - C r₃) := by
      have hC : C (r₂ ^ 2 + b * r₂ + c) = 0 := by rw [hr₂', C_0]
      simp only [C_add, C_mul, C_pow] at hC; simp only [r₃, C_neg, C_sub]; linear_combination hC
    obtain ⟨s₁, s₂, s₃, hs₁₂, hs₂₃, hm⟩ := sort_three A r₂ r₃
    refine Or.inr ⟨s₁, s₂, s₃, hs₁₂, hs₂₃, ?_⟩
    calc φ = C a₀ * ((X - C A) * (X - C r₂) * (X - C r₃)) := by rw [hφ_fac, hq_split]; ring
      _ = C a₀ * (X - C s₁) * (X - C s₂) * (X - C s₃) := by
          rw [prod_three_eq_of_multiset_eq hm]; ring
/-- Factorization of a cubic polynomial with positive leading coefficient over an ordered real
closed field. -/
theorem exists_factor_of_isPosCubic {φ : R[X]} (hφ : IsPosCubic φ) :
    (∃ A b c : R, discrim (1 : R) b c < 0 ∧
        φ = C φ.leadingCoeff * (X - C A) * (X ^ 2 + C b * X + C c)) ∨
      (∃ r₁ r₂ r₃ : R, r₁ ≤ r₂ ∧ r₂ ≤ r₃ ∧
        φ = C φ.leadingCoeff * (X - C r₁) * (X - C r₂) * (X - C r₃)) :=
  exists_factor_of_natDegree_eq_three hφ.natDegree_eq
private lemma roots_of_linear_mul_irreducible {a₀ A b c : R} (ha₀ : a₀ ≠ 0)
    (hd : discrim (1 : R) b c < 0) :
    (C a₀ * (X - C A) * (X ^ 2 + C b * X + C c)).roots = {A} := by
  set q : R[X] := X ^ 2 + C b * X + C c
  have hq1 : q = C 1 * X ^ 2 + C b * X + C c := by simp [q]
  have hq_irr : Irreducible q :=
    hq1 ▸ (TauCeti.irreducible_quadratic_iff_discrim_neg one_ne_zero).mpr hd
  have hq_deg : q.natDegree = 2 := hq1 ▸ natDegree_quadratic one_ne_zero
  have hq_pos : ∀ x : R, 0 < q.eval x := fun x ↦
    (TauCeti.irreducible_quadratic_eval_pos_iff_leadingCoeff_pos hq_irr hq_deg x).mpr
      (by rw [leadingCoeff, hq_deg]; simp [q, coeff_X_pow])
  have hq_roots : q.roots = 0 := Multiset.eq_zero_iff_forall_notMem.mpr fun x hx ↦
    (hq_pos x).ne' ((mem_roots hq_irr.ne_zero).mp hx)
  rw [roots_mul (mul_ne_zero (mul_ne_zero (C_ne_zero.mpr ha₀) (X_sub_C_ne_zero A)) hq_irr.ne_zero),
    hq_roots, add_zero, roots_C_mul _ ha₀, roots_X_sub_C]
private lemma discr_lt_zero_of_linear_mul_irreducible {a₀ : R} (ha₀ : a₀ ≠ 0) (A b c : R)
    (hd : discrim (1 : R) b c < 0) :
    (C a₀ * (X - C A) * (X ^ 2 + C b * X + C c)).discr < 0 := by
  rw [discr_C_mul_linear_mul_quadratic ha₀]
  have hq_irr : Irreducible (C 1 * X ^ 2 + C b * X + C c) :=
    (TauCeti.irreducible_quadratic_iff_discrim_neg one_ne_zero).mpr hd
  have hq_pos : 0 < A ^ 2 + b * A + c := by
    simpa using (TauCeti.irreducible_quadratic_eval_pos_iff one_ne_zero hq_irr A).mpr one_pos
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity)
    (by simpa [discrim] using hd)) (sq_pos_of_pos hq_pos)
/-- `φ.discr < 0` iff `φ` has a unique real root (`φ.roots.card = 1`). -/
theorem discr_lt_zero_iff_card_roots_eq_one {φ : R[X]} (hdeg : φ.natDegree = 3) :
    φ.discr < 0 ↔ φ.roots.card = 1 := by
  set a₀ : R := φ.leadingCoeff
  have ha₀ : a₀ ≠ 0 := leadingCoeff_ne_zero.mpr (fun h0 ↦ by simp [h0] at hdeg)
  rcases exists_factor_of_natDegree_eq_three hdeg with
    ⟨A, b, c, hd, hfac⟩ | ⟨r₁, r₂, r₃, _, _, hfac⟩
  · exact ⟨fun _ ↦ by rw [hfac, roots_of_linear_mul_irreducible ha₀ hd, Multiset.card_singleton],
      fun _ ↦ hfac ▸ discr_lt_zero_of_linear_mul_irreducible ha₀ A b c hd⟩
  · have hdnn : 0 ≤ φ.discr := by rw [hfac, discr_C_mul_prod_three_roots ha₀]; positivity
    have hcard : φ.roots.card = 3 := by rw [hfac, roots_of_prod_three ha₀]; simp
    exact ⟨fun h ↦ by linarith, fun h ↦ by omega⟩
/-- `0 < φ.discr` iff `φ` has three distinct real roots. -/
theorem discr_pos_iff_card_roots_eq_three_nodup {φ : R[X]} (hdeg : φ.natDegree = 3) :
    0 < φ.discr ↔ φ.roots.card = 3 ∧ φ.roots.Nodup := by
  set a₀ : R := φ.leadingCoeff
  have ha₀ : a₀ ≠ 0 := leadingCoeff_ne_zero.mpr (fun h0 ↦ by simp [h0] at hdeg)
  rcases exists_factor_of_natDegree_eq_three hdeg with
    ⟨A, b, c, hd, hfac⟩ | ⟨r₁, r₂, r₃, _, _, hfac⟩
  · have hdneg : φ.discr < 0 := hfac ▸ discr_lt_zero_of_linear_mul_irreducible ha₀ A b c hd
    have hcard : φ.roots.card = 1 := by
      rw [hfac, roots_of_linear_mul_irreducible ha₀ hd, Multiset.card_singleton]
    exact ⟨fun h ↦ absurd h hdneg.not_gt, fun ⟨hc, _⟩ ↦ by omega⟩
  · rw [hfac, discr_C_mul_prod_three_roots ha₀, roots_of_prod_three ha₀]
    have hnodup : ({r₁, r₂, r₃} : Multiset R).Nodup ↔ r₁ ≠ r₂ ∧ r₁ ≠ r₃ ∧ r₂ ≠ r₃ := by
      change (r₁ ::ₘ r₂ ::ₘ {r₃}).Nodup ↔ _; simp [and_assoc]
    have hpos : 0 < a₀ ^ 4 * ((r₁ - r₂) * (r₁ - r₃) * (r₂ - r₃)) ^ 2 ↔
        r₁ ≠ r₂ ∧ r₁ ≠ r₃ ∧ r₂ ≠ r₃ := by
      rw [mul_pos_iff_of_pos_left (by positivity : 0 < a₀ ^ 4), sq_pos_iff]
      simp [sub_ne_zero, and_assoc]
    rw [hpos, hnodup]; exact ⟨fun h ↦ ⟨by simp, h⟩, And.right⟩
/-- `φ.discr = 0` iff `φ` has a root of multiplicity at least `2`. -/
theorem discr_eq_zero_iff_exists_two_le_rootMultiplicity {φ : R[X]} (hdeg : φ.natDegree = 3) :
    φ.discr = 0 ↔ ∃ r : R, 2 ≤ φ.rootMultiplicity r := by
  set a₀ : R := φ.leadingCoeff
  have ha₀ : a₀ ≠ 0 := leadingCoeff_ne_zero.mpr (fun h0 ↦ by simp [h0] at hdeg)
  rcases exists_factor_of_natDegree_eq_three hdeg with ⟨A, b, c, hd, hfac⟩ |
    ⟨r₁, r₂, r₃, h₁₂, h₂₃, hfac⟩
  · have hdneg : φ.discr < 0 := hfac ▸ discr_lt_zero_of_linear_mul_irreducible ha₀ A b c hd
    have hmult : ∀ r : R, φ.rootMultiplicity r ≤ 1 := fun r ↦ by
      rw [← count_roots, hfac, roots_of_linear_mul_irreducible ha₀ hd]
      by_cases hr : r = A <;> simp [hr]
    exact ⟨fun h ↦ absurd h hdneg.ne, fun ⟨r, hr⟩ ↦ by have := hmult r; omega⟩
  · have hroots : φ.roots = {r₁, r₂, r₃} := by rw [hfac, roots_of_prod_three ha₀]
    have hdiscr : φ.discr = a₀ ^ 4 * ((r₁ - r₂) * (r₁ - r₃) * (r₂ - r₃)) ^ 2 := by
      nth_rw 1 [hfac]; exact discr_C_mul_prod_three_roots ha₀ r₁ r₂ r₃
    rw [hdiscr, mul_eq_zero, or_iff_right (pow_ne_zero 4 ha₀), pow_eq_zero_iff two_ne_zero]
    refine ⟨fun h ↦ ?_, fun ⟨r, hr⟩ ↦ ?_⟩
    · rcases (by simpa [mul_eq_zero, sub_eq_zero] using h :
          (r₁ = r₂ ∨ r₁ = r₃) ∨ r₂ = r₃) with (rfl | h13) | rfl
      · exact ⟨r₁, by rw [← count_roots, hroots]; simp [Multiset.insert_eq_cons]⟩
      · obtain rfl : r₁ = r₂ := le_antisymm h₁₂ (h13 ▸ h₂₃)
        exact ⟨r₁, by rw [← count_roots, hroots]; simp [Multiset.insert_eq_cons]⟩
      · refine ⟨r₂, ?_⟩; rw [← count_roots, hroots, Multiset.insert_eq_cons,
          Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_cons,
          Multiset.count_singleton]; by_cases h12 : r₂ = r₁ <;> simp [h12]
    · rw [← count_roots, hroots] at hr; change 2 ≤ Multiset.count r (r₁ ::ₘ r₂ ::ₘ {r₃}) at hr
      by_contra hne
      have hnd : (r₁ ::ₘ r₂ ::ₘ {r₃}).Nodup := by
        simp [show r₁ ≠ r₂ from fun h ↦ hne (by simp [h]),
          show r₁ ≠ r₃ from fun h ↦ hne (by simp [h]),
          show r₂ ≠ r₃ from fun h ↦ hne (by simp [h])]
      have hle := Multiset.nodup_iff_count_le_one.mp hnd r; omega
private lemma posDomain_of_linear_mul_irreducible {a₀ A b c : R} (ha₀ : 0 < a₀)
    (hd : discrim (1 : R) b c < 0) :
    posDomain (C a₀ * (X - C A) * (X ^ 2 + C b * X + C c)) = Set.Ioi A ∧
      nonnegDomain (C a₀ * (X - C A) * (X ^ 2 + C b * X + C c)) = Set.Ici A := by
  have hq_irr : Irreducible (C 1 * X ^ 2 + C b * X + C c) :=
    (TauCeti.irreducible_quadratic_iff_discrim_neg one_ne_zero).mpr hd
  have hq_pos : ∀ x : R, 0 < x ^ 2 + b * x + c := fun x ↦ by
    simpa using (TauCeti.irreducible_quadratic_eval_pos_iff one_ne_zero hq_irr x).mpr one_pos
  constructor <;> ext x <;> simp only [mem_posDomain_iff, mem_nonnegDomain_iff, eval_mul,
      eval_sub, eval_add, eval_pow, eval_C, eval_X, Set.mem_Ioi, Set.mem_Ici]
  · rw [mul_pos_iff_of_pos_right (hq_pos x), mul_pos_iff_of_pos_left ha₀, sub_pos]
  · rw [mul_nonneg_iff_left_nonneg_of_pos (hq_pos x), mul_nonneg_iff_right_nonneg_of_pos ha₀,
      sub_nonneg]
private lemma cubic_posDomain_cases {φ : R[X]} (hφ : IsPosCubic φ) :
    ((φ.discr < 0 ∨ (∃ B A : R, B < A ∧ φ = C φ.leadingCoeff * (X - C B) ^ 2 * (X - C A)) ∨
        (∃ A : R, φ = C φ.leadingCoeff * (X - C A) ^ 3)) ∧ ∃ A : R, posDomain φ = Set.Ioi A) ∨
      (0 < φ.discr ∧
        ∃ A₁ B₁ A₂ : R, A₁ < B₁ ∧ B₁ < A₂ ∧ posDomain φ = Set.Ioo A₁ B₁ ∪ Set.Ioi A₂) ∨
      (φ.discr = 0 ∧ (∃ A B : R, A < B ∧ φ = C φ.leadingCoeff * (X - C A) * (X - C B) ^ 2) ∧
        ∃ A B : R, A < B ∧ posDomain φ = Set.Ioo A B ∪ Set.Ioi B) := by
  set a₀ : R := φ.leadingCoeff; have ha₀ : 0 < a₀ := hφ.leadingCoeff_pos
  rcases exists_factor_of_isPosCubic hφ with ⟨A, b, c, hq, hfac⟩ | ⟨r₁, r₂, r₃, h₁₂, h₂₃, hfac⟩
  · exact Or.inl ⟨Or.inl (hfac ▸ discr_lt_zero_of_linear_mul_irreducible ha₀.ne' A b c hq),
      ⟨A, hfac ▸ (posDomain_of_linear_mul_irreducible ha₀ hq).1⟩⟩
  · rcases lt_or_eq_of_le h₁₂ with h12 | rfl
    · rcases lt_or_eq_of_le h₂₃ with h23 | rfl
      · right; left; refine ⟨?_, r₁, r₂, r₃, h12, h23,
          hfac ▸ (posDomain_of_distinct_three_roots ha₀ h12 h23).1⟩
        rw [hfac, discr_C_mul_prod_three_roots ha₀.ne']
        exact mul_pos (by positivity) (sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero
          (sub_ne_zero.mpr h12.ne) (sub_ne_zero.mpr (h12.trans h23).ne))
          (sub_ne_zero.mpr h23.ne)))
      · right; right; have hfac' : φ = C a₀ * (X - C r₁) * (X - C r₂) ^ 2 := by rw [hfac]; ring
        refine ⟨by rw [hfac, discr_C_mul_prod_three_roots ha₀.ne']; simp,
          ⟨r₁, r₂, h12, hfac'⟩, ⟨r₁, r₂, h12, hfac' ▸ (posDomain_of_simple_lt_double ha₀ h12).1⟩⟩
    · rcases lt_or_eq_of_le h₂₃ with h23 | rfl
      · have hfac' : φ = C a₀ * (X - C r₁) ^ 2 * (X - C r₃) := by rw [hfac]; ring
        exact Or.inl ⟨Or.inr (Or.inl ⟨r₁, r₃, h23, hfac'⟩),
          ⟨r₃, hfac' ▸ (posDomain_of_double_lt_simple ha₀ h23).1⟩⟩
      · have hfac' : φ = C a₀ * (X - C r₁) ^ 3 := by rw [hfac]; ring
        exact Or.inl ⟨Or.inr (Or.inr ⟨r₁, hfac'⟩), ⟨r₁, hfac' ▸ (posDomain_of_triple_root ha₀).1⟩⟩
/-- Three-case classification of $\Omega_\gamma$ for positive-leading cubics over an ordered real
closed field. -/
theorem posDomain_trichotomy_of_isPosCubic {φ : R[X]} (hφ : IsPosCubic φ) :
    (∃ A : R, posDomain φ = Set.Ioi A) ∨
      (∃ A₁ B₁ A₂ : R, A₁ < B₁ ∧ B₁ < A₂ ∧ posDomain φ = Set.Ioo A₁ B₁ ∪ Set.Ioi A₂) ∨
      (∃ A B : R, A < B ∧ posDomain φ = Set.Ioo A B ∪ Set.Ioi B) := by
  rcases cubic_posDomain_cases hφ with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ <;>
    [exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h)]
/-- Case `(II)` holds iff `0 < φ.discr`. -/
theorem posDomain_eq_caseII_iff_discr_pos {φ : R[X]} (hφ : IsPosCubic φ) :
    (∃ A₁ B₁ A₂ : R, A₁ < B₁ ∧ B₁ < A₂ ∧ posDomain φ = Set.Ioo A₁ B₁ ∪ Set.Ioi A₂) ↔
      0 < φ.discr := by
  rcases cubic_posDomain_cases hφ with ⟨hP, hI⟩ | ⟨hd, hII⟩ | ⟨_, _, hIII⟩
  · refine ⟨fun h2 ↦ absurd h2 (fun h ↦ not_caseI_and_caseII hI h), fun hd ↦ ?_⟩
    set a₀ : R := φ.leadingCoeff; have ha₀_ne : a₀ ≠ 0 := hφ.leadingCoeff_ne_zero
    rcases hP with hdlt | ⟨B, A, _, hfac⟩ | ⟨A, hfac⟩
    · exact absurd hd hdlt.not_gt
    · have hd0 : φ.discr = 0 := by
        rw [show φ = C a₀ * (X - C B) * (X - C B) * (X - C A) by rw [hfac]; ring,
          discr_C_mul_prod_three_roots ha₀_ne]; simp
      linarith
    · have hd0 : φ.discr = 0 := by
        rw [show φ = C a₀ * (X - C A) * (X - C A) * (X - C A) by rw [hfac]; ring,
          discr_C_mul_prod_three_roots ha₀_ne]; simp
      linarith
  · exact ⟨fun _ ↦ hd, fun _ ↦ hII⟩
  · exact ⟨fun h2 ↦ absurd h2 (fun h ↦ not_caseII_and_caseIII h hIII), fun h ↦ by linarith⟩
/-- Case `(III)` holds iff `φ` has a simple root `A` and double root `B` with `A < B`. -/
theorem posDomain_eq_caseIII_iff {φ : R[X]} (hφ : IsPosCubic φ) :
    (∃ A B : R, A < B ∧ posDomain φ = Set.Ioo A B ∪ Set.Ioi B) ↔
      ∃ A B : R, A < B ∧ φ = C φ.leadingCoeff * (X - C A) * (X - C B) ^ 2 := by
  refine ⟨fun h3 ↦ ?_, fun ⟨A, B, hAB, hfac⟩ ↦
    ⟨A, B, hAB, hfac ▸ (posDomain_of_simple_lt_double hφ.leadingCoeff_pos hAB).1⟩⟩
  rcases cubic_posDomain_cases hφ with ⟨_, hI⟩ | ⟨_, hII⟩ | ⟨_, hR, _⟩ <;>
    [exact False.elim (not_caseI_and_caseIII hI h3);
     exact False.elim (not_caseII_and_caseIII hII h3); exact hR]
/-- Case `(I)` holds when `φ.discr < 0`. -/
theorem posDomain_eq_caseI_of_discr_lt_zero {φ : R[X]} (hφ : IsPosCubic φ) (hd : φ.discr < 0) :
    ∃ A : R, φ.IsRoot A ∧ posDomain φ = Set.Ioi A ∧ nonnegDomain φ = Set.Ici A := by
  set a₀ : R := φ.leadingCoeff; have ha₀_pos : 0 < a₀ := hφ.leadingCoeff_pos
  rcases exists_factor_of_isPosCubic hφ with ⟨A, b, c, hq, hfac⟩ | ⟨r₁, r₂, r₃, _, _, hfac⟩
  · refine ⟨A, by rw [hfac]; simp, hfac ▸ posDomain_of_linear_mul_irreducible ha₀_pos hq⟩
  · have hdnn : 0 ≤ φ.discr := by
      nth_rw 1 [hfac]; rw [discr_C_mul_prod_three_roots ha₀_pos.ne']; positivity
    exact absurd hd hdnn.not_gt

end RealClosedClassification
end Classification

/-! ### 3. Elliptic Curves, Shifted Form, and Concrete Curve Families -/

section EllipticAndExamples

section AlgebraBridge
variable {R : Type*} [CommRing R]
/-- The short Weierstrass cubic $X^3 + a X + b$ over a commutative ring. -/
noncomputable def shortWeierstrassPoly (a b : R) : R[X] := X ^ 3 + C a * X + C b
lemma shortWeierstrassPoly_def (a b : R) : shortWeierstrassPoly a b = X ^ 3 + C a * X + C b := rfl
@[simp, grind =] lemma eval_shortWeierstrassPoly (a b x : R) :
    (shortWeierstrassPoly a b).eval x = x ^ 3 + a * x + b := by simp [shortWeierstrassPoly]
@[simp] lemma monic_shortWeierstrassPoly (a b : R) : (shortWeierstrassPoly a b).Monic := by
  rw [show shortWeierstrassPoly a b = (Cubic.mk (1 : R) 0 a b).toPoly by
    simp [shortWeierstrassPoly, Cubic.toPoly]]; exact Cubic.monic_of_a_eq_one'
@[simp] lemma natDegree_shortWeierstrassPoly [Nontrivial R] (a b : R) :
    (shortWeierstrassPoly a b).natDegree = 3 := by
  rw [show shortWeierstrassPoly a b = (Cubic.mk (1 : R) 0 a b).toPoly by
    simp [shortWeierstrassPoly, Cubic.toPoly]]; exact Cubic.natDegree_of_a_ne_zero' one_ne_zero
/-- `shortWeierstrassPoly a b` is a positive-leading cubic whenever `(0 : R) < 1`. -/
lemma isPosCubic_shortWeierstrassPoly [Preorder R] [NeZero (1 : R)]
    (h01 : (0 : R) < 1) (a b : R) : IsPosCubic (shortWeierstrassPoly a b) := by
  have : Nontrivial R := ⟨⟨1, 0, NeZero.ne 1⟩⟩
  exact ⟨natDegree_shortWeierstrassPoly a b, by
    rw [(monic_shortWeierstrassPoly a b).leadingCoeff]; exact h01⟩
/-- The Mathlib affine Weierstrass curve for $y^2 = x^3 + a x + b$. -/
def shortWeierstrassCurve (a b : R) : WeierstrassCurve.Affine R := ⟨0, 0, 0, a, b⟩
lemma shortWeierstrassCurve_def (a b : R) : shortWeierstrassCurve a b = ⟨0, 0, 0, a, b⟩ := rfl
/-- Short normal form instance for `shortWeierstrassCurve a b`. -/
instance instIsShortNF_shortWeierstrassCurve (a b : R) :
    (shortWeierstrassCurve a b).IsShortNF := ⟨rfl, rfl, rfl⟩
/-- `(x, y)` lies in `locus (shortWeierstrassPoly a b)` iff it satisfies the affine Weierstrass
equation. -/
theorem mem_locus_shortWeierstrass_iff_equation (a b x y : R) :
    (x, y) ∈ locus (shortWeierstrassPoly a b) ↔ (shortWeierstrassCurve a b).Equation x y := by
  simp only [mem_locus_iff, eval_shortWeierstrassPoly, shortWeierstrassCurve,
    WeierstrassCurve.Affine.equation_iff]; ring_nf
/-- Discriminant formula $\Delta = -16(4a^3 + 27b^2)$ for `shortWeierstrassCurve a b`. -/
theorem shortWeierstrassCurve_Δ (a b : R) :
    (shortWeierstrassCurve a b).Δ = -16 * (4 * a ^ 3 + 27 * b ^ 2) := by
  rw [WeierstrassCurve.Δ_of_isCharNeTwoNF (shortWeierstrassCurve a b), shortWeierstrassCurve_def]
  ring
/-- Polynomial discriminant `-(4a^3 + 27b^2)` of `shortWeierstrassPoly a b`. -/
@[simp] theorem shortWeierstrassPoly_discr (a b : R) :
    (shortWeierstrassPoly a b).discr = -(4 * a ^ 3 + 27 * b ^ 2) := by
  nontriviality R
  rw [show shortWeierstrassPoly a b = (Cubic.mk (1 : R) 0 a b).toPoly by
    simp [shortWeierstrassPoly, Cubic.toPoly], Cubic.toPoly_discr one_ne_zero, Cubic.discr]; ring
/-- Relates Weierstrass and polynomial discriminants: $\Delta = 16\,\mathrm{discr}(\phi)$. -/
theorem shortWeierstrassCurve_Δ_eq_sixteen_mul_discr (a b : R) :
    (shortWeierstrassCurve a b).Δ = 16 * (shortWeierstrassPoly a b).discr := by
  rw [shortWeierstrassCurve_Δ, shortWeierstrassPoly_discr]; ring
/-- Identifies `W.polynomial` and `W.Δ` with `curvePoly` and polynomial discriminant when `W` is
in characteristic-$\neq 2$ normal form. -/
theorem weierstrass_charNeTwoNF_bridge (W : WeierstrassCurve.Affine R) [W.IsCharNeTwoNF] :
    W.polynomial = curvePoly (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆) ∧
      W.Δ = 16 * (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆).discr := by
  constructor
  · rw [WeierstrassCurve.Affine.polynomial, curvePoly_def, W.a₁_of_isCharNeTwoNF,
      W.a₃_of_isCharNeTwoNF]; simp only [map_zero, zero_mul, add_zero]
  · nontriviality R
    have h : X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆ =
        (Cubic.mk (1 : R) W.a₂ W.a₄ W.a₆).toPoly := by simp [Cubic.toPoly]
    rw [h, Cubic.toPoly_discr one_ne_zero, Cubic.discr, W.Δ_of_isCharNeTwoNF]; ring
/-- The shifted cubic $(X - A)((X + A / 2)^2 + c)$ over a field. -/
noncomputable def shiftedCubicPoly {F : Type*} [Field F] (A c : F) : F[X] :=
  (X - C A) * ((X + C (A / 2)) ^ 2 + C c)
lemma shiftedCubicPoly_def {F : Type*} [Field F] (A c : F) :
    shiftedCubicPoly A c = (X - C A) * ((X + C (A / 2)) ^ 2 + C c) := rfl
@[simp, grind =] lemma eval_shiftedCubicPoly {F : Type*} [Field F] (A c x : F) :
    (shiftedCubicPoly A c).eval x = (x - A) * ((x + A / 2) ^ 2 + c) := by simp [shiftedCubicPoly]

end AlgebraBridge

section NonsingularityAndShifted
/-- Every point on $y^2 = x^3 + a x + b$ is nonsingular iff $\Delta_E \neq 0$ (`char ≠ 2, 3`). -/
theorem shortWeierstrass_forall_nonsingular_iff_Δ_ne_zero {F : Type*} [Field F]
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (a b : F) :
    (∀ x y : F, (x, y) ∈ locus (shortWeierstrassPoly a b) →
        (shortWeierstrassCurve a b).Nonsingular x y) ↔
      (shortWeierstrassCurve a b).Δ ≠ 0 := by
  refine ⟨fun hns hΔ ↦ ?_, fun hΔ x y hm ↦
    ((shortWeierstrassCurve a b).equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp
      ((mem_locus_shortWeierstrass_iff_equation a b x y).mp hm)⟩
  have h16 : (16 : F) ≠ 0 := by rw [show (16 : F) = 2 ^ 4 by norm_num]; exact pow_ne_zero 4 h2
  rw [shortWeierstrassCurve_Δ, neg_mul, neg_eq_zero, mul_eq_zero, or_iff_right h16] at hΔ
  by_cases ha : a = 0
  · have hb : b = 0 := by
      have h27 : (27 : F) ≠ 0 := by rw [show (27 : F) = 3 ^ 3 by norm_num]; exact pow_ne_zero 3 h3
      rw [ha, zero_pow three_ne_zero, mul_zero, zero_add, mul_eq_zero, or_iff_right h27] at hΔ
      exact (pow_eq_zero_iff two_ne_zero).mp hΔ
    have h0 := hns 0 0 (by simp [ha, hb])
    simp [shortWeierstrassCurve, WeierstrassCurve.Affine.nonsingular_iff, ha] at h0
  · set r : F := -(3 * b) / (2 * a)
    have hr_der : 3 * r ^ 2 + a = 0 := by dsimp [r]; field_simp [h2, ha]; linear_combination hΔ
    have hr_root : r ^ 3 + a * r + b = 0 := by
      dsimp [r]; field_simp [h2, ha]; linear_combination -b * hΔ
    have h0 := hns r 0 (by simp [hr_root])
    simp only [shortWeierstrassCurve, WeierstrassCurve.Affine.nonsingular_iff, zero_mul,
      mul_zero, add_zero, sub_zero, neg_zero, not_true_eq_false, or_false, ne_eq] at h0
    exact h0.2 (by linear_combination -hr_der)
/-- A short Weierstrass cubic with $\Delta < 0$ falls into Case (I) over an ordered real closed
field. -/
theorem posDomain_shortWeierstrass_of_Δ_neg {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R] {a b : R} (hΔ : (shortWeierstrassCurve a b).Δ < 0) :
    ∃ A : R, (shortWeierstrassPoly a b).IsRoot A ∧
      posDomain (shortWeierstrassPoly a b) = Set.Ioi A ∧
      nonnegDomain (shortWeierstrassPoly a b) = Set.Ici A :=
  posDomain_eq_caseI_of_discr_lt_zero (isPosCubic_shortWeierstrassPoly one_pos a b)
    (by have := shortWeierstrassCurve_Δ_eq_sixteen_mul_discr a b; linarith)
/-- A short Weierstrass cubic with $\Delta > 0$ falls into Case (II) over an ordered real closed
field. -/
theorem posDomain_shortWeierstrass_of_Δ_pos {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R] {a b : R} (hΔ : 0 < (shortWeierstrassCurve a b).Δ) :
    ∃ A₁ B₁ A₂ : R, A₁ < B₁ ∧ B₁ < A₂ ∧
      posDomain (shortWeierstrassPoly a b) = Set.Ioo A₁ B₁ ∪ Set.Ioi A₂ :=
  (posDomain_eq_caseII_iff_discr_pos (isPosCubic_shortWeierstrassPoly one_pos a b)).mpr
    (by have := shortWeierstrassCurve_Δ_eq_sixteen_mul_discr a b; linarith)
/-- Factors $X^3 + a X + b$ around a real root $A$ into shifted form $(X - A)((X + A/2)^2 + c)$
when `2 ≠ 0`. -/
theorem shortWeierstrassPoly_eq_shifted {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) {a b A : F}
    (hA : (shortWeierstrassPoly a b).IsRoot A) :
    b = -(A ^ 3 + a * A) ∧
      shortWeierstrassPoly a b = shiftedCubicPoly A (a + 3 / 4 * A ^ 2) := by
  have hb : b = -(A ^ 3 + a * A) := by
    have h0 : A ^ 3 + a * A + b = 0 := by simpa using hA
    calc b = (A ^ 3 + a * A + b) - (A ^ 3 + a * A) := by ring
      _ = -(A ^ 3 + a * A) := by rw [h0, zero_sub]
  refine ⟨hb, ?_⟩; rw [shortWeierstrassPoly, shiftedCubicPoly, hb]
  have h4 : (4 : F) ≠ 0 := by rw [show (4 : F) = 2 ^ 2 by norm_num]; exact pow_ne_zero 2 h2
  have hc1 : C (A / 2) * 2 = C A := by rw [← C_ofNat, ← C_mul, div_mul_cancel₀ _ h2]
  have hc2 : C (A / 2) ^ 2 + C (3 / 4 * A ^ 2) = C (A ^ 2) := by
    rw [← C_pow, ← C_add]; congr 1; field_simp [h2, h4]; ring
  calc X ^ 3 + C a * X + C (-(A ^ 3 + a * A))
      = (X - C A) * (X ^ 2 + C A * X + C (A ^ 2) + C a) := by
        simp only [C_neg, C_add, C_mul, C_pow]; ring
    _ = (X - C A) * ((X + C (A / 2)) ^ 2 + C (a + 3 / 4 * A ^ 2)) := by
        have hsq : (X + C (A / 2)) ^ 2 + C (a + 3 / 4 * A ^ 2) =
            X ^ 2 + C A * X + C (A ^ 2) + C a := by
          rw [add_sq, C_add]; linear_combination X * hc1 + hc2
        rw [hsq]
/-- Relates the discriminant term $4a^3 + 27b^2$ of a shifted cubic to $c(2c + \frac{9}{2} A^2)^2$
when `2 ≠ 0`. -/
theorem discriminant_shifted {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) (A c : F) :
    let a := c - 3 / 4 * A ^ 2; let b := -(A ^ 3 + a * A)
    4 * a ^ 3 + 27 * b ^ 2 = c * (2 * c + 9 / 2 * A ^ 2) ^ 2 := by
  dsimp only
  have h4 : (4 : F) ≠ 0 := by rw [show (4 : F) = 2 ^ 2 by norm_num]; exact pow_ne_zero 2 h2
  field_simp [h2, h4]; ring
/-- When $c > 0$, `shiftedCubicPoly A c` has positive domain $(A, \infty)$ and positive
discriminant term. -/
theorem posDomain_shifted_of_pos {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {A c : R} (hc : 0 < c) :
    posDomain (shiftedCubicPoly A c) = Set.Ioi A ∧
      4 * (c - 3 / 4 * A ^ 2) ^ 3 + 27 * (-(A ^ 3 + (c - 3 / 4 * A ^ 2) * A)) ^ 2 > 0 := by
  refine ⟨?_, by rw [discriminant_shifted two_ne_zero A c]
                 exact mul_pos hc (sq_pos_of_pos (by positivity))⟩
  ext x; simp only [mem_posDomain_iff, eval_shiftedCubicPoly, Set.mem_Ioi]
  rw [mul_pos_iff_of_pos_right (add_pos_of_nonneg_of_pos (sq_nonneg _) hc), sub_pos]
/-- When $c < 0$ and $c \neq -\frac{9}{4} A^2$, `shiftedCubicPoly A c` falls into Case (II) over an
ordered real closed field. -/
theorem posDomain_shifted_of_neg {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    [IsRealClosed R] {A c : R} (hc : c < 0) (hne : c ≠ -9 / 4 * A ^ 2) :
    ∃ A₁ B₁ A₂ : R, A₁ < B₁ ∧ B₁ < A₂ ∧
      posDomain (shiftedCubicPoly A c) = Set.Ioo A₁ B₁ ∪ Set.Ioi A₂ := by
  have hqm : ((X + C (A / 2)) ^ 2 + C c : R[X]).Monic := ((monic_X_add_C (A / 2)).pow 2).add_of_left
    (by rw [degree_pow, degree_X_add_C]; exact lt_of_le_of_lt degree_C_le (by decide))
  have hdeg : (shiftedCubicPoly A c).natDegree = 3 := by
    rw [shiftedCubicPoly, natDegree_mul (X_sub_C_ne_zero A) hqm.ne_zero, natDegree_X_sub_C,
      natDegree_add_C, natDegree_pow, natDegree_X_add_C, mul_one]
  refine (posDomain_eq_caseII_iff_discr_pos ⟨hdeg, by
    rw [(show (shiftedCubicPoly A c).Monic from (monic_X_sub_C A).mul hqm).leadingCoeff]
    exact zero_lt_one⟩).mpr ?_
  have heq : shiftedCubicPoly A c = shortWeierstrassPoly (c - 3 / 4 * A ^ 2)
      (-(A ^ 3 + (c - 3 / 4 * A ^ 2) * A)) := by
    have h := (shortWeierstrassPoly_eq_shifted two_ne_zero (a := c - 3 / 4 * A ^ 2)
      (b := -(A ^ 3 + (c - 3 / 4 * A ^ 2) * A)) (A := A) (by simp)).2
    rw [sub_add_cancel] at h; exact h.symm
  rw [heq, shortWeierstrassPoly_discr, discriminant_shifted two_ne_zero A c]
  linarith [mul_neg_of_neg_of_pos hc (sq_pos_of_ne_zero (show 2 * c + 9 / 2 * A ^ 2 ≠ 0
    from fun h0 ↦ hne (by linarith)))]
/-- Sharpness counterexample for `paper_OPs_cubic.tex` line 304 ($c = -\frac{9}{4} A^2$). -/
theorem shifted_neg_nonElliptic_counterexample :
    (shiftedCubicPoly (2 : ℝ) (-9) = (X + C 4) * (X - C 2) ^ 2 ∧
        posDomain (shiftedCubicPoly (2 : ℝ) (-9)) = Set.Ioo (-4) 2 ∪ Set.Ioi 2) ∧
      (shiftedCubicPoly (-2 : ℝ) (-9) = (X + C 2) ^ 2 * (X - C 4) ∧
        posDomain (shiftedCubicPoly (-2 : ℝ) (-9)) = Set.Ioi 4 ∧
        ((-2 : ℝ), (0 : ℝ)) ∈ locus (shiftedCubicPoly (-2 : ℝ) (-9))) := by
  have h1 : shiftedCubicPoly (2 : ℝ) (-9) = (X + C 4) * (X - C 2) ^ 2 := by
    rw [shiftedCubicPoly_def]; simp only [show (2 : ℝ) / 2 = 1 by norm_num, C_neg, C_ofNat, C_1]
    ring
  have h2 : shiftedCubicPoly (-2 : ℝ) (-9) = (X + C 2) ^ 2 * (X - C 4) := by
    rw [shiftedCubicPoly_def]; simp only [show (-2 : ℝ) / 2 = -1 by norm_num, C_neg, C_ofNat, C_1]
    ring
  refine ⟨⟨h1, ?_⟩, ⟨h2, ?_, by simp [h2]⟩⟩
  · rw [show shiftedCubicPoly (2 : ℝ) (-9) = C 1 * (X - C (-4)) * (X - C 2) ^ 2 by
      rw [h1]; simp only [C_neg, C_1, C_ofNat, one_mul, sub_neg_eq_add]]
    exact (posDomain_of_simple_lt_double zero_lt_one (by norm_num : (-4 : ℝ) < 2)).1
  · rw [show shiftedCubicPoly (-2 : ℝ) (-9) = C 1 * (X - C (-2)) ^ 2 * (X - C 4) by
      rw [h2]; simp only [C_neg, C_1, C_ofNat, one_mul, sub_neg_eq_add]]
    exact (posDomain_of_double_lt_simple zero_lt_one (by norm_num : (-2 : ℝ) < 4)).1
/-- Concrete Case (I) elliptic curve witness $y^2 = x^3 - x + 1$ ($\Delta = -368$, nonsingular). -/
theorem ellipticOneComp_witness :
    let φ : ℝ[X] := shortWeierstrassPoly (-1) 1
    (shortWeierstrassCurve (-1 : ℝ) 1).Δ = -368 ∧
      (∀ x y : ℝ, (x, y) ∈ locus φ → (shortWeierstrassCurve (-1 : ℝ) 1).Nonsingular x y) ∧
      ∃ A : ℝ, φ.IsRoot A ∧ posDomain φ = Set.Ioi A := by
  have hΔ : (shortWeierstrassCurve (-1 : ℝ) 1).Δ = -368 := by rw [shortWeierstrassCurve_Δ]; norm_num
  obtain ⟨A, hA, hpos, _⟩ := posDomain_shortWeierstrass_of_Δ_neg (R := ℝ) (by rw [hΔ]; norm_num)
  exact ⟨hΔ, (shortWeierstrass_forall_nonsingular_iff_Δ_ne_zero two_ne_zero three_ne_zero _ _).mpr
    (by rw [hΔ]; norm_num), A, hA, hpos⟩
/-- Concrete Case (II) elliptic curve witness $y^2 = x^3 - 3x + 1$ ($\Delta = 1296$,
nonsingular). -/
theorem ellipticTwoComp_witness :
    let φ : ℝ[X] := shortWeierstrassPoly (-3) 1
    (shortWeierstrassCurve (-3 : ℝ) 1).Δ = 1296 ∧
      (∀ x y : ℝ, (x, y) ∈ locus φ → (shortWeierstrassCurve (-3 : ℝ) 1).Nonsingular x y) ∧
      ∃ A₁ B₁ A₂ : ℝ, A₁ < B₁ ∧ B₁ < A₂ ∧ posDomain φ = Set.Ioo A₁ B₁ ∪ Set.Ioi A₂ := by
  have hΔ : (shortWeierstrassCurve (-3 : ℝ) 1).Δ = 1296 := by rw [shortWeierstrassCurve_Δ]; norm_num
  exact ⟨hΔ, (shortWeierstrass_forall_nonsingular_iff_Δ_ne_zero two_ne_zero three_ne_zero _ _).mpr
    (by rw [hΔ]; norm_num), posDomain_shortWeierstrass_of_Δ_pos (R := ℝ) (by rw [hΔ]; norm_num)⟩
/-- Nodal cubic witnesses $y^2 = a(x^3 - bx^2)$ (Case (I) with isolated acnode) and
$y^2 = x^2(x + 1)$ (Case (III)). -/
theorem nodalCubic_witness :
    (∀ {a b : ℝ}, 0 < a → 0 < b →
        posDomain (C a * (X ^ 3 - C b * X ^ 2)) = Set.Ioi b ∧
        nonnegDomain (C a * (X ^ 3 - C b * X ^ 2)) = insert 0 (Set.Ici b)) ∧
      (posDomain ((X ^ 2 : ℝ[X]) * (X + 1)) = Set.Ioo (-1) 0 ∪ Set.Ioi 0 ∧
        nonnegDomain ((X ^ 2 : ℝ[X]) * (X + 1)) = Set.Ici (-1) ∧
        (shortWeierstrassCurve (0 : ℝ) 0).Δ = 0) := by
  refine ⟨fun {a b} ha hb ↦ ?_, ?_, ?_, by rw [shortWeierstrassCurve_Δ]; norm_num⟩
  · rw [show C a * (X ^ 3 - C b * X ^ 2) = C a * (X - C 0) ^ 2 * (X - C b) by simp; ring]
    exact posDomain_of_double_lt_simple ha hb
  · rw [show (X ^ 2 : ℝ[X]) * (X + 1) = C 1 * (X - C (-1)) * (X - C 0) ^ 2 by simp; ring]
    exact (posDomain_of_simple_lt_double zero_lt_one (by norm_num : (-1 : ℝ) < 0)).1
  · rw [show (X ^ 2 : ℝ[X]) * (X + 1) = C 1 * (X - C (-1)) * (X - C 0) ^ 2 by simp; ring]
    exact (posDomain_of_simple_lt_double zero_lt_one (by norm_num : (-1 : ℝ) < 0)).2
/-- Teardrop cubic $4a^2 y^2 = (x - a)^2(x + a)$ lies in Case (III) and inside the unit disk for
$a = 1$. -/
theorem teardropCubic_mem_unitDisk :
    (∀ {a : ℝ}, 0 < a → posDomain (C (1 / (4 * a ^ 2)) * (X - C a) ^ 2 * (X + C a)) =
        Set.Ioo (-a) a ∪ Set.Ioi a) ∧
      (∀ x y : ℝ, 4 * y ^ 2 = (x - 1) ^ 2 * (x + 1) → -1 ≤ x → x ≤ 1 → x ^ 2 + y ^ 2 ≤ 1) := by
  refine ⟨fun {a} ha ↦ ?_, fun x y hxy hx1 hx2 ↦ ?_⟩
  · rw [show C (1 / (4 * a ^ 2)) * (X - C a) ^ 2 * (X + C a) =
      C (1 / (4 * a ^ 2)) * (X - C (-a)) * (X - C a) ^ 2 by simp only [C_neg]; ring]
    exact (posDomain_of_simple_lt_double (by positivity) (by linarith : -a < a)).1
  · have h4 : 4 * (x ^ 2 + y ^ 2 - 1) = (x + 3) * (x - 1) * (x + 1) := by linear_combination hxy
    nlinarith [mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
      (by linarith : 0 ≤ x + 3) (by linarith : x - 1 ≤ 0)) (by linarith : 0 ≤ x + 1)]
/-- Cuspidal cubic $y^2 = x^3$ has $\Delta = 0$, positive domain $(0, \infty)$, and singular point
`(0, 0)`. -/
theorem cuspidalCubic_witness :
    (shortWeierstrassCurve (0 : ℝ) 0).Δ = 0 ∧
      posDomain (shortWeierstrassPoly (0 : ℝ) 0) = Set.Ioi 0 ∧
      ¬ (shortWeierstrassCurve (0 : ℝ) 0).Nonsingular 0 0 := by
  refine ⟨by rw [shortWeierstrassCurve_Δ]; norm_num, ?_,
    by simp [shortWeierstrassCurve, WeierstrassCurve.Affine.nonsingular_iff]⟩
  rw [show shortWeierstrassPoly (0 : ℝ) 0 = C 1 * (X - C 0) ^ 3 by simp [shortWeierstrassPoly]]
  exact (posDomain_of_triple_root zero_lt_one).1
/-- Acnodal cubic $y^2 = x^2(x - 1)$ has positive domain $(1, \infty)$ and isolated point `(0, 0)`.
-/
theorem acnodeCubic_witness :
    posDomain ((X ^ 2 : ℝ[X]) * (X - 1)) = Set.Ioi 1 ∧
      nonnegDomain ((X ^ 2 : ℝ[X]) * (X - 1)) = insert 0 (Set.Ici 1) := by
  rw [show (X ^ 2 : ℝ[X]) * (X - 1) = C 1 * (X - C 0) ^ 2 * (X - C 1) by simp]
  exact posDomain_of_double_lt_simple zero_lt_one zero_lt_one

end NonsingularityAndShifted
end EllipticAndExamples

end Papers.arxiv_2011_10884
