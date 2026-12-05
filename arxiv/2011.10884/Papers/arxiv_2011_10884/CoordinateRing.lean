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

public import Papers.arxiv_2011_10884.CubicCurve
public import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.Algebra.Polynomial.Cubic.Basic

/-!
# Coordinate Ring and Polynomial Filtration on Planar Cubic Curves

Formalizes the algebraic coordinate ring $R[X][Y] / \langle Y^2 - \phi(X) \rangle$, its free
$\{1, y\}$-decomposition over $R[X]$, the bivariate quotient isomorphism, point evaluation on
$\gamma$, the degree filtration $\Pi_n(\gamma)$, the basis complement $\mathcal{B}_n$, and
$\dim \mathcal{V}_n$ from Sections 2.2 and 3.1 of Fasondini, Olver, and Xu,
*Orthogonal polynomials on planar cubic curves*
(`paper_OPs_cubic.tex`).

## Main declarations

- **Ring & $\{1, y\}$-decomposition**: `CoordinateRing`, `x`, `y`, `y_sq`, `evenPart`, `oddPart`,
  `evenPart_add_oddPart_mul_y`, `linearEquivProd`, `basis`.
- **Bivariate quotient & evaluation**: `mvToCoordinateRing`, `bivariateQuotientIdeal`,
  `mvQuotientEquivCoordinateRing`, `evalPoint`, `evalPoint_injective_of_isPosCubic`.
- **Polynomial filtration $\Pi_n(\gamma)$**: `polySubspace`, `xBound`, `yBound`,
  `mem_polySubspace_iff`, `polySubspaceEquivDegreeLT`, `finrank_polySubspace_zero`,
  `finrank_polySubspace`.
- **Monomial basis $\mathcal{B}_n$ & $\dim \mathcal{V}_n$**: `basisMonomialsBn`,
  `isCompl_polySubspace_span_even_deg`, `isCompl_polySubspace_span_odd_deg`,
  `isCompl_polySubspace_span_Bn`, `finrank_polySubspace_quot_one`, `finrank_polySubspace_quot`,
  `finrank_eq_of_isCompl_polySubspace`.
- **Witnesses**: `polySubspace_elliptic_witness`, `isCompl_polySubspace_Bn_witness`,
  `quadratic_counterexample_finrank_lt_six`.

## Source correspondence

- `paper_OPs_cubic.tex` §2.2 (Proposition 2.1): `CoordinateRing`, `x`, `y`, `evenPart`,
  `oddPart`, `linearEquivProd`, `basis`, `mvQuotientEquivCoordinateRing`, `polySubspace`,
  `mem_polySubspace_iff`, `polySubspaceEquivDegreeLT`, `basisMonomialsBn`,
  `isCompl_polySubspace_span_Bn`, `finrank_polySubspace_quot_one`, `finrank_polySubspace_quot`.
- `paper_OPs_cubic.tex` §3.1 (Eq. (3.1)): `polySubspace`, `finrank_polySubspace_zero`,
  `finrank_polySubspace`, `evalPoint`, `evalPoint_injective_of_isPosCubic`.
-/

@[expose] public section

open Polynomial
open scoped Polynomial.Bivariate

namespace Papers.arxiv_2011_10884

/-! ### 1. Coordinate Ring and `{1, y}` Decomposition -/

section RingDecomposition
variable {R : Type*} [CommRing R]

/-- The algebraic coordinate ring $R[X][Y] / \langle Y^2 - \phi(X) \rangle$. -/
abbrev CoordinateRing (φ : R[X]) : Type _ := AdjoinRoot (curvePoly φ)

/-- The coordinate function $x$ in `CoordinateRing φ`. -/
noncomputable def x (φ : R[X]) : CoordinateRing φ := algebraMap R[X] (CoordinateRing φ) X

/-- Definitional unfolding of `x`. -/
lemma x_def (φ : R[X]) : x φ = algebraMap R[X] (CoordinateRing φ) X := rfl

/-- The coordinate function $y$ in `CoordinateRing φ`, satisfying $y^2 = \phi(x)$. -/
noncomputable def y (φ : R[X]) : CoordinateRing φ := AdjoinRoot.root (curvePoly φ)

/-- Definitional unfolding of `y`. -/
lemma y_def (φ : R[X]) : y φ = AdjoinRoot.root (curvePoly φ) := rfl

/-- The defining relation $y^2 = \phi(x)$ in `CoordinateRing φ`. -/
@[simp] lemma y_sq (φ : R[X]) : y φ ^ 2 = algebraMap R[X] (CoordinateRing φ) φ := by
  have hmk : y φ ^ 2 - algebraMap R[X] (CoordinateRing φ) φ =
      AdjoinRoot.mk (curvePoly φ) (Y ^ 2 - C φ) := by
    rw [y_def, AdjoinRoot.root, AdjoinRoot.algebraMap_eq, AdjoinRoot.of]; simp [map_sub, map_pow]
  rw [← curvePoly_def, AdjoinRoot.mk_self] at hmk; exact sub_eq_zero.mp hmk

/-- $R[X]$-linear projection extracting the coefficient of $1$ in `{1, y}` coordinates. -/
noncomputable def evenPart (φ : R[X]) : CoordinateRing φ →ₗ[R[X]] R[X] :=
  (Polynomial.lcoeff R[X] 0).comp (AdjoinRoot.modByMonicHom (monic_curvePoly φ))

/-- $R[X]$-linear projection extracting the coefficient of $y$ in `{1, y}` coordinates. -/
noncomputable def oddPart (φ : R[X]) : CoordinateRing φ →ₗ[R[X]] R[X] :=
  (Polynomial.lcoeff R[X] 1).comp (AdjoinRoot.modByMonicHom (monic_curvePoly φ))

/-- Definitional unfolding of `evenPart`. -/
lemma evenPart_def (φ : R[X]) : evenPart φ =
    (Polynomial.lcoeff R[X] 0).comp (AdjoinRoot.modByMonicHom (monic_curvePoly φ)) := rfl

/-- Definitional unfolding of `oddPart`. -/
lemma oddPart_def (φ : R[X]) : oddPart φ =
    (Polynomial.lcoeff R[X] 1).comp (AdjoinRoot.modByMonicHom (monic_curvePoly φ)) := rfl

/-- Evaluation formula for `evenPart` via `AdjoinRoot.modByMonicHom`. -/
lemma evenPart_apply (φ : R[X]) (z : CoordinateRing φ) :
    evenPart φ z = (AdjoinRoot.modByMonicHom (monic_curvePoly φ) z).coeff 0 := rfl

/-- Evaluation formula for `oddPart` via `AdjoinRoot.modByMonicHom`. -/
lemma oddPart_apply (φ : R[X]) (z : CoordinateRing φ) :
    oddPart φ z = (AdjoinRoot.modByMonicHom (monic_curvePoly φ) z).coeff 1 := rfl

/-- Decomposition $z = \mathrm{evenPart}\,z + (\mathrm{oddPart}\,z) y$ in `CoordinateRing φ`. -/
theorem evenPart_add_oddPart_mul_y (φ : R[X]) (z : CoordinateRing φ) :
    algebraMap R[X] (CoordinateRing φ) (evenPart φ z) +
      algebraMap R[X] (CoordinateRing φ) (oddPart φ z) * y φ = z := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact @Subsingleton.elim _ AdjoinRoot.mk_surjective.subsingleton _ _
  · induction z using AdjoinRoot.induction_on with | _ p =>
    let r := p %ₘ curvePoly φ
    have hr_deg : r.degree < 2 := by
      have h := degree_modByMonic_lt p (monic_curvePoly φ)
      rwa [degree_eq_natDegree (monic_curvePoly φ).ne_zero, natDegree_curvePoly] at h
    have hr_nd : r.natDegree < 2 := by
      by_cases hr0 : r = 0 <;> [simp [hr0]; exact (natDegree_lt_iff_degree_lt hr0).mpr hr_deg]
    have hr_eq : r = C (r.coeff 0) + C (r.coeff 1) * Y := by
      ext k
      rcases k with _ | _ | k
      · simp
      · simp
      · simp [coeff_eq_zero_of_natDegree_lt (by omega : r.natDegree < k + 1 + 1)]
    have hmk : AdjoinRoot.mk (curvePoly φ) p = AdjoinRoot.mk (curvePoly φ) r := by
      dsimp [r]; rw [AdjoinRoot.mk_eq_mk, modByMonic_eq_sub_mul_div, sub_sub_cancel]
      exact dvd_mul_right _ _
    rw [evenPart_apply, oddPart_apply, AdjoinRoot.modByMonicHom_mk]
    change AdjoinRoot.mk (curvePoly φ) (C (r.coeff 0)) +
        AdjoinRoot.mk (curvePoly φ) (C (r.coeff 1)) * AdjoinRoot.mk (curvePoly φ) Y =
        AdjoinRoot.mk (curvePoly φ) p
    rw [← map_mul, ← map_add, ← hr_eq, ← hmk]

private lemma modByMonic_C_add_C_mul_Y [Nontrivial R] (φ p q : R[X]) :
    (C p + C q * Y) %ₘ curvePoly φ = C p + C q * Y := by
  refine (modByMonic_eq_self_iff (monic_curvePoly φ)).mpr ?_
  have hdeg : (curvePoly φ).degree = 2 := by
    rw [degree_eq_natDegree (monic_curvePoly φ).ne_zero, natDegree_curvePoly]; rfl
  rw [hdeg]; exact lt_of_le_of_lt (degree_add_le _ _)
    (max_lt (degree_C_le.trans_lt (by decide)) ((degree_C_mul_X_le q).trans_lt (by decide)))

/-- `evenPart` extracts `p` from `algebraMap R[X] (CoordinateRing φ) p + algebraMap ... q * y φ`. -/
theorem evenPart_algebraMap_add_mul_y (φ p q : R[X]) :
    evenPart φ (algebraMap R[X] (CoordinateRing φ) p +
      algebraMap R[X] (CoordinateRing φ) q * y φ) = p := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  · have hmk : algebraMap R[X] (CoordinateRing φ) p +
        algebraMap R[X] (CoordinateRing φ) q * y φ =
        AdjoinRoot.mk (curvePoly φ) (C p + C q * Y) := by simp [y_def, AdjoinRoot.algebraMap_eq]
    rw [evenPart_apply, hmk, AdjoinRoot.modByMonicHom_mk, modByMonic_C_add_C_mul_Y]; simp [coeff_C]

/-- `oddPart` extracts `q` from `algebraMap R[X] (CoordinateRing φ) p + algebraMap ... q * y φ`. -/
theorem oddPart_algebraMap_add_mul_y (φ p q : R[X]) :
    oddPart φ (algebraMap R[X] (CoordinateRing φ) p +
      algebraMap R[X] (CoordinateRing φ) q * y φ) = q := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  · have hmk : algebraMap R[X] (CoordinateRing φ) p +
        algebraMap R[X] (CoordinateRing φ) q * y φ =
        AdjoinRoot.mk (curvePoly φ) (C p + C q * Y) := by simp [y_def, AdjoinRoot.algebraMap_eq]
    rw [oddPart_apply, hmk, AdjoinRoot.modByMonicHom_mk, modByMonic_C_add_C_mul_Y]; simp [coeff_C]

/-- `evenPart` of `algebraMap R[X] (CoordinateRing φ) p` is `p`. -/
lemma evenPart_algebraMap (φ p : R[X]) :
    evenPart φ (algebraMap R[X] (CoordinateRing φ) p) = p := by
  simpa using evenPart_algebraMap_add_mul_y φ p 0

/-- `oddPart` of `algebraMap R[X] (CoordinateRing φ) p` is `0`. -/
lemma oddPart_algebraMap (φ p : R[X]) :
    oddPart φ (algebraMap R[X] (CoordinateRing φ) p) = 0 := by
  simpa using oddPart_algebraMap_add_mul_y φ p 0

/-- `evenPart` of `algebraMap R[X] (CoordinateRing φ) q * y φ` is `0`. -/
lemma evenPart_algebraMap_mul_y (φ q : R[X]) :
    evenPart φ (algebraMap R[X] (CoordinateRing φ) q * y φ) = 0 := by
  simpa using evenPart_algebraMap_add_mul_y φ 0 q

/-- `oddPart` of `algebraMap R[X] (CoordinateRing φ) q * y φ` is `q`. -/
lemma oddPart_algebraMap_mul_y (φ q : R[X]) :
    oddPart φ (algebraMap R[X] (CoordinateRing φ) q * y φ) = q := by
  simpa using oddPart_algebraMap_add_mul_y φ 0 q

/-- `evenPart` of `AdjoinRoot.of (curvePoly φ) p` is `p`. -/
@[simp] lemma evenPart_of (φ p : R[X]) :
    evenPart φ (AdjoinRoot.of (curvePoly φ) p) = p :=
  evenPart_algebraMap φ p

/-- `oddPart` of `AdjoinRoot.of (curvePoly φ) p` is `0`. -/
@[simp] lemma oddPart_of (φ p : R[X]) :
    oddPart φ (AdjoinRoot.of (curvePoly φ) p) = 0 :=
  oddPart_algebraMap φ p

/-- `evenPart` of `AdjoinRoot.of (curvePoly φ) q * y φ` is `0`. -/
@[simp] lemma evenPart_of_mul_y (φ q : R[X]) :
    evenPart φ (AdjoinRoot.of (curvePoly φ) q * y φ) = 0 :=
  evenPart_algebraMap_mul_y φ q

/-- `oddPart` of `AdjoinRoot.of (curvePoly φ) q * y φ` is `q`. -/
@[simp] lemma oddPart_of_mul_y (φ q : R[X]) :
    oddPart φ (AdjoinRoot.of (curvePoly φ) q * y φ) = q :=
  oddPart_algebraMap_mul_y φ q

/-- `evenPart` of `1` is `1`. -/
@[simp] lemma evenPart_one (φ : R[X]) : evenPart φ 1 = 1 := by
  simpa using evenPart_algebraMap φ 1

/-- `oddPart` of `1` is `0`. -/
@[simp] lemma oddPart_one (φ : R[X]) : oddPart φ 1 = 0 := by
  simpa using oddPart_algebraMap φ 1

/-- `evenPart` of `x φ` is `X`. -/
@[simp] lemma evenPart_x (φ : R[X]) : evenPart φ (x φ) = X := by
  rw [x_def, evenPart_algebraMap]

/-- `oddPart` of `x φ` is `0`. -/
@[simp] lemma oddPart_x (φ : R[X]) : oddPart φ (x φ) = 0 := by
  rw [x_def, oddPart_algebraMap]

/-- `evenPart` of `y φ` is `0`. -/
@[simp] lemma evenPart_y (φ : R[X]) : evenPart φ (y φ) = 0 := by
  simpa using evenPart_algebraMap_mul_y φ 1

/-- `oddPart` of `y φ` is `1`. -/
@[simp] lemma oddPart_y (φ : R[X]) : oddPart φ (y φ) = 1 := by
  simpa using oddPart_algebraMap_mul_y φ 1

/-- Explicit $R[X]$-linear isomorphism `CoordinateRing φ ≃ₗ[R[X]] R[X] × R[X]`. -/
noncomputable def linearEquivProd (φ : R[X]) : CoordinateRing φ ≃ₗ[R[X]] R[X] × R[X] where
  toFun z := (evenPart φ z, oddPart φ z)
  invFun pq := algebraMap R[X] (CoordinateRing φ) pq.1 +
    algebraMap R[X] (CoordinateRing φ) pq.2 * y φ
  map_add' _ _ := by simp
  map_smul' _ _ := by simp
  left_inv z := evenPart_add_oddPart_mul_y φ z
  right_inv pq := Prod.ext (evenPart_algebraMap_add_mul_y φ pq.1 pq.2)
    (oddPart_algebraMap_add_mul_y φ pq.1 pq.2)

@[simp] lemma linearEquivProd_apply (φ : R[X]) (z : CoordinateRing φ) :
    linearEquivProd φ z = (evenPart φ z, oddPart φ z) := rfl

@[simp] lemma linearEquivProd_symm_apply (φ : R[X]) (pq : R[X] × R[X]) :
    (linearEquivProd φ).symm pq = algebraMap R[X] (CoordinateRing φ) pq.1 +
      algebraMap R[X] (CoordinateRing φ) pq.2 * y φ := rfl

/-- Free $R[X]$-module basis $\{1, y\}$ of `CoordinateRing φ`. -/
noncomputable def basis (φ : R[X]) : Module.Basis (Fin 2) R[X] (CoordinateRing φ) :=
  Module.Basis.ofEquivFun ((linearEquivProd φ).trans (LinearEquiv.finTwoArrow R[X] R[X]).symm)

@[simp] lemma basis_zero (φ : R[X]) : basis φ 0 = 1 := by
  apply (linearEquivProd φ).injective; ext <;> simp [basis, Module.Basis.ofEquivFun]

@[simp] lemma basis_one (φ : R[X]) : basis φ 1 = y φ := by
  apply (linearEquivProd φ).injective; ext <;> simp [basis, Module.Basis.ofEquivFun]

@[simp] lemma basis_repr_zero (φ : R[X]) (z : CoordinateRing φ) :
    (basis φ).repr z 0 = evenPart φ z := rfl

@[simp] lemma basis_repr_one (φ : R[X]) (z : CoordinateRing φ) :
    (basis φ).repr z 1 = oddPart φ z := rfl

end RingDecomposition

/-! ### 2. Bivariate Quotient Isomorphism and Point Evaluation -/

section BivariateQuotient
variable {R : Type*} [CommRing R]

/-- Canonical $R$-algebra homomorphism $R[X_0, X_1] \to \mathrm{CoordinateRing}\,\phi$ sending
$X_0 \mapsto x$ and $X_1 \mapsto y$. -/
noncomputable def mvToCoordinateRing (φ : R[X]) : MvPolynomial (Fin 2) R →ₐ[R] CoordinateRing φ :=
  MvPolynomial.aeval ![x φ, y φ]

/-- Definitional unfolding of `mvToCoordinateRing`. -/
lemma mvToCoordinateRing_def (φ : R[X]) :
    mvToCoordinateRing φ = MvPolynomial.aeval ![x φ, y φ] := rfl

@[simp] lemma mvToCoordinateRing_X_zero (φ : R[X]) :
    mvToCoordinateRing φ (MvPolynomial.X 0) = x φ := by simp [mvToCoordinateRing_def]

@[simp] lemma mvToCoordinateRing_X_one (φ : R[X]) :
    mvToCoordinateRing φ (MvPolynomial.X 1) = y φ := by simp [mvToCoordinateRing_def]

@[simp] lemma mvToCoordinateRing_aeval_X_zero (φ p : R[X]) :
    mvToCoordinateRing φ (Polynomial.aeval (MvPolynomial.X 0) p) =
      algebraMap R[X] (CoordinateRing φ) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a => rw [← C_mul_X_pow_eq_monomial]; simp [MvPolynomial.algebraMap_eq, x_def,
      IsScalarTower.algebraMap_apply R R[X] (CoordinateRing φ), map_mul, map_pow]

/-- Defining ideal $\langle X_1^2 - \phi(X_0) \rangle$ inside $R[X_0, X_1]$. -/
noncomputable def bivariateQuotientIdeal (φ : R[X]) : Ideal (MvPolynomial (Fin 2) R) :=
  Ideal.span {MvPolynomial.X 1 ^ 2 - Polynomial.aeval (MvPolynomial.X 0) φ}

/-- Definitional unfolding of `bivariateQuotientIdeal`. -/
lemma bivariateQuotientIdeal_def (φ : R[X]) : bivariateQuotientIdeal φ =
    Ideal.span {MvPolynomial.X 1 ^ 2 - Polynomial.aeval (MvPolynomial.X 0) φ} := rfl

/-- $R$-algebra isomorphism $R[X, Y] / \langle Y^2 - \phi(X) \rangle \simeq_R
\mathrm{CoordinateRing}\,\phi$. -/
noncomputable def mvQuotientEquivCoordinateRing (φ : R[X]) :
    (MvPolynomial (Fin 2) R ⧸ bivariateQuotientIdeal φ) ≃ₐ[R] CoordinateRing φ := by
  let Q := MvPolynomial (Fin 2) R ⧸ bivariateQuotientIdeal φ
  let q : MvPolynomial (Fin 2) R →ₐ[R] Q := Ideal.Quotient.mkₐ R (bivariateQuotientIdeal φ)
  let fwd : Q →ₐ[R] CoordinateRing φ :=
    Ideal.Quotient.liftₐ (bivariateQuotientIdeal φ) (mvToCoordinateRing φ) (by
      intro a ha; rw [bivariateQuotientIdeal_def, Ideal.mem_span_singleton] at ha
      obtain ⟨c, rfl⟩ := ha; simp [y_sq])
  let baseHom : R[X] →ₐ[R] Q := Polynomial.aeval (q (MvPolynomial.X 0))
  have hbase (p : R[X]) : baseHom p = q (Polynomial.aeval (MvPolynomial.X 0) p) := by
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ h₁ h₂ => simp [h₁, h₂]
    | monomial n a => rw [← C_mul_X_pow_eq_monomial]; simp [baseHom]
  have hrel : (curvePoly φ).eval₂ (baseHom : R[X] →+* Q) (q (MvPolynomial.X 1)) = 0 := by
    rw [curvePoly_def, eval₂_sub, eval₂_X_pow, eval₂_C]
    change q (MvPolynomial.X 1) ^ 2 - baseHom φ = 0
    rw [hbase φ, ← map_pow, ← map_sub]
    exact (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.subset_span rfl)
  let bwd : CoordinateRing φ →ₐ[R] Q :=
    AdjoinRoot.liftAlgHom (curvePoly φ) baseHom (q (MvPolynomial.X 1)) hrel
  refine AlgEquiv.ofAlgHom fwd bwd ?_ ?_
  · apply AlgHom.toRingHom_injective; apply AdjoinRoot.ringHom_ext
    · apply Polynomial.ringHom_ext'
      · ext r; change fwd (bwd (AdjoinRoot.of (curvePoly φ) (C r))) =
          AdjoinRoot.of (curvePoly φ) (C r)
        dsimp only [bwd]; rw [AdjoinRoot.liftAlgHom_of, ← Polynomial.algebraMap_eq, AlgHom.commutes,
          AlgHom.commutes]; exact (IsScalarTower.algebraMap_apply R R[X] (CoordinateRing φ) r).symm
      · change fwd (bwd (AdjoinRoot.of (curvePoly φ) X)) = AdjoinRoot.of (curvePoly φ) X
        dsimp only [bwd]; rw [AdjoinRoot.liftAlgHom_of, show baseHom X = q (MvPolynomial.X 0) by
          simp [baseHom]]; exact mvToCoordinateRing_X_zero φ
    · change fwd (bwd (AdjoinRoot.root (curvePoly φ))) = AdjoinRoot.root (curvePoly φ)
      dsimp only [bwd]; rw [AdjoinRoot.liftAlgHom_root]; exact mvToCoordinateRing_X_one φ
  · apply Ideal.Quotient.algHom_ext R; apply MvPolynomial.algHom_ext; intro i; fin_cases i
    · change bwd (mvToCoordinateRing φ (MvPolynomial.X 0)) = q (MvPolynomial.X 0)
      rw [mvToCoordinateRing_X_zero, x_def, show algebraMap R[X] (CoordinateRing φ) X =
        AdjoinRoot.of (curvePoly φ) X from rfl]
      dsimp only [bwd]; rw [AdjoinRoot.liftAlgHom_of]; simp [baseHom]
    · change bwd (mvToCoordinateRing φ (MvPolynomial.X 1)) = q (MvPolynomial.X 1)
      rw [mvToCoordinateRing_X_one, y_def]; dsimp only [bwd]; rw [AdjoinRoot.liftAlgHom_root]

/-- Canonical $R$-algebra point-evaluation homomorphism $f \mapsto f(pt)$ on `CoordinateRing φ` at
a point `pt ∈ locus φ`. -/
noncomputable def evalPoint (φ : R[X]) (pt : R × R) (hpt : pt ∈ locus φ) :
    CoordinateRing φ →ₐ[R] R :=
  AdjoinRoot.liftAlgHom (curvePoly φ) (Polynomial.aeval pt.1) pt.2 (by
    rw [curvePoly_def, eval₂_sub, eval₂_X_pow, eval₂_C, AlgHom.coe_toRingHom,
      Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Algebra.algebraMap_self,
      Polynomial.map_id, sub_eq_zero]
    exact mem_locus_iff.mp hpt)

/-- Definitional unfolding of `evalPoint`. -/
lemma evalPoint_def (φ : R[X]) (pt : R × R) (hpt : pt ∈ locus φ) :
    evalPoint φ pt hpt = AdjoinRoot.liftAlgHom (curvePoly φ) (Polynomial.aeval pt.1) pt.2 (by
      rw [curvePoly_def, eval₂_sub, eval₂_X_pow, eval₂_C, AlgHom.coe_toRingHom,
        Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Algebra.algebraMap_self,
        Polynomial.map_id, sub_eq_zero]
      exact mem_locus_iff.mp hpt) := rfl

/-- Point evaluation of `AdjoinRoot.of (curvePoly φ) p` at `pt ∈ locus φ` equals `p.eval pt.1`. -/
@[simp] lemma evalPoint_of (φ : R[X]) (pt : R × R) (hpt : pt ∈ locus φ) (p : R[X]) :
    evalPoint φ pt hpt (AdjoinRoot.of (curvePoly φ) p) = p.eval pt.1 := by
  rw [evalPoint_def, AdjoinRoot.liftAlgHom_of, Polynomial.aeval_def,
    Polynomial.eval₂_eq_eval_map, Algebra.algebraMap_self, Polynomial.map_id]

/-- Point evaluation of `x φ` at `pt ∈ locus φ` equals `pt.1`. -/
@[simp] lemma evalPoint_x (φ : R[X]) (pt : R × R) (hpt : pt ∈ locus φ) :
    evalPoint φ pt hpt (x φ) = pt.1 := by
  rw [x_def, AdjoinRoot.algebraMap_eq, evalPoint_of, eval_X]

/-- Point evaluation of `y φ` at `pt ∈ locus φ` equals `pt.2`. -/
@[simp] lemma evalPoint_y (φ : R[X]) (pt : R × R) (hpt : pt ∈ locus φ) :
    evalPoint φ pt hpt (y φ) = pt.2 := by
  rw [evalPoint_def, y_def, AdjoinRoot.liftAlgHom_root]

/-- Point evaluation of `mvToCoordinateRing φ P` at `pt ∈ locus φ` agrees with
`MvPolynomial.eval ![pt.1, pt.2] P`. -/
@[simp] lemma evalPoint_mvToCoordinateRing (φ : R[X]) (pt : R × R) (hpt : pt ∈ locus φ)
    (P : MvPolynomial (Fin 2) R) :
    evalPoint φ pt hpt (mvToCoordinateRing φ P) = MvPolynomial.eval ![pt.1, pt.2] P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => fin_cases i <;> simp [hp]

/-- Point evaluation of `algebraMap R[X] (CoordinateRing φ) p` at `pt ∈ locus φ` equals
`p.eval pt.1`. -/
lemma evalPoint_algebraMap (φ : R[X]) (pt : R × R) (hpt : pt ∈ locus φ) (p : R[X]) :
    evalPoint φ pt hpt (algebraMap R[X] (CoordinateRing φ) p) = p.eval pt.1 := by
  rw [AdjoinRoot.algebraMap_eq, evalPoint_of]

/-- Point evaluation of `z : CoordinateRing φ` in terms of `evenPart` and `oddPart`. -/
theorem evalPoint_eq_evenPart_add_oddPart_mul (φ : R[X]) (pt : R × R) (hpt : pt ∈ locus φ)
    (z : CoordinateRing φ) :
    evalPoint φ pt hpt z = (evenPart φ z).eval pt.1 + (oddPart φ z).eval pt.1 * pt.2 := by
  conv_lhs => rw [← evenPart_add_oddPart_mul_y φ z]
  rw [map_add, map_mul, evalPoint_algebraMap, evalPoint_algebraMap, evalPoint_y]

/-- Over `ℝ`, point evaluation on `locus φ` is injective whenever `IsPosCubic φ`. -/
theorem evalPoint_injective_of_isPosCubic {φ : ℝ[X]} (hφ : IsPosCubic φ) :
    Function.Injective (fun z (pt : locus φ) ↦ evalPoint φ pt.1 pt.2 z) := by
  intro z₁ z₂ h
  have hzero : ∀ pt : locus φ, evalPoint φ pt.1 pt.2 (z₁ - z₂) = 0 := fun pt ↦ by
    have hpt : evalPoint φ pt.1 pt.2 z₁ = evalPoint φ pt.1 pt.2 z₂ := congrFun h pt
    rw [map_sub, hpt, sub_self]
  have hpos_roots : ∀ t ∈ posDomain φ,
      (evenPart φ (z₁ - z₂)).eval t = 0 ∧ (oddPart φ (z₁ - z₂)).eval t = 0 := by
    intro t ht
    obtain ⟨s, hst, hs0⟩ := (exists_snd_ne_zero_mem_locus_iff_mem_posDomain φ t).mpr ht
    have hst' : (t, -s) ∈ locus φ := mem_locus_neg_iff.mpr hst
    have h1 := hzero ⟨(t, s), hst⟩
    have h2 := hzero ⟨(t, -s), hst'⟩
    rw [evalPoint_eq_evenPart_add_oddPart_mul] at h1 h2
    dsimp only at h1 h2
    have hev : (evenPart φ (z₁ - z₂)).eval t = 0 := by linarith
    have hod : (oddPart φ (z₁ - z₂)).eval t * s = 0 := by linarith
    exact ⟨hev, (mul_eq_zero.mp hod).resolve_right hs0⟩
  have hinf : (posDomain φ).Infinite := by
    rcases posDomain_trichotomy_of_isPosCubic hφ with
      ⟨A, hdom⟩ | ⟨_, _, A₂, _, _, hdom⟩ | ⟨_, B, _, hdom⟩
    · rw [hdom]; exact Set.Ioi_infinite A
    · rw [hdom]; exact (Set.Ioi_infinite A₂).mono Set.subset_union_right
    · rw [hdom]; exact (Set.Ioi_infinite B).mono Set.subset_union_right
  have hev0 : evenPart φ (z₁ - z₂) = 0 := by
    by_contra hne
    exact hinf (((evenPart φ (z₁ - z₂)).roots.toFinset.finite_toSet).subset fun t ht ↦
      Multiset.mem_toFinset.mpr ((mem_roots hne).mpr (hpos_roots t ht).1))
  have hod0 : oddPart φ (z₁ - z₂) = 0 := by
    by_contra hne
    exact hinf (((oddPart φ (z₁ - z₂)).roots.toFinset.finite_toSet).subset fun t ht ↦
      Multiset.mem_toFinset.mpr ((mem_roots hne).mpr (hpos_roots t ht).2))
  have hz : z₁ - z₂ = 0 := by
    rw [← evenPart_add_oddPart_mul_y φ (z₁ - z₂), hev0, hod0, map_zero, zero_mul, add_zero]
  exact sub_eq_zero.mp hz

end BivariateQuotient

/-! ### 3. Filtration $\Pi_n(\gamma)$, Basis $\mathcal{B}_n$, and $\dim \mathcal{V}_n$ -/

section PolynomialFiltration
variable {R : Type*} [CommRing R]

/-- The filtration $\Pi_n(\gamma)$ of degree-`≤ n` polynomials restricted to `y^2 = φ(x)`. -/
noncomputable def polySubspace (φ : R[X]) (n : ℕ) : Submodule R (CoordinateRing φ) :=
  (MvPolynomial.restrictTotalDegree (Fin 2) R n).map (mvToCoordinateRing φ).toLinearMap

/-- Definitional unfolding of `polySubspace`. -/
lemma polySubspace_def (φ : R[X]) (n : ℕ) : polySubspace φ n =
    (MvPolynomial.restrictTotalDegree (Fin 2) R n).map (mvToCoordinateRing φ).toLinearMap := rfl

/-- Monotonicity of the filtration `polySubspace φ` with respect to total degree. -/
lemma polySubspace_mono (φ : R[X]) : Monotone (polySubspace φ) := fun _ _ h ↦
  Submodule.map_mono (MvPolynomial.restrictTotalDegree_mono (Fin 2) R h)

private instance instFiniteDegLE (n : ℕ) : Finite {s : Fin 2 →₀ ℕ // s.degree ≤ n} :=
  Finite.of_injective (β := Fin (n + 1) × Fin (n + 1))
    (fun s ↦
      (⟨s.1 0, by have := s.2; rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at this; omega⟩,
       ⟨s.1 1, by have := s.2; rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at this; omega⟩))
    fun a b hab ↦ Subtype.ext (Finsupp.ext fun i ↦ by
      fin_cases i <;> [exact congrArg (fun p : Fin (n + 1) × Fin (n + 1) ↦ (p.1 : ℕ)) hab;
        exact congrArg (fun p : Fin (n + 1) × Fin (n + 1) ↦ (p.2 : ℕ)) hab])

/-- Finite-generation instance for `polySubspace φ n`. -/
instance instModuleFinite_polySubspace (φ : R[X]) (n : ℕ) : Module.Finite R (polySubspace φ n) :=
  @Module.Finite.map _ _ _ _ _ _ _ _ _
    (Module.Finite.of_basis (MvPolynomial.basisRestrictTotalDegree (Fin 2) R n))
    (mvToCoordinateRing φ).toLinearMap

/-- Strict degree upper bound on `evenPart` in $\Pi_n(\gamma)$. -/
def xBound (n : ℕ) : ℕ := if Even n then 3 * (n / 2) + 1 else 3 * (n / 2) + 2

/-- Definitional unfolding of `xBound`. -/
lemma xBound_def (n : ℕ) :
    xBound n = if Even n then 3 * (n / 2) + 1 else 3 * (n / 2) + 2 := rfl

/-- Strict degree upper bound on `oddPart` in $\Pi_n(\gamma)$. -/
def yBound (n : ℕ) : ℕ := if Even n then 3 * (n / 2) - 1 else 3 * (n / 2) + 1

/-- Definitional unfolding of `yBound`. -/
lemma yBound_def (n : ℕ) :
    yBound n = if Even n then 3 * (n / 2) - 1 else 3 * (n / 2) + 1 := rfl

@[simp] lemma xBound_zero : xBound 0 = 1 := by simp [xBound]
@[simp] lemma yBound_zero : yBound 0 = 0 := by simp [yBound]
@[simp] lemma xBound_one : xBound 1 = 2 := by simp [xBound]
@[simp] lemma yBound_one : yBound 1 = 1 := by simp [yBound]
lemma xBound_even (k : ℕ) : xBound (2 * k) = 3 * k + 1 := by simp [xBound]
lemma yBound_even (k : ℕ) : yBound (2 * k) = 3 * k - 1 := by simp [yBound]

lemma xBound_odd (k : ℕ) : xBound (2 * k + 1) = 3 * k + 2 := by
  simp [xBound, Nat.not_even_two_mul_add_one k, show (2 * k + 1) / 2 = k by omega]

lemma yBound_odd (k : ℕ) : yBound (2 * k + 1) = 3 * k + 1 := by
  simp [yBound, Nat.not_even_two_mul_add_one k, show (2 * k + 1) / 2 = k by omega]

lemma xBound_add_yBound {n : ℕ} (hn : 1 ≤ n) : xBound n + yBound n = 3 * n := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩ <;> [rw [xBound_even, yBound_even];
    rw [xBound_odd, yBound_odd]] <;> omega

private lemma mvToCoordinateRing_monomial (φ : R[X]) (s : Fin 2 →₀ ℕ) :
    mvToCoordinateRing φ (MvPolynomial.monomial s 1) = x φ ^ (s 0) * y φ ^ (s 1) := by
  have hs : MvPolynomial.monomial s (1 : R) =
      MvPolynomial.X 0 ^ (s 0) * MvPolynomial.X 1 ^ (s 1) := by
    ext t; rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.coeff_monomial,
      MvPolynomial.coeff_monomial]
    congr 1; exact propext ⟨fun h ↦ by subst h; ext i; fin_cases i <;> simp,
      fun h ↦ by ext i; fin_cases i <;> simp [← h]⟩
  rw [hs, map_mul, map_pow, map_pow, mvToCoordinateRing_X_zero, mvToCoordinateRing_X_one]

private lemma y_pow_two_mul_add_mod (φ : R[X]) (m : ℕ) :
    (m % 2 = 0 → y φ ^ m = algebraMap R[X] (CoordinateRing φ) (φ ^ (m / 2))) ∧
      (m % 2 = 1 → y φ ^ m = algebraMap R[X] (CoordinateRing φ) (φ ^ (m / 2)) * y φ) := by
  constructor <;> intro hm
  · conv_lhs => rw [← Nat.div_add_mod m 2, hm, add_zero]; rw [pow_mul, y_sq, ← map_pow]
  · conv_lhs => rw [← Nat.div_add_mod m 2, hm]; rw [pow_add, pow_mul, y_sq, ← map_pow, pow_one]

private lemma mem_degreeLT_of_natDegree_lt {q : R[X]} {d : ℕ} (hlt : q.natDegree < d) :
    q ∈ degreeLT R d := by
  rw [mem_degreeLT]; by_cases hq0 : q = 0
  · rw [hq0, degree_zero]; exact WithBot.bot_lt_coe d
  · rw [degree_eq_natDegree hq0]; exact Nat.cast_lt.mpr hlt

private lemma mem_polySubspace_forward {φ : R[X]} (hdeg : φ.natDegree = 3) (n : ℕ)
    {f : CoordinateRing φ} (hf : f ∈ polySubspace φ n) :
    evenPart φ f ∈ degreeLT R (xBound n) ∧ oddPart φ f ∈ degreeLT R (yBound n) := by
  rw [polySubspace_def, MvPolynomial.restrictTotalDegree_eq_span, Submodule.map_span] at hf
  induction hf using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ hu hv =>
      rw [map_add, map_add]; exact ⟨Submodule.add_mem _ hu.1 hv.1, Submodule.add_mem _ hu.2 hv.2⟩
  | smul c _ _ hu =>
      rw [← LinearMap.restrictScalars_apply R (evenPart φ), map_smul,
        ← LinearMap.restrictScalars_apply R (oddPart φ), map_smul]
      exact ⟨Submodule.smul_mem _ c hu.1, Submodule.smul_mem _ c hu.2⟩
  | mem _ hz =>
      rcases hz with ⟨_, ⟨s, hs, rfl⟩, rfl⟩
      have hdeg_s : s 0 + s 1 ≤ n := by
        have hs' : s.degree ≤ n := hs; rwa [Finsupp.degree_eq_sum, Fin.sum_univ_two] at hs'
      change evenPart φ (mvToCoordinateRing φ (MvPolynomial.monomial s 1)) ∈ _ ∧
        oddPart φ (mvToCoordinateRing φ (MvPolynomial.monomial s 1)) ∈ _
      rw [mvToCoordinateRing_monomial]
      have hpow_nd : (X ^ (s 0) * φ ^ (s 1 / 2)).natDegree ≤ s 0 + 3 * (s 1 / 2) :=
        natDegree_mul_le.trans (add_le_add (natDegree_X_pow_le (s 0))
          (natDegree_pow_le.trans (by rw [hdeg]; omega)))
      rcases Nat.mod_two_eq_zero_or_one (s 1) with hm | hm
      · have hxy : x φ ^ s 0 * y φ ^ s 1 =
            algebraMap R[X] (CoordinateRing φ) (X ^ s 0 * φ ^ (s 1 / 2)) := by
          rw [(y_pow_two_mul_add_mod φ (s 1)).1 hm, x_def, ← map_pow, ← map_mul]
        rw [hxy, evenPart_algebraMap, oddPart_algebraMap]
        refine ⟨mem_degreeLT_of_natDegree_lt (hpow_nd.trans_lt ?_), zero_mem _⟩
        rcases Nat.even_or_odd' n with ⟨t, rfl | rfl⟩ <;>
          [rw [xBound_even]; rw [xBound_odd]] <;> omega
      · have hxy : x φ ^ s 0 * y φ ^ s 1 =
            algebraMap R[X] (CoordinateRing φ) (X ^ s 0 * φ ^ (s 1 / 2)) * y φ := by
          rw [(y_pow_two_mul_add_mod φ (s 1)).2 hm, x_def, ← map_pow, ← mul_assoc, ← map_mul]
        rw [hxy, evenPart_algebraMap_mul_y, oddPart_algebraMap_mul_y]
        refine ⟨zero_mem _, mem_degreeLT_of_natDegree_lt (hpow_nd.trans_lt ?_)⟩
        rcases Nat.even_or_odd' n with ⟨t, rfl | rfl⟩ <;>
          [rw [yBound_even]; rw [yBound_odd]] <;> omega

private lemma x_pow_mem_polySubspace_aux [Nontrivial R] {φ : R[X]} (hdeg : φ.natDegree = 3)
    (hlc : IsUnit φ.leadingCoeff) (n : ℕ) :
    (∀ d < xBound n, algebraMap R[X] (CoordinateRing φ) (X ^ d) ∈ polySubspace φ n) ∧
      (∀ d < yBound n, algebraMap R[X] (CoordinateRing φ) (X ^ d) * y φ ∈ polySubspace φ n) := by
  have hφ_eq : φ = C φ.leadingCoeff * X ^ 3 + C (φ.coeff 2) * X ^ 2 + C (φ.coeff 1) * X +
      C (φ.coeff 0) := by
    have hlc3 : φ.coeff 3 = φ.leadingCoeff := by simp [leadingCoeff, hdeg]
    simpa [hlc3] using eq_cubic_of_natDegree_le_three hdeg.le
  set u := hlc.unit
  let ψ₀ : MvPolynomial (Fin 2) R :=
    MvPolynomial.X 1 ^ 2 - MvPolynomial.C (φ.coeff 2) * MvPolynomial.X 0 ^ 2 -
      MvPolynomial.C (φ.coeff 1) * MvPolynomial.X 0 - MvPolynomial.C (φ.coeff 0)
  let ψ : MvPolynomial (Fin 2) R := MvPolynomial.C ((u⁻¹ : Rˣ) : R) * ψ₀
  have hX0 (p : R) : mvToCoordinateRing φ (MvPolynomial.C p) =
      algebraMap R[X] (CoordinateRing φ) (C p) := by
    simp [IsScalarTower.algebraMap_apply R R[X] (CoordinateRing φ)]
  have hψ_eval : mvToCoordinateRing φ ψ = x φ ^ 3 := by
    have hφ_map : algebraMap R[X] (CoordinateRing φ) φ =
        algebraMap R[X] (CoordinateRing φ) (C φ.leadingCoeff) * x φ ^ 3 +
        algebraMap R[X] (CoordinateRing φ) (C (φ.coeff 2)) * x φ ^ 2 +
        algebraMap R[X] (CoordinateRing φ) (C (φ.coeff 1)) * x φ +
        algebraMap R[X] (CoordinateRing φ) (C (φ.coeff 0)) := by
      simpa [x_def] using congrArg (algebraMap R[X] (CoordinateRing φ)) hφ_eq
    have hsub : mvToCoordinateRing φ ψ₀ =
        algebraMap R[X] (CoordinateRing φ) (C φ.leadingCoeff * X ^ 3) := by
      simp only [ψ₀, map_sub, map_mul, map_pow, mvToCoordinateRing_X_zero, mvToCoordinateRing_X_one,
        y_sq, hX0, hφ_map, x_def]; ring
    rw [show ψ = MvPolynomial.C ((u⁻¹ : Rˣ) : R) * ψ₀ from rfl, map_mul, hX0, hsub,
      ← map_mul, ← mul_assoc, ← C_mul, show ((u⁻¹ : Rˣ) : R) * φ.leadingCoeff = 1
      from Units.inv_mul u, C_1, one_mul, map_pow, x_def]
  have hψ_deg : ψ.totalDegree ≤ 2 := (MvPolynomial.totalDegree_mul _ _).trans (by
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact (MvPolynomial.totalDegree_sub _ _).trans (max_le
      ((MvPolynomial.totalDegree_sub _ _).trans (max_le
        ((MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp)
          ((MvPolynomial.totalDegree_mul _ _).trans (by simp))))
        ((MvPolynomial.totalDegree_mul _ _).trans (by simp)))) (by simp)))
  have hpow_deg (j : ℕ) : (ψ ^ j).totalDegree ≤ 2 * j :=
    (MvPolynomial.totalDegree_pow _ _).trans (by rw [mul_comm]; exact Nat.mul_le_mul_right j hψ_deg)
  constructor
  · intro d hd
    refine ⟨MvPolynomial.X 0 ^ (d % 3) * ψ ^ (d / 3),
      (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr ((MvPolynomial.totalDegree_mul _ _).trans
        ((add_le_add (MvPolynomial.totalDegree_X_pow 0 (d % 3)).le (hpow_deg _)).trans (by
          rcases Nat.even_or_odd' n with ⟨t, rfl | rfl⟩ <;>
            [rw [xBound_even] at hd; rw [xBound_odd] at hd] <;> omega))), by
      simp only [AlgHom.toLinearMap_apply, map_mul, map_pow, mvToCoordinateRing_X_zero, hψ_eval]
      rw [← pow_mul, ← pow_add, show d % 3 + 3 * (d / 3) = d by omega, x_def, ← map_pow]⟩
  · intro d hd
    refine ⟨MvPolynomial.X 0 ^ (d % 3) * MvPolynomial.X 1 * ψ ^ (d / 3),
      (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr ((MvPolynomial.totalDegree_mul _ _).trans
        ((add_le_add ((MvPolynomial.totalDegree_mul _ _).trans
          (add_le_add (MvPolynomial.totalDegree_X_pow 0 (d % 3)).le
            (MvPolynomial.totalDegree_X 1).le)) (hpow_deg _)).trans (by
          rcases Nat.even_or_odd' n with ⟨t, rfl | rfl⟩ <;>
            [rw [yBound_even] at hd; rw [yBound_odd] at hd] <;> omega))), by
      simp only [AlgHom.toLinearMap_apply, map_mul, map_pow, mvToCoordinateRing_X_zero,
        mvToCoordinateRing_X_one, hψ_eval, ← pow_mul]
      rw [mul_right_comm _ (y φ), ← pow_add, show d % 3 + 3 * (d / 3) = d by omega, x_def,
        ← map_pow]⟩

/-- Exact characterization of $\Pi_n(\gamma)$ in `{1, y}`-coordinates when $\phi$ is cubic with
unit leading coefficient. -/
theorem mem_polySubspace_iff {φ : R[X]} (hdeg : φ.natDegree = 3) (hlc : IsUnit φ.leadingCoeff)
    (n : ℕ) (f : CoordinateRing φ) :
    f ∈ polySubspace φ n ↔
      evenPart φ f ∈ degreeLT R (xBound n) ∧ oddPart φ f ∈ degreeLT R (yBound n) := by
  refine ⟨mem_polySubspace_forward hdeg n, fun ⟨hp, hq⟩ ↦ ?_⟩
  rcases subsingleton_or_nontrivial R with _ | _
  · rw [@Subsingleton.elim _ AdjoinRoot.mk_surjective.subsingleton f 0]; exact zero_mem _
  · rw [← evenPart_add_oddPart_mul_y φ f]; have hX := x_pow_mem_polySubspace_aux hdeg hlc n
    have hsum_eq (g : R[X]) {d : ℕ} (hg : g ∈ degreeLT R d) :
        g = ∑ i ∈ Finset.range d, C (g.coeff i) * X ^ i := by
      by_cases hg0 : g = 0
      · simp [hg0]
      · have hnd : g.natDegree + 1 ≤ d := by
          have := mem_degreeLT.mp hg; rw [degree_eq_natDegree hg0, Nat.cast_lt] at this; omega
        conv_lhs => rw [g.as_sum_range_C_mul_X_pow]
        exact Finset.sum_subset (Finset.range_mono hnd) fun i hi1 hi2 ↦ by
          simp only [Finset.mem_range, not_lt] at hi1 hi2
          rw [coeff_eq_zero_of_natDegree_lt (by omega), map_zero, zero_mul]
    have hterm {g : R[X]} {d : ℕ} (hg : g ∈ degreeLT R d) {z : CoordinateRing φ}
        (hz : ∀ i < d, algebraMap R[X] (CoordinateRing φ) (X ^ i) * z ∈ polySubspace φ n) :
        algebraMap R[X] (CoordinateRing φ) g * z ∈ polySubspace φ n := by
      rw [hsum_eq g hg, map_sum, Finset.sum_mul]
      exact sum_mem fun i hi ↦ by
        rw [map_mul, mul_assoc, ← Polynomial.algebraMap_eq,
          ← IsScalarTower.algebraMap_apply R R[X] (CoordinateRing φ), ← Algebra.smul_def]
        exact Submodule.smul_mem _ _ (hz i (Finset.mem_range.mp hi))
    exact Submodule.add_mem _
      (by simpa using hterm (z := 1) hp fun i hi ↦ by simpa using hX.1 i hi) (hterm hq hX.2)

/-- $R$-linear isomorphism between `polySubspace φ n` and bounded-degree polynomial pairs. -/
noncomputable def polySubspaceEquivDegreeLT {φ : R[X]} (hdeg : φ.natDegree = 3)
    (hlc : IsUnit φ.leadingCoeff) (n : ℕ) :
    polySubspace φ n ≃ₗ[R] degreeLT R (xBound n) × degreeLT R (yBound n) where
  toFun f := (⟨evenPart φ f.1, ((mem_polySubspace_iff hdeg hlc n f.1).mp f.2).1⟩,
    ⟨oddPart φ f.1, ((mem_polySubspace_iff hdeg hlc n f.1).mp f.2).2⟩)
  invFun pq := ⟨algebraMap R[X] (CoordinateRing φ) pq.1.1 +
      algebraMap R[X] (CoordinateRing φ) pq.2.1 * y φ,
    (mem_polySubspace_iff hdeg hlc n _).mpr
      ⟨by rw [evenPart_algebraMap_add_mul_y]; exact pq.1.2,
       by rw [oddPart_algebraMap_add_mul_y]; exact pq.2.2⟩⟩
  map_add' _ _ := by ext <;> simp
  map_smul' r f := Prod.ext
    (Subtype.ext (by
      change evenPart φ (r • f.1) = r • evenPart φ f.1
      rw [← LinearMap.restrictScalars_apply R (evenPart φ), map_smul]; rfl))
    (Subtype.ext (by
      change oddPart φ (r • f.1) = r • oddPart φ f.1
      rw [← LinearMap.restrictScalars_apply R (oddPart φ), map_smul]; rfl))
  left_inv f := Subtype.ext (evenPart_add_oddPart_mul_y φ f.1)
  right_inv pq := Prod.ext (Subtype.ext (evenPart_algebraMap_add_mul_y φ pq.1.1 pq.2.1))
    (Subtype.ext (oddPart_algebraMap_add_mul_y φ pq.1.1 pq.2.1))

/-- Over a field, $\dim \Pi_0(\gamma) = 1$ whenever $\deg \phi = 3$. -/
theorem finrank_polySubspace_zero {F : Type*} [Field F] {φ : F[X]} (hdeg : φ.natDegree = 3) :
    Module.finrank F (polySubspace φ 0) = 1 := by
  have hlc : IsUnit φ.leadingCoeff :=
    (leadingCoeff_ne_zero.mpr (fun h0 ↦ by simp [h0] at hdeg)).isUnit
  rw [(polySubspaceEquivDegreeLT hdeg hlc 0).finrank_eq,
    Module.finrank_eq_card_basis (degreeLT.basisProd F (xBound 0) (yBound 0)), Fintype.card_fin,
    xBound_zero, yBound_zero]

/-- Over a field, $\dim \Pi_n(\gamma) = 3n$ for $n \ge 1$ whenever $\deg \phi = 3$. -/
theorem finrank_polySubspace {F : Type*} [Field F] {φ : F[X]} (hdeg : φ.natDegree = 3)
    {n : ℕ} (hn : 1 ≤ n) : Module.finrank F (polySubspace φ n) = 3 * n := by
  have hlc : IsUnit φ.leadingCoeff :=
    (leadingCoeff_ne_zero.mpr (fun h0 ↦ by simp [h0] at hdeg)).isUnit
  rw [(polySubspaceEquivDegreeLT hdeg hlc n).finrank_eq,
    Module.finrank_eq_card_basis (degreeLT.basisProd F (xBound n) (yBound n)), Fintype.card_fin,
    xBound_add_yBound hn]

end PolynomialFiltration

section BasisBnAndDimVn
variable {R : Type*} [CommRing R]

/-- The monomial triple $\mathcal{B}_n = (y^n, x y^{n-1}, x^2 y^{n-2})$. -/
noncomputable def basisMonomialsBn (φ : R[X]) (n : ℕ) : Fin 3 → CoordinateRing φ :=
  ![y φ ^ n, x φ * y φ ^ (n - 1), x φ ^ 2 * y φ ^ (n - 2)]

/-- Definitional unfolding of `basisMonomialsBn`. -/
lemma basisMonomialsBn_def (φ : R[X]) (n : ℕ) :
    basisMonomialsBn φ n = ![y φ ^ n, x φ * y φ ^ (n - 1), x φ ^ 2 * y φ ^ (n - 2)] := rfl

/-- Coordinate application of `basisMonomialsBn`. -/
lemma basisMonomialsBn_apply (φ : R[X]) (n : ℕ) (i : Fin 3) :
    basisMonomialsBn φ n i = ![y φ ^ n, x φ * y φ ^ (n - 1), x φ ^ 2 * y φ ^ (n - 2)] i := rfl

/-- Zero-th entry of `basisMonomialsBn φ n` is `y φ ^ n`. -/
@[simp] lemma basisMonomialsBn_zero (φ : R[X]) (n : ℕ) :
    basisMonomialsBn φ n 0 = y φ ^ n := rfl

/-- First entry of `basisMonomialsBn φ n` is `x φ * y φ ^ (n - 1)`. -/
@[simp] lemma basisMonomialsBn_one (φ : R[X]) (n : ℕ) :
    basisMonomialsBn φ n 1 = x φ * y φ ^ (n - 1) := rfl

/-- Second entry of `basisMonomialsBn φ n` is `x φ ^ 2 * y φ ^ (n - 2)`. -/
@[simp] lemma basisMonomialsBn_two (φ : R[X]) (n : ℕ) :
    basisMonomialsBn φ n 2 = x φ ^ 2 * y φ ^ (n - 2) := rfl

private lemma exists_sub_smul_mem_degreeLT {d : ℕ} {p q : R[X]} (hp : p ∈ degreeLT R (d + 1))
    (hq_deg : q.natDegree = d) (hq_lc : IsUnit q.leadingCoeff) :
    ∃ c : R, p - c • q ∈ degreeLT R d := by
  let c : R := p.coeff d * ((hq_lc.unit⁻¹ : Rˣ) : R)
  refine ⟨c, mem_degreeLT.mpr (Iff.mpr (degree_lt_iff_coeff_zero _ _) fun m hm ↦ ?_)⟩
  rw [coeff_sub, smul_eq_C_mul, coeff_C_mul]
  rcases eq_or_lt_of_le hm with rfl | hlt
  · rw [show q.coeff d = q.leadingCoeff from hq_deg ▸ rfl,
      show q.leadingCoeff = (hq_lc.unit : R) from rfl, mul_assoc, Units.inv_mul, mul_one, sub_self]
  · rw [(degree_lt_iff_coeff_zero _ _).mp (mem_degreeLT.mp hp) m hlt,
      coeff_eq_zero_of_natDegree_lt (by omega), mul_zero, sub_zero]

private lemma mem_degreeLT_of_isUnit_lc {q : R[X]} {d : ℕ} (hq : IsUnit q.leadingCoeff)
    (hlt : q.natDegree < d) : q ∈ degreeLT R d := by
  rcases subsingleton_or_nontrivial R with _ | _
  · rw [Subsingleton.elim q 0]; exact zero_mem _
  · rw [mem_degreeLT, degree_eq_natDegree (leadingCoeff_ne_zero.mp hq.ne_zero)]
    exact Nat.cast_lt.mpr hlt

private lemma isCompl_two_plus_one {φ : R[X]} (π₂ π₁ : CoordinateRing φ →ₗ[R] R[X])
    (mk : R[X] → R[X] → CoordinateRing φ)
    (hπ₂ : ∀ p q, π₂ (mk p q) = p) (hπ₁ : ∀ p q, π₁ (mk p q) = q)
    (n_prev n_curr d₂ d₁ : ℕ) (hle : n_prev ≤ n_curr)
    (hprev : ∀ g, g ∈ polySubspace φ n_prev ↔ π₂ g ∈ degreeLT R d₂ ∧ π₁ g ∈ degreeLT R d₁)
    (hcurr : ∀ f, f ∈ polySubspace φ n_curr ↔
      π₂ f ∈ degreeLT R (d₂ + 2) ∧ π₁ f ∈ degreeLT R (d₁ + 1))
    {a₀ a₁ b₀ : R[X]} (ha₀_deg : a₀.natDegree = d₂) (ha₀_lc : IsUnit a₀.leadingCoeff)
    (ha₁_deg : a₁.natDegree = d₂ + 1) (ha₁_lc : IsUnit a₁.leadingCoeff)
    (hb₀_deg : b₀.natDegree = d₁) (hb₀_lc : IsUnit b₀.leadingCoeff) :
    let u₀ := mk a₀ 0; let u₁ := mk a₁ 0; let w := mk 0 b₀
    LinearIndependent R ![u₀, u₁, w] ∧
      Disjoint (polySubspace φ n_prev) (Submodule.span R (Set.range ![u₀, u₁, w])) ∧
      polySubspace φ n_prev ⊔ Submodule.span R (Set.range ![u₀, u₁, w]) =
        polySubspace φ n_curr := by
  intro u₀ u₁ w
  have hu₀ : u₀ ∈ polySubspace φ n_curr := (hcurr u₀).mpr
    ⟨by rw [hπ₂]; exact mem_degreeLT_of_isUnit_lc ha₀_lc (by omega), by rw [hπ₁]; exact zero_mem _⟩
  have hu₁ : u₁ ∈ polySubspace φ n_curr := (hcurr u₁).mpr
    ⟨by rw [hπ₂]; exact mem_degreeLT_of_isUnit_lc ha₁_lc (by omega), by rw [hπ₁]; exact zero_mem _⟩
  have hw : w ∈ polySubspace φ n_curr := (hcurr w).mpr
    ⟨by rw [hπ₂]; exact zero_mem _, by rw [hπ₁]; exact mem_degreeLT_of_isUnit_lc hb₀_lc (by omega)⟩
  have hvan : ∀ (c₀ c₁ c₂ : R) (g : CoordinateRing φ), g ∈ polySubspace φ n_prev →
      c₀ • u₀ + c₁ • u₁ + c₂ • w = g → c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 := by
    intro c₀ c₁ c₂ g hg heq; have hg' := (hprev g).mp hg
    have h2 := congrArg (fun z ↦ (π₂ z).coeff (d₂ + 1)) heq
    simp only [map_add, map_smul, u₀, u₁, w, hπ₂, coeff_add, smul_eq_C_mul, coeff_C_mul,
      mul_zero, add_zero] at h2
    rw [coeff_eq_zero_of_natDegree_lt (by omega), mul_zero, zero_add,
      (degree_lt_iff_coeff_zero _ _).mp (mem_degreeLT.mp hg'.1) _ (by omega),
      show a₁.coeff (d₂ + 1) = a₁.leadingCoeff from ha₁_deg ▸ rfl] at h2
    have hc₁ : c₁ = 0 := ha₁_lc.mul_left_eq_zero.mp h2
    have h0 := congrArg (fun z ↦ (π₂ z).coeff d₂) heq
    simp only [map_add, map_smul, u₀, u₁, w, hπ₂, coeff_add, smul_eq_C_mul, coeff_C_mul,
      mul_zero, add_zero, hc₁, zero_mul] at h0
    rw [(degree_lt_iff_coeff_zero _ _).mp (mem_degreeLT.mp hg'.1) _ le_rfl,
      show a₀.coeff d₂ = a₀.leadingCoeff from ha₀_deg ▸ rfl] at h0
    have h1 := congrArg (fun z ↦ (π₁ z).coeff d₁) heq
    simp only [map_add, map_smul, u₀, u₁, w, hπ₁, smul_eq_C_mul, coeff_C_mul, mul_zero,
      zero_add] at h1
    rw [(degree_lt_iff_coeff_zero _ _).mp (mem_degreeLT.mp hg'.2) _ le_rfl,
      show b₀.coeff d₁ = b₀.leadingCoeff from hb₀_deg ▸ rfl] at h1
    exact ⟨ha₀_lc.mul_left_eq_zero.mp h0, hc₁, hb₀_lc.mul_left_eq_zero.mp h1⟩
  have hli : LinearIndependent R ![u₀, u₁, w] := Fintype.linearIndependent_iff.mpr fun c hs i ↦ by
    obtain ⟨h0, h1, h2⟩ := hvan (c 0) (c 1) (c 2) 0 (zero_mem _)
      (by simpa [Fin.sum_univ_three, add_assoc] using hs)
    fin_cases i <;> assumption
  have hdisj : Disjoint (polySubspace φ n_prev) (Submodule.span R (Set.range ![u₀, u₁, w])) :=
    Submodule.disjoint_def.mpr fun g hg_prev hg_sp ↦ by
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp hg_sp
      rw [Fin.sum_univ_three] at hc; dsimp at hc
      obtain ⟨h0, h1, h2⟩ := hvan (c 0) (c 1) (c 2) g hg_prev (by rw [← hc, add_assoc])
      rw [← hc, h0, h1, h2, zero_smul, zero_smul, zero_smul, add_zero, add_zero]
  refine ⟨hli, hdisj, le_antisymm (sup_le (polySubspace_mono φ hle) ?_) ?_⟩
  · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; fin_cases i <;> assumption
  · intro f hf; have hf' := (hcurr f).mp hf
    obtain ⟨c₁, hc₁⟩ := exists_sub_smul_mem_degreeLT
      (show π₂ f ∈ degreeLT R ((d₂ + 1) + 1) from hf'.1) ha₁_deg ha₁_lc
    obtain ⟨c₀, hc₀⟩ := exists_sub_smul_mem_degreeLT hc₁ ha₀_deg ha₀_lc
    obtain ⟨c₂, hc₂⟩ := exists_sub_smul_mem_degreeLT hf'.2 hb₀_deg hb₀_lc
    let g := f - (c₀ • u₀ + c₁ • u₁ + c₂ • w)
    have hg_mem : g ∈ polySubspace φ n_prev := by
      rw [hprev, show π₂ g = π₂ f - c₁ • a₁ - c₀ • a₀ by simp [g, u₀, u₁, w, hπ₂]; abel,
        show π₁ g = π₁ f - c₂ • b₀ by simp [g, u₀, u₁, w, hπ₁]]
      exact ⟨hc₀, hc₂⟩
    rw [show f = g + (c₀ • u₀ + c₁ • u₁ + c₂ • w) by simp [g]]
    exact Submodule.add_mem_sup hg_mem (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩)))

/-- Direct complement decomposition of $\Pi_{2k}(\gamma)$ over $\Pi_{2k-1}(\gamma)$ via a
degree-graded triple `(q₀, q₁ * y, q₂)` with unit leading coefficients (`1 ≤ k`). -/
theorem isCompl_polySubspace_span_even_deg {φ : R[X]} (hdeg : φ.natDegree = 3)
    (hlc : IsUnit φ.leadingCoeff) {k : ℕ} (hk : 1 ≤ k) {q₀ q₁ q₂ : R[X]}
    (hq₀_deg : q₀.natDegree = 3 * k - 1) (hq₀_lc : IsUnit q₀.leadingCoeff)
    (hq₁_deg : q₁.natDegree = 3 * k - 2) (hq₁_lc : IsUnit q₁.leadingCoeff)
    (hq₂_deg : q₂.natDegree = 3 * k) (hq₂_lc : IsUnit q₂.leadingCoeff) :
    let p₀ : CoordinateRing φ := algebraMap R[X] (CoordinateRing φ) q₀
    let p₁ : CoordinateRing φ := algebraMap R[X] (CoordinateRing φ) q₁ * y φ
    let p₂ : CoordinateRing φ := algebraMap R[X] (CoordinateRing φ) q₂
    LinearIndependent R ![p₀, p₁, p₂] ∧
      Disjoint (polySubspace φ (2 * k - 1)) (Submodule.span R (Set.range ![p₀, p₁, p₂])) ∧
      polySubspace φ (2 * k - 1) ⊔ Submodule.span R (Set.range ![p₀, p₁, p₂]) =
        polySubspace φ (2 * k) := by
  intro p₀ p₁ p₂
  have hx_prev : xBound (2 * k - 1) = 3 * k - 1 := by
    rw [show 2 * k - 1 = 2 * (k - 1) + 1 by omega, xBound_odd]; omega
  have hy_prev : yBound (2 * k - 1) = 3 * k - 2 := by
    rw [show 2 * k - 1 = 2 * (k - 1) + 1 by omega, yBound_odd]; omega
  let mk : R[X] → R[X] → CoordinateRing φ := fun p q ↦
    algebraMap R[X] (CoordinateRing φ) p + algebraMap R[X] (CoordinateRing φ) q * y φ
  have hprev : ∀ g : CoordinateRing φ, g ∈ polySubspace φ (2 * k - 1) ↔
      (evenPart φ).restrictScalars R g ∈ degreeLT R (3 * k - 1) ∧
      (oddPart φ).restrictScalars R g ∈ degreeLT R (3 * k - 2) := fun g ↦ by
    rw [mem_polySubspace_iff hdeg hlc (2 * k - 1) g, hx_prev, hy_prev]; rfl
  have hcurr : ∀ f : CoordinateRing φ, f ∈ polySubspace φ (2 * k) ↔
      (evenPart φ).restrictScalars R f ∈ degreeLT R (3 * k - 1 + 2) ∧
      (oddPart φ).restrictScalars R f ∈ degreeLT R (3 * k - 2 + 1) := fun f ↦ by
    rw [mem_polySubspace_iff hdeg hlc (2 * k) f, xBound_even, yBound_even,
      show 3 * k - 1 + 2 = 3 * k + 1 by omega, show 3 * k - 2 + 1 = 3 * k - 1 by omega]; rfl
  have hres := isCompl_two_plus_one ((evenPart φ).restrictScalars R) ((oddPart φ).restrictScalars R)
    mk (fun p q ↦ evenPart_algebraMap_add_mul_y φ p q)
    (fun p q ↦ oddPart_algebraMap_add_mul_y φ p q) (2 * k - 1) (2 * k) (3 * k - 1) (3 * k - 2)
    (by omega) hprev hcurr hq₀_deg hq₀_lc (by rw [hq₂_deg]; omega) hq₂_lc hq₁_deg hq₁_lc
  have hperm : ![p₀, p₁, p₂] = ![mk q₀ 0, mk q₂ 0, mk 0 q₁] ∘ ![0, 2, 1] := by
    ext i; fin_cases i <;> simp [mk, p₀, p₁, p₂]
  have hbij : Function.Bijective (![0, 2, 1] : Fin 3 → Fin 3) :=
    ⟨fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp_all,
     fun i ↦ by fin_cases i <;> [exact ⟨0, rfl⟩; exact ⟨2, rfl⟩; exact ⟨1, rfl⟩]⟩
  have hrange : Set.range ![p₀, p₁, p₂] = Set.range ![mk q₀ 0, mk q₂ 0, mk 0 q₁] := by
    rw [hperm, Set.range_comp, hbij.surjective.range_eq, Set.image_univ]
  exact ⟨hperm ▸ hres.1.comp _ hbij.injective, hrange ▸ hres.2.1, hrange ▸ hres.2.2⟩

/-- Direct complement decomposition of $\Pi_{2k+1}(\gamma)$ over $\Pi_{2k}(\gamma)$ via a
degree-graded triple `(q₀ * y, q₁ * y, q₂)` with unit leading coefficients (`1 ≤ k`). -/
theorem isCompl_polySubspace_span_odd_deg {φ : R[X]} (hdeg : φ.natDegree = 3)
    (hlc : IsUnit φ.leadingCoeff) {k : ℕ} (hk : 1 ≤ k) {q₀ q₁ q₂ : R[X]}
    (hq₀_deg : q₀.natDegree = 3 * k - 1) (hq₀_lc : IsUnit q₀.leadingCoeff)
    (hq₁_deg : q₁.natDegree = 3 * k) (hq₁_lc : IsUnit q₁.leadingCoeff)
    (hq₂_deg : q₂.natDegree = 3 * k + 1) (hq₂_lc : IsUnit q₂.leadingCoeff) :
    let p₀ : CoordinateRing φ := algebraMap R[X] (CoordinateRing φ) q₀ * y φ
    let p₁ : CoordinateRing φ := algebraMap R[X] (CoordinateRing φ) q₁ * y φ
    let p₂ : CoordinateRing φ := algebraMap R[X] (CoordinateRing φ) q₂
    LinearIndependent R ![p₀, p₁, p₂] ∧
      Disjoint (polySubspace φ (2 * k)) (Submodule.span R (Set.range ![p₀, p₁, p₂])) ∧
      polySubspace φ (2 * k) ⊔ Submodule.span R (Set.range ![p₀, p₁, p₂]) =
        polySubspace φ (2 * k + 1) := by
  intro p₀ p₁ p₂
  let mk : R[X] → R[X] → CoordinateRing φ := fun p q ↦
    algebraMap R[X] (CoordinateRing φ) q + algebraMap R[X] (CoordinateRing φ) p * y φ
  have hprev : ∀ g : CoordinateRing φ, g ∈ polySubspace φ (2 * k) ↔
      (oddPart φ).restrictScalars R g ∈ degreeLT R (3 * k - 1) ∧
      (evenPart φ).restrictScalars R g ∈ degreeLT R (3 * k + 1) := fun g ↦ by
    rw [mem_polySubspace_iff hdeg hlc (2 * k) g, xBound_even, yBound_even, and_comm]; rfl
  have hcurr : ∀ f : CoordinateRing φ, f ∈ polySubspace φ (2 * k + 1) ↔
      (oddPart φ).restrictScalars R f ∈ degreeLT R (3 * k - 1 + 2) ∧
      (evenPart φ).restrictScalars R f ∈ degreeLT R (3 * k + 1 + 1) := fun f ↦ by
    rw [mem_polySubspace_iff hdeg hlc (2 * k + 1) f, xBound_odd, yBound_odd,
      show 3 * k - 1 + 2 = 3 * k + 1 by omega, show 3 * k + 1 + 1 = 3 * k + 2 by omega,
      and_comm]; rfl
  have hres := isCompl_two_plus_one ((oddPart φ).restrictScalars R) ((evenPart φ).restrictScalars R)
    mk (fun p q ↦ oddPart_algebraMap_add_mul_y φ q p)
    (fun p q ↦ evenPart_algebraMap_add_mul_y φ q p) (2 * k) (2 * k + 1) (3 * k - 1) (3 * k + 1)
    (by omega) hprev hcurr hq₀_deg hq₀_lc (by rw [hq₁_deg]; omega) hq₁_lc hq₂_deg hq₂_lc
  have heq : ![mk q₀ 0, mk q₁ 0, mk 0 q₂] = ![p₀, p₁, p₂] := by
    ext i; fin_cases i <;> simp [mk, p₀, p₁, p₂]
  simpa only [heq] using hres

private lemma natDegree_and_lc_pow {φ : R[X]} (hdeg : φ.natDegree = 3)
    (hlc : IsUnit φ.leadingCoeff) (m : ℕ) :
    (φ ^ m).natDegree = 3 * m ∧ IsUnit (φ ^ m).leadingCoeff := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact absurd hdeg (by rw [Subsingleton.elim φ 0]; simp)
  · have hlcp : IsUnit (φ.leadingCoeff ^ m) := hlc.pow m
    rw [natDegree_pow' hlcp.ne_zero, hdeg, mul_comm, leadingCoeff_pow' hlcp.ne_zero]
    exact ⟨rfl, hlcp⟩

private lemma natDegree_and_lc_X_pow_mul {φ : R[X]} (hdeg : φ.natDegree = 3)
    (hlc : IsUnit φ.leadingCoeff) (r m : ℕ) :
    (X ^ r * φ ^ m).natDegree = r + 3 * m ∧ IsUnit (X ^ r * φ ^ m).leadingCoeff := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact absurd hdeg (by rw [Subsingleton.elim φ 0]; simp)
  · have hm := natDegree_and_lc_pow hdeg hlc m; have h1 : (X ^ r : R[X]).Monic := monic_X_pow r
    exact ⟨by rw [h1.natDegree_mul' (leadingCoeff_ne_zero.mp hm.2.ne_zero), natDegree_X_pow, hm.1],
      by rw [leadingCoeff_mul' (by rw [h1.leadingCoeff]; simp [hm.2.ne_zero]),
        h1.leadingCoeff, one_mul]; exact hm.2⟩

private lemma y_pow_even_and_odd (φ : R[X]) (m : ℕ) :
    y φ ^ (2 * m) = algebraMap R[X] (CoordinateRing φ) (φ ^ m) ∧
      y φ ^ (2 * m + 1) = algebraMap R[X] (CoordinateRing φ) (φ ^ m) * y φ :=
  ⟨by rw [pow_mul, y_sq, ← map_pow], by rw [pow_add, pow_mul, y_sq, ← map_pow, pow_one]⟩

private lemma isCompl_perm_fin3 {φ : R[X]} {n_prev n_curr : ℕ}
    {v w : Fin 3 → CoordinateRing φ} (σ : Fin 3 → Fin 3) (hbij : Function.Bijective σ)
    (hperm : v = w ∘ σ)
    (h : LinearIndependent R w ∧ Disjoint (polySubspace φ n_prev)
      (Submodule.span R (Set.range w)) ∧
      polySubspace φ n_prev ⊔ Submodule.span R (Set.range w) = polySubspace φ n_curr) :
    LinearIndependent R v ∧ Disjoint (polySubspace φ n_prev) (Submodule.span R (Set.range v)) ∧
      polySubspace φ n_prev ⊔ Submodule.span R (Set.range v) = polySubspace φ n_curr := by
  have hr : Set.range v = Set.range w := by
    rw [hperm, Set.range_comp, hbij.surjective.range_eq, Set.image_univ]
  exact ⟨hperm ▸ h.1.comp _ hbij.injective, hr ▸ h.2.1, hr ▸ h.2.2⟩

/-- For `n ≥ 2`, `basisMonomialsBn φ n` is `R`-linearly independent and spans a direct complement
of $\Pi_{n-1}(\gamma)$ in $\Pi_n(\gamma)$. -/
theorem isCompl_polySubspace_span_Bn {φ : R[X]} (hdeg : φ.natDegree = 3)
    (hlc : IsUnit φ.leadingCoeff) {n : ℕ} (hn : 2 ≤ n) :
    LinearIndependent R (basisMonomialsBn φ n) ∧
      Disjoint (polySubspace φ (n - 1)) (Submodule.span R (Set.range (basisMonomialsBn φ n))) ∧
      polySubspace φ (n - 1) ⊔ Submodule.span R (Set.range (basisMonomialsBn φ n)) =
        polySubspace φ n := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have hk : 1 ≤ k := by omega
    have h0 := natDegree_and_lc_X_pow_mul hdeg hlc 2 (k - 1)
    have h1 := natDegree_and_lc_X_pow_mul hdeg hlc 1 (k - 1)
    have h2 := natDegree_and_lc_pow hdeg hlc k
    refine isCompl_perm_fin3 ![2, 1, 0]
      ⟨fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp_all,
       fun i ↦ by fin_cases i <;> [exact ⟨2, rfl⟩; exact ⟨1, rfl⟩; exact ⟨0, rfl⟩]⟩ ?_
      (isCompl_polySubspace_span_even_deg hdeg hlc hk (by rw [h0.1]; omega) h0.2
        (by rw [h1.1]; omega) h1.2 h2.1 h2.2)
    ext i; fin_cases i <;> simp [basisMonomialsBn_apply, x_def, ← map_pow, ← map_mul, ← mul_assoc,
      (y_pow_even_and_odd φ k).1, show 2 * k - 1 = 2 * (k - 1) + 1 by omega,
      (y_pow_even_and_odd φ (k - 1)).2, show 2 * k - 2 = 2 * (k - 1) by omega,
      (y_pow_even_and_odd φ (k - 1)).1]
  · have hk : 1 ≤ k := by omega
    have h0 := natDegree_and_lc_X_pow_mul hdeg hlc 2 (k - 1)
    have h1 := natDegree_and_lc_pow hdeg hlc k
    have h2 := natDegree_and_lc_X_pow_mul hdeg hlc 1 k
    refine isCompl_perm_fin3 ![1, 2, 0]
      ⟨fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp_all,
       fun i ↦ by fin_cases i <;> [exact ⟨2, rfl⟩; exact ⟨0, rfl⟩; exact ⟨1, rfl⟩]⟩ ?_
      (isCompl_polySubspace_span_odd_deg hdeg hlc hk (by rw [h0.1]; omega) h0.2
        h1.1 h1.2 (by rw [h2.1]; omega) h2.2)
    ext i; fin_cases i <;> simp [basisMonomialsBn_apply, x_def, ← map_pow, ← map_mul, ← mul_assoc,
      (y_pow_even_and_odd φ k).2, (y_pow_even_and_odd φ k).1,
      show 2 * k + 1 - 2 = 2 * (k - 1) + 1 by omega, (y_pow_even_and_odd φ (k - 1)).2]

private lemma finrank_comap_polySubspace {F : Type*} [Field F] {φ : F[X]} {m n : ℕ}
    (hmn : m ≤ n) :
    Module.finrank F ((polySubspace φ m).comap (polySubspace φ n).subtype) =
      Module.finrank F (polySubspace φ m) := by
  have hsub : ((polySubspace φ m).comap (polySubspace φ n).subtype).map (polySubspace φ n).subtype =
      polySubspace φ m := by
    rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_of_le_right (polySubspace_mono φ hmn)]
  have heq := (Submodule.equivMapOfInjective (polySubspace φ n).subtype
    (Submodule.subtype_injective _)
    ((polySubspace φ m).comap (polySubspace φ n).subtype)).finrank_eq
  rwa [hsub] at heq

/-- Quotient dimension at degree `1`: $\dim(\Pi_1(\gamma) / \Pi_0(\gamma)) = 2$ over a field when
$\deg \phi = 3$. -/
theorem finrank_polySubspace_quot_one {F : Type*} [Field F] {φ : F[X]} (hdeg : φ.natDegree = 3) :
    Module.finrank F (polySubspace φ 1 ⧸ (polySubspace φ 0).comap (polySubspace φ 1).subtype) =
      2 := by
  have hadd :=
    Submodule.finrank_quotient_add_finrank ((polySubspace φ 0).comap (polySubspace φ 1).subtype)
  rw [finrank_comap_polySubspace zero_le_one, finrank_polySubspace_zero hdeg,
    show Module.finrank F (polySubspace φ 1) = 3 by
      simpa using finrank_polySubspace hdeg (le_refl 1)] at hadd; omega

/-- Quotient dimension for `n ≥ 2`: $\dim(\Pi_n(\gamma) / \Pi_{n-1}(\gamma)) = 3$ over a field
when $\deg \phi = 3$. -/
theorem finrank_polySubspace_quot {F : Type*} [Field F] {φ : F[X]} (hdeg : φ.natDegree = 3)
    {n : ℕ} (hn : 2 ≤ n) :
    Module.finrank F
      (polySubspace φ n ⧸ (polySubspace φ (n - 1)).comap (polySubspace φ n).subtype) = 3 := by
  have hadd := Submodule.finrank_quotient_add_finrank
    ((polySubspace φ (n - 1)).comap (polySubspace φ n).subtype)
  rw [finrank_comap_polySubspace (Nat.sub_le n 1), finrank_polySubspace hdeg (by omega),
    finrank_polySubspace hdeg (by omega)] at hadd; omega

/-- Every direct complement `V` of $\Pi_{n-1}(\gamma)$ inside $\Pi_n(\gamma)$ (`n ≥ 2`) has
dimension `3` over a field when $\deg \phi = 3$. -/
theorem finrank_eq_of_isCompl_polySubspace {F : Type*} [Field F] {φ : F[X]}
    (hdeg : φ.natDegree = 3) {n : ℕ} (hn : 2 ≤ n) {V : Submodule F (CoordinateRing φ)}
    (hdisj : Disjoint (polySubspace φ (n - 1)) V)
    (hsup : polySubspace φ (n - 1) ⊔ V = polySubspace φ n) : Module.finrank F V = 3 := by
  have hfin : Module.Finite F V := Module.Finite.of_injective
    (Submodule.inclusion (show V ≤ polySubspace φ n by rw [← hsup]; exact le_sup_right))
    (Submodule.inclusion_injective _)
  have hadd := Submodule.finrank_sup_add_finrank_inf_eq (polySubspace φ (n - 1)) V
  rw [hdisj.eq_bot, finrank_bot, add_zero, hsup, finrank_polySubspace hdeg (by omega),
    finrank_polySubspace hdeg (by omega)] at hadd; omega

end BasisBnAndDimVn

/-! ### 4. Non-Vacuity and Non-Tautology Witnesses -/

section NonTautologyWitnesses

/-- Positive witness on the elliptic curve $y^2 = x^3 - x + 1$: $\dim \Pi_0 = 1$,
$\dim \Pi_1 = 3$, $\dim \Pi_2 = 6$, $\dim(\Pi_2 / \Pi_1) = 3$, and $y^2 \in \Pi_2 \setminus \Pi_1$.
-/
theorem polySubspace_elliptic_witness :
    let φ : ℝ[X] := shortWeierstrassPoly (-1) 1
    Module.finrank ℝ (polySubspace φ 0) = 1 ∧ Module.finrank ℝ (polySubspace φ 1) = 3 ∧
      Module.finrank ℝ (polySubspace φ 2) = 6 ∧
      Module.finrank ℝ (polySubspace φ 2 ⧸ (polySubspace φ 1).comap (polySubspace φ 2).subtype) =
        3 ∧ y φ ^ 2 ∈ polySubspace φ 2 ∧ y φ ^ 2 ∉ polySubspace φ 1 := by
  have hdeg : (shortWeierstrassPoly (-1 : ℝ) 1).natDegree = 3 := natDegree_shortWeierstrassPoly _ _
  have hlc : IsUnit (shortWeierstrassPoly (-1 : ℝ) 1).leadingCoeff := by
    rw [(monic_shortWeierstrassPoly (-1 : ℝ) 1).leadingCoeff]; exact isUnit_one
  refine ⟨finrank_polySubspace_zero hdeg, finrank_polySubspace hdeg (le_refl 1),
    finrank_polySubspace hdeg (by decide), finrank_polySubspace_quot hdeg (le_refl 2),
    ⟨MvPolynomial.X 1 ^ 2, (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr (by simp), by simp⟩,
    fun hmem ↦ ?_⟩
  have hev := ((mem_polySubspace_iff hdeg hlc 1 _).mp hmem).1
  rw [y_sq, evenPart_algebraMap, mem_degreeLT, xBound_one,
    degree_eq_natDegree (isPosCubic_shortWeierstrassPoly one_pos (-1 : ℝ) 1).ne_zero, hdeg] at hev
  exact absurd hev (by decide)

/-- Positive witness that `basisMonomialsBn φ 2` is linearly independent and spans a
3-dimensional space for $\phi(x) = x^3 - x + 1$. -/
theorem isCompl_polySubspace_Bn_witness :
    let φ : ℝ[X] := shortWeierstrassPoly (-1) 1
    LinearIndependent ℝ (basisMonomialsBn φ 2) ∧
      Module.finrank ℝ (Submodule.span ℝ (Set.range (basisMonomialsBn φ 2))) = 3 := by
  have hdeg : (shortWeierstrassPoly (-1 : ℝ) 1).natDegree = 3 := natDegree_shortWeierstrassPoly _ _
  have hlc : IsUnit (shortWeierstrassPoly (-1 : ℝ) 1).leadingCoeff := by
    rw [(monic_shortWeierstrassPoly (-1 : ℝ) 1).leadingCoeff]; exact isUnit_one
  have h := isCompl_polySubspace_span_Bn hdeg hlc (le_refl 2)
  exact ⟨h.1, finrank_eq_of_isCompl_polySubspace hdeg (le_refl 2) h.2.1 h.2.2⟩

/-- Sharpness counterexample: for quadratic $\phi(x) = x^2$, $\deg \phi = 2$, $y^2 - x^2 = 0$,
and $\dim \Pi_2(\gamma) = 5 < 6$. -/
theorem quadratic_counterexample_finrank_lt_six :
    let φ : ℝ[X] := X ^ 2
    φ.natDegree = 2 ∧
      y φ ^ 2 - x φ ^ 2 = 0 ∧
      Module.finrank ℝ (polySubspace φ 2) = 5 ∧
      Module.finrank ℝ (polySubspace φ 2) < 6 := by
  intro φ
  have hrel : y φ ^ 2 - x φ ^ 2 = 0 := by
    rw [y_sq, x_def, ← map_pow, sub_self]
  let v : Fin 5 → CoordinateRing φ := ![1, x φ, y φ, x φ ^ 2, x φ * y φ]
  have hmem : ∀ i : Fin 5, v i ∈ polySubspace φ 2 := by
    intro i; fin_cases i
    · refine ⟨1, (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr (by simp), by simp [v]⟩
    · refine ⟨MvPolynomial.X 0, (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr (by simp),
        by simp [v]⟩
    · refine ⟨MvPolynomial.X 1, (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr (by simp),
        by simp [v]⟩
    · refine ⟨MvPolynomial.X 0 ^ 2, (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr (by simp),
        by simp [v]⟩
    · refine ⟨MvPolynomial.X 0 * MvPolynomial.X 1,
        (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr ?_, by simp [v]⟩
      exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
  have hspan : polySubspace φ 2 = Submodule.span ℝ (Set.range v) := by
    apply le_antisymm
    · rw [polySubspace_def, MvPolynomial.restrictTotalDegree_eq_span, Submodule.map_span,
        Submodule.span_le]
      rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
      have hdeg_s : s 0 + s 1 ≤ 2 := by
        have hs' : s.degree ≤ 2 := hs
        rwa [Finsupp.degree_eq_sum, Fin.sum_univ_two] at hs'
      change mvToCoordinateRing φ (MvPolynomial.monomial s 1) ∈ Submodule.span ℝ (Set.range v)
      rw [mvToCoordinateRing_monomial]
      have hs0 : s 0 = 0 ∨ s 0 = 1 ∨ s 0 = 2 := by omega
      have hs1 : s 1 = 0 ∨ s 1 = 1 ∨ s 1 = 2 := by omega
      rcases hs0 with h0 | h0 | h0 <;> rcases hs1 with h1 | h1 | h1 <;>
        simp only [h0, h1, pow_zero, pow_one, mul_one, one_mul]
      · exact Submodule.subset_span ⟨0, rfl⟩
      · exact Submodule.subset_span ⟨2, rfl⟩
      · have hy2 : y φ ^ 2 = v 3 := by rw [sub_eq_zero.mp hrel]; rfl
        rw [hy2]; exact Submodule.subset_span ⟨3, rfl⟩
      · exact Submodule.subset_span ⟨1, rfl⟩
      · exact Submodule.subset_span ⟨4, rfl⟩
      · omega
      · exact Submodule.subset_span ⟨3, rfl⟩
      · omega
      · omega
    · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact hmem i
  have hli : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hsmul_ev (r : ℝ) (z : CoordinateRing φ) : evenPart φ (r • z) = C r * evenPart φ z := by
      rw [← LinearMap.restrictScalars_apply ℝ, map_smul, LinearMap.restrictScalars_apply,
        Algebra.smul_def, Polynomial.algebraMap_eq]
    have hsmul_od (r : ℝ) (z : CoordinateRing φ) : oddPart φ (r • z) = C r * oddPart φ z := by
      rw [← LinearMap.restrictScalars_apply ℝ, map_smul, LinearMap.restrictScalars_apply,
        Algebra.smul_def, Polynomial.algebraMap_eq]
    have hx2_ev : evenPart φ (x φ ^ 2) = X ^ 2 := by
      rw [x_def, ← map_pow, AdjoinRoot.algebraMap_eq, evenPart_of]
    have hx2_od : oddPart φ (x φ ^ 2) = 0 := by
      rw [x_def, ← map_pow, AdjoinRoot.algebraMap_eq, oddPart_of]
    have hxy_ev : evenPart φ (x φ * y φ) = 0 := by
      rw [x_def, AdjoinRoot.algebraMap_eq, evenPart_of_mul_y]
    have hxy_od : oddPart φ (x φ * y φ) = X := by
      rw [x_def, AdjoinRoot.algebraMap_eq, oddPart_of_mul_y]
    have hev := congrArg (evenPart φ) hc
    rw [Fin.sum_univ_five] at hev
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_add, map_zero,
      hsmul_ev, evenPart_one, evenPart_x, evenPart_y, hx2_ev, hxy_ev, mul_zero, add_zero] at hev
    have hod := congrArg (oddPart φ) hc
    rw [Fin.sum_univ_five] at hod
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_add, map_zero,
      hsmul_od, oddPart_one, oddPart_x, oddPart_y, hx2_od, hxy_od, mul_zero, add_zero,
      zero_add] at hod
    have hc0 : c 0 = 0 := by
      simpa [coeff_C, coeff_X] using congrArg (fun p : ℝ[X] ↦ p.coeff 0) hev
    have hc1 : c 1 = 0 := by
      simpa [coeff_C, coeff_X] using congrArg (fun p : ℝ[X] ↦ p.coeff 1) hev
    have hc3 : c 3 = 0 := by
      simpa [coeff_C, coeff_X] using congrArg (fun p : ℝ[X] ↦ p.coeff 2) hev
    have hc2 : c 2 = 0 := by
      simpa [coeff_C, coeff_X] using congrArg (fun p : ℝ[X] ↦ p.coeff 0) hod
    have hc4 : c 4 = 0 := by
      simpa [coeff_C, coeff_X] using congrArg (fun p : ℝ[X] ↦ p.coeff 1) hod
    fin_cases i <;> assumption
  have hfin : Module.finrank ℝ (polySubspace φ 2) = 5 := by
    rw [hspan, finrank_span_eq_card hli, Fintype.card_fin]
  exact ⟨natDegree_X_pow 2, hrel, hfin, by omega⟩

end NonTautologyWitnesses

end Papers.arxiv_2011_10884
