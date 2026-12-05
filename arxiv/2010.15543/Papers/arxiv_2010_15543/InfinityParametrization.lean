module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Massimiliano Sala, Daniele Taufer, "The
   group structure of elliptic curves over Z/NZ", arXiv:2010.15543,
   https://arxiv.org/abs/2010.15543, DOI: https://doi.org/10.1515/jmc-2023-0025. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Papers.arxiv_2010_15543.EllipticCurveRing
public import Papers.arxiv_2010_15543.RingSplitting
public import Papers.arxiv_2010_15543.StrongRank

import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Reduction Modulo $p$ and Polynomial Parametrization of Points at Infinity

This module formalizes the first part of Section 3 of
*The group structure of elliptic curves over $\mathbb{Z}/N\mathbb{Z}$* (`arXiv:2010.15543`,
Massimiliano Sala and Daniele Taufer), under standard Lean axioms.

Given a prime `p`, an exponent `e ≥ 1`, and a short Weierstrass elliptic curve
`E = shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e))`, we construct the canonical reduction
homomorphism `zmodProj : E(ZMod (p^e)) →+ E(ZMod p)` and its composition `zmodProjToAffine` into
`W.toAffine.Point`, characterize affine and infinity representatives, and construct the truncated
recursive integer polynomial `infPoly A B e` parametrizing `E^∞` together with its modulo-`p^10`
and modulo-`p^11` expansions (Proposition 11, ).

## Main declarations

* `isElliptic_shortCurve_zmod_prime_of_pow`, `two_ne_zero_zmod_prime`,
  `three_le_of_isElliptic_shortCurve_zmod`, `odd_of_isElliptic_shortCurve_zmod`, `zmodProj`,
  `zmodProjToAffine`: canonical reduction modulo `p` and odd-prime consequence of ellipticity.
* `isAffine_zmodPow_iff`, `isInfinity_zmodPow_iff_mem_ker`,
  `isInfinity_zmodPow_iff_toAffine_eq_zero`, `isInfinity_zmodPow_iff_exists_rep`,
  `mk_eq_mk_of_one_mid_iff`: prescribed representatives on $E^a$ and $E^\infty$.
* `infPolyAux`, `infPoly`, `natDegree_infPoly_le`, `X_pow_three_dvd_infPoly`,
  `coeff_infPoly_zero`, `infPoly_eval_eq_of_equation`, `infPoly_eval_equation`, `infPoint`,
  `exists_unique_infPoint_eq`, `infPoly_congr_mod_pow_eleven`, `infPoly_congr_mod_pow_ten`:
  explicit polynomial parametrization of points at infinity and its congruence modulo `p ^ 10`.

## Source correspondence

* Prescribed representatives (`main.tex` lines 463–476):
  `isAffine_zmodPow_iff`, `isInfinity_zmodPow_iff_mem_ker`, `isInfinity_zmodPow_iff_exists_rep`,
  `mk_eq_mk_of_one_mid_iff`.
* Proposition 11 (, `main.tex` lines 548–599): `infPolyAux`, `infPoly`,
  `natDegree_infPoly_le`, `infPoly_eval_eq_of_equation`, `infPoly_eval_equation`, `infPoint`,
  `exists_unique_infPoint_eq`, `infPoly_congr_mod_pow_ten`.
-/

public section

namespace Papers.arxiv_2010_15543

open scoped Matrix

/-! ### 1. Canonical reduction homomorphism `ZMod (p ^ e) → ZMod p` -/

section CanonicalReduction

/-- Ellipticity of a short Weierstrass curve over `ZMod (p ^ e)` (`1 ≤ e`) descends to `ZMod p`. -/
theorem isElliptic_shortCurve_zmod_prime_of_pow {p e : ℕ} [Fact p.Prime] (he : 1 ≤ e) {A B : ℤ}
    [(shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e))).IsElliptic] :
    (shortCurve (A : ZMod p) (B : ZMod p)).IsElliptic :=
  isElliptic_shortCurve_zmod_of_dvd (dvd_pow_self p (by omega : e ≠ 0))

/-- If `shortCurve A B` is elliptic over `ZMod (p ^ e)` (`1 ≤ e`), then `2 ≠ 0` in `ZMod p`. -/
theorem two_ne_zero_zmod_prime {p e : ℕ} [Fact p.Prime] (he : 1 ≤ e) {A B : ℤ}
    [(shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e))).IsElliptic] :
    (2 : ZMod p) ≠ 0 := by
  have hE : (shortCurve (A : ZMod p) (B : ZMod p)).IsElliptic :=
    isElliptic_shortCurve_zmod_prime_of_pow he
  exact ((isElliptic_shortCurve_iff (A : ZMod p) (B : ZMod p)).mp hE).1.ne_zero

/-- If `shortCurve A B` is elliptic over `ZMod (p ^ e)` (`1 ≤ e`), then `3 ≤ p`. -/
theorem three_le_of_isElliptic_shortCurve_zmod {p e : ℕ} [Fact p.Prime] (he : 1 ≤ e) {A B : ℤ}
    [(shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e))).IsElliptic] :
    3 ≤ p := by
  have hp : p.Prime := Fact.out
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod_prime he (A := A) (B := B)
  have hpne2 : p ≠ 2 := by
    rintro rfl
    exact h2 (ZMod.natCast_self 2)
  have h2le : 2 ≤ p := hp.two_le
  omega

/-- If `shortCurve A B` is elliptic over `ZMod (p ^ e)` (`1 ≤ e`), then `p` is odd. -/
theorem odd_of_isElliptic_shortCurve_zmod {p e : ℕ} [Fact p.Prime] (he : 1 ≤ e) {A B : ℤ}
    [(shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e))).IsElliptic] :
    Odd p := by
  have hp : p.Prime := Fact.out
  have h3 : 3 ≤ p := three_le_of_isElliptic_shortCurve_zmod he (A := A) (B := B)
  exact hp.odd_of_ne_two (by omega)

private lemma map_shortCurve_zmod_prime (p e : ℕ) [Fact p.Prime] (he : 1 ≤ e) (A B : ℤ) :
    (shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e))).map
        (ZMod.castHom (dvd_pow_self p (by omega : e ≠ 0)) (ZMod p)) =
      shortCurve (A : ZMod p) (B : ZMod p) := by
  rw [map_shortCurve, map_intCast, map_intCast]

/-- Reduction of a projective short-Weierstrass solution from `ZMod (p ^ e)` to `ZMod p`. -/
theorem zmod_prime_equation_comp {p e : ℕ} [Fact p.Prime] (he : 1 ≤ e) {A B : ℤ}
    {v : Fin 3 → ZMod (p ^ e)}
    (heq : (shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e))).toProjective.Equation v) :
    (shortCurve (A : ZMod p) (B : ZMod p)).toProjective.Equation
      (ZMod.castHom (dvd_pow_self p (by omega : e ≠ 0)) (ZMod p) ∘ v) := by
  have h := equation_map_comp (ZMod.castHom (dvd_pow_self p (by omega : e ≠ 0)) (ZMod p)) heq
  rwa [map_shortCurve_zmod_prime p e he A B] at h

/-- Reduction of an affine short-Weierstrass solution from `ZMod (p ^ e)` to `ZMod p`. -/
theorem zmod_prime_affine_equation {p e : ℕ} [Fact p.Prime] (he : 1 ≤ e) {A B : ℤ}
    {x y : ZMod (p ^ e)}
    (h : (shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e))).toAffine.Equation x y) :
    (shortCurve (A : ZMod p) (B : ZMod p)).toAffine.Equation
      (ZMod.castHom (dvd_pow_self p (by omega : e ≠ 0)) (ZMod p) x)
      (ZMod.castHom (dvd_pow_self p (by omega : e ≠ 0)) (ZMod p) y) := by
  have h' :=
    RingPoint.affine_equation_map (ZMod.castHom (dvd_pow_self p (by omega : e ≠ 0)) (ZMod p)) h
  rwa [map_shortCurve_zmod_prime p e he A B] at h'

/-- Casting a `RingPoint` along a reflexive curve equality is the identity. -/
theorem ringPoint_cast_rfl {R : Type*} [CommRing R] {W : WeierstrassCurve R} (P : RingPoint W) :
    RingPoint.cast (rfl : W = W) P = P := by
  induction P using RingPoint.ind with
  | hmk v hv heq => rw [RingPoint.cast_mk]

/-- Casting an affine point `RingPoint.some heq` across a curve equality yields `RingPoint.some`. -/
theorem ringPoint_cast_some {R : Type*} [CommRing R] {W₁ W₂ : WeierstrassCurve R} (h : W₁ = W₂)
    {x y : R} (heq : W₁.toAffine.Equation x y) :
    RingPoint.cast h (RingPoint.some heq) = RingPoint.some (h ▸ heq) := by
  subst h
  exact ringPoint_cast_rfl _

/-- Canonical reduction homomorphism `E_{A,B}(ZMod (p ^ e)) →+ E_{A,B}(ZMod p)`. -/
noncomputable def zmodProj (p e : ℕ) [Fact p.Prime] (he : 1 ≤ e) (A B : ℤ)
    [(shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e))).IsElliptic] :
    @AddMonoidHom
      (RingPoint (shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e))))
      (RingPoint (shortCurve (A : ZMod p) (B : ZMod p)))
      _
      (@RingPoint.instAddCommGroupRingPoint (ZMod p) _ _ (shortCurve (A : ZMod p) (B : ZMod p))
        (isElliptic_shortCurve_zmod_prime_of_pow he)).toAddZero := by
  have : (shortCurve (A : ZMod p) (B : ZMod p)).IsElliptic :=
    isElliptic_shortCurve_zmod_prime_of_pow he
  exact (RingPoint.castAddEquiv (map_shortCurve_zmod_prime p e he A B)).toAddMonoidHom.comp
    (RingPoint.mapAddMonoidHom (shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e)))
      (ZMod.castHom (dvd_pow_self p (by omega : e ≠ 0)) (ZMod p)))

@[simp]
theorem zmodProj_mk (p e : ℕ) [Fact p.Prime] (he : 1 ≤ e) (A B : ℤ)
    [(shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e))).IsElliptic]
    {v : Fin 3 → ZMod (p ^ e)} (hv : Module.IsUnimodular (ZMod (p ^ e)) v)
    (heq : (shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e))).toProjective.Equation v) :
    zmodProj p e he A B (RingPoint.mk hv heq) =
      RingPoint.mk
        (isUnimodular_comp_ringHom
          (ZMod.castHom (dvd_pow_self p (by omega : e ≠ 0)) (ZMod p)) hv)
        (zmod_prime_equation_comp he heq) := by
  have : (shortCurve (A : ZMod p) (B : ZMod p)).IsElliptic :=
    isElliptic_shortCurve_zmod_prime_of_pow he
  simp [zmodProj]

@[simp]
theorem zmodProj_some (p e : ℕ) [Fact p.Prime] (he : 1 ≤ e) (A B : ℤ)
    [(shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e))).IsElliptic]
    {x y : ZMod (p ^ e)}
    (h : (shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e))).toAffine.Equation x y) :
    zmodProj p e he A B (RingPoint.some h) = RingPoint.some (zmod_prime_affine_equation he h) := by
  have : (shortCurve (A : ZMod p) (B : ZMod p)).IsElliptic :=
    isElliptic_shortCurve_zmod_prime_of_pow he
  simp only [zmodProj, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
    RingPoint.castAddEquiv_apply, RingPoint.mapAddMonoidHom_some, ringPoint_cast_some]

theorem zmodProj_zero (p e : ℕ) [Fact p.Prime] (he : 1 ≤ e) (A B : ℤ)
    [(shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e))).IsElliptic] :
    zmodProj p e he A B 0 = 0 :=
  map_zero (zmodProj p e he A B)

/-- Canonical reduction homomorphism landing in Mathlib's affine curve group over `ZMod p`. -/
noncomputable def zmodProjToAffine (p e : ℕ) [Fact p.Prime] (he : 1 ≤ e) (A B : ℤ)
    [(shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e))).IsElliptic] :
    RingPoint (shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e))) →+
      (shortCurve (A : ZMod p) (B : ZMod p)).toAffine.Point := by
  have : (shortCurve (A : ZMod p) (B : ZMod p)).IsElliptic :=
    isElliptic_shortCurve_zmod_prime_of_pow he
  exact (RingPoint.toAffineAddEquiv (shortCurve (A : ZMod p) (B : ZMod p))).toAddMonoidHom.comp
    (zmodProj p e he A B)

theorem zmodProjToAffine_apply (p e : ℕ) [Fact p.Prime] (he : 1 ≤ e) (A B : ℤ)
    [(shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e))).IsElliptic]
    [(shortCurve (A : ZMod p) (B : ZMod p)).IsElliptic]
    (P : RingPoint (shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e)))) :
    zmodProjToAffine p e he A B P =
      RingPoint.toAffineAddEquiv (shortCurve (A : ZMod p) (B : ZMod p))
        (zmodProj p e he A B P) := by
  rfl

@[simp]
theorem zmodProjToAffine_some (p e : ℕ) [Fact p.Prime] (he : 1 ≤ e) (A B : ℤ)
    [(shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e))).IsElliptic]
    {x y : ZMod (p ^ e)}
    (h : (shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e))).toAffine.Equation x y) :
    zmodProjToAffine p e he A B (RingPoint.some h) =
      WeierstrassCurve.Affine.Point.some _ _
        ((@WeierstrassCurve.Affine.equation_iff_nonsingular _ _ _ _
          (isElliptic_shortCurve_zmod_prime_of_pow he) _ _).mp
          (zmod_prime_affine_equation he h)) := by
  have : (shortCurve (A : ZMod p) (B : ZMod p)).IsElliptic :=
    isElliptic_shortCurve_zmod_prime_of_pow he
  rw [zmodProjToAffine_apply, zmodProj_some, RingPoint.toAffineAddEquiv_some]

theorem zmodProjToAffine_eq_zero_iff (p e : ℕ) [Fact p.Prime] (he : 1 ≤ e) (A B : ℤ)
    [(shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e))).IsElliptic]
    (P : RingPoint (shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e)))) :
    zmodProjToAffine p e he A B P = 0 ↔ zmodProj p e he A B P = 0 := by
  have : (shortCurve (A : ZMod p) (B : ZMod p)).IsElliptic :=
    isElliptic_shortCurve_zmod_prime_of_pow he
  rw [zmodProjToAffine_apply]
  exact map_eq_zero_iff (RingPoint.toAffineAddEquiv (shortCurve (A : ZMod p) (B : ZMod p)))
    (RingPoint.toAffineAddEquiv _).injective

end CanonicalReduction

/-! ### 2. Prescribed representatives on affine and infinity points -/

section PrescribedRepresentatives

/-- In `ZMod (p ^ e)` (`1 ≤ e`), divisibility by `p` is equivalent to vanishing modulo `p`. -/
theorem prime_dvd_zmodPow_iff_castHom_eq_zero {p e : ℕ} [Fact p.Prime] (he : 1 ≤ e)
    (x : ZMod (p ^ e)) :
    (p : ZMod (p ^ e)) ∣ x ↔
      ZMod.castHom (dvd_pow_self p (by omega : e ≠ 0)) (ZMod p) x = 0 := by
  let π := ZMod.castHom (dvd_pow_self p (by omega : e ≠ 0)) (ZMod p)
  constructor
  · rintro ⟨y, rfl⟩
    change π ((p : ZMod (p ^ e)) * y) = 0
    rw [map_mul, map_natCast, ZMod.natCast_self, zero_mul]
  · intro hx
    have hxval : ((x.val : ℕ) : ZMod p) = 0 := by
      simpa [π, ZMod.natCast_zmod_val] using hx
    obtain ⟨k, hk⟩ := (ZMod.natCast_eq_zero_iff x.val p).mp hxval
    refine ⟨(k : ZMod (p ^ e)), ?_⟩
    rw [← ZMod.natCast_zmod_val x, hk, Nat.cast_mul]

/-- In `ZMod (p ^ e)` (`1 ≤ e`), an element is a unit iff its reduction modulo `p` is nonzero. -/
theorem isUnit_zmodPow_iff_castHom_ne_zero {p e : ℕ} [Fact p.Prime] (he : 1 ≤ e)
    (x : ZMod (p ^ e)) :
    IsUnit x ↔ ZMod.castHom (dvd_pow_self p (by omega : e ≠ 0)) (ZMod p) x ≠ 0 := by
  have hp : p.Prime := Fact.out
  let π := ZMod.castHom (dvd_pow_self p (by omega : e ≠ 0)) (ZMod p)
  constructor
  · intro hx
    exact (hx.map π).ne_zero
  · intro hx
    have hndvd : ¬ p ∣ x.val := by
      intro hdvd
      apply hx
      rw [← ZMod.natCast_zmod_val x, map_natCast]
      exact (ZMod.natCast_eq_zero_iff x.val p).mpr hdvd
    have hcop : x.val.Coprime (p ^ e) := (hp.coprime_iff_not_dvd.mpr hndvd).symm.pow_right e
    rw [← ZMod.natCast_zmod_val x]
    exact (ZMod.isUnit_iff_coprime x.val (p ^ e)).mpr hcop

private lemma not_isUnit_zmodPow_iff_prime_dvd {p e : ℕ} [Fact p.Prime] (he : 1 ≤ e)
    (x : ZMod (p ^ e)) :
    ¬ IsUnit x ↔ (p : ZMod (p ^ e)) ∣ x := by
  rw [isUnit_zmodPow_iff_castHom_ne_zero he, not_not, prime_dvd_zmodPow_iff_castHom_eq_zero he]

/-- In `ZMod (p ^ e)` (`1 ≤ e`), adding a multiple of `p` to `1` produces a unit. -/
theorem isUnit_one_add_of_prime_dvd {p e : ℕ} [Fact p.Prime] (he : 1 ≤ e)
    {y : ZMod (p ^ e)} (hy : (p : ZMod (p ^ e)) ∣ y) : IsUnit (1 + y) := by
  rw [isUnit_zmodPow_iff_castHom_ne_zero he, map_add, map_one,
    (prime_dvd_zmodPow_iff_castHom_eq_zero he y).mp hy, add_zero]
  exact one_ne_zero

/-- Over a field, the only point at infinity on `shortCurve A B` is `0`. -/
theorem eq_zero_of_isInfinity_field {F : Type*} [Field F] {A B : F}
    {P : RingPoint (shortCurve A B)} (hP : P.IsInfinity) : P = 0 := by
  induction P using RingPoint.ind with
  | hmk v hv heq =>
    have hv2 : v 2 = 0 := by
      have hnu : ¬ IsUnit (v 2) := (RingPoint.isInfinity_mk_iff hv heq).mp hP
      rwa [isUnit_iff_ne_zero, not_not] at hnu
    have hv0 : v 0 = 0 := by
      rw [WeierstrassCurve.Projective.equation_iff] at heq
      simp only [shortCurve_a₁, shortCurve_a₂, shortCurve_a₃, shortCurve_a₄, shortCurve_a₆, hv2,
        zero_mul, mul_zero, add_zero, zero_pow (by norm_num : 2 ≠ 0),
        zero_pow (by norm_num : 3 ≠ 0)] at heq
      simpa using heq
    have hv1 : v 1 ≠ 0 := by
      intro h1
      have hvzero : v = 0 := by
        ext i; fin_cases i <;> simp [hv0, h1, hv2]
      obtain ⟨f, hf⟩ := Module.isUnimodular_iff.mp hv
      rw [hvzero, map_zero] at hf
      exact zero_ne_one hf
    rw [RingPoint.zero_def, RingPoint.mk_eq_mk_iff]
    refine ⟨Units.mk0 (v 1) hv1, ?_⟩
    ext i; fin_cases i <;> simp [Units.smul_def, hv0, hv2]

/-- Over `ZMod (p ^ e)`, a point is affine iff it equals `RingPoint.some h` for some affine
`(X, Y)`. -/
theorem isAffine_zmodPow_iff {p e : ℕ} {A B : ℤ}
    (P : RingPoint (shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e)))) :
    P.IsAffine ↔
      ∃ (X Y : ZMod (p ^ e))
        (h : (shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e))).toAffine.Equation X Y),
        P = RingPoint.some h :=
  RingPoint.isAffine_iff_exists_some P

/-- Over `ZMod (p ^ e)` (`1 ≤ e`), a point is at infinity iff it lies in the kernel of `zmodProj`.
-/
theorem isInfinity_zmodPow_iff_mem_ker {p e : ℕ} [Fact p.Prime] (he : 1 ≤ e) {A B : ℤ}
    [(shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e))).IsElliptic]
    (P : RingPoint (shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e)))) :
    P.IsInfinity ↔ zmodProj p e he A B P = 0 := by
  induction P using RingPoint.ind with
  | hmk v hv heq =>
    rw [RingPoint.isInfinity_mk_iff, zmodProj_mk]
    constructor
    · intro hnu
      have hv2 : ZMod.castHom (dvd_pow_self p (by omega : e ≠ 0)) (ZMod p) (v 2) = 0 :=
        (prime_dvd_zmodPow_iff_castHom_eq_zero he (v 2)).mp
          ((not_isUnit_zmodPow_iff_prime_dvd he (v 2)).mp hnu)
      refine eq_zero_of_isInfinity_field ?_
      rw [RingPoint.isInfinity_mk_iff]
      simp [hv2]
    · intro hz
      rw [RingPoint.zero_def, RingPoint.mk_eq_mk_iff] at hz
      obtain ⟨u, hu⟩ := hz
      have hv2 : ZMod.castHom (dvd_pow_self p (by omega : e ≠ 0)) (ZMod p) (v 2) = 0 := by
        simpa [Units.smul_def] using (congrFun hu 2).symm
      exact (not_isUnit_zmodPow_iff_prime_dvd he (v 2)).mpr
        ((prime_dvd_zmodPow_iff_castHom_eq_zero he (v 2)).mpr hv2)

/-- Over `ZMod (p ^ e)` (`1 ≤ e`), a point is at infinity iff its affine reduction modulo `p` is
`0`. -/
theorem isInfinity_zmodPow_iff_toAffine_eq_zero {p e : ℕ} [Fact p.Prime] (he : 1 ≤ e) {A B : ℤ}
    [(shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e))).IsElliptic]
    (P : RingPoint (shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e)))) :
    P.IsInfinity ↔ zmodProjToAffine p e he A B P = 0 := by
  rw [isInfinity_zmodPow_iff_mem_ker he, zmodProjToAffine_eq_zero_iff]

/-- Over `ZMod (p ^ e)` (`1 ≤ e`), a point is at infinity iff it admits a representative
`(X : 1 : Z)` with `p ∣ X` and `p ∣ Z`. -/
theorem isInfinity_zmodPow_iff_exists_rep {p e : ℕ} [Fact p.Prime] (he : 1 ≤ e) {A B : ℤ}
    (P : RingPoint (shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e)))) :
    P.IsInfinity ↔
      ∃ (X Z : ZMod (p ^ e)), (p : ZMod (p ^ e)) ∣ X ∧ (p : ZMod (p ^ e)) ∣ Z ∧
        ∃ (hv : Module.IsUnimodular (ZMod (p ^ e)) ![X, 1, Z])
          (heq : (shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e))).toProjective.Equation
            ![X, 1, Z]),
          P = RingPoint.mk hv heq := by
  let π := ZMod.castHom (dvd_pow_self p (by omega : e ≠ 0)) (ZMod p)
  constructor
  · intro hinf
    induction P using RingPoint.ind with
    | hmk v hv heq =>
      have hv2_dvd : (p : ZMod (p ^ e)) ∣ v 2 :=
        (not_isUnit_zmodPow_iff_prime_dvd he (v 2)).mp
          ((RingPoint.isInfinity_mk_iff hv heq).mp hinf)
      have hv2_zero : π (v 2) = 0 :=
        (prime_dvd_zmodPow_iff_castHom_eq_zero he (v 2)).mp hv2_dvd
      have hproj_p := zmod_prime_equation_comp he heq
      have hv0_zero : π (v 0) = 0 := by
        rw [WeierstrassCurve.Projective.equation_iff] at hproj_p
        simp only [Function.comp_apply, shortCurve_a₁, shortCurve_a₂, shortCurve_a₃, shortCurve_a₄,
          shortCurve_a₆, zero_mul, add_zero] at hproj_p
        change (π (v 1)) ^ 2 * π (v 2) -
            ((π (v 0)) ^ 3 + (A : ZMod p) * π (v 0) * (π (v 2)) ^ 2 +
              (B : ZMod p) * (π (v 2)) ^ 3) = 0 at hproj_p
        rw [hv2_zero] at hproj_p
        simpa using hproj_p
      have hv1_ne : π (v 1) ≠ 0 := by
        intro hv1_zero
        have hcomp_zero : π ∘ v = 0 := by
          ext i; fin_cases i <;> simp [hv0_zero, hv1_zero, hv2_zero]
        obtain ⟨f, hf⟩ := Module.isUnimodular_iff.mp (isUnimodular_comp_ringHom π hv)
        rw [hcomp_zero, map_zero] at hf
        exact zero_ne_one hf
      obtain ⟨u, hu⟩ := (isUnit_zmodPow_iff_castHom_ne_zero he (v 1)).mpr hv1_ne
      let X : ZMod (p ^ e) := ↑u⁻¹ * v 0
      let Z : ZMod (p ^ e) := ↑u⁻¹ * v 2
      have hscaled : (u⁻¹ : (ZMod (p ^ e))ˣ) • v = ![X, 1, Z] := by
        ext i; fin_cases i <;> simp [X, Z, Units.smul_def, ← hu]
      have hX : (p : ZMod (p ^ e)) ∣ X := by
        rw [prime_dvd_zmodPow_iff_castHom_eq_zero he]
        change π (↑u⁻¹ * v 0) = 0
        rw [map_mul, hv0_zero, mul_zero]
      have hZ : (p : ZMod (p ^ e)) ∣ Z := by
        rw [prime_dvd_zmodPow_iff_castHom_eq_zero he]
        change π (↑u⁻¹ * v 2) = 0
        rw [map_mul, hv2_zero, mul_zero]
      have hv' : Module.IsUnimodular (ZMod (p ^ e)) ![X, 1, Z] :=
        IsUnit.isUnimodular_pi (i := 1) (by simp)
      have heq' : (shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e))).toProjective.Equation
          ![X, 1, Z] := by
        rw [← hscaled]
        exact ((shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e))).toProjective.equation_smul v
          u⁻¹.isUnit).mpr heq
      refine ⟨X, Z, hX, hZ, hv', heq', (RingPoint.mk_eq_mk_iff _ _ _ _).mpr ⟨u, ?_⟩⟩
      rw [← hscaled, smul_inv_smul]
  · rintro ⟨X, Z, -, hZ, hv, heq, rfl⟩
    rw [RingPoint.isInfinity_mk_iff]
    exact (not_isUnit_zmodPow_iff_prime_dvd he Z).mpr hZ

/-- Equality of `(X : 1 : Z)` representatives forces coordinatewise equality. -/
theorem mk_eq_mk_of_one_mid_iff {R : Type*} [CommRing R] {W : WeierstrassCurve R}
    {X₁ Z₁ X₂ Z₂ : R} (hv₁ : Module.IsUnimodular R ![X₁, 1, Z₁])
    (heq₁ : W.toProjective.Equation ![X₁, 1, Z₁]) (hv₂ : Module.IsUnimodular R ![X₂, 1, Z₂])
    (heq₂ : W.toProjective.Equation ![X₂, 1, Z₂]) :
    RingPoint.mk hv₁ heq₁ = RingPoint.mk hv₂ heq₂ ↔ X₁ = X₂ ∧ Z₁ = Z₂ := by
  rw [RingPoint.mk_eq_mk_iff]
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun ⟨hX, hZ⟩ ↦ ⟨1, by rw [hX, hZ, one_smul]⟩⟩
  have hu1 : (u : R) = 1 := by simpa [Units.smul_def] using congrFun hu 1
  exact ⟨(by simpa [Units.smul_def, hu1] using congrFun hu 0 : X₂ = X₁).symm,
    (by simpa [Units.smul_def, hu1] using congrFun hu 2 : Z₂ = Z₁).symm⟩

end PrescribedRepresentatives

/-! ### 3. Polynomial parametrization of points at infinity -/

section InfPointsPolynomial

open Polynomial

/-- Truncation of an integer polynomial to terms of degree strictly less than `e`. -/
private noncomputable def polyTrunc (e : ℕ) (f : ℤ[X]) : ℤ[X] :=
  ∑ k ∈ Finset.range e, Polynomial.monomial k (f.coeff k)

private lemma coeff_polyTrunc (e : ℕ) (f : ℤ[X]) (k : ℕ) :
    (polyTrunc e f).coeff k = if k < e then f.coeff k else 0 := by
  have hsum : (polyTrunc e f).coeff k =
      ∑ b ∈ Finset.range e, (Polynomial.monomial b (f.coeff b)).coeff k := by
    rw [polyTrunc, ← Polynomial.lcoeff_apply, map_sum]
    rfl
  rw [hsum]
  simp only [Polynomial.coeff_monomial]
  by_cases hk : k < e
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hk h, Finset.sum_eq_single k]
    · simp
    · intro b _ hbk; simp [hbk]
    · intro hmem; exact (hmem (Finset.mem_range.mpr hk)).elim
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk]
    refine Finset.sum_eq_zero fun b hb ↦ ?_
    have hbk : b ≠ k := fun h ↦ hk (h ▸ Finset.mem_range.mp hb)
    simp [hbk]

/-- Recursive integer polynomial sequence approximating the `Z`-coordinate of points at infinity:
`infPolyAux A B 0 = 0`, `infPolyAux A B (n + 1) = X³ + A X f_n² + B f_n³`. -/
noncomputable def infPolyAux (A B : ℤ) : ℕ → ℤ[X]
  | 0 => 0
  | n + 1 =>
    X ^ 3 + C A * X * (infPolyAux A B n) ^ 2 + C B * (infPolyAux A B n) ^ 3

@[simp]
theorem infPolyAux_zero (A B : ℤ) : infPolyAux A B 0 = 0 := by rfl

@[simp]
theorem infPolyAux_succ (A B : ℤ) (n : ℕ) :
    infPolyAux A B (n + 1) =
      X ^ 3 + C A * X * (infPolyAux A B n) ^ 2 + C B * (infPolyAux A B n) ^ 3 := by rfl

/-- The truncated integer polynomial of degree `< e` parametrizing points at infinity over
`ZMod (p ^ e)`. -/
noncomputable def infPoly (A B : ℤ) (e : ℕ) : ℤ[X] :=
  polyTrunc e (infPolyAux A B e)

theorem infPoly_coeff (A B : ℤ) (e k : ℕ) :
    (infPoly A B e).coeff k = if k < e then (infPolyAux A B e).coeff k else 0 :=
  coeff_polyTrunc e (infPolyAux A B e) k

/-- The polynomial `infPoly A B e` has degree at most `e - 1` for `1 ≤ e`. -/
theorem natDegree_infPoly_le (A B : ℤ) {e : ℕ} (he : 1 ≤ e) :
    (infPoly A B e).natDegree ≤ e - 1 := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
  rw [infPoly_coeff, ite_eq_right_iff.mpr (by omega)]

private lemma X_pow_three_dvd_infPolyAux (A B : ℤ) (n : ℕ) :
    X ^ 3 ∣ infPolyAux A B n := by
  induction n with
  | zero => exact dvd_zero _
  | succ n ih =>
    rw [infPolyAux_succ]
    refine dvd_add (dvd_add dvd_rfl ?_) ?_
    · have h2 : X ^ 3 ∣ (infPolyAux A B n) ^ 2 := dvd_pow ih (by norm_num)
      exact dvd_mul_of_dvd_right h2 _
    · have h3 : X ^ 3 ∣ (infPolyAux A B n) ^ 3 := dvd_pow ih (by norm_num)
      exact dvd_mul_of_dvd_right h3 _

/-- Every term of `infPoly A B e` has degree at least `3`, so `X ^ 3 ∣ infPoly A B e`. -/
theorem X_pow_three_dvd_infPoly (A B : ℤ) (e : ℕ) :
    X ^ 3 ∣ infPoly A B e := by
  rw [Polynomial.X_pow_dvd_iff]
  intro d hd
  rw [infPoly_coeff]
  split_ifs
  · exact (Polynomial.X_pow_dvd_iff.mp (X_pow_three_dvd_infPolyAux A B e)) d hd
  · rfl

/-- The constant term of `infPoly A B e` vanishes. -/
@[simp]
theorem coeff_infPoly_zero (A B : ℤ) (e : ℕ) : (infPoly A B e).coeff 0 = 0 :=
  (Polynomial.X_pow_dvd_iff.mp (X_pow_three_dvd_infPoly A B e)) 0 (by omega)

private lemma X_pow_dvd_infPolyAux_succ_sub (A B : ℤ) (n : ℕ) :
    X ^ (4 * n + 3) ∣ infPolyAux A B (n + 1) - infPolyAux A B n := by
  induction n with
  | zero =>
    simp only [zero_add, infPolyAux_succ, infPolyAux_zero, zero_pow (by norm_num : 2 ≠ 0),
      zero_pow (by norm_num : 3 ≠ 0), mul_zero, add_zero, sub_zero]
    exact dvd_rfl
  | succ n ih =>
    set f := infPolyAux A B n
    set g := infPolyAux A B (n + 1)
    have hdiff : infPolyAux A B (n + 2) - g =
        (g - f) * (C A * X * (g + f) + C B * (g ^ 2 + g * f + f ^ 2)) := by
      simp only [infPolyAux_succ, g, f]
      ring
    rw [hdiff, show 4 * (n + 1) + 3 = (4 * n + 3) + 4 by omega, pow_add]
    refine mul_dvd_mul ih ?_
    have hf3 : X ^ 3 ∣ f := X_pow_three_dvd_infPolyAux A B n
    have hg3 : X ^ 3 ∣ g := X_pow_three_dvd_infPolyAux A B (n + 1)
    refine dvd_add ?_ ?_
    · have hgf : X ^ 3 ∣ g + f := dvd_add hg3 hf3
      rw [show (X : ℤ[X]) ^ 4 = X * X ^ 3 by ring]
      exact mul_dvd_mul (dvd_mul_left X (C A)) hgf
    · have h46 : (X : ℤ[X]) ^ 4 ∣ X ^ 6 := pow_dvd_pow X (by omega)
      have h6 : X ^ 6 ∣ g ^ 2 + g * f + f ^ 2 := by
        have h1 : X ^ 6 ∣ g ^ 2 := by
          rw [show (6 : ℕ) = 3 * 2 by norm_num, pow_mul]; exact pow_dvd_pow_of_dvd hg3 2
        have h2 : X ^ 6 ∣ g * f := by
          rw [show (6 : ℕ) = 3 + 3 by norm_num, pow_add]; exact mul_dvd_mul hg3 hf3
        have h3 : X ^ 6 ∣ f ^ 2 := by
          rw [show (6 : ℕ) = 3 * 2 by norm_num, pow_mul]; exact pow_dvd_pow_of_dvd hf3 2
        exact dvd_add (dvd_add h1 h2) h3
      exact dvd_mul_of_dvd_right (h46.trans h6) (C B)

private lemma infPolyAux_two (A B : ℤ) :
    infPolyAux A B 2 = X ^ 3 + C A * X ^ 7 + C B * X ^ 9 := by
  simp only [infPolyAux_succ, infPolyAux_zero, zero_pow (by norm_num : 2 ≠ 0),
    zero_pow (by norm_num : 3 ≠ 0), mul_zero, add_zero]
  ring

private lemma X_pow_eleven_dvd_infPolyAux_sub_two (A B : ℤ) {n : ℕ} (hn : 2 ≤ n) :
    X ^ 11 ∣ infPolyAux A B n - (X ^ 3 + C A * X ^ 7 + C B * X ^ 9) := by
  induction n, hn using Nat.le_induction with
  | base => rw [infPolyAux_two, sub_self]; exact dvd_zero _
  | succ k hk ih =>
    have hstep : X ^ 11 ∣ infPolyAux A B (k + 1) - infPolyAux A B k :=
      (pow_dvd_pow X (by omega : 11 ≤ 4 * k + 3)).trans (X_pow_dvd_infPolyAux_succ_sub A B k)
    have hadd : infPolyAux A B (k + 1) - (X ^ 3 + C A * X ^ 7 + C B * X ^ 9) =
        (infPolyAux A B (k + 1) - infPolyAux A B k) +
          (infPolyAux A B k - (X ^ 3 + C A * X ^ 7 + C B * X ^ 9)) := by ring
    rw [hadd]
    exact dvd_add hstep ih

private lemma pow_e_eq_zero_zmodPow (p e : ℕ) : ((p : ZMod (p ^ e)) ^ e) = 0 := by
  rw [← Nat.cast_pow, ZMod.natCast_self]

/-- If `X ^ m ∣ g` in `ℤ[X]` and `r ∣ x` in `R`, then `r ^ m ∣ g.eval₂ (Int.castRingHom R) x`. -/
theorem pow_dvd_eval₂_of_X_pow_dvd {R : Type*} [CommRing R] {r x : R} (hrx : r ∣ x)
    {g : ℤ[X]} {m : ℕ} (hg : X ^ m ∣ g) :
    r ^ m ∣ g.eval₂ (Int.castRingHom R) x := by
  obtain ⟨q, rfl⟩ := hg
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X]
  exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hrx m) _

private lemma eval₂_polyTrunc_eq {p e : ℕ} (f : ℤ[X]) {X : ZMod (p ^ e)}
    (hX : (p : ZMod (p ^ e)) ∣ X) :
    (polyTrunc e f).eval₂ (Int.castRingHom (ZMod (p ^ e))) X =
      f.eval₂ (Int.castRingHom (ZMod (p ^ e))) X := by
  have hdvd : Polynomial.X ^ e ∣ f - polyTrunc e f := by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    rw [Polynomial.coeff_sub, coeff_polyTrunc, ite_eq_left_iff.mpr fun h ↦ absurd hd h, sub_self]
  have hev : (p : ZMod (p ^ e)) ^ e ∣
      (f - polyTrunc e f).eval₂ (Int.castRingHom (ZMod (p ^ e))) X :=
    pow_dvd_eval₂_of_X_pow_dvd hX hdvd
  rw [pow_e_eq_zero_zmodPow, zero_dvd_iff, Polynomial.eval₂_sub, sub_eq_zero] at hev
  exact hev.symm

/-- For any `(X, Z)` in `p (ZMod (p ^ e))` solving `Z = X³ + A X Z² + B Z³`, we have
`Z = infPoly(X)`. -/
theorem infPoly_eval_eq_of_equation {p e : ℕ} (A B : ℤ) {X Z : ZMod (p ^ e)}
    (hX : (p : ZMod (p ^ e)) ∣ X) (hZ : (p : ZMod (p ^ e)) ∣ Z)
    (heq : Z = X ^ 3 + (A : ZMod (p ^ e)) * X * Z ^ 2 + (B : ZMod (p ^ e)) * Z ^ 3) :
    Z = (infPoly A B e).eval₂ (Int.castRingHom (ZMod (p ^ e))) X := by
  have hstep : ∀ n : ℕ, (p : ZMod (p ^ e)) ^ (2 * n + 1) ∣
      Z - (infPolyAux A B n).eval₂ (Int.castRingHom (ZMod (p ^ e))) X := by
    intro n
    induction n with
    | zero => simpa using hZ
    | succ n ih =>
      set zn := (infPolyAux A B n).eval₂ (Int.castRingHom (ZMod (p ^ e))) X
      have h13 : (p : ZMod (p ^ e)) ∣ (p : ZMod (p ^ e)) ^ 3 := by
        simpa only [pow_one] using pow_dvd_pow (p : ZMod (p ^ e)) (by norm_num : 1 ≤ 3)
      have hzn : (p : ZMod (p ^ e)) ∣ zn :=
        h13.trans (pow_dvd_eval₂_of_X_pow_dvd hX (X_pow_three_dvd_infPolyAux A B n))
      have hzn1 : (infPolyAux A B (n + 1)).eval₂ (Int.castRingHom (ZMod (p ^ e))) X =
          X ^ 3 + (A : ZMod (p ^ e)) * X * zn ^ 2 + (B : ZMod (p ^ e)) * zn ^ 3 := by
        simp only [infPolyAux_succ, Polynomial.eval₂_add, Polynomial.eval₂_mul,
          Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C, Int.coe_castRingHom, zn]
      have hfac : Z - (infPolyAux A B (n + 1)).eval₂ (Int.castRingHom (ZMod (p ^ e))) X =
          (Z - zn) *
            ((A : ZMod (p ^ e)) * X * (Z + zn) +
              (B : ZMod (p ^ e)) * (Z ^ 2 + Z * zn + zn ^ 2)) := by
        rw [hzn1]
        conv_lhs => rw [heq]
        ring
      rw [hfac, show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega, pow_add]
      refine mul_dvd_mul ih (dvd_add ?_ ?_)
      · rw [sq]
        have h1 : (p : ZMod (p ^ e)) * (p : ZMod (p ^ e)) ∣ X * (Z + zn) :=
          mul_dvd_mul hX (dvd_add hZ hzn)
        rw [mul_assoc]
        exact dvd_mul_of_dvd_right h1 _
      · rw [sq]
        have h2 : (p : ZMod (p ^ e)) * (p : ZMod (p ^ e)) ∣ Z ^ 2 + Z * zn + zn ^ 2 := by
          rw [sq, sq]
          exact dvd_add (dvd_add (mul_dvd_mul hZ hZ) (mul_dvd_mul hZ hzn)) (mul_dvd_mul hzn hzn)
        exact dvd_mul_of_dvd_right h2 _
  have hev : (p : ZMod (p ^ e)) ^ e ∣
      Z - (infPolyAux A B e).eval₂ (Int.castRingHom (ZMod (p ^ e))) X :=
    (pow_dvd_pow _ (by omega : e ≤ 2 * e + 1)).trans (hstep e)
  rw [pow_e_eq_zero_zmodPow, zero_dvd_iff, sub_eq_zero] at hev
  rw [infPoly, eval₂_polyTrunc_eq _ hX]
  exact hev

/-- Conversely, for any `X ∈ p (ZMod (p ^ e))`, `Z = infPoly(X)` is divisible by `p ^ 3` (hence
`p`) and satisfies `Z = X³ + A X Z² + B Z³`. -/
theorem infPoly_eval_equation {p e : ℕ} (A B : ℤ) {X : ZMod (p ^ e)}
    (hX : (p : ZMod (p ^ e)) ∣ X) :
    let Z := (infPoly A B e).eval₂ (Int.castRingHom (ZMod (p ^ e))) X
    (p : ZMod (p ^ e)) ^ 3 ∣ Z ∧
      Z = X ^ 3 + (A : ZMod (p ^ e)) * X * Z ^ 2 + (B : ZMod (p ^ e)) * Z ^ 3 := by
  intro Z
  refine ⟨pow_dvd_eval₂_of_X_pow_dvd hX (X_pow_three_dvd_infPoly A B e), ?_⟩
  have hZ : Z = (infPolyAux A B e).eval₂ (Int.castRingHom (ZMod (p ^ e))) X :=
    eval₂_polyTrunc_eq _ hX
  have hdiff : (p : ZMod (p ^ e)) ^ e ∣
      (infPolyAux A B (e + 1) - infPolyAux A B e).eval₂ (Int.castRingHom (ZMod (p ^ e))) X :=
    (pow_dvd_pow _ (by omega : e ≤ 4 * e + 3)).trans
      (pow_dvd_eval₂_of_X_pow_dvd hX (X_pow_dvd_infPolyAux_succ_sub A B e))
  rw [pow_e_eq_zero_zmodPow, zero_dvd_iff, Polynomial.eval₂_sub, sub_eq_zero] at hdiff
  rw [hZ]
  conv_lhs => rw [← hdiff]
  simp only [infPolyAux_succ, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
    Polynomial.eval₂_X, Polynomial.eval₂_C, Int.coe_castRingHom]

/-- For any `X ∈ p (ZMod (p ^ e))`, `![X, 1, infPoly(X)]` satisfies the projective short
Weierstrass equation. -/
theorem infPoly_eval_projective_equation (p e : ℕ) (A B : ℤ) (X : ZMod (p ^ e))
    (hX : (p : ZMod (p ^ e)) ∣ X) :
    (shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e))).toProjective.Equation
      ![X, 1, (infPoly A B e).eval₂ (Int.castRingHom (ZMod (p ^ e))) X] := by
  rw [WeierstrassCurve.Projective.equation_iff]
  simpa [shortCurve_def] using sub_eq_zero.mpr (infPoly_eval_equation A B hX).2

/-- Construct the point at infinity `(X : 1 : infPoly(X))` from `X ∈ p (ZMod (p ^ e))`. -/
noncomputable def infPoint (p e : ℕ) (_he : 1 ≤ e) (A B : ℤ)
    (X : ZMod (p ^ e)) (hX : (p : ZMod (p ^ e)) ∣ X) :
    RingPoint (shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e))) :=
  RingPoint.mk
    (v := ![X, 1, (infPoly A B e).eval₂ (Int.castRingHom (ZMod (p ^ e))) X])
    (IsUnit.isUnimodular_pi (i := 1) (by simp))
    (infPoly_eval_projective_equation p e A B X hX)

theorem infPoint_def (p e : ℕ) (he : 1 ≤ e) (A B : ℤ)
    (X : ZMod (p ^ e)) (hX : (p : ZMod (p ^ e)) ∣ X) :
    infPoint p e he A B X hX =
      RingPoint.mk
        (v := ![X, 1, (infPoly A B e).eval₂ (Int.castRingHom (ZMod (p ^ e))) X])
        (IsUnit.isUnimodular_pi (i := 1) (by simp))
        (infPoly_eval_projective_equation p e A B X hX) := by rfl

@[simp]
theorem infPoint_zero (p e : ℕ) (he : 1 ≤ e) (A B : ℤ) :
    infPoint p e he A B 0 (dvd_zero _) = 0 := by
  have hev0 : (infPoly A B e).eval₂ (Int.castRingHom (ZMod (p ^ e))) 0 = 0 := by
    rw [Polynomial.eval₂_at_zero, coeff_infPoly_zero, map_zero]
  rw [infPoint_def, RingPoint.zero_def, RingPoint.mk_eq_mk_iff]
  exact ⟨1, by ext i; fin_cases i <;> simp [hev0]⟩

@[simp]
theorem infPoint_inj {p e : ℕ} {he : 1 ≤ e} {A B : ℤ}
    {X₁ X₂ : ZMod (p ^ e)} (hX₁ : (p : ZMod (p ^ e)) ∣ X₁) (hX₂ : (p : ZMod (p ^ e)) ∣ X₂) :
    infPoint p e he A B X₁ hX₁ = infPoint p e he A B X₂ hX₂ ↔ X₁ = X₂ := by
  rw [infPoint_def, infPoint_def, mk_eq_mk_of_one_mid_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by rw [h]⟩⟩

theorem isInfinity_infPoint {p e : ℕ} [Fact p.Prime] (he : 1 ≤ e) (A B : ℤ)
    (X : ZMod (p ^ e)) (hX : (p : ZMod (p ^ e)) ∣ X) :
    (infPoint p e he A B X hX).IsInfinity := by
  rw [infPoint_def, RingPoint.isInfinity_mk_iff]
  have h13 : (p : ZMod (p ^ e)) ∣ (p : ZMod (p ^ e)) ^ 3 := by
    simpa only [pow_one] using pow_dvd_pow (p : ZMod (p ^ e)) (by norm_num : 1 ≤ 3)
  have hZ : (p : ZMod (p ^ e)) ∣ (infPoly A B e).eval₂ (Int.castRingHom (ZMod (p ^ e))) X :=
    h13.trans (infPoly_eval_equation A B hX).1
  exact (not_isUnit_zmodPow_iff_prime_dvd he _).mpr hZ

@[simp]
theorem zmodProj_infPoint {p e : ℕ} [Fact p.Prime] (he : 1 ≤ e) (A B : ℤ)
    [(shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e))).IsElliptic]
    (X : ZMod (p ^ e)) (hX : (p : ZMod (p ^ e)) ∣ X) :
    zmodProj p e he A B (infPoint p e he A B X hX) = 0 :=
  (isInfinity_zmodPow_iff_mem_ker he _).mp (isInfinity_infPoint he A B X hX)

@[simp]
theorem zmodProjToAffine_infPoint {p e : ℕ} [Fact p.Prime] (he : 1 ≤ e) (A B : ℤ)
    [(shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e))).IsElliptic]
    (X : ZMod (p ^ e)) (hX : (p : ZMod (p ^ e)) ∣ X) :
    zmodProjToAffine p e he A B (infPoint p e he A B X hX) = 0 :=
  (isInfinity_zmodPow_iff_toAffine_eq_zero he _).mp (isInfinity_infPoint he A B X hX)

/-- Every point at infinity over `ZMod (p ^ e)` (`1 ≤ e`) is uniquely of the form
`(X : 1 : infPoly(X))` for some `X ∈ p (ZMod (p ^ e))`. -/
theorem exists_unique_infPoint_eq {p e : ℕ} [Fact p.Prime] (he : 1 ≤ e) {A B : ℤ}
    {P : RingPoint (shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e)))} (hP : P.IsInfinity) :
    ∃! X : ZMod (p ^ e), ∃ hX : (p : ZMod (p ^ e)) ∣ X, P = infPoint p e he A B X hX := by
  obtain ⟨X, Z, hX, hZ, hv, heq, rfl⟩ := (isInfinity_zmodPow_iff_exists_rep he P).mp hP
  have hZeq : Z = (infPoly A B e).eval₂ (Int.castRingHom (ZMod (p ^ e))) X := by
    rw [WeierstrassCurve.Projective.equation_iff] at heq
    exact infPoly_eval_eq_of_equation A B hX hZ
      (sub_eq_zero.mp (by simpa [shortCurve_def] using heq))
  refine ⟨X, ⟨hX, ?_⟩, ?_⟩
  · rw [infPoint_def, mk_eq_mk_of_one_mid_iff]
    exact ⟨rfl, hZeq⟩
  · rintro X' ⟨hX', hEq⟩
    have hEq' : infPoint p e he A B X hX = infPoint p e he A B X' hX' := by
      rw [← hEq, infPoint_def, mk_eq_mk_of_one_mid_iff]
      exact ⟨rfl, hZeq.symm⟩
    exact ((infPoint_inj hX hX').mp hEq').symm

/-- Modulo `p ^ 11` (and hence modulo `p ^ 10`), `infPoly(X)` agrees with `X³ + A X⁷ + B X⁹`
for all `X ∈ p (ZMod (p ^ e))`. -/
theorem infPoly_congr_mod_pow_eleven {p e : ℕ} (he : 1 ≤ e) (A B : ℤ) {X : ZMod (p ^ e)}
    (hX : (p : ZMod (p ^ e)) ∣ X) :
    (p : ZMod (p ^ e)) ^ 11 ∣
      ((infPoly A B e).eval₂ (Int.castRingHom (ZMod (p ^ e))) X -
        (X ^ 3 + (A : ZMod (p ^ e)) * X ^ 7 + (B : ZMod (p ^ e)) * X ^ 9)) := by
  rcases eq_or_lt_of_le he with rfl | h2
  · have hX0 : X = 0 := by
      obtain ⟨r, rfl⟩ := hX
      have hp0 : (p : ZMod (p ^ 1)) = 0 := by
        simpa only [pow_one] using pow_e_eq_zero_zmodPow p 1
      rw [hp0, zero_mul]
    subst hX0
    simp [Polynomial.eval₂_at_zero]
  · rw [infPoly, eval₂_polyTrunc_eq _ hX]
    have hdvd := pow_dvd_eval₂_of_X_pow_dvd hX (X_pow_eleven_dvd_infPolyAux_sub_two A B h2)
    simpa only [Polynomial.eval₂_sub, Polynomial.eval₂_add, Polynomial.eval₂_mul,
      Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C, Int.coe_castRingHom] using hdvd

/-- Modulo `p ^ 10`, `infPoly(X)` agrees with `X³ + A X⁷ + B X⁹` for all `X ∈ p (ZMod (p ^ e))`. -/
theorem infPoly_congr_mod_pow_ten {p e : ℕ} (he : 1 ≤ e) (A B : ℤ) {X : ZMod (p ^ e)}
    (hX : (p : ZMod (p ^ e)) ∣ X) :
    (p : ZMod (p ^ e)) ^ 10 ∣
      ((infPoly A B e).eval₂ (Int.castRingHom (ZMod (p ^ e))) X -
        (X ^ 3 + (A : ZMod (p ^ e)) * X ^ 7 + (B : ZMod (p ^ e)) * X ^ 9)) :=
  (pow_dvd_pow _ (by norm_num : 10 ≤ 11)).trans (infPoly_congr_mod_pow_eleven he A B hX)

end InfPointsPolynomial

end Papers.arxiv_2010_15543
