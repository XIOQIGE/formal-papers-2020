module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Cory V. Frontin, Gage S. Walters, Freddie D. Witherden, Carl W. Lee, David M. Williams, and
David L. Darmofal, "Foundations of Space-Time Finite Element Methods: Polytopes, Interpolation,
and Integration", arXiv:2012.08701, https://arxiv.org/abs/2012.08701. Original paper copyright
(c) 2020 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical definitions, constructions, and theorems translated and formalized in
Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Quadrature.GaussLegendreLobatto
public import Papers.arxiv_2012_08701.OrthonormalBases
public import Papers.arxiv_2012_08701.SymmetryGroups

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Symmetric Quadrature Rules, Duffy Transformation, and Table 4 Pentatope Rule
(`arXiv:2012.08701`, Sections 4 and 5)

Formalization of Sections 4 and 5 of Frontin, Walters, Witherden, Lee, Williams, and Darmofal,
*Foundations of Space-Time Finite Element Methods: Polytopes, Interpolation, and Integration*
(`main.tex`):

1. **Quadrature Rules & Moment Matching (`Eq. (4.1)`)**: `QuadratureRule`, polynomial and monomial
   exactness equivalence (`isExactOnPoly_iff_isExactOnMonomials`), PKDO basis exactness, and the
   exact PKDO basis moment identity `∫_Ω ψ_{rstv} = (1 / ψ_{0000}) δ_{0r} δ_{0s} δ_{0t} δ_{0v}`
   on `refTesseract`, `refTetPrism`, and `refPentatope`.
2. **Orbital Decomposition, Symmetry Reduction, Penalty & Separability**: orbit-based rule
   assembly (`orbitRuleOfList`), the three `N_p = 61` pentatope orbital parameter reductions
   (`9`, `14`, and `25` parameters vs `305`), permutation symmetry reduction on `refTesseract`,
   the weight-positivity penalty functional `ε = ∑ (ω_i - |ω_i|) / 2`, orbital parameter clamping,
   and affine weight-separability of the least-squares residual.
3. **Tensor-Product Gauss–Legendre & Duffy Quadrature**: 4D Gauss–Legendre rule on `refTesseract`
   with `(l + 1)^4` interior nodes, positive weights, and exactness of degree `2l + 1`; the 3D+1D
   Duffy transformation on `refPentatope` (`Eqs. (4.2)–(4.3)`); and iterated Duffy quadrature.
4. **Central-Symmetry Degree Upgrade & Table 4 Degree-9 Pentatope Rule**: odd-function exactness
   and even-to-odd degree upgrade (`2k → 2k + 1`) on `refTesseract`, plus the explicit 10-orbit,
   `151`-point degree-`9` pentatope rule from Table 4 with verified
   point count, strict weight positivity, strict interiority, and unit weight normalization.

## Main declarations

* `Papers.«arxiv-2012.08701».QuadratureRule`, `Papers.«arxiv-2012.08701».monomial4`,
  `Papers.«arxiv-2012.08701».isExactOnPoly_iff_isExactOnMonomials`,
  `Papers.«arxiv-2012.08701».setIntegral_tesseractBasis_eq`,
  `Papers.«arxiv-2012.08701».setIntegral_tetPrismBasis_eq`,
  `Papers.«arxiv-2012.08701».setIntegral_pentatopeBasis_eq`.
* `Papers.«arxiv-2012.08701».orbitRuleOfList`, `Papers.«arxiv-2012.08701».weightPenalty`,
  `Papers.«arxiv-2012.08701».weightPenalty_nonpos`,
  `Papers.«arxiv-2012.08701».weightPenalty_eq_zero_iff`, `Papers.«arxiv-2012.08701».clampInterval`,
  `Papers.«arxiv-2012.08701».quadratureResidual`.
* `Papers.«arxiv-2012.08701».gaussLegendreTesseractRule`,
  `Papers.«arxiv-2012.08701».isExactOnPoly_gaussLegendreTesseractRule`,
  `Papers.«arxiv-2012.08701».refTet3`, `Papers.«arxiv-2012.08701».pentatopeDuffyMap`,
  `Papers.«arxiv-2012.08701».pentatopeDuffyInv`,
  `Papers.«arxiv-2012.08701».setIntegral_refPentatope_eq_duffy`,
  `Papers.«arxiv-2012.08701».duffyPentatopeRule`.
* `Papers.«arxiv-2012.08701».isExactOnPoly_succ_of_even_isCentrallySymmetric`,
  `Papers.«arxiv-2012.08701».table4PentatopeOrbits`,
  `Papers.«arxiv-2012.08701».table4PentatopePointCount_eq`,
  `Papers.«arxiv-2012.08701».table4PentatopeWeights_pos`,
  `Papers.«arxiv-2012.08701».table4PentatopeNodes_interior`,
  `Papers.«arxiv-2012.08701».table4PentatopeWeightSum_close_vol`.

## Source correspondence

* `main.tex`:
  - Section 4, Subsection "Our approach" (lines 603–638, Eq. (4.1)):
    `QuadratureRule`, `isExactOnPoly_iff_isExactOnMonomials`, `setIntegral_*Basis_eq`,
    `orbitRuleOfList`, `pentatope61_decomp*`, `weightPenalty`, `clampInterval`,
    `quadratureResidual`.
  - Section 4, Subsection "Alternative approaches" (lines 641–671,
    Eqs. (4.2)–(4.3)): `gaussLegendreTesseractRule`, `pentatopeDuffyMap`, `pentatopeDuffyInv`,
    `setIntegral_refPentatope_eq_duffy`, `duffyPentatopeRule`.
  - Section 5 (lines 682–743, Table 4):
    `isExactOnPoly_succ_of_even_isCentrallySymmetric`, `table4PentatopeOrbits`,
    `table4PentatopePointCount_eq`, `table4PentatopeWeights_pos`,
    `table4PentatopeNodes_interior`, `table4PentatopeWeightSum_close_vol`.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory Set
open scoped Polynomial Topology

namespace Papers.arxiv_2012_08701

/-! ### 1. Quadrature Rules, Monomial/Polynomial Exactness, and PKDO Moments (`Eq. (4.1)`) -/

section QuadratureBasics

/-- An `N`-point quadrature rule on `EuclideanSpace ℝ (Fin 4)` specified by abscissae
`nodes : Fin N → EuclideanSpace ℝ (Fin 4)` and weights `weights : Fin N → ℝ` (`main.tex` line 603).
-/
@[ext]
structure QuadratureRule (N : ℕ) where
  /-- Quadrature abscissae `x_i ∈ ℝ⁴`. -/
  nodes : Fin N → EuclideanSpace ℝ (Fin 4)
  /-- Quadrature weights `ω_i ∈ ℝ`. -/
  weights : Fin N → ℝ

namespace QuadratureRule

/-- Quadrature approximation `∑ i, ω_i f(x_i)` of `∫_Ω f(x) dx` (`main.tex` line 606). -/
def eval {N : ℕ} (Q : QuadratureRule N) (f : EuclideanSpace ℝ (Fin 4) → ℝ) : ℝ :=
  ∑ i : Fin N, Q.weights i * f (Q.nodes i)

theorem eval_def {N : ℕ} (Q : QuadratureRule N) (f : EuclideanSpace ℝ (Fin 4) → ℝ) :
    Q.eval f = ∑ i : Fin N, Q.weights i * f (Q.nodes i) := rfl

@[simp]
theorem eval_zero {N : ℕ} (Q : QuadratureRule N) : Q.eval (fun _ ↦ 0) = 0 := by
  simp [eval_def]

theorem eval_add {N : ℕ} (Q : QuadratureRule N) (f g : EuclideanSpace ℝ (Fin 4) → ℝ) :
    Q.eval (fun x ↦ f x + g x) = Q.eval f + Q.eval g := by
  simp [eval_def, mul_add, Finset.sum_add_distrib]

theorem eval_sub {N : ℕ} (Q : QuadratureRule N) (f g : EuclideanSpace ℝ (Fin 4) → ℝ) :
    Q.eval (fun x ↦ f x - g x) = Q.eval f - Q.eval g := by
  simp [eval_def, mul_sub, Finset.sum_sub_distrib]

theorem eval_smul {N : ℕ} (Q : QuadratureRule N) (c : ℝ) (f : EuclideanSpace ℝ (Fin 4) → ℝ) :
    Q.eval (fun x ↦ c * f x) = c * Q.eval f := by
  simp only [eval_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

theorem eval_congr {N : ℕ} (Q : QuadratureRule N) {f g : EuclideanSpace ℝ (Fin 4) → ℝ}
    (h : ∀ i : Fin N, f (Q.nodes i) = g (Q.nodes i)) : Q.eval f = Q.eval g := by
  simp only [eval_def]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [h i]

/-- Strict weight positivity `ω_i > 0` for all `i` (`main.tex` line 609). -/
def IsPositive {N : ℕ} (Q : QuadratureRule N) : Prop :=
  ∀ i : Fin N, 0 < Q.weights i

theorem isPositive_def {N : ℕ} (Q : QuadratureRule N) :
    Q.IsPositive = ∀ i : Fin N, 0 < Q.weights i := rfl

@[simp, grind =]
theorem isPositive_iff {N : ℕ} (Q : QuadratureRule N) :
    Q.IsPositive ↔ ∀ i : Fin N, 0 < Q.weights i := Iff.rfl

/-- Nonnegativity of all quadrature weights `ω_i ≥ 0`. -/
def IsNonneg {N : ℕ} (Q : QuadratureRule N) : Prop :=
  ∀ i : Fin N, 0 ≤ Q.weights i

theorem IsPositive.isNonneg {N : ℕ} {Q : QuadratureRule N} (h : Q.IsPositive) : Q.IsNonneg :=
  fun i ↦ (h i).le

/-- Containment of all quadrature nodes inside a domain `Ω` (`main.tex` line 609). -/
def IsSubsetOf {N : ℕ} (Q : QuadratureRule N) (Ω : Set (EuclideanSpace ℝ (Fin 4))) : Prop :=
  ∀ i : Fin N, Q.nodes i ∈ Ω

theorem isSubsetOf_def {N : ℕ} (Q : QuadratureRule N) (Ω : Set (EuclideanSpace ℝ (Fin 4))) :
    Q.IsSubsetOf Ω = ∀ i : Fin N, Q.nodes i ∈ Ω := rfl

@[simp, grind =]
theorem isSubsetOf_iff {N : ℕ} (Q : QuadratureRule N) (Ω : Set (EuclideanSpace ℝ (Fin 4))) :
    Q.IsSubsetOf Ω ↔ ∀ i : Fin N, Q.nodes i ∈ Ω := Iff.rfl

/-- Exactness of `Q` for a function `f` over `Ω`: `Q.eval f = ∫ x in Ω, f x`. -/
def IsExactOn {N : ℕ} (Q : QuadratureRule N) (Ω : Set (EuclideanSpace ℝ (Fin 4)))
    (f : EuclideanSpace ℝ (Fin 4) → ℝ) : Prop :=
  Q.eval f = ∫ x in Ω, f x

theorem isExactOn_def {N : ℕ} (Q : QuadratureRule N) (Ω : Set (EuclideanSpace ℝ (Fin 4)))
    (f : EuclideanSpace ℝ (Fin 4) → ℝ) :
    Q.IsExactOn Ω f = (Q.eval f = ∫ x in Ω, f x) := rfl

@[simp, grind =]
theorem isExactOn_iff {N : ℕ} (Q : QuadratureRule N) (Ω : Set (EuclideanSpace ℝ (Fin 4)))
    (f : EuclideanSpace ℝ (Fin 4) → ℝ) :
    Q.IsExactOn Ω f ↔ Q.eval f = ∫ x in Ω, f x := Iff.rfl

end QuadratureRule

/-- Four-dimensional monomial `g_{rstv}(x) = x₁^r x₂^s x₃^t x₄^v` (`main.tex` line 609). -/
def monomial4 (r s t v : ℕ) (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  x 0 ^ r * x 1 ^ s * x 2 ^ t * x 3 ^ v

theorem monomial4_def (r s t v : ℕ) (x : EuclideanSpace ℝ (Fin 4)) :
    monomial4 r s t v x = x 0 ^ r * x 1 ^ s * x 2 ^ t * x 3 ^ v := rfl

@[simp, grind =]
theorem monomial4_zero (x : EuclideanSpace ℝ (Fin 4)) : monomial4 0 0 0 0 x = 1 := by
  simp [monomial4_def]

theorem continuous_monomial4 (r s t v : ℕ) : Continuous (monomial4 r s t v) := by
  have h : ∀ k : Fin 4, Continuous (fun x : EuclideanSpace ℝ (Fin 4) ↦ x k) :=
    fun k ↦ (continuous_apply k).comp (PiLp.continuous_ofLp 2 _)
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
  unfold monomial4
  fun_prop

/-- Exactness of `Q` on all 4D monomials `g_{rstv}` of total degree `r + s + t + v ≤ P`
(`Eq. (4.1)`, `main.tex` line 606). -/
def QuadratureRule.IsExactOnMonomials {N : ℕ} (Q : QuadratureRule N)
    (Ω : Set (EuclideanSpace ℝ (Fin 4))) (P : ℕ) : Prop :=
  ∀ r s t v : ℕ, r + s + t + v ≤ P → Q.IsExactOn Ω (monomial4 r s t v)

/-- Exactness of `Q` on all 4D multivariate polynomials of total degree at most `P`. -/
def QuadratureRule.IsExactOnPoly {N : ℕ} (Q : QuadratureRule N)
    (Ω : Set (EuclideanSpace ℝ (Fin 4))) (P : ℕ) : Prop :=
  ∀ p ∈ MvPolynomial.restrictTotalDegree (Fin 4) ℝ P,
    Q.IsExactOn Ω (fun x : EuclideanSpace ℝ (Fin 4) ↦ MvPolynomial.eval (x : Fin 4 → ℝ) p)

lemma eval_monomial_fin4 (d : Fin 4 →₀ ℕ) (x : EuclideanSpace ℝ (Fin 4)) :
    MvPolynomial.eval (x : Fin 4 → ℝ) (MvPolynomial.monomial d (1 : ℝ)) =
      monomial4 (d 0) (d 1) (d 2) (d 3) x := by
  rw [MvPolynomial.eval_monomial, one_mul,
    Finsupp.prod_fintype d (fun n e ↦ (x : Fin 4 → ℝ) n ^ e) (fun _ ↦ pow_zero _),
    Fin.prod_univ_four]
  rfl

/-- On any compact domain `Ω ⊆ ℝ⁴`, exactness of a quadrature rule on all polynomials of total
degree `≤ P` is equivalent to exactness on all monomials `g_{rstv}` with `r + s + t + v ≤ P`
(`Eq. (4.1)`). -/
theorem isExactOnPoly_iff_isExactOnMonomials {N : ℕ} (Q : QuadratureRule N)
    {Ω : Set (EuclideanSpace ℝ (Fin 4))} (hΩ : IsCompact Ω) (P : ℕ) :
    Q.IsExactOnPoly Ω P ↔ Q.IsExactOnMonomials Ω P := by
  constructor
  · intro hpoly r s t v hdeg
    let d : Fin 4 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![r, s, t, v]
    have hd0 : d 0 = r := rfl
    have hd1 : d 1 = s := rfl
    have hd2 : d 2 = t := rfl
    have hd3 : d 3 = v := rfl
    have hd_deg : d.degree ≤ P := by
      rw [Finsupp.degree_eq_weight_one, Finsupp.weight_apply,
        Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_four]
      simp only [nsmul_eq_mul, mul_one, hd0, hd1, hd2, hd3]
      exact hdeg
    have hm_deg : (MvPolynomial.monomial d (1 : ℝ)).totalDegree ≤ P :=
      (MvPolynomial.totalDegree_monomial_le (s := d) (c := (1 : ℝ))).trans hd_deg
    have h := hpoly (MvPolynomial.monomial d (1 : ℝ))
      ((MvPolynomial.mem_restrictTotalDegree (Fin 4) P _).mpr hm_deg)
    rw [QuadratureRule.isExactOn_iff] at h ⊢
    have hfun : (fun x : EuclideanSpace ℝ (Fin 4) ↦
        MvPolynomial.eval (x : Fin 4 → ℝ) (MvPolynomial.monomial d (1 : ℝ))) =
        monomial4 r s t v := funext fun x ↦ by
      rw [eval_monomial_fin4, hd0, hd1, hd2, hd3]
    rwa [hfun] at h
  · intro hmon p hp
    rw [QuadratureRule.isExactOn_iff]
    have hdeg : p.totalDegree ≤ P := (MvPolynomial.mem_restrictTotalDegree (Fin 4) P p).mp hp
    have hsum_eval : ∀ x : EuclideanSpace ℝ (Fin 4),
        MvPolynomial.eval (x : Fin 4 → ℝ) p =
          ∑ d ∈ p.support, p.coeff d * monomial4 (d 0) (d 1) (d 2) (d 3) x := fun x ↦ by
      conv_lhs => rw [MvPolynomial.as_sum p]
      rw [MvPolynomial.eval_sum]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [MvPolynomial.eval_monomial,
        Finsupp.prod_fintype d (fun n e ↦ (x : Fin 4 → ℝ) n ^ e) (fun _ ↦ pow_zero _),
        Fin.prod_univ_four]
      rfl
    have hQ : Q.eval (fun x ↦ MvPolynomial.eval (x : Fin 4 → ℝ) p) =
        ∑ d ∈ p.support, p.coeff d * Q.eval (monomial4 (d 0) (d 1) (d 2) (d 3)) := by
      simp_rw [hsum_eval, QuadratureRule.eval_def, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    have hint_term : ∀ d : Fin 4 →₀ ℕ,
        IntegrableOn (fun x : EuclideanSpace ℝ (Fin 4) ↦
          p.coeff d * monomial4 (d 0) (d 1) (d 2) (d 3) x) Ω := fun d ↦
      ((continuous_const.mul (continuous_monomial4 (d 0) (d 1) (d 2) (d 3))).continuousOn
        ).integrableOn_compact hΩ
    have hint_finset : ∀ s : Finset (Fin 4 →₀ ℕ),
        IntegrableOn (fun x : EuclideanSpace ℝ (Fin 4) ↦
          ∑ d ∈ s, p.coeff d * monomial4 (d 0) (d 1) (d 2) (d 3) x) Ω := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        have hcongr : (fun x : EuclideanSpace ℝ (Fin 4) ↦
              ∑ d ∈ insert a s, p.coeff d * monomial4 (d 0) (d 1) (d 2) (d 3) x) =
            fun x ↦ p.coeff a * monomial4 (a 0) (a 1) (a 2) (a 3) x +
              ∑ d ∈ s, p.coeff d * monomial4 (d 0) (d 1) (d 2) (d 3) x :=
          funext fun _ ↦ Finset.sum_insert ha
        rw [hcongr]
        exact (hint_term a).add ih
    have hI : ∫ x in Ω, MvPolynomial.eval (x : Fin 4 → ℝ) p =
        ∑ d ∈ p.support, p.coeff d * ∫ x in Ω, monomial4 (d 0) (d 1) (d 2) (d 3) x := by
      simp_rw [hsum_eval]
      induction p.support using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        rw [MeasureTheory.integral_add (hint_term a) (hint_finset s), integral_const_mul, ih]
    rw [hQ, hI]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd_deg : d 0 + d 1 + d 2 + d 3 ≤ P := by
      have h1 : d.degree ≤ p.totalDegree := Finset.le_sup hd
      have h2 : d.degree = d 0 + d 1 + d 2 + d 3 := by
        rw [Finsupp.degree_eq_weight_one, Finsupp.weight_apply,
          Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_four]
        simp
      omega
    rw [hmon (d 0) (d 1) (d 2) (d 3) hd_deg]

/-- Any quadrature rule exact on polynomials of total degree `≤ P` over a compact set `Ω`
integrates all three PKDO basis families (`tesseractBasis`, `tetPrismBasis`, `pentatopeBasis`)
with `i + j + k + q ≤ P` exactly (`main.tex` line 613). -/
theorem isExactOnPKDOBases_of_isExactOnPoly {N : ℕ} {Q : QuadratureRule N}
    {Ω : Set (EuclideanSpace ℝ (Fin 4))} {P : ℕ} (hQ : Q.IsExactOnPoly Ω P)
    {i j k q : ℕ} (hdeg : i + j + k + q ≤ P) :
    Q.IsExactOn Ω (tesseractBasis i j k q) ∧
      Q.IsExactOn Ω (tetPrismBasis i j k q) ∧
      Q.IsExactOn Ω (pentatopeBasis i j k q) := by
  refine ⟨?_, ?_, ?_⟩
  · have hmem : tesseractBasisPoly i j k q ∈ MvPolynomial.restrictTotalDegree (Fin 4) ℝ P :=
      (MvPolynomial.mem_restrictTotalDegree (Fin 4) P _).mpr
        ((totalDegree_tesseractBasisPoly_le i j k q).trans hdeg)
    have h := hQ _ hmem
    have hfun : (fun x : EuclideanSpace ℝ (Fin 4) ↦
        MvPolynomial.eval (x : Fin 4 → ℝ) (tesseractBasisPoly i j k q)) = tesseractBasis i j k q :=
      funext (eval_tesseractBasisPoly i j k q)
    rwa [hfun] at h
  · have hmem : tetPrismBasisPoly i j k q ∈ MvPolynomial.restrictTotalDegree (Fin 4) ℝ P :=
      (MvPolynomial.mem_restrictTotalDegree (Fin 4) P _).mpr
        ((totalDegree_tetPrismBasisPoly_le i j k q).trans hdeg)
    have h := hQ _ hmem
    have hfun : (fun x : EuclideanSpace ℝ (Fin 4) ↦
        MvPolynomial.eval (x : Fin 4 → ℝ) (tetPrismBasisPoly i j k q)) = tetPrismBasis i j k q :=
      funext fun x ↦ (tetPrismBasis_def i j k q x).symm
    rwa [hfun] at h
  · have hmem : pentatopeBasisPoly i j k q ∈ MvPolynomial.restrictTotalDegree (Fin 4) ℝ P :=
      (MvPolynomial.mem_restrictTotalDegree (Fin 4) P _).mpr
        ((totalDegree_pentatopeBasisPoly_le i j k q).trans hdeg)
    have h := hQ _ hmem
    have hfun : (fun x : EuclideanSpace ℝ (Fin 4) ↦
        MvPolynomial.eval (x : Fin 4 → ℝ) (pentatopeBasisPoly i j k q)) = pentatopeBasis i j k q :=
      funext fun x ↦ (pentatopeBasis_def i j k q x).symm
    rwa [hfun] at h

/-- Exact PKDO basis moment identity on `refTesseract` (`main.tex` line 617):
`∫_{refTesseract} ψ_{rstv}(x) dx = (1 / ψ_{0000}) δ_{0r} δ_{0s} δ_{0t} δ_{0v} = 4 δ`. -/
theorem setIntegral_tesseractBasis_eq (r s t v : ℕ) :
    ∫ x in refTesseract, tesseractBasis r s t v x =
      if r = 0 ∧ s = 0 ∧ t = 0 ∧ v = 0 then (tesseractBasis 0 0 0 0 0)⁻¹ else 0 := by
  have h0 : ∀ x : EuclideanSpace ℝ (Fin 4),
      tesseractBasis r s t v x = 4 * (tesseractBasis 0 0 0 0 x * tesseractBasis r s t v x) :=
    fun x ↦ by rw [tesseractBasis_zero]; ring
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_refTesseract (fun x _ ↦ h0 x)]
  rw [integral_const_mul, tesseractBasis_orthonormal]
  by_cases h : r = 0 ∧ s = 0 ∧ t = 0 ∧ v = 0
  · obtain ⟨hr, hs, ht, hv⟩ := h
    subst hr; subst hs; subst ht; subst hv
    simp [tesseractBasis_zero]
  · have h' : ¬(0 = r ∧ 0 = s ∧ 0 = t ∧ 0 = v) := by tauto
    simp [h, h']

/-- Exact PKDO basis moment identity on `refTetPrism` (`main.tex` line 617):
`∫_{refTetPrism} ψ_{rstv}(x) dx = (1 / ψ_{0000}) δ_{0r} δ_{0s} δ_{0t} δ_{0v}`. -/
theorem setIntegral_tetPrismBasis_eq (r s t v : ℕ) :
    ∫ x in refTetPrism, tetPrismBasis r s t v x =
      if r = 0 ∧ s = 0 ∧ t = 0 ∧ v = 0 then (tetPrismBasis 0 0 0 0 0)⁻¹ else 0 := by
  have hc_pos : 0 < Real.sqrt (3 / 8) := Real.sqrt_pos.mpr (by norm_num)
  have hc_ne : Real.sqrt (3 / 8) ≠ 0 := hc_pos.ne'
  have h0 : ∀ x : EuclideanSpace ℝ (Fin 4),
      tetPrismBasis r s t v x =
        (Real.sqrt (3 / 8))⁻¹ * (tetPrismBasis 0 0 0 0 x * tetPrismBasis r s t v x) :=
    fun x ↦ by rw [tetPrismBasis_zero]; field_simp [hc_ne]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_refTetPrism (fun x _ ↦ h0 x)]
  rw [integral_const_mul, tetPrismBasis_orthonormal, tetPrismBasis_zero]
  by_cases h : r = 0 ∧ s = 0 ∧ t = 0 ∧ v = 0
  · obtain ⟨hr, hs, ht, hv⟩ := h
    subst hr; subst hs; subst ht; subst hv
    simp
  · have h' : ¬(0 = r ∧ 0 = s ∧ 0 = t ∧ 0 = v) := by tauto
    simp [h, h']

/-- Exact PKDO basis moment identity on `refPentatope` (`main.tex` line 617):
`∫_{refPentatope} ψ_{rstv}(x) dx = (1 / ψ_{0000}) δ_{0r} δ_{0s} δ_{0t} δ_{0v}`. -/
theorem setIntegral_pentatopeBasis_eq (r s t v : ℕ) :
    ∫ x in refPentatope, pentatopeBasis r s t v x =
      if r = 0 ∧ s = 0 ∧ t = 0 ∧ v = 0 then (pentatopeBasis 0 0 0 0 0)⁻¹ else 0 := by
  have hc_pos : 0 < Real.sqrt (3 / 2) := Real.sqrt_pos.mpr (by norm_num)
  have hc_ne : Real.sqrt (3 / 2) ≠ 0 := hc_pos.ne'
  have h0 : ∀ x : EuclideanSpace ℝ (Fin 4),
      pentatopeBasis r s t v x =
        (Real.sqrt (3 / 2))⁻¹ * (pentatopeBasis 0 0 0 0 x * pentatopeBasis r s t v x) :=
    fun x ↦ by rw [pentatopeBasis_zero]; field_simp [hc_ne]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_refPentatope (fun x _ ↦ h0 x)]
  rw [integral_const_mul, pentatopeBasis_orthonormal, pentatopeBasis_zero]
  by_cases h : r = 0 ∧ s = 0 ∧ t = 0 ∧ v = 0
  · obtain ⟨hr, hs, ht, hv⟩ := h
    subst hr; subst hs; subst ht; subst hv
    simp
  · have h' : ¬(0 = r ∧ 0 = s ∧ 0 = t ∧ 0 = v) := by tauto
    simp [h, h']

end QuadratureBasics

/-! ### 2. Orbital Decomposition, Symmetry Reduction, Penalty, Clamping, and Separability -/

section OptimizationFormulation

/-- Assemble a quadrature rule from a list of `(orbit, sharedWeight)` pairs (`main.tex` line 621).
-/
def orbitRuleOfList (orbits : List (Finset (EuclideanSpace ℝ (Fin 4)) × ℝ)) :
    Σ N, QuadratureRule N :=
  let entries : List (EuclideanSpace ℝ (Fin 4) × ℝ) :=
    orbits.flatMap fun ow ↦ by
      classical exact ow.1.toList.map fun x ↦ (x, ow.2)
  ⟨entries.length,
    { nodes := fun i ↦ (entries.get i).1
      weights := fun i ↦ (entries.get i).2 }⟩

/-- Total number of quadrature nodes in `orbitRuleOfList orbits` equals the sum of orbit
cardinalities. -/
theorem orbitRuleOfList_fst_eq (orbits : List (Finset (EuclideanSpace ℝ (Fin 4)) × ℝ)) :
    (orbitRuleOfList orbits).1 = (orbits.map fun ow ↦ ow.1.card).sum := by
  classical
  dsimp only [orbitRuleOfList]
  rw [List.length_flatMap]
  congr 1
  refine List.map_congr_left fun ow _ ↦ ?_
  rw [List.length_map, Finset.length_toList]

private lemma orbitRuleOfList_entry_mem (orbits : List (Finset (EuclideanSpace ℝ (Fin 4)) × ℝ))
    (i : Fin (orbitRuleOfList orbits).1) :
    ∃ ow ∈ orbits,
      (orbitRuleOfList orbits).2.nodes i ∈ ow.1 ∧
        (orbitRuleOfList orbits).2.weights i = ow.2 := by
  classical
  let entries := orbits.flatMap fun ow ↦ ow.1.toList.map fun x ↦ (x, ow.2)
  have hi : i.val < entries.length := i.isLt
  have hmem : entries[i.val]'hi ∈ entries := List.getElem_mem hi
  rw [List.mem_flatMap] at hmem
  rcases hmem with ⟨ow, how, hx⟩
  rw [List.mem_map] at hx
  rcases hx with ⟨x, hxlist, hxeq⟩
  refine ⟨ow, how, ?_, ?_⟩
  · have hnode : (orbitRuleOfList orbits).2.nodes i = (entries[i.val]'hi).1 := rfl
    rw [hnode, ← hxeq]
    exact Finset.mem_toList.mp hxlist
  · have hw : (orbitRuleOfList orbits).2.weights i = (entries[i.val]'hi).2 := rfl
    rw [hw, ← hxeq]

/-- Evaluating `orbitRuleOfList orbits` sums `w_k * ∑_{x ∈ O_k} f(x)` over all orbits. -/
theorem orbitRuleOfList_eval (orbits : List (Finset (EuclideanSpace ℝ (Fin 4)) × ℝ))
    (f : EuclideanSpace ℝ (Fin 4) → ℝ) :
    (orbitRuleOfList orbits).2.eval f =
      (orbits.map fun ow ↦ ow.2 * ∑ x ∈ ow.1, f x).sum := by
  classical
  dsimp only [orbitRuleOfList, QuadratureRule.eval]
  have hlist : ∀ L : List (EuclideanSpace ℝ (Fin 4) × ℝ),
      (∑ i : Fin L.length, (L.get i).2 * f (L.get i).1) =
        (L.map fun p ↦ p.2 * f p.1).sum := by
    intro L
    induction L with
    | nil => simp
    | cons hd tl ih =>
      simp only [List.length_cons, Fin.sum_univ_succ, List.map_cons, List.sum_cons,
        List.get_eq_getElem, Fin.val_zero, Fin.val_succ, List.getElem_cons_zero,
        List.getElem_cons_succ]
      simp only [List.get_eq_getElem] at ih
      exact congrArg (hd.2 * f hd.1 + ·) ih
  rw [hlist]
  induction orbits with
  | nil => simp
  | cons ow tl ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, ih]
    congr 1
    rw [List.map_map, Function.comp_def]
    dsimp only
    rw [← List.sum_toFinset (fun x ↦ ow.2 * f x) ow.1.nodup_toList,
      Finset.toList_toFinset, Finset.mul_sum]

/-- If every orbit weight is strictly positive, then `orbitRuleOfList orbits` has strictly
positive weights. -/
theorem orbitRuleOfList_isPositive {orbits : List (Finset (EuclideanSpace ℝ (Fin 4)) × ℝ)}
    (hpos : ∀ ow ∈ orbits, 0 < ow.2) : (orbitRuleOfList orbits).2.IsPositive := by
  intro i
  obtain ⟨ow, how, _, hw⟩ := orbitRuleOfList_entry_mem orbits i
  rw [hw]
  exact hpos ow how

/-- If every orbit lies inside `Ω`, then all nodes of `orbitRuleOfList orbits` lie in `Ω`. -/
theorem orbitRuleOfList_isSubsetOf {orbits : List (Finset (EuclideanSpace ℝ (Fin 4)) × ℝ)}
    {Ω : Set (EuclideanSpace ℝ (Fin 4))} (hsub : ∀ ow ∈ orbits, (ow.1 : Set _) ⊆ Ω) :
    (orbitRuleOfList orbits).2.IsSubsetOf Ω := by
  intro i
  obtain ⟨ow, how, hnode, _⟩ := orbitRuleOfList_entry_mem orbits i
  exact hsub ow how (Finset.mem_coe.mpr hnode)

/-- Parameter-count verification for the three `N_p = 61` pentatope orbital decompositions in
`main.tex` lines 621–625 (`9`, `14`, and `25` parameters vs `305` asymmetric parameters). -/
theorem pentatope61_orbital_parameter_counts :
    (1 + 10 + 20 + 30 = 61 ∧ (0 + 1 + 2 + 2) + 4 = 9) ∧
      (1 + 4 * 5 + 10 + 30 = 61 ∧ (0 + 4 * 1 + 1 + 2) + 7 = 14) ∧
      (1 + 12 * 5 = 61 ∧ (0 + 12 * 1) + 13 = 25) ∧
      61 * 4 + 61 = 305 := by
  norm_num

private lemma iterated_integral_mul4 (f0 f1 f2 f3 : ℝ → ℝ) :
    (∫ d in (-1 : ℝ)..1, ∫ c in (-1 : ℝ)..1, ∫ b in (-1 : ℝ)..1, ∫ a in (-1 : ℝ)..1,
        f0 a * f1 b * f2 c * f3 d) =
      (∫ a in (-1 : ℝ)..1, f0 a) * (∫ b in (-1 : ℝ)..1, f1 b) *
        (∫ c in (-1 : ℝ)..1, f2 c) * (∫ d in (-1 : ℝ)..1, f3 d) := by
  simp_rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]

/-- Permutation symmetry reduction on `refTesseract` (`main.tex` line 627): if a quadrature rule
`Q` is invariant under coordinate permutation `σ : Equiv.Perm (Fin 4)` and exactly integrates
`tesseractBasis i₀ i₁ i₂ i₃`, then it also exactly integrates the permuted basis function
`tesseractBasis (i (σ 0)) (i (σ 1)) (i (σ 2)) (i (σ 3))`. -/
theorem tesseractBasis_perm_exact_of_permSym {N : ℕ} (Q : QuadratureRule N)
    (σ : Equiv.Perm (Fin 4))
    (hsym : ∃ π : Equiv.Perm (Fin N), ∀ j : Fin N,
      Q.nodes (π j) = toLp2 (fun k : Fin 4 ↦ Q.nodes j (σ k)) ∧ Q.weights (π j) = Q.weights j)
    (i : Fin 4 → ℕ)
    (hex : Q.IsExactOn refTesseract (tesseractBasis (i 0) (i 1) (i 2) (i 3))) :
    Q.IsExactOn refTesseract
      (tesseractBasis (i (σ 0)) (i (σ 1)) (i (σ 2)) (i (σ 3))) := by
  rw [QuadratureRule.isExactOn_iff] at hex ⊢
  obtain ⟨π, hπ⟩ := hsym
  have hprod_perm : ∀ a : Fin 4 → ℝ,
      a (σ 0) * a (σ 1) * a (σ 2) * a (σ 3) = a 0 * a 1 * a 2 * a 3 := fun a ↦ by
    have h4 : ∏ k : Fin 4, a (σ k) = ∏ k : Fin 4, a k := Equiv.prod_comp σ a
    simpa [Fin.prod_univ_four, mul_assoc] using h4
  have hQ_eq : Q.eval (tesseractBasis (i (σ 0)) (i (σ 1)) (i (σ 2)) (i (σ 3))) =
      Q.eval (tesseractBasis (i 0) (i 1) (i 2) (i 3)) := by
    simp only [QuadratureRule.eval_def]
    refine (Equiv.sum_comp π (fun j ↦ Q.weights j *
        tesseractBasis (i (σ 0)) (i (σ 1)) (i (σ 2)) (i (σ 3)) (Q.nodes j))).symm.trans ?_
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    obtain ⟨hn, hw⟩ := hπ j
    rw [hw, hn]
    congr 1
    simp only [tesseractBasis_def, toLp2_apply]
    exact hprod_perm fun k ↦
      (Polynomial.orthonormalJacobiPoly (0 : ℝ) 0 (i k)).eval (Q.nodes j k)
  have hI_eq : ∫ x in refTesseract,
        tesseractBasis (i (σ 0)) (i (σ 1)) (i (σ 2)) (i (σ 3)) x =
      ∫ x in refTesseract, tesseractBasis (i 0) (i 1) (i 2) (i 3) x := by
    have hint1 : IntegrableOn (tesseractBasis (i (σ 0)) (i (σ 1)) (i (σ 2)) (i (σ 3)))
        refTesseract :=
      (continuous_tesseractBasis _ _ _ _).continuousOn.integrableOn_compact
        isCompact_refTesseract
    have hint2 : IntegrableOn (tesseractBasis (i 0) (i 1) (i 2) (i 3)) refTesseract :=
      (continuous_tesseractBasis _ _ _ _).continuousOn.integrableOn_compact
        isCompact_refTesseract
    rw [setIntegral_refTesseract_eq_iterated hint1, setIntegral_refTesseract_eq_iterated hint2]
    simp only [tesseractBasis_def, toLp2_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    rw [iterated_integral_mul4, iterated_integral_mul4]
    exact hprod_perm fun k ↦ ∫ t in (-1 : ℝ)..1,
      (Polynomial.orthonormalJacobiPoly (0 : ℝ) 0 (i k)).eval t
  rw [hQ_eq, hex, hI_eq]

/-- Weight-positivity penalty functional `ε = ∑_{i=1}^{N_p} (ω_i - |ω_i|) / 2` (`main.tex`
line 632). -/
def weightPenalty {N : ℕ} (w : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, (w i - |w i|) / 2

theorem weightPenalty_def {N : ℕ} (w : Fin N → ℝ) :
    weightPenalty w = ∑ i : Fin N, (w i - |w i|) / 2 := rfl

/-- The weight-positivity penalty `weightPenalty w` is always nonpositive (`≤ 0`). -/
theorem weightPenalty_nonpos {N : ℕ} (w : Fin N → ℝ) : weightPenalty w ≤ 0 := by
  rw [weightPenalty_def]
  refine Finset.sum_nonpos fun i _ ↦ ?_
  have h := le_abs_self (w i)
  linarith

/-- The weight-positivity penalty vanishes if and only if all weights are nonnegative
(`main.tex` line 630). -/
theorem weightPenalty_eq_zero_iff {N : ℕ} (w : Fin N → ℝ) :
    weightPenalty w = 0 ↔ ∀ i : Fin N, 0 ≤ w i := by
  rw [weightPenalty_def, Finset.sum_eq_zero_iff_of_nonpos
    (fun i _ ↦ by have h := le_abs_self (w i); linarith)]
  refine ⟨fun h i ↦ ?_, fun h i _ ↦ ?_⟩
  · have hi := h i (Finset.mem_univ i)
    by_contra hneg
    push Not at hneg
    rw [abs_of_neg hneg] at hi
    linarith
  · rw [abs_of_nonneg (h i), sub_self, zero_div]

/-- Clamping map onto `[a, b]` used to constrain orbital parameters (`main.tex` line 635). -/
def clampInterval (a b t : ℝ) : ℝ :=
  max a (min b t)

theorem clampInterval_def (a b t : ℝ) : clampInterval a b t = max a (min b t) := rfl

/-- For `a ≤ b`, `clampInterval a b t` always lies in `[a, b]`. -/
theorem clampInterval_mem_Icc {a b : ℝ} (hab : a ≤ b) (t : ℝ) :
    clampInterval a b t ∈ Set.Icc a b :=
  ⟨le_max_left a _, max_le hab (min_le_left b t)⟩

/-- On `[a, b]`, `clampInterval a b` acts as the identity. -/
theorem clampInterval_eq_self {a b t : ℝ} (ht : t ∈ Set.Icc a b) :
    clampInterval a b t = t := by
  rw [clampInterval_def, min_eq_right ht.2, max_eq_right ht.1]

/-- Moment-matching residual vector `r_m(w) = ∑_i w_i g_m(x_i) - I_m` for fixed nodes
(`main.tex` line 637). -/
def quadratureResidual {N M : ℕ} (nodes : Fin N → EuclideanSpace ℝ (Fin 4))
    (funcs : Fin M → EuclideanSpace ℝ (Fin 4) → ℝ) (targets : Fin M → ℝ)
    (w : Fin N → ℝ) (m : Fin M) : ℝ :=
  (∑ i : Fin N, w i * funcs m (nodes i)) - targets m

/-- Separability of the moment-matching problem (`main.tex` line 637): for fixed nodes, the
residual is an affine function of the quadrature weight vector `w`. -/
theorem quadratureResidual_affine {N M : ℕ} (nodes : Fin N → EuclideanSpace ℝ (Fin 4))
    (funcs : Fin M → EuclideanSpace ℝ (Fin 4) → ℝ) (targets : Fin M → ℝ)
    (w₁ w₂ : Fin N → ℝ) {a b : ℝ} (hab : a + b = 1) (m : Fin M) :
    quadratureResidual nodes funcs targets (a • w₁ + b • w₂) m =
      a * quadratureResidual nodes funcs targets w₁ m +
        b * quadratureResidual nodes funcs targets w₂ m := by
  simp only [quadratureResidual, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
    Finset.sum_add_distrib]
  have h1 : (∑ i : Fin N, a * w₁ i * funcs m (nodes i)) =
      a * ∑ i : Fin N, w₁ i * funcs m (nodes i) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
  have h2 : (∑ i : Fin N, b * w₂ i * funcs m (nodes i)) =
      b * ∑ i : Fin N, w₂ i * funcs m (nodes i) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [h1, h2]
  linear_combination targets m * hab

end OptimizationFormulation

/-! ### 3. Tensor-Product Gauss–Legendre Rule and Duffy Transformation (`Eqs. (4.2)–(4.3)`) -/

section TensorAndDuffy

/-- Index equivalence between `Fin (n ^ 4)` and nested pairs `(Fin n × Fin n) × (Fin n × Fin n)`.
-/
def finProd4Equiv (n : ℕ) :
    Fin (n ^ 4) ≃ (Fin n × Fin n) × (Fin n × Fin n) :=
  (finCongr (by ring : n ^ 4 = (n * n) * (n * n))).trans
    (finProdFinEquiv.symm.trans (Equiv.prodCongr finProdFinEquiv.symm finProdFinEquiv.symm))

/-- 4D tensor-product Gauss–Legendre rule on `refTesseract = [-1, 1]^4` constructed from the
`(l + 1)`-point 1D Gauss–Legendre rule (`main.tex` line 641). -/
def gaussLegendreTesseractRule (l : ℕ) : QuadratureRule ((l + 1) ^ 4) where
  nodes idx :=
    let p := finProd4Equiv (l + 1) idx
    toLp2 ![2 * Quadrature.gaussLegendreUnitNodes l p.1.1 - 1,
      2 * Quadrature.gaussLegendreUnitNodes l p.1.2 - 1,
      2 * Quadrature.gaussLegendreUnitNodes l p.2.1 - 1,
      2 * Quadrature.gaussLegendreUnitNodes l p.2.2 - 1]
  weights idx :=
    let p := finProd4Equiv (l + 1) idx
    16 * (Quadrature.gaussLegendreUnitRule l).weights p.1.1 *
      (Quadrature.gaussLegendreUnitRule l).weights p.1.2 *
      (Quadrature.gaussLegendreUnitRule l).weights p.2.1 *
      (Quadrature.gaussLegendreUnitRule l).weights p.2.2

/-- Every weight of `gaussLegendreTesseractRule l` is strictly positive (`main.tex` line 641). -/
theorem isPositive_gaussLegendreTesseractRule (l : ℕ) :
    (gaussLegendreTesseractRule l).IsPositive := by
  intro idx
  have hpos := Quadrature.isPositive_gaussLegendreUnitRule l
  dsimp only [gaussLegendreTesseractRule]
  have h1 := hpos (finProd4Equiv (l + 1) idx).1.1
  have h2 := hpos (finProd4Equiv (l + 1) idx).1.2
  have h3 := hpos (finProd4Equiv (l + 1) idx).2.1
  have h4 := hpos (finProd4Equiv (l + 1) idx).2.2
  positivity

/-- Every coordinate of every node of `gaussLegendreTesseractRule l` lies strictly in `(-1, 1)`.
-/
theorem gaussLegendreTesseractRule_node_mem_Ioo (l : ℕ) (idx : Fin ((l + 1) ^ 4)) (k : Fin 4) :
    (gaussLegendreTesseractRule l).nodes idx k ∈ Set.Ioo (-1 : ℝ) 1 := by
  dsimp only [gaussLegendreTesseractRule]
  rcases k with ⟨_ | _ | _ | _ | k, hk⟩
  · have h := Quadrature.gaussLegendreUnitNodes_mem_Ioo l (finProd4Equiv (l + 1) idx).1.1
    rw [Set.mem_Ioo] at h
    change 2 * Quadrature.gaussLegendreUnitNodes l (finProd4Equiv (l + 1) idx).1.1 - 1 ∈
      Set.Ioo (-1 : ℝ) 1
    exact Set.mem_Ioo.mpr ⟨by linarith [h.1], by linarith [h.2]⟩
  · have h := Quadrature.gaussLegendreUnitNodes_mem_Ioo l (finProd4Equiv (l + 1) idx).1.2
    rw [Set.mem_Ioo] at h
    change 2 * Quadrature.gaussLegendreUnitNodes l (finProd4Equiv (l + 1) idx).1.2 - 1 ∈
      Set.Ioo (-1 : ℝ) 1
    exact Set.mem_Ioo.mpr ⟨by linarith [h.1], by linarith [h.2]⟩
  · have h := Quadrature.gaussLegendreUnitNodes_mem_Ioo l (finProd4Equiv (l + 1) idx).2.1
    rw [Set.mem_Ioo] at h
    change 2 * Quadrature.gaussLegendreUnitNodes l (finProd4Equiv (l + 1) idx).2.1 - 1 ∈
      Set.Ioo (-1 : ℝ) 1
    exact Set.mem_Ioo.mpr ⟨by linarith [h.1], by linarith [h.2]⟩
  · have h := Quadrature.gaussLegendreUnitNodes_mem_Ioo l (finProd4Equiv (l + 1) idx).2.2
    rw [Set.mem_Ioo] at h
    change 2 * Quadrature.gaussLegendreUnitNodes l (finProd4Equiv (l + 1) idx).2.2 - 1 ∈
      Set.Ioo (-1 : ℝ) 1
    exact Set.mem_Ioo.mpr ⟨by linarith [h.1], by linarith [h.2]⟩
  · omega

/-- All nodes of `gaussLegendreTesseractRule l` lie inside `refTesseract`. -/
theorem isSubsetOf_gaussLegendreTesseractRule (l : ℕ) :
    (gaussLegendreTesseractRule l).IsSubsetOf refTesseract := fun idx k ↦
  Set.Ioo_subset_Icc_self (gaussLegendreTesseractRule_node_mem_Ioo l idx k)

private lemma gaussLegendre_symm_pow_exact (l r : ℕ) (hr : r ≤ 2 * l + 1) :
    (∑ j : Fin (l + 1),
        (2 * (Quadrature.gaussLegendreUnitRule l).weights j) *
          (2 * Quadrature.gaussLegendreUnitNodes l j - 1) ^ r) =
      ∫ x in (-1 : ℝ)..1, x ^ r := by
  let p : ℝ[X] := (Polynomial.C 2 * Polynomial.X - 1) ^ r
  have hdeg : p.natDegree ≤ 2 * l + 1 := by
    refine (Polynomial.natDegree_pow_le).trans ?_
    have hlin : (Polynomial.C 2 * Polynomial.X - 1 : ℝ[X]).natDegree ≤ 1 := by
      rw [sub_eq_add_neg]
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
      exact (Polynomial.natDegree_C_mul_le 2 Polynomial.X).trans Polynomial.natDegree_X_le
    nlinarith
  have hex := Quadrature.isExactOfDegree_gaussLegendreUnitRule l p hdeg
  simp only [Quadrature.UnitRule.eval_apply, smul_eq_mul,
    Quadrature.gaussLegendreUnitRule_nodes] at hex
  have hlhs : (∑ j : Fin (l + 1),
        (2 * (Quadrature.gaussLegendreUnitRule l).weights j) *
          (2 * Quadrature.gaussLegendreUnitNodes l j - 1) ^ r) =
      2 * ∑ j : Fin (l + 1),
        (Quadrature.gaussLegendreUnitRule l).weights j *
          p.eval (Quadrature.gaussLegendreUnitNodes l j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [p, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
    ring
  have hrhs : ∫ x in (-1 : ℝ)..1, x ^ r = 2 * ∫ t in (0 : ℝ)..1, p.eval t := by
    have haff := intervalIntegral.smul_integral_comp_add_mul
      (a := (0 : ℝ)) (b := 1) (fun x : ℝ ↦ x ^ r) 2 (-1)
    have h0 : (-1 : ℝ) + 2 * 0 = -1 := by norm_num
    have h2 : (-1 : ℝ) + 2 * 1 = 1 := by norm_num
    rw [h0, h2, smul_eq_mul] at haff
    rw [← haff]
    congr 1
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp only [p, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
    ring
  rw [hlhs, hex, hrhs]

/-- Exactness of `gaussLegendreTesseractRule l` on every tensor-product monomial
`g_{rstv}(x) = x₁^r x₂^s x₃^t x₄^v` with `0 ≤ r, s, t, v ≤ 2l + 1` (`main.tex` line 641). -/
theorem isExactOnTensorMonomials_gaussLegendreTesseractRule (l : ℕ) {r s t v : ℕ}
    (hr : r ≤ 2 * l + 1) (hs : s ≤ 2 * l + 1) (ht : t ≤ 2 * l + 1) (hv : v ≤ 2 * l + 1) :
    (gaussLegendreTesseractRule l).IsExactOn refTesseract (monomial4 r s t v) := by
  rw [QuadratureRule.isExactOn_iff]
  have hint : IntegrableOn (monomial4 r s t v) refTesseract :=
    (continuous_monomial4 r s t v).continuousOn.integrableOn_compact isCompact_refTesseract
  rw [setIntegral_refTesseract_eq_iterated hint]
  simp only [monomial4_def, toLp2_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  rw [iterated_integral_mul4]
  rw [← gaussLegendre_symm_pow_exact l r hr, ← gaussLegendre_symm_pow_exact l s hs,
    ← gaussLegendre_symm_pow_exact l t ht, ← gaussLegendre_symm_pow_exact l v hv]
  dsimp only [QuadratureRule.eval, gaussLegendreTesseractRule]
  simp only [monomial4_def, toLp2_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  rw [Equiv.sum_comp (finProd4Equiv (l + 1)) (fun p ↦
    (16 * (Quadrature.gaussLegendreUnitRule l).weights p.1.1 *
      (Quadrature.gaussLegendreUnitRule l).weights p.1.2 *
      (Quadrature.gaussLegendreUnitRule l).weights p.2.1 *
      (Quadrature.gaussLegendreUnitRule l).weights p.2.2) *
      ((2 * Quadrature.gaussLegendreUnitNodes l p.1.1 - 1) ^ r *
       (2 * Quadrature.gaussLegendreUnitNodes l p.1.2 - 1) ^ s *
       (2 * Quadrature.gaussLegendreUnitNodes l p.2.1 - 1) ^ t *
       (2 * Quadrature.gaussLegendreUnitNodes l p.2.2 - 1) ^ v))]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  simp only [Finset.sum_mul, Finset.mul_sum]
  conv_lhs => arg 2; ext j0; arg 2; ext j1; rw [Finset.sum_comm]
  conv_lhs => arg 2; ext j0; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext j3; arg 2; ext j0; rw [Finset.sum_comm]
  conv_lhs => arg 2; ext j3; rw [Finset.sum_comm]
  conv_lhs => arg 2; ext j3; arg 2; ext j2; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j0 _ ↦ Finset.sum_congr rfl fun j1 _ ↦
    Finset.sum_congr rfl fun j2 _ ↦ Finset.sum_congr rfl fun j3 _ ↦ ?_
  ring

/-- `gaussLegendreTesseractRule l` exactly integrates all polynomials of total degree at most
`2 * l + 1` over `refTesseract`. -/
theorem isExactOnPoly_gaussLegendreTesseractRule (l : ℕ) :
    (gaussLegendreTesseractRule l).IsExactOnPoly refTesseract (2 * l + 1) :=
  (isExactOnPoly_iff_isExactOnMonomials _ isCompact_refTesseract (2 * l + 1)).mpr
    fun _ _ _ _ hdeg ↦
      isExactOnTensorMonomials_gaussLegendreTesseractRule l
        (by omega) (by omega) (by omega) (by omega)

/-- The 3D reference tetrahedron in `EuclideanSpace ℝ (Fin 3)` (`main.tex` line 666):
`-1 ≤ y₁, y₂, y₃` and `y₁ + y₂ + y₃ ≤ -1`. -/
def refTet3 : Set (EuclideanSpace ℝ (Fin 3)) :=
  {y | -1 ≤ y 0 ∧ -1 ≤ y 1 ∧ -1 ≤ y 2 ∧ y 0 + y 1 + y 2 ≤ -1}

theorem refTet3_def :
    refTet3 = {y : EuclideanSpace ℝ (Fin 3) |
      -1 ≤ y 0 ∧ -1 ≤ y 1 ∧ -1 ≤ y 2 ∧ y 0 + y 1 + y 2 ≤ -1} := rfl

@[simp, grind =]
theorem mem_refTet3_iff {y : EuclideanSpace ℝ (Fin 3)} :
    y ∈ refTet3 ↔ -1 ≤ y 0 ∧ -1 ≤ y 1 ∧ -1 ≤ y 2 ∧ y 0 + y 1 + y 2 ≤ -1 := Iff.rfl

private def proj4To3 (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 3) :=
  toLp2 ![x 0, x 1, x 2]

private lemma continuous_proj4To3 : Continuous proj4To3 := by
  refine (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun idx ↦ ?_
  have hap : ∀ k : Fin 4, Continuous (fun x : EuclideanSpace ℝ (Fin 4) ↦ x k) :=
    fun k ↦ (continuous_apply k).comp (PiLp.continuous_ofLp 2 _)
  fin_cases idx
  · exact hap 0
  · exact hap 1
  · exact hap 2

private lemma image_proj4To3_refTetPrism : proj4To3 '' refTetPrism = refTet3 := by
  ext y
  refine ⟨?_, fun hy ↦ ⟨toLp2 ![y 0, y 1, y 2, 0], ?_, ?_⟩⟩
  · rintro ⟨x, hx, rfl⟩
    rw [mem_refTetPrism_iff] at hx
    rcases hx with ⟨_, _, h2, h1, h0, hsum⟩
    exact ⟨h0, h1, h2, hsum⟩
  · rw [mem_refTetPrism_iff]
    rcases hy with ⟨h0, h1, h2, hsum⟩
    refine ⟨by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩ <;> simp [h0, h1, h2, hsum]
  · ext i; fin_cases i <;> simp [proj4To3]

/-- `refTet3` is compact. -/
theorem isCompact_refTet3 : IsCompact refTet3 := by
  rw [← image_proj4To3_refTetPrism]
  exact isCompact_refTetPrism.image continuous_proj4To3

private lemma setIntegral_refTet3_eq_iterated {g : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hg : ContinuousOn g refTet3) :
    ∫ y in refTet3, g y =
      ∫ y₃ in (-1 : ℝ)..1, ∫ y₂ in (-1 : ℝ)..(-y₃), ∫ y₁ in (-1 : ℝ)..(-1 - y₂ - y₃),
        g (toLp2 ![y₁, y₂, y₃]) := by
  have hg4 : ContinuousOn (fun x : EuclideanSpace ℝ (Fin 4) ↦ g (proj4To3 x)) refTetPrism :=
    hg.comp continuous_proj4To3.continuousOn fun x hx ↦
      image_proj4To3_refTetPrism ▸ Set.mem_image_of_mem proj4To3 hx
  have h4 := setIntegral_refTetPrism_eq_iterated (hg4.integrableOn_compact isCompact_refTetPrism)
  have hrhs : (∫ x₄ in (-1 : ℝ)..1, ∫ y₃ in (-1 : ℝ)..1,
        ∫ y₂ in (-1 : ℝ)..(-y₃), ∫ y₁ in (-1 : ℝ)..(-1 - y₂ - y₃),
          g (proj4To3 (toLp2 ![y₁, y₂, y₃, x₄]))) =
      2 * ∫ y₃ in (-1 : ℝ)..1, ∫ y₂ in (-1 : ℝ)..(-y₃), ∫ y₁ in (-1 : ℝ)..(-1 - y₂ - y₃),
        g (toLp2 ![y₁, y₂, y₃]) := by
    have hconst : ∀ x₄ : ℝ,
        (∫ y₃ in (-1 : ℝ)..1, ∫ y₂ in (-1 : ℝ)..(-y₃), ∫ y₁ in (-1 : ℝ)..(-1 - y₂ - y₃),
          g (proj4To3 (toLp2 ![y₁, y₂, y₃, x₄]))) =
        ∫ y₃ in (-1 : ℝ)..1, ∫ y₂ in (-1 : ℝ)..(-y₃), ∫ y₁ in (-1 : ℝ)..(-1 - y₂ - y₃),
          g (toLp2 ![y₁, y₂, y₃]) := fun x₄ ↦ by
      refine intervalIntegral.integral_congr fun y₃ _ ↦
        intervalIntegral.integral_congr fun y₂ _ ↦ intervalIntegral.integral_congr fun y₁ _ ↦ ?_
      have heq : proj4To3 (toLp2 ![y₁, y₂, y₃, x₄]) = toLp2 ![y₁, y₂, y₃] := by
        ext i; fin_cases i <;> simp [proj4To3]
      rw [heq]
    simp_rw [hconst, intervalIntegral.integral_const, smul_eq_mul]
    norm_num
  have hlhs : ∫ x in refTetPrism, g (proj4To3 x) = 2 * ∫ y in refTet3, g y := by
    let Γ4 := MeasurableEquiv.toLp 2 (Fin 4 → ℝ)
    let Γ3 := MeasurableEquiv.toLp 2 (Fin 3 → ℝ)
    have hΓ4 : MeasurePreserving Γ4 := PiLp.volume_preserving_toLp (Fin 4)
    have hΓ3 : MeasurePreserving Γ3 := PiLp.volume_preserving_toLp (Fin 3)
    let split4 : (Fin 4 → ℝ) ≃ᵐ ℝ × (Fin 3 → ℝ) :=
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 ↦ ℝ) (Fin.last 3)
    have hsplit : MeasurePreserving split4 volume (volume.prod volume) :=
      MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 4 ↦ ℝ) (Fin.last 3)
    have hpre_Prism : Γ4 ⁻¹' refTetPrism = split4 ⁻¹' (Set.Icc (-1 : ℝ) 1 ×ˢ (Γ3 ⁻¹' refTet3)) := by
      ext z
      simp only [Γ4, Γ3, split4, MeasurableEquiv.toLp_apply, Set.mem_preimage,
        mem_refTetPrism_iff, mem_refTet3_iff, Set.mem_prod, Set.mem_Icc,
        MeasurableEquiv.piFinSuccAbove_apply]
      have hs1 : ((Fin.insertNthEquiv (fun _ : Fin 4 ↦ ℝ) (Fin.last 3)).symm z).1 = z 3 := rfl
      have hs2_0 : ((Fin.insertNthEquiv (fun _ : Fin 4 ↦ ℝ) (Fin.last 3)).symm z).2 0 = z 0 := rfl
      have hs2_1 : ((Fin.insertNthEquiv (fun _ : Fin 4 ↦ ℝ) (Fin.last 3)).symm z).2 1 = z 1 := rfl
      have hs2_2 : ((Fin.insertNthEquiv (fun _ : Fin 4 ↦ ℝ) (Fin.last 3)).symm z).2 2 = z 2 := rfl
      change -1 ≤ z 3 ∧ z 3 ≤ 1 ∧ -1 ≤ z 2 ∧ -1 ≤ z 1 ∧ -1 ≤ z 0 ∧ z 0 + z 1 + z 2 ≤ -1 ↔ _
      rw [hs1, hs2_0, hs2_1, hs2_2]
      tauto
    have hg3_int : IntegrableOn g refTet3 := hg.integrableOn_compact isCompact_refTet3
    have hg3_pi : IntegrableOn (fun u : Fin 3 → ℝ ↦ g (Γ3 u)) (Γ3 ⁻¹' refTet3) :=
      (hΓ3.integrableOn_comp_preimage Γ3.measurableEmbedding).2 hg3_int
    rw [← hΓ4.setIntegral_preimage_emb Γ4.measurableEmbedding (fun x ↦ g (proj4To3 x)) refTetPrism,
      hpre_Prism]
    have hfun_eq : (fun z : Fin 4 → ℝ ↦ g (proj4To3 (Γ4 z))) =
        (fun p : ℝ × (Fin 3 → ℝ) ↦ g (Γ3 p.2)) ∘ split4 := by
      ext z
      have hproj : proj4To3 (Γ4 z) = Γ3 (split4 z).2 := by
        ext i; fin_cases i <;> rfl
      exact congrArg g hproj
    rw [hfun_eq]
    have hprod_int := hsplit.setIntegral_preimage_emb split4.measurableEmbedding
      (fun p : ℝ × (Fin 3 → ℝ) ↦ g (Γ3 p.2)) (Set.Icc (-1 : ℝ) 1 ×ˢ (Γ3 ⁻¹' refTet3))
    change ∫ z in split4 ⁻¹' (Set.Icc (-1 : ℝ) 1 ×ˢ (Γ3 ⁻¹' refTet3)),
      (fun p : ℝ × (Fin 3 → ℝ) ↦ g (Γ3 p.2)) (split4 z) = _
    have h_int_prod : IntegrableOn (fun p : ℝ × (Fin 3 → ℝ) ↦ g (Γ3 p.2))
        (Set.Icc (-1 : ℝ) 1 ×ˢ (Γ3 ⁻¹' refTet3)) (volume.prod volume) := by
      rw [IntegrableOn, ← Measure.prod_restrict]
      exact hg3_pi.comp_snd (μ := volume.restrict (Set.Icc (-1 : ℝ) 1))
    rw [hprod_int, MeasureTheory.setIntegral_prod _ h_int_prod]
    dsimp only
    rw [MeasureTheory.integral_const, Measure.real_def, Measure.restrict_apply_univ,
      Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 - -1), smul_eq_mul,
      hΓ3.setIntegral_preimage_emb Γ3.measurableEmbedding g refTet3]
    norm_num
  linarith

/-- Forward Duffy transformation `(y, t) ↦ ((2 y + (1 + t) 1) / (1 - t), t)` mapping
`refPentatope ∩ {t < 1}` onto `refTet3 × [-1, 1)` (`main.tex` line 649). -/
def pentatopeDuffyMap (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 3) × ℝ :=
  (toLp2 ![2 * x 0 / (1 - x 3) + (1 + x 3) / (1 - x 3),
      2 * x 1 / (1 - x 3) + (1 + x 3) / (1 - x 3),
      2 * x 2 / (1 - x 3) + (1 + x 3) / (1 - x 3)],
    x 3)

/-- Inverse Duffy transformation `(y', t) ↦ (((1 - t) y' - (1 + t) 1) / 2, t)` mapping
`refTet3 × [-1, 1]` onto `refPentatope` (`main.tex` line 656). -/
def pentatopeDuffyInv (y' : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  toLp2 ![((1 - t) * y' 0 - (1 + t)) / 2,
    ((1 - t) * y' 1 - (1 + t)) / 2,
    ((1 - t) * y' 2 - (1 + t)) / 2,
    t]

/-- Left inverse identity `pentatopeDuffyMap (pentatopeDuffyInv y' t) = (y', t)` for `t ≠ 1`. -/
theorem pentatopeDuffyMap_inv (y' : EuclideanSpace ℝ (Fin 3)) {t : ℝ} (ht : t ≠ 1) :
    pentatopeDuffyMap (pentatopeDuffyInv y' t) = (y', t) := by
  have ht1 : 1 - t ≠ 0 := sub_ne_zero.mpr ht.symm
  simp only [pentatopeDuffyMap, pentatopeDuffyInv, Prod.mk.injEq]
  refine ⟨?_, rfl⟩
  ext i
  fin_cases i <;> simp <;> field_simp [ht1] <;> ring

/-- Right inverse identity `pentatopeDuffyInv (pentatopeDuffyMap x).1 (pentatopeDuffyMap x).2 = x`
whenever `x 3 ≠ 1`. -/
theorem pentatopeDuffyInv_map {x : EuclideanSpace ℝ (Fin 4)} (hx : x 3 ≠ 1) :
    pentatopeDuffyInv (pentatopeDuffyMap x).1 (pentatopeDuffyMap x).2 = x := by
  have hx1 : 1 - x 3 ≠ 0 := sub_ne_zero.mpr hx.symm
  ext i
  fin_cases i <;> simp [pentatopeDuffyMap, pentatopeDuffyInv] <;> field_simp [hx1] <;> ring

/-- Domain equivalence for the Duffy map when `-1 ≤ t < 1`: `pentatopeDuffyInv y' t ∈ refPentatope`
if and only if `y' ∈ refTet3` (`main.tex` lines 649–656). -/
theorem pentatopeDuffyInv_mem_refPentatope_iff (y' : EuclideanSpace ℝ (Fin 3))
    {t : ℝ} (ht_lo : -1 ≤ t) (ht_hi : t < 1) :
    pentatopeDuffyInv y' t ∈ refPentatope ↔ y' ∈ refTet3 := by
  have h1t : 0 < 1 - t := by linarith
  rw [mem_refPentatope_iff, mem_refTet3_iff]
  simp only [pentatopeDuffyInv, toLp2_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  constructor
  · rintro ⟨hl, hsum⟩
    have h0 : -1 ≤ ((1 - t) * y' 0 - (1 + t)) / 2 := hl 0
    have h1 : -1 ≤ ((1 - t) * y' 1 - (1 + t)) / 2 := hl 1
    have h2 : -1 ≤ ((1 - t) * y' 2 - (1 + t)) / 2 := hl 2
    have h0' : -(1 - t) ≤ (1 - t) * y' 0 := by linarith
    have h1' : -(1 - t) ≤ (1 - t) * y' 1 := by linarith
    have h2' : -(1 - t) ≤ (1 - t) * y' 2 := by linarith
    have hs' : (1 - t) * (y' 0 + y' 1 + y' 2) ≤ -(1 - t) := by linarith
    refine ⟨?_, ?_, ?_, ?_⟩
    · nlinarith
    · nlinarith
    · nlinarith
    · nlinarith
  · rintro ⟨hy0, hy1, hy2, hysum⟩
    have h0 : -(1 - t) ≤ (1 - t) * y' 0 := by nlinarith
    have h1 : -(1 - t) ≤ (1 - t) * y' 1 := by nlinarith
    have h2 : -(1 - t) ≤ (1 - t) * y' 2 := by nlinarith
    have hs : (1 - t) * (y' 0 + y' 1 + y' 2) ≤ -(1 - t) := by nlinarith
    refine ⟨fun i ↦ ?_, by linarith⟩
    fin_cases i <;> simp <;> linarith

/-- **Duffy transformation integral identity on `refPentatope`** (`Eqs. (4.2)–(4.3)`,
`main.tex` lines 654–667): for every `ContinuousOn f refPentatope`,
`∫ x in refPentatope, f x =`
`(1 / 8) * ∫ t in (-1)..1, (1 - t)^3 * ∫ y' in refTet3, f (pentatopeDuffyInv y' t)`. -/
theorem setIntegral_refPentatope_eq_duffy {f : EuclideanSpace ℝ (Fin 4) → ℝ}
    (hf : ContinuousOn f refPentatope) :
    ∫ x in refPentatope, f x =
      (1 / 8 : ℝ) * ∫ t in (-1 : ℝ)..1, (1 - t) ^ 3 *
        ∫ y' in refTet3, f (pentatopeDuffyInv y' t) := by
  have hint : IntegrableOn f refPentatope := hf.integrableOn_compact isCompact_refPentatope
  rw [setIntegral_refPentatope_eq_iterated hint, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
  by_cases ht1 : t = 1
  · subst ht1
    simp
  · have ht_lt : t < 1 := lt_of_le_of_ne ht.2 ht1
    have hcont_t : ContinuousOn (fun y' : EuclideanSpace ℝ (Fin 3) ↦ f (pentatopeDuffyInv y' t))
        refTet3 := by
      have hmap_cont : Continuous (fun y' : EuclideanSpace ℝ (Fin 3) ↦ pentatopeDuffyInv y' t) := by
        refine (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun idx ↦ ?_
        have hap : ∀ k : Fin 3, Continuous (fun y' : EuclideanSpace ℝ (Fin 3) ↦ y' k) :=
          fun k ↦ (continuous_apply k).comp (PiLp.continuous_ofLp 2 _)
        fin_cases idx
        · change Continuous fun y' : EuclideanSpace ℝ (Fin 3) ↦
            ((1 - t) * y' 0 - (1 + t)) / 2
          have := hap 0; fun_prop
        · change Continuous fun y' : EuclideanSpace ℝ (Fin 3) ↦
            ((1 - t) * y' 1 - (1 + t)) / 2
          have := hap 1; fun_prop
        · change Continuous fun y' : EuclideanSpace ℝ (Fin 3) ↦
            ((1 - t) * y' 2 - (1 + t)) / 2
          have := hap 2; fun_prop
        · exact continuous_const
      exact hf.comp hmap_cont.continuousOn fun y' hy' ↦
        (pentatopeDuffyInv_mem_refPentatope_iff y' ht.1 ht_lt).mpr hy'
    rw [setIntegral_refTet3_eq_iterated hcont_t]
    have haff := fun (a b : ℝ) (g : ℝ → ℝ) ↦
      intervalIntegral.smul_integral_comp_add_mul (a := a) (b := b) g ((1 - t) / 2) (-(1 + t) / 2)
    have hstep3 : (∫ y₃ in (-1 : ℝ)..(-t), ∫ y₂ in (-1 : ℝ)..(-1 - y₃ - t),
          ∫ y₁ in (-1 : ℝ)..(-2 - y₂ - y₃ - t), f (toLp2 ![y₁, y₂, y₃, t])) =
        ((1 - t) / 2) * ∫ y₃' in (-1 : ℝ)..1,
          ∫ y₂ in (-1 : ℝ)..(-1 - (((1 - t) * y₃' - (1 + t)) / 2) - t),
            ∫ y₁ in (-1 : ℝ)..(-2 - y₂ - (((1 - t) * y₃' - (1 + t)) / 2) - t),
              f (toLp2 ![y₁, y₂, ((1 - t) * y₃' - (1 + t)) / 2, t]) := by
      have h := haff (-1) 1 (fun y₃ ↦ ∫ y₂ in (-1 : ℝ)..(-1 - y₃ - t),
        ∫ y₁ in (-1 : ℝ)..(-2 - y₂ - y₃ - t), f (toLp2 ![y₁, y₂, y₃, t]))
      have ha : -(1 + t) / 2 + ((1 - t) / 2) * (-1) = -1 := by ring
      have hb : -(1 + t) / 2 + ((1 - t) / 2) * 1 = -t := by ring
      rw [ha, hb, smul_eq_mul] at h
      rw [← h]
      congr 1
      refine intervalIntegral.integral_congr fun y₃' _ ↦ ?_
      have hv : -(1 + t) / 2 + ((1 - t) / 2) * y₃' = ((1 - t) * y₃' - (1 + t)) / 2 := by ring
      rw [hv]
    rw [hstep3]
    have hstep2 : ∀ y₃' : ℝ,
        (∫ y₂ in (-1 : ℝ)..(-1 - (((1 - t) * y₃' - (1 + t)) / 2) - t),
          ∫ y₁ in (-1 : ℝ)..(-2 - y₂ - (((1 - t) * y₃' - (1 + t)) / 2) - t),
            f (toLp2 ![y₁, y₂, ((1 - t) * y₃' - (1 + t)) / 2, t])) =
        ((1 - t) / 2) * ∫ y₂' in (-1 : ℝ)..(-y₃'),
          ∫ y₁ in (-1 : ℝ)..(-2 - (((1 - t) * y₂' - (1 + t)) / 2) -
              (((1 - t) * y₃' - (1 + t)) / 2) - t),
            f (toLp2 ![y₁, ((1 - t) * y₂' - (1 + t)) / 2,
              ((1 - t) * y₃' - (1 + t)) / 2, t]) := by
      intro y₃'
      have h := haff (-1) (-y₃') (fun y₂ ↦
        ∫ y₁ in (-1 : ℝ)..(-2 - y₂ - (((1 - t) * y₃' - (1 + t)) / 2) - t),
          f (toLp2 ![y₁, y₂, ((1 - t) * y₃' - (1 + t)) / 2, t]))
      have ha : -(1 + t) / 2 + ((1 - t) / 2) * (-1) = -1 := by ring
      have hb : -(1 + t) / 2 + ((1 - t) / 2) * (-y₃') =
          -1 - (((1 - t) * y₃' - (1 + t)) / 2) - t := by ring
      rw [ha, hb, smul_eq_mul] at h
      rw [← h]
      congr 1
      refine intervalIntegral.integral_congr fun y₂' _ ↦ ?_
      have hv : -(1 + t) / 2 + ((1 - t) / 2) * y₂' = ((1 - t) * y₂' - (1 + t)) / 2 := by ring
      rw [hv]
    simp_rw [hstep2, intervalIntegral.integral_const_mul]
    have hstep1 : ∀ y₃' y₂' : ℝ,
        (∫ y₁ in (-1 : ℝ)..(-2 - (((1 - t) * y₂' - (1 + t)) / 2) -
            (((1 - t) * y₃' - (1 + t)) / 2) - t),
          f (toLp2 ![y₁, ((1 - t) * y₂' - (1 + t)) / 2,
            ((1 - t) * y₃' - (1 + t)) / 2, t])) =
        ((1 - t) / 2) * ∫ y₁' in (-1 : ℝ)..(-1 - y₂' - y₃'),
          f (pentatopeDuffyInv (toLp2 ![y₁', y₂', y₃']) t) := by
      intro y₃' y₂'
      have h := haff (-1) (-1 - y₂' - y₃') (fun y₁ ↦
        f (toLp2 ![y₁, ((1 - t) * y₂' - (1 + t)) / 2,
          ((1 - t) * y₃' - (1 + t)) / 2, t]))
      have ha : -(1 + t) / 2 + ((1 - t) / 2) * (-1) = -1 := by ring
      have hb : -(1 + t) / 2 + ((1 - t) / 2) * (-1 - y₂' - y₃') =
          -2 - (((1 - t) * y₂' - (1 + t)) / 2) - (((1 - t) * y₃' - (1 + t)) / 2) - t := by ring
      rw [ha, hb, smul_eq_mul] at h
      rw [← h]
      congr 1
      refine intervalIntegral.integral_congr fun y₁' _ ↦ ?_
      have hv : -(1 + t) / 2 + ((1 - t) / 2) * y₁' = ((1 - t) * y₁' - (1 + t)) / 2 := by ring
      rw [hv]
      rfl
    simp_rw [hstep1, intervalIntegral.integral_const_mul]
    ring

/-- Repeated Duffy / collapsed-coordinate Gauss–Legendre quadrature rule on `refPentatope`
(`main.tex` line 669), obtained by pushing `gaussLegendreTesseractRule l` forward along
`pentatopeCollapsedMap` with Jacobian factor `(1 - b)(1 - c)^2(1 - d)^3 / 64`. -/
def duffyPentatopeRule (l : ℕ) : QuadratureRule ((l + 1) ^ 4) where
  nodes idx := pentatopeCollapsedMap ((gaussLegendreTesseractRule l).nodes idx)
  weights idx :=
    let u := (gaussLegendreTesseractRule l).nodes idx
    ((1 - u 1) * (1 - u 2) ^ 2 * (1 - u 3) ^ 3 / 64) *
      (gaussLegendreTesseractRule l).weights idx

/-- Every weight of `duffyPentatopeRule l` is strictly positive (`main.tex` line 671). -/
theorem isPositive_duffyPentatopeRule (l : ℕ) : (duffyPentatopeRule l).IsPositive := by
  intro idx
  have hpos := isPositive_gaussLegendreTesseractRule l idx
  have h1 := (gaussLegendreTesseractRule_node_mem_Ioo l idx 1).2
  have h2 := (gaussLegendreTesseractRule_node_mem_Ioo l idx 2).2
  have h3 := (gaussLegendreTesseractRule_node_mem_Ioo l idx 3).2
  dsimp only [duffyPentatopeRule]
  have hb : 0 < 1 - (gaussLegendreTesseractRule l).nodes idx 1 := by linarith
  have hc : 0 < 1 - (gaussLegendreTesseractRule l).nodes idx 2 := by linarith
  have hd : 0 < 1 - (gaussLegendreTesseractRule l).nodes idx 3 := by linarith
  positivity

/-- All nodes of `duffyPentatopeRule l` lie inside `refPentatope`. -/
theorem isSubsetOf_duffyPentatopeRule (l : ℕ) :
    (duffyPentatopeRule l).IsSubsetOf refPentatope := fun idx ↦
  pentatopeCollapsedMap_mapsTo (isSubsetOf_gaussLegendreTesseractRule l idx)

end TensorAndDuffy

/-! ### 4. Central-Symmetry Degree Upgrade and Table 4 Pentatope Rule (`Section 5`) -/

section SummaryAndTable4

/-- Central reflection symmetry `x ↦ -x` of a quadrature rule (`main.tex` line 682). -/
def QuadratureRule.IsCentrallySymmetric {N : ℕ} (Q : QuadratureRule N) : Prop :=
  ∃ π : Equiv.Perm (Fin N), ∀ i : Fin N,
    Q.nodes (π i) = -Q.nodes i ∧ Q.weights (π i) = Q.weights i

/-- Any centrally symmetric quadrature rule annihilates every odd function `f (-x) = -f x` and
therefore integrates it exactly over `refTesseract` (`main.tex` line 682). -/
theorem isExactOnOdd_of_isCentrallySymmetric {N : ℕ} {Q : QuadratureRule N}
    (hsym : Q.IsCentrallySymmetric) {f : EuclideanSpace ℝ (Fin 4) → ℝ}
    (hodd : ∀ x : EuclideanSpace ℝ (Fin 4), f (-x) = -f x) :
    Q.IsExactOn refTesseract f := by
  rw [QuadratureRule.isExactOn_iff, setIntegral_refTesseract_eq_zero_of_odd hodd]
  obtain ⟨π, hπ⟩ := hsym
  have hsum : Q.eval f = -Q.eval f := by
    simp only [QuadratureRule.eval_def]
    calc (∑ i : Fin N, Q.weights i * f (Q.nodes i))
        = ∑ i : Fin N, Q.weights (π i) * f (Q.nodes (π i)) :=
          (Equiv.sum_comp π (fun i ↦ Q.weights i * f (Q.nodes i))).symm
      _ = ∑ i : Fin N, -(Q.weights i * f (Q.nodes i)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [(hπ i).1, (hπ i).2, hodd]
          ring
      _ = -(∑ i : Fin N, Q.weights i * f (Q.nodes i)) := by
          rw [Finset.sum_neg_distrib]
  linarith

/-- **Extra order of accuracy on `refTesseract`** (`main.tex` line 682): any centrally symmetric
quadrature rule on `refTesseract` exact on polynomials of even total degree `2 * k` is
automatically exact on all polynomials of total degree `2 * k + 1`. -/
theorem isExactOnPoly_succ_of_even_isCentrallySymmetric {N : ℕ} {Q : QuadratureRule N}
    (hsym : Q.IsCentrallySymmetric) {k : ℕ} (hex : Q.IsExactOnPoly refTesseract (2 * k)) :
    Q.IsExactOnPoly refTesseract (2 * k + 1) := by
  rw [isExactOnPoly_iff_isExactOnMonomials _ isCompact_refTesseract (2 * k + 1)]
  rw [isExactOnPoly_iff_isExactOnMonomials _ isCompact_refTesseract (2 * k)] at hex
  intro r s t v hdeg
  by_cases hle : r + s + t + v ≤ 2 * k
  · exact hex r s t v hle
  · have hodd_deg : r + s + t + v = 2 * k + 1 := by omega
    refine isExactOnOdd_of_isCentrallySymmetric hsym fun x ↦ ?_
    simp only [monomial4_def, PiLp.neg_apply]
    rw [neg_pow (x 0) r, neg_pow (x 1) s, neg_pow (x 2) t, neg_pow (x 3) v]
    have hpow : (-1 : ℝ) ^ r * (-1 : ℝ) ^ s * (-1 : ℝ) ^ t * (-1 : ℝ) ^ v = -1 := by
      rw [← pow_add, ← pow_add, ← pow_add, hodd_deg, pow_add, pow_mul, pow_one]
      norm_num
    calc (-1 : ℝ) ^ r * x 0 ^ r * ((-1 : ℝ) ^ s * x 1 ^ s) *
          ((-1 : ℝ) ^ t * x 2 ^ t) * ((-1 : ℝ) ^ v * x 3 ^ v)
        = ((-1 : ℝ) ^ r * (-1 : ℝ) ^ s * (-1 : ℝ) ^ t * (-1 : ℝ) ^ v) *
            (x 0 ^ r * x 1 ^ s * x 2 ^ t * x 3 ^ v) := by ring
      _ = -(x 0 ^ r * x 1 ^ s * x 2 ^ t * x 3 ^ v) := by rw [hpow]; ring

/-- The 10 symmetry-orbit specifications `(orbit, weight)` of the `𝒫 = 9`, `N_p = 151` pentatope
quadrature rule in Table 4 (`main.tex` lines 710–743). -/
def table4PentatopeOrbits : List (Finset (EuclideanSpace ℝ (Fin 4)) × ℝ) :=
  [ (pentatopeOrbit1,
      3285431333114973818069366375955875 / 125000000000000000000000000000000000),
    (pentatopeOrbit2 (6679215438991328169700477295019 / 200000000000000000000000000000000),
      19033309102568724533910056983731 / 20000000000000000000000000000000000),
    (pentatopeOrbit2 (12194834962172173033733558840257 / 50000000000000000000000000000000),
      10657347396678176509183437341993 / 1000000000000000000000000000000000),
    (pentatopeOrbit3 (63489901326327511223632378484735 / 12500000000000000000000000000000000),
      39264182063706416198398916472165 / 125000000000000000000000000000000000),
    (pentatopeOrbit3 (593499131920625696263190316027 / 2000000000000000000000000000000),
      11334029741446587013061345750027 / 1000000000000000000000000000000000),
    (pentatopeOrbit4
      (7940708189498646827764364683787 / 200000000000000000000000000000000)
      (18556651270749874050254409289523 / 100000000000000000000000000000000),
      216045362625793492293747473381725 / 62500000000000000000000000000000000),
    (pentatopeOrbit4
      (49199535282531859833670170090989 / 500000000000000000000000000000000)
      (25309277814594493439811072010579 / 100000000000000000000000000000000),
      89501016561121758766577213589523 / 10000000000000000000000000000000000),
    (pentatopeOrbit4
      (15177815296591115799210754308869 / 100000000000000000000000000000000)
      (1467203099976820853820006753533 / 125000000000000000000000000000000),
      8480051411973603175598562578557 / 2000000000000000000000000000000000),
    (pentatopeOrbit5
      (88561456625601727465721736167059 / 10000000000000000000000000000000000)
      (10819825165591142396927696147587 / 50000000000000000000000000000000),
      15526370637512027432010914510579 / 10000000000000000000000000000000000),
    (pentatopeOrbit5
      (85781201932866919896943973150337 / 1000000000000000000000000000000000)
      (41353118973888920995638429357091 / 100000000000000000000000000000000),
      1151207260911758398627462345421 / 400000000000000000000000000000000) ]

/-- The Table 4 pentatope quadrature rule has exact total node count `N_p = 151`
(`main.tex` line 741). -/
theorem table4PentatopePointCount_eq : (orbitRuleOfList table4PentatopeOrbits).1 = 151 := by
  rw [orbitRuleOfList_fst_eq]
  dsimp only [table4PentatopeOrbits, List.map, List.sum_cons, List.sum_nil]
  rw [card_pentatopeOrbit1,
    card_pentatopeOrbit2 (by norm_num),
    card_pentatopeOrbit2 (by norm_num),
    card_pentatopeOrbit3 (by norm_num),
    card_pentatopeOrbit3 (by norm_num),
    card_pentatopeOrbit4 (by norm_num) (by norm_num) (by norm_num),
    card_pentatopeOrbit4 (by norm_num) (by norm_num) (by norm_num),
    card_pentatopeOrbit4 (by norm_num) (by norm_num) (by norm_num),
    card_pentatopeOrbit5 (by norm_num) (by norm_num) (by norm_num),
    card_pentatopeOrbit5 (by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-- All `151` weights of the Table 4 pentatope quadrature rule are strictly positive (`main.tex`
line 682). -/
theorem table4PentatopeWeights_pos : (orbitRuleOfList table4PentatopeOrbits).2.IsPositive := by
  refine orbitRuleOfList_isPositive fun ow how ↦ ?_
  simp only [table4PentatopeOrbits, List.mem_cons, List.not_mem_nil, or_false] at how
  rcases how with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

/-- All `151` abscissae of the Table 4 pentatope quadrature rule have strictly positive barycentric
coordinates (hence lie strictly in the interior of `refPentatope`, `main.tex` line 682). -/
theorem table4PentatopeNodes_interior (i : Fin (orbitRuleOfList table4PentatopeOrbits).1)
    (k : Fin 5) :
    0 < pentatopeCartToBary ((orbitRuleOfList table4PentatopeOrbits).2.nodes i) k := by
  obtain ⟨ow, how, hxmem, _⟩ := orbitRuleOfList_entry_mem table4PentatopeOrbits i
  simp only [table4PentatopeOrbits, List.mem_cons, List.not_mem_nil, or_false] at how
  rcases how with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pentatopeOrbit_bary_pos (by rw [Fin.sum_univ_five]; norm_num)
      (fun j ↦ by fin_cases j <;> simp) hxmem k
  · exact pentatopeOrbit_bary_pos (by rw [Fin.sum_univ_five]; simp; ring)
      (fun j ↦ by fin_cases j <;> simp; norm_num) hxmem k
  · exact pentatopeOrbit_bary_pos (by rw [Fin.sum_univ_five]; simp; ring)
      (fun j ↦ by fin_cases j <;> simp; norm_num) hxmem k
  · exact pentatopeOrbit_bary_pos (by rw [Fin.sum_univ_five]; simp; ring)
      (fun j ↦ by fin_cases j <;> simp <;> norm_num) hxmem k
  · exact pentatopeOrbit_bary_pos (by rw [Fin.sum_univ_five]; simp; ring)
      (fun j ↦ by fin_cases j <;> simp <;> norm_num) hxmem k
  · exact pentatopeOrbit_bary_pos (by rw [Fin.sum_univ_five]; simp; ring)
      (fun j ↦ by fin_cases j <;> simp; norm_num) hxmem k
  · exact pentatopeOrbit_bary_pos (by rw [Fin.sum_univ_five]; simp; ring)
      (fun j ↦ by fin_cases j <;> simp; norm_num) hxmem k
  · exact pentatopeOrbit_bary_pos (by rw [Fin.sum_univ_five]; simp; ring)
      (fun j ↦ by fin_cases j <;> simp; norm_num) hxmem k
  · exact pentatopeOrbit_bary_pos (by rw [Fin.sum_univ_five]; simp; ring)
      (fun j ↦ by fin_cases j <;> simp; norm_num) hxmem k
  · exact pentatopeOrbit_bary_pos (by rw [Fin.sum_univ_five]; simp; ring)
      (fun j ↦ by fin_cases j <;> simp; norm_num) hxmem k

/-- The Table 4 pentatope quadrature weights sum to the pentatope reference volume `2 / 3`
within `10⁻³⁰` (`main.tex` lines 715–739). -/
theorem table4PentatopeWeightSum_close_vol :
    |(orbitRuleOfList table4PentatopeOrbits).2.eval (fun _ ↦ 1) - 2 / 3| <
      (10 : ℝ) ^ (-30 : ℤ) := by
  rw [orbitRuleOfList_eval]
  dsimp only [table4PentatopeOrbits, List.map, List.sum_cons, List.sum_nil]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [card_pentatopeOrbit1,
    card_pentatopeOrbit2 (by norm_num),
    card_pentatopeOrbit2 (by norm_num),
    card_pentatopeOrbit3 (by norm_num),
    card_pentatopeOrbit3 (by norm_num),
    card_pentatopeOrbit4 (by norm_num) (by norm_num) (by norm_num),
    card_pentatopeOrbit4 (by norm_num) (by norm_num) (by norm_num),
    card_pentatopeOrbit4 (by norm_num) (by norm_num) (by norm_num),
    card_pentatopeOrbit5 (by norm_num) (by norm_num) (by norm_num),
    card_pentatopeOrbit5 (by norm_num) (by norm_num) (by norm_num)]
  norm_num

end SummaryAndTable4

end Papers.arxiv_2012_08701
