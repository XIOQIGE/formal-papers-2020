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

public import Papers.arxiv_2012_08701.ReferenceElements

import PaperLib.NumericalAnalysis.FiniteElement.SimplicialLagrange
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# PKDO Orthonormal Polynomial Bases and Section 3.5 Prefactor Erratum
(`arXiv:2012.08701`, Section 3)

Formalizes the modal orthonormal polynomial (Proriol–Koornwinder–Dubiner–Owens / PKDO) bases on the
engineering reference tesseract, tetrahedral prism, and pentatope from Section 3
of Frontin, Walters, Witherden, Lee, Williams, and Darmofal,
*Foundations of Space-Time Finite Element Methods: Polytopes, Interpolation, and Integration*
(`main.tex`), together with the degree-of-freedom counts,
denominator-free multivariate polynomial representations via `Papers.«arxiv-2012.08701».homogSubst`,
full `L²`
orthonormality theorems, and the Section 3.5 pentatope prefactor discrepancy counterexample.

## Main declarations

* `Papers.«arxiv-2012.08701».tesseractIndices`, `Papers.«arxiv-2012.08701».card_tesseractIndices`,
  `Papers.«arxiv-2012.08701».tesseractBasisPoly`, `Papers.«arxiv-2012.08701».tesseractBasis`,
  `Papers.«arxiv-2012.08701».totalDegree_tesseractBasisPoly_le`,
  `Papers.«arxiv-2012.08701».tesseractBasis_zero`,
  `Papers.«arxiv-2012.08701».tesseractBasis_orthonormal`.
* `Papers.«arxiv-2012.08701».tetPrismIndices`, `Papers.«arxiv-2012.08701».card_tetPrismIndices`,
  `Papers.«arxiv-2012.08701».tetPrismBasisPoly`, `Papers.«arxiv-2012.08701».tetPrismBasis`,
  `Papers.«arxiv-2012.08701».totalDegree_tetPrismBasisPoly_le`,
  `Papers.«arxiv-2012.08701».tetPrismBasis_zero`,
  `Papers.«arxiv-2012.08701».tetPrismBasis_eq_formula`,
  `Papers.«arxiv-2012.08701».tetPrismBasis_collapsed`,
  `Papers.«arxiv-2012.08701».tetPrismBasis_orthonormal`.
* `Papers.«arxiv-2012.08701».pentatopeIndices`, `Papers.«arxiv-2012.08701».card_pentatopeIndices`,
  `Papers.«arxiv-2012.08701».pentatopeBasisPoly`, `Papers.«arxiv-2012.08701».pentatopeBasis`,
  `Papers.«arxiv-2012.08701».totalDegree_pentatopeBasisPoly_le`,
  `Papers.«arxiv-2012.08701».pentatopeBasis_zero`,
  `Papers.«arxiv-2012.08701».pentatopeBasis_eq_formula`,
  `Papers.«arxiv-2012.08701».pentatopeBasis_collapsed`,
  `Papers.«arxiv-2012.08701».pentatopeBasis_orthonormal`.
* `Papers.«arxiv-2012.08701».pentatopeBasisPaperErratum`,
  `Papers.«arxiv-2012.08701».pentatopeBasisPaperErratum_not_orthonormal`.

## Source correspondence

* `main.tex`, Section 3:
  - Subsection "Preliminaries" (lines 389–401): `tesseractBasis_orthonormal`,
    `tetPrismBasis_orthonormal`, `pentatopeBasis_orthonormal`.
  - Subsection "Tesseract" (lines 424–428): `tesseractBasis`, `tesseractBasisPoly`,
    `card_tesseractIndices`.
  - Subsection "Tetrahedral Prism" (lines 479–482): `tetPrismBasis`, `tetPrismBasisPoly`,
    `tetPrismBasis_eq_formula`, `card_tetPrismIndices`.
  - Subsection "Pentatope" (lines 549–553): `pentatopeBasis`, `pentatopeBasisPoly`,
    `pentatopeBasis_eq_formula`, `card_pentatopeIndices`, `pentatopeBasisPaperErratum`,
    `pentatopeBasisPaperErratum_not_orthonormal`.

## Formalization Notes

* Section 3.5 (`main.tex:549`): the normalizing prefactor in the
  pentatope PKDO basis `\psi_{ijkq}` is written `4`, whereas exact `L²`-orthonormality on the
  volume-`2/3` engineering pentatope requires `8 = √64`. Specifically,
  `pentatopeBasisPaperErratum_not_orthonormal` proves that with factor `4` the constant mode has
  squared `L²` integral `1 / 4 ≠ 1`, while `pentatopeBasis_orthonormal` proves exact
  orthonormality for all multi-indices with factor `8`. See `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Finset
open scoped Polynomial Topology

namespace Papers.arxiv_2012_08701

section Helpers

/-- Lift a univariate polynomial `q : ℝ[X]` in coordinate `m : Fin 4` into `MvPolynomial (Fin 4) ℝ`
via `homogSubst`. -/
def univariateToMv4 (q : ℝ[X]) (m : Fin 4) : MvPolynomial (Fin 4) ℝ :=
  homogSubst q q.natDegree (MvPolynomial.X m) 1

theorem univariateToMv4_def (q : ℝ[X]) (m : Fin 4) :
    univariateToMv4 q m = homogSubst q q.natDegree (MvPolynomial.X m) 1 := rfl

@[simp, grind =]
theorem eval_univariateToMv4 (q : ℝ[X]) (m : Fin 4) (x : EuclideanSpace ℝ (Fin 4)) :
    MvPolynomial.eval (x : Fin 4 → ℝ) (univariateToMv4 q m) = q.eval (x m) := by
  have h1 : MvPolynomial.eval (x : Fin 4 → ℝ) (1 : MvPolynomial (Fin 4) ℝ) ≠ 0 := by simp
  rw [univariateToMv4_def, eval_homogSubst q le_rfl (MvPolynomial.X m) 1 h1]
  simp

/-- Total-degree bound for `Papers.«arxiv-2012.08701».univariateToMv4`. -/
theorem totalDegree_univariateToMv4_le (q : ℝ[X]) (m : Fin 4) :
    (univariateToMv4 q m).totalDegree ≤ q.natDegree := by
  have hX : (MvPolynomial.X m : MvPolynomial (Fin 4) ℝ).totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_X m).le
  have h1 : (1 : MvPolynomial (Fin 4) ℝ).totalDegree ≤ 1 := by simp
  simpa [univariateToMv4_def] using totalDegree_homogSubst_le q q.natDegree hX h1

private lemma totalDegree_four_mul_le {p0 p1 p2 p3 : MvPolynomial (Fin 4) ℝ} {d0 d1 d2 d3 : ℕ}
    (h0 : p0.totalDegree ≤ d0) (h1 : p1.totalDegree ≤ d1)
    (h2 : p2.totalDegree ≤ d2) (h3 : p3.totalDegree ≤ d3) :
    (p0 * p1 * p2 * p3).totalDegree ≤ d0 + d1 + d2 + d3 := by
  calc (p0 * p1 * p2 * p3).totalDegree
      ≤ (p0 * p1 * p2).totalDegree + p3.totalDegree := MvPolynomial.totalDegree_mul _ _
    _ ≤ ((p0 * p1).totalDegree + p2.totalDegree) + p3.totalDegree :=
        Nat.add_le_add_right (MvPolynomial.totalDegree_mul _ _) _
    _ ≤ ((p0.totalDegree + p1.totalDegree) + p2.totalDegree) + p3.totalDegree :=
        Nat.add_le_add_right (Nat.add_le_add_right (MvPolynomial.totalDegree_mul _ _) _) _
    _ ≤ d0 + d1 + d2 + d3 := by omega

private lemma totalDegree_linear_combo {m0 m1 m2 m3 c : ℝ} :
    (MvPolynomial.C c + MvPolynomial.C m0 * MvPolynomial.X 0 +
      MvPolynomial.C m1 * MvPolynomial.X 1 + MvPolynomial.C m2 * MvPolynomial.X 2 +
      MvPolynomial.C m3 * MvPolynomial.X 3 : MvPolynomial (Fin 4) ℝ).totalDegree ≤ 1 := by
  have hC : ∀ a : ℝ, (MvPolynomial.C a : MvPolynomial (Fin 4) ℝ).totalDegree ≤ 1 := fun a ↦ by simp
  have hCX : ∀ (a : ℝ) (j : Fin 4),
      (MvPolynomial.C a * MvPolynomial.X j : MvPolynomial (Fin 4) ℝ).totalDegree ≤ 1 := fun a j ↦
    (MvPolynomial.totalDegree_mul _ _).trans (by simp [MvPolynomial.totalDegree_X])
  repeat refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
  all_goals first | exact hC _ | exact hCX _ _

private lemma continuous_mvPoly_eval_fin4 (P : MvPolynomial (Fin 4) ℝ) :
    Continuous (fun x : EuclideanSpace ℝ (Fin 4) ↦ MvPolynomial.eval (x : Fin 4 → ℝ) P) := by
  have heq : (fun x : EuclideanSpace ℝ (Fin 4) ↦ MvPolynomial.eval (x : Fin 4 → ℝ) P) =
      fun x ↦ ∑ d ∈ P.support, P.coeff d * ∏ m : Fin 4, x m ^ d m := by
    ext x; rw [MvPolynomial.eval_eq']
  rw [heq]
  refine continuous_finsetSum _ fun d _ ↦ continuous_const.mul ?_
  exact continuous_finsetProd _ fun m _ ↦
    (((continuous_apply m).comp (PiLp.continuous_ofLp 2 _)).pow (d m))

private lemma continuous_poly_eval (p : ℝ[X]) : Continuous (fun t : ℝ ↦ p.eval t) := by
  have heq : (fun t : ℝ ↦ p.eval t) = fun t ↦ ∑ c ∈ p.support, p.coeff c * t ^ c := by
    ext t; exact Polynomial.eval_eq_sum
  rw [heq]
  exact continuous_finsetSum _ fun c _ ↦ continuous_const.mul (continuous_pow c)

private lemma continuous_toLp2_vec4 {f0 f1 f2 f3 : ℝ → ℝ}
    (h0 : Continuous f0) (h1 : Continuous f1) (h2 : Continuous f2) (h3 : Continuous f3) :
    Continuous (fun t : ℝ ↦ toLp2 ![f0 t, f1 t, f2 t, f3 t]) :=
  (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun idx ↦ by
    fin_cases idx
    · exact h0
    · exact h1
    · exact h2
    · exact h3

private lemma eval_orthonormalJacobiPoly_zero_val (α : ℕ) (x : ℝ) :
    (Polynomial.orthonormalJacobiPoly (α : ℝ) 0 0).eval x =
      1 / Real.sqrt ((2 : ℝ) ^ (α + 1) / (α + 1)) := by
  have h := eval_orthonormalJacobiPoly_natCast α 0 0 x
  simp only [Nat.cast_zero, mul_zero, zero_add, add_zero, Polynomial.jacobiPoly_zero,
    Polynomial.eval_one, Nat.factorial_zero, one_mul, mul_one] at h
  have hfac : (((α.factorial : ℕ) : ℝ) / ((α.factorial : ℕ) : ℝ)) = 1 :=
    div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero α))
  rw [h, hfac, mul_one]

private lemma coeff_zero_orthonormalJacobiPoly_zero (α : ℕ) :
    (Polynomial.orthonormalJacobiPoly (α : ℝ) 0 0).coeff 0 =
      1 / Real.sqrt ((2 : ℝ) ^ (α + 1) / (α + 1)) := by
  rw [Polynomial.coeff_zero_eq_eval_zero, eval_orthonormalJacobiPoly_zero_val]

private lemma integral_iterated_mul_four (f0 f1 f2 f3 : ℝ → ℝ) :
    (∫ d in (-1 : ℝ)..1, ∫ c in (-1 : ℝ)..1, ∫ b in (-1 : ℝ)..1, ∫ a in (-1 : ℝ)..1,
        f0 a * f1 b * f2 c * f3 d) =
      (∫ a in (-1 : ℝ)..1, f0 a) * (∫ b in (-1 : ℝ)..1, f1 b) *
        (∫ c in (-1 : ℝ)..1, f2 c) * (∫ d in (-1 : ℝ)..1, f3 d) := by
  simp_rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]

private lemma continuous_eq_of_ne_one {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ t : ℝ, t ≠ 1 → f t = g t) : ∀ t : ℝ, f t = g t := fun t ↦ by
  by_cases ht : t = 1
  · subst ht
    have hlim : Filter.Tendsto f (𝓝[≠] 1) (𝓝 (f 1)) := hf.continuousAt.continuousWithinAt
    have hlim' : Filter.Tendsto f (𝓝[≠] 1) (𝓝 (g 1)) :=
      (hg.continuousAt.continuousWithinAt).congr'
        (eventually_nhdsWithin_of_forall fun y hy ↦ (h y hy).symm)
    exact tendsto_nhds_unique hlim hlim'
  · exact h t ht

end Helpers

/-! ### 1. Tesseract Tensor-Product Legendre Basis (`main.tex` lines 424–428) -/

section TesseractBasis

/-- Index set of degrees `0 ≤ i, j, k, q ≤ p` on `refTesseract`. -/
def tesseractIndices (p : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  Finset.range (p + 1) ×ˢ Finset.range (p + 1) ×ˢ Finset.range (p + 1) ×ˢ Finset.range (p + 1)

@[simp, grind =]
theorem mem_tesseractIndices_iff {p : ℕ} {idx : ℕ × ℕ × ℕ × ℕ} :
    idx ∈ tesseractIndices p ↔ idx.1 ≤ p ∧ idx.2.1 ≤ p ∧ idx.2.2.1 ≤ p ∧ idx.2.2.2 ≤ p := by
  simp only [tesseractIndices, Finset.mem_product, Finset.mem_range, Nat.lt_succ_iff]

/-- Exact DOF count `N_dof = (p + 1)^4` on the reference tesseract (`main.tex` line 428). -/
theorem card_tesseractIndices (p : ℕ) : (tesseractIndices p).card = (p + 1) ^ 4 := by
  simp only [tesseractIndices, Finset.card_product, Finset.card_range]
  ring

/-- Polynomial form of the orthonormal tensor-product Legendre basis on `refTesseract`. -/
def tesseractBasisPoly (i j k q : ℕ) : MvPolynomial (Fin 4) ℝ :=
  univariateToMv4 (Polynomial.orthonormalJacobiPoly 0 0 i) 0 *
    univariateToMv4 (Polynomial.orthonormalJacobiPoly 0 0 j) 1 *
    univariateToMv4 (Polynomial.orthonormalJacobiPoly 0 0 k) 2 *
    univariateToMv4 (Polynomial.orthonormalJacobiPoly 0 0 q) 3

/-- Orthonormal Legendre basis function `\psi_{ijkq}` on `refTesseract` (`main.tex` line 425). -/
def tesseractBasis (i j k q : ℕ) (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  (Polynomial.orthonormalJacobiPoly (0 : ℝ) 0 i).eval (x 0) *
    (Polynomial.orthonormalJacobiPoly (0 : ℝ) 0 j).eval (x 1) *
    (Polynomial.orthonormalJacobiPoly (0 : ℝ) 0 k).eval (x 2) *
    (Polynomial.orthonormalJacobiPoly (0 : ℝ) 0 q).eval (x 3)

theorem tesseractBasis_def (i j k q : ℕ) (x : EuclideanSpace ℝ (Fin 4)) :
    tesseractBasis i j k q x =
      (Polynomial.orthonormalJacobiPoly (0 : ℝ) 0 i).eval (x 0) *
        (Polynomial.orthonormalJacobiPoly (0 : ℝ) 0 j).eval (x 1) *
        (Polynomial.orthonormalJacobiPoly (0 : ℝ) 0 k).eval (x 2) *
        (Polynomial.orthonormalJacobiPoly (0 : ℝ) 0 q).eval (x 3) := rfl

@[simp, grind =]
theorem eval_tesseractBasisPoly (i j k q : ℕ) (x : EuclideanSpace ℝ (Fin 4)) :
    MvPolynomial.eval (x : Fin 4 → ℝ) (tesseractBasisPoly i j k q) = tesseractBasis i j k q x := by
  simp only [tesseractBasisPoly, tesseractBasis, MvPolynomial.eval_mul, eval_univariateToMv4]

/-- Total-degree bound `(tesseractBasisPoly i j k q).totalDegree ≤ i + j + k + q`. -/
theorem totalDegree_tesseractBasisPoly_le (i j k q : ℕ) :
    (tesseractBasisPoly i j k q).totalDegree ≤ i + j + k + q := by
  refine totalDegree_four_mul_le ?_ ?_ ?_ ?_ <;>
    exact (totalDegree_univariateToMv4_le _ _).trans
      (by simpa using (natDegree_orthonormalJacobiPoly_natCast 0 0 _).le)

/-- `Papers.«arxiv-2012.08701».tesseractBasis` is continuous on `EuclideanSpace ℝ (Fin 4)`. -/
theorem continuous_tesseractBasis (i j k q : ℕ) : Continuous (tesseractBasis i j k q) := by
  have heq : tesseractBasis i j k q =
      fun x : EuclideanSpace ℝ (Fin 4) ↦
        MvPolynomial.eval (x : Fin 4 → ℝ) (tesseractBasisPoly i j k q) :=
    funext fun x ↦ (eval_tesseractBasisPoly i j k q x).symm
  rw [heq]
  exact continuous_mvPoly_eval_fin4 (tesseractBasisPoly i j k q)

/-- Constant mode `\psi_{0000} = 1 / 4` on `refTesseract`. -/
theorem tesseractBasis_zero (x : EuclideanSpace ℝ (Fin 4)) :
    tesseractBasis 0 0 0 0 x = 1 / 4 := by
  have h0 : ∀ t : ℝ, (Polynomial.orthonormalJacobiPoly (0 : ℝ) 0 0).eval t = 1 / Real.sqrt 2 := by
    intro t
    have h := eval_orthonormalJacobiPoly_zero_val 0 t
    simp only [Nat.cast_zero, zero_add, pow_one, div_one] at h
    exact h
  rw [tesseractBasis_def, h0, h0, h0, h0]
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hsne : Real.sqrt 2 ≠ 0 := by positivity
  field_simp [hsne]
  nlinarith [hs2]

/-- **Tesseract PKDO `L²`-orthonormality** (`main.tex` lines 389, 425):
`∫_{refTesseract} ψ_{ijkq} ψ_{rstv} = δ_{ir} δ_{js} δ_{kt} δ_{qv}`. -/
theorem tesseractBasis_orthonormal (i j k q r s t v : ℕ) :
    ∫ x in refTesseract, tesseractBasis i j k q x * tesseractBasis r s t v x =
      if i = r ∧ j = s ∧ k = t ∧ q = v then 1 else 0 := by
  have hcont : Continuous fun x : EuclideanSpace ℝ (Fin 4) ↦
      tesseractBasis i j k q x * tesseractBasis r s t v x :=
    (continuous_tesseractBasis i j k q).mul (continuous_tesseractBasis r s t v)
  rw [setIntegral_refTesseract_eq_iterated
    (hcont.continuousOn.integrableOn_compact isCompact_refTesseract)]
  have hfac : ∀ x₁ x₂ x₃ x₄ : ℝ,
      tesseractBasis i j k q (toLp2 ![x₁, x₂, x₃, x₄]) *
        tesseractBasis r s t v (toLp2 ![x₁, x₂, x₃, x₄]) =
      ((Polynomial.orthonormalJacobiPoly 0 0 i).eval x₁ *
        (Polynomial.orthonormalJacobiPoly 0 0 r).eval x₁) *
      ((Polynomial.orthonormalJacobiPoly 0 0 j).eval x₂ *
        (Polynomial.orthonormalJacobiPoly 0 0 s).eval x₂) *
      ((Polynomial.orthonormalJacobiPoly 0 0 k).eval x₃ *
        (Polynomial.orthonormalJacobiPoly 0 0 t).eval x₃) *
      ((Polynomial.orthonormalJacobiPoly 0 0 q).eval x₄ *
        (Polynomial.orthonormalJacobiPoly 0 0 v).eval x₄) := fun x₁ x₂ x₃ x₄ ↦ by
    simp only [tesseractBasis_def, toLp2_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    ring
  simp_rw [hfac, integral_iterated_mul_four]
  have h1 : ∫ a in (-1 : ℝ)..1,
      (Polynomial.orthonormalJacobiPoly 0 0 i).eval a *
        (Polynomial.orthonormalJacobiPoly 0 0 r).eval a = if i = r then 1 else 0 := by
    simpa using orthonormalJacobiPoly_natCast_integral_mul 0 0 i r
  have h2 : ∫ b in (-1 : ℝ)..1,
      (Polynomial.orthonormalJacobiPoly 0 0 j).eval b *
        (Polynomial.orthonormalJacobiPoly 0 0 s).eval b = if j = s then 1 else 0 := by
    simpa using orthonormalJacobiPoly_natCast_integral_mul 0 0 j s
  have h3 : ∫ c in (-1 : ℝ)..1,
      (Polynomial.orthonormalJacobiPoly 0 0 k).eval c *
        (Polynomial.orthonormalJacobiPoly 0 0 t).eval c = if k = t then 1 else 0 := by
    simpa using orthonormalJacobiPoly_natCast_integral_mul 0 0 k t
  have h4 : ∫ d in (-1 : ℝ)..1,
      (Polynomial.orthonormalJacobiPoly 0 0 q).eval d *
        (Polynomial.orthonormalJacobiPoly 0 0 v).eval d = if q = v then 1 else 0 := by
    simpa using orthonormalJacobiPoly_natCast_integral_mul 0 0 q v
  rw [h1, h2, h3, h4]
  by_cases hi : i = r <;> by_cases hj : j = s <;> by_cases hk : k = t <;> by_cases hq : q = v <;>
    simp [hi, hj, hk, hq]

end TesseractBasis

/-! ### 2. Tetrahedral Prism PKDO Basis (`main.tex` lines 479–482) -/

section TetPrismBasis

/-- Index set `0 ≤ i + j + k ≤ p`, `0 ≤ q ≤ p` on `refTetPrism`. -/
def tetPrismIndices (p : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (Finset.range (p + 1) ×ˢ Finset.range (p + 1) ×ˢ Finset.range (p + 1) ×ˢ
    Finset.range (p + 1)).filter fun x ↦ x.1 + x.2.1 + x.2.2.1 ≤ p

@[simp, grind =]
theorem mem_tetPrismIndices_iff {p : ℕ} {idx : ℕ × ℕ × ℕ × ℕ} :
    idx ∈ tetPrismIndices p ↔ idx.1 + idx.2.1 + idx.2.2.1 ≤ p ∧ idx.2.2.2 ≤ p := by
  simp only [tetPrismIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    Nat.lt_succ_iff]
  constructor
  · rintro ⟨⟨_, _, _, hq⟩, hsum⟩; exact ⟨hsum, hq⟩
  · rintro ⟨hsum, hq⟩; exact ⟨⟨by omega, by omega, by omega, hq⟩, hsum⟩

/-- Exact DOF count `N_dof = (p + 1)^2 * (p + 2) * (p + 3) / 6` on `refTetPrism`
(`main.tex` line 482). -/
theorem card_tetPrismIndices (p : ℕ) :
    (tetPrismIndices p).card = (p + 1) ^ 2 * (p + 2) * (p + 3) / 6 := by
  have heq : (tetPrismIndices p).card =
      (MvPolynomial.principalLatticeFinset 3 p ×ˢ Finset.range (p + 1)).card := by
    refine Finset.card_bij
      (fun x _ ↦ (![x.1, x.2.1, x.2.2.1], x.2.2.2))
      (fun x hx ↦ ?_) (fun x _ y _ h ↦ ?_) (fun z hz ↦ ?_)
    · rw [mem_tetPrismIndices_iff] at hx
      rw [Finset.mem_product, Finset.mem_range, Nat.lt_succ_iff,
        MvPolynomial.mem_principalLatticeFinset_iff, Fin.sum_univ_three]
      exact ⟨hx.1, hx.2⟩
    · have h1 := congrArg (fun p : (Fin 3 → ℕ) × ℕ ↦ p.1 0) h
      have h2 := congrArg (fun p : (Fin 3 → ℕ) × ℕ ↦ p.1 1) h
      have h3 := congrArg (fun p : (Fin 3 → ℕ) × ℕ ↦ p.1 2) h
      have h4 := congrArg Prod.snd h
      rcases x with ⟨x1, x2, x3, x4⟩; rcases y with ⟨y1, y2, y3, y4⟩
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1 h2 h3 h4
      subst h1 h2 h3 h4; rfl
    · rw [Finset.mem_product, Finset.mem_range, Nat.lt_succ_iff,
        MvPolynomial.mem_principalLatticeFinset_iff, Fin.sum_univ_three] at hz
      refine ⟨(z.1 0, z.1 1, z.1 2, z.2), mem_tetPrismIndices_iff.mpr hz, ?_⟩
      ext1 <;> [ext i; rfl]
      fin_cases i <;> rfl
  have hlat := MvPolynomial.card_principalLatticeFinset 3 p
  have hchoose : (p + 3).choose 3 * 6 = (p + 3) * (p + 2) * (p + 1) := by
    have h := Nat.descFactorial_eq_factorial_mul_choose (p + 3) 3
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, mul_one, Nat.factorial] at h
    have hsub : (p + 3 - 2) * ((p + 3 - 1) * (p + 3 - 0)) = (p + 1) * ((p + 2) * (p + 3)) := by
      have h1 : p + 3 - 2 = p + 1 := by omega
      have h2 : p + 3 - 1 = p + 2 := by omega
      have h3 : p + 3 - 0 = p + 3 := by omega
      rw [h1, h2, h3]
    rw [hsub] at h
    linarith
  have hsymm : (3 + p).choose p = (p + 3).choose 3 := by
    rw [Nat.add_comm 3 p, ← Nat.choose_symm (by omega : p ≤ p + 3)]
    congr 1; omega
  have hmul : (tetPrismIndices p).card * 6 = (p + 1) ^ 2 * (p + 2) * (p + 3) := by
    rw [heq, Finset.card_product, Finset.card_range, hlat, hsymm]
    linear_combination (p + 1) * hchoose
  omega

/-- Denominator-free polynomial form of the tetrahedral prism PKDO basis via `homogSubst`. -/
def tetPrismBasisPoly (i j k q : ℕ) : MvPolynomial (Fin 4) ℝ :=
  let Ua : MvPolynomial (Fin 4) ℝ :=
    MvPolynomial.C 2 + MvPolynomial.C 2 * MvPolynomial.X 0 +
      MvPolynomial.C 1 * MvPolynomial.X 1 + MvPolynomial.C 1 * MvPolynomial.X 2 +
      MvPolynomial.C 0 * MvPolynomial.X 3
  let Va : MvPolynomial (Fin 4) ℝ :=
    MvPolynomial.C 0 + MvPolynomial.C 0 * MvPolynomial.X 0 +
      MvPolynomial.C (-1) * MvPolynomial.X 1 + MvPolynomial.C (-1) * MvPolynomial.X 2 +
      MvPolynomial.C 0 * MvPolynomial.X 3
  let Ub : MvPolynomial (Fin 4) ℝ :=
    MvPolynomial.C 1 + MvPolynomial.C 0 * MvPolynomial.X 0 +
      MvPolynomial.C 2 * MvPolynomial.X 1 + MvPolynomial.C 1 * MvPolynomial.X 2 +
      MvPolynomial.C 0 * MvPolynomial.X 3
  let Vb : MvPolynomial (Fin 4) ℝ :=
    MvPolynomial.C 1 + MvPolynomial.C 0 * MvPolynomial.X 0 +
      MvPolynomial.C 0 * MvPolynomial.X 1 + MvPolynomial.C (-1) * MvPolynomial.X 2 +
      MvPolynomial.C 0 * MvPolynomial.X 3
  MvPolynomial.C (Real.sqrt 8 * (2 : ℝ) ^ i) *
    (homogSubst (Polynomial.orthonormalJacobiPoly 0 0 i) i Ua Va *
      homogSubst (Polynomial.orthonormalJacobiPoly ((2 * i + 1 : ℕ) : ℝ) 0 j) j Ub Vb *
      univariateToMv4 (Polynomial.orthonormalJacobiPoly ((2 * i + 2 * j + 2 : ℕ) : ℝ) 0 k) 2 *
      univariateToMv4 (Polynomial.orthonormalJacobiPoly 0 0 q) 3)

/-- Orthonormal PKDO basis function `\psi_{ijkq}` on `refTetPrism` (`main.tex` line 479). -/
def tetPrismBasis (i j k q : ℕ) (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  MvPolynomial.eval (x : Fin 4 → ℝ) (tetPrismBasisPoly i j k q)

theorem tetPrismBasis_def (i j k q : ℕ) (x : EuclideanSpace ℝ (Fin 4)) :
    tetPrismBasis i j k q x = MvPolynomial.eval (x : Fin 4 → ℝ) (tetPrismBasisPoly i j k q) := rfl

/-- Total-degree bound `(tetPrismBasisPoly i j k q).totalDegree ≤ i + j + k + q`. -/
theorem totalDegree_tetPrismBasisPoly_le (i j k q : ℕ) :
    (tetPrismBasisPoly i j k q).totalDegree ≤ i + j + k + q := by
  dsimp only [tetPrismBasisPoly]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine totalDegree_four_mul_le ?_ ?_ ?_ ?_
  · exact (totalDegree_homogSubst_le _ i totalDegree_linear_combo totalDegree_linear_combo).trans
      (by simp)
  · exact (totalDegree_homogSubst_le _ j totalDegree_linear_combo totalDegree_linear_combo).trans
      (by simp)
  · exact (totalDegree_univariateToMv4_le _ 2).trans
      (by simpa using (natDegree_orthonormalJacobiPoly_natCast (2 * i + 2 * j + 2) 0 k).le)
  · exact (totalDegree_univariateToMv4_le _ 3).trans
      (by simpa using (natDegree_orthonormalJacobiPoly_natCast 0 0 q).le)

/-- `Papers.«arxiv-2012.08701».tetPrismBasis` is continuous on `EuclideanSpace ℝ (Fin 4)`. -/
theorem continuous_tetPrismBasis (i j k q : ℕ) : Continuous (tetPrismBasis i j k q) :=
  continuous_mvPoly_eval_fin4 (tetPrismBasisPoly i j k q)

/-- Constant mode `\psi_{0000} = √(3 / 8)` on `refTetPrism`. -/
theorem tetPrismBasis_zero (x : EuclideanSpace ℝ (Fin 4)) :
    tetPrismBasis 0 0 0 0 x = Real.sqrt (3 / 8) := by
  rw [tetPrismBasis_def]
  dsimp only [tetPrismBasisPoly]
  simp only [pow_zero, mul_one, mul_zero, zero_add, MvPolynomial.eval_mul, MvPolynomial.eval_C,
    eval_homogSubst_zero, eval_univariateToMv4]
  have hp0 : (Polynomial.orthonormalJacobiPoly (0 : ℝ) 0 0).coeff 0 = 1 / Real.sqrt 2 := by
    have h := coeff_zero_orthonormalJacobiPoly_zero 0
    simp only [Nat.cast_zero, zero_add, pow_one, div_one] at h
    exact h
  have hp1 : (Polynomial.orthonormalJacobiPoly ((1 : ℕ) : ℝ) 0 0).coeff 0 = 1 / Real.sqrt 2 := by
    have h := coeff_zero_orthonormalJacobiPoly_zero 1
    rw [h]; congr 2; norm_num
  have hp2 : ∀ t : ℝ,
      (Polynomial.orthonormalJacobiPoly ((2 : ℕ) : ℝ) 0 0).eval t = 1 / Real.sqrt (8 / 3) := by
    intro t
    rw [eval_orthonormalJacobiPoly_zero_val 2 t]
    congr 2; norm_num
  have hp0_ev : ∀ t : ℝ,
      (Polynomial.orthonormalJacobiPoly (0 : ℝ) 0 0).eval t = 1 / Real.sqrt 2 := by
    intro t
    have h := eval_orthonormalJacobiPoly_zero_val 0 t
    simp only [Nat.cast_zero, zero_add, pow_one, div_one] at h
    exact h
  rw [hp0, hp1, hp2, hp0_ev]
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
    rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have h83 : Real.sqrt (8 / 3 : ℝ) = Real.sqrt 8 / Real.sqrt 3 := Real.sqrt_div (by norm_num) 3
  have h38 : Real.sqrt (3 / 8 : ℝ) = Real.sqrt 3 / Real.sqrt 8 := Real.sqrt_div (by norm_num) 8
  rw [h83, h38, h8]
  have hs2 : Real.sqrt 2 ≠ 0 := by positivity
  have hs3 : Real.sqrt 3 ≠ 0 := by positivity
  field_simp [hs2, hs3]
  nlinarith [h2]

/-- On the open locus `x 1 + x 2 ≠ 0` and `1 - x 2 ≠ 0`, `tetPrismBasis` agrees verbatim with
the collapsed-coordinate Jacobi formula of `main.tex` lines 479–482. -/
theorem tetPrismBasis_eq_formula (i j k q : ℕ) {x : EuclideanSpace ℝ (Fin 4)}
    (hx12 : x 1 + x 2 ≠ 0) (hx2 : 1 - x 2 ≠ 0) :
    let a := -2 * (1 + x 0) / (x 1 + x 2) - 1
    let b := 2 * (1 + x 1) / (1 - x 2) - 1
    let c := x 2
    let d := x 3
    tetPrismBasis i j k q x =
      Real.sqrt 8 *
        (Polynomial.orthonormalJacobiPoly (0 : ℝ) 0 i).eval a *
        (Polynomial.orthonormalJacobiPoly ((2 * i + 1 : ℕ) : ℝ) 0 j).eval b *
        (Polynomial.orthonormalJacobiPoly ((2 * i + 2 * j + 2 : ℕ) : ℝ) 0 k).eval c *
        (Polynomial.orthonormalJacobiPoly (0 : ℝ) 0 q).eval d *
        (1 - b) ^ i * (1 - c) ^ (i + j) := by
  intro a b c d
  rw [tetPrismBasis_def]
  dsimp only [tetPrismBasisPoly]
  have hVa : MvPolynomial.eval (x : Fin 4 → ℝ)
      (MvPolynomial.C 0 + MvPolynomial.C 0 * MvPolynomial.X 0 +
        MvPolynomial.C (-1) * MvPolynomial.X 1 + MvPolynomial.C (-1) * MvPolynomial.X 2 +
        MvPolynomial.C 0 * MvPolynomial.X 3) = -(x 1 + x 2) := by
    simp; ring
  have hVb : MvPolynomial.eval (x : Fin 4 → ℝ)
      (MvPolynomial.C 1 + MvPolynomial.C 0 * MvPolynomial.X 0 +
        MvPolynomial.C 0 * MvPolynomial.X 1 + MvPolynomial.C (-1) * MvPolynomial.X 2 +
        MvPolynomial.C 0 * MvPolynomial.X 3) = 1 - x 2 := by
    simp; ring
  have hUa : MvPolynomial.eval (x : Fin 4 → ℝ)
      (MvPolynomial.C 2 + MvPolynomial.C 2 * MvPolynomial.X 0 +
        MvPolynomial.C 1 * MvPolynomial.X 1 + MvPolynomial.C 1 * MvPolynomial.X 2 +
        MvPolynomial.C 0 * MvPolynomial.X 3) = 2 + 2 * x 0 + x 1 + x 2 := by
    simp
  have hUb : MvPolynomial.eval (x : Fin 4 → ℝ)
      (MvPolynomial.C 1 + MvPolynomial.C 0 * MvPolynomial.X 0 +
        MvPolynomial.C 2 * MvPolynomial.X 1 + MvPolynomial.C 1 * MvPolynomial.X 2 +
        MvPolynomial.C 0 * MvPolynomial.X 3) = 1 + 2 * x 1 + x 2 := by
    simp
  have hVane : -(x 1 + x 2) ≠ 0 := neg_ne_zero.mpr hx12
  simp only [MvPolynomial.eval_mul, MvPolynomial.eval_C, eval_univariateToMv4]
  have hdeg_i : (Polynomial.orthonormalJacobiPoly (0 : ℝ) 0 i).natDegree ≤ i := by
    simpa using (natDegree_orthonormalJacobiPoly_natCast 0 0 i).le
  have hdeg_j : (Polynomial.orthonormalJacobiPoly ((2 * i + 1 : ℕ) : ℝ) 0 j).natDegree ≤ j := by
    simpa using (natDegree_orthonormalJacobiPoly_natCast (2 * i + 1) 0 j).le
  rw [eval_homogSubst _ hdeg_i _ _ (hVa.symm ▸ hVane),
    eval_homogSubst _ hdeg_j _ _ (hVb.symm ▸ hx2),
    hVa, hUa, hVb, hUb]
  have ha_eq : (2 + 2 * x 0 + x 1 + x 2) / -(x 1 + x 2) = a := by
    dsimp [a]; field_simp [hx12]; ring
  have hb_eq : (1 + 2 * x 1 + x 2) / (1 - x 2) = b := by
    dsimp [b]; field_simp [hx2]; ring
  have h1b_eq : 1 - b = -2 * (x 1 + x 2) / (1 - x 2) := by
    dsimp [b]; field_simp [hx2]; ring
  rw [ha_eq, hb_eq, h1b_eq]
  have hpow : (-(x 1 + x 2)) ^ i * (1 - x 2) ^ j * (2 : ℝ) ^ i =
      (-2 * (x 1 + x 2) / (1 - x 2)) ^ i * (1 - x 2) ^ (i + j) := by
    have hx2_pow : (1 - x 2) ^ i ≠ 0 := pow_ne_zero i hx2
    rw [div_pow, pow_add, show -2 * (x 1 + x 2) = 2 * -(x 1 + x 2) by ring, mul_pow]
    field_simp [hx2_pow]
  dsimp only [c, d]
  push_cast
  linear_combination (Real.sqrt 8 *
      (Polynomial.orthonormalJacobiPoly (0 : ℝ) 0 i).eval a *
      (Polynomial.orthonormalJacobiPoly (2 * (i : ℝ) + 1) 0 j).eval b *
      (Polynomial.orthonormalJacobiPoly (2 * (i : ℝ) + 2 * (j : ℝ) + 2) 0 k).eval (x 2) *
      (Polynomial.orthonormalJacobiPoly 0 0 q).eval (x 3)) * hpow

/-- Evaluation of `tetPrismBasis` along `tetPrismCollapsedMap (toLp2 ![a, b, c, d])` for all
`a, b, c, d : ℝ`. -/
theorem tetPrismBasis_collapsed (i j k q : ℕ) (a b c d : ℝ) :
    tetPrismBasis i j k q (tetPrismCollapsedMap (toLp2 ![a, b, c, d])) =
      Real.sqrt 8 *
        (Polynomial.orthonormalJacobiPoly (0 : ℝ) 0 i).eval a *
        (Polynomial.orthonormalJacobiPoly ((2 * i + 1 : ℕ) : ℝ) 0 j).eval b *
        (Polynomial.orthonormalJacobiPoly ((2 * i + 2 * j + 2 : ℕ) : ℝ) 0 k).eval c *
        (Polynomial.orthonormalJacobiPoly (0 : ℝ) 0 q).eval d *
        (1 - b) ^ i * (1 - c) ^ (i + j) := by
  let L : ℝ → ℝ → ℝ := fun b' c' ↦
    tetPrismBasis i j k q (tetPrismCollapsedMap (toLp2 ![a, b', c', d]))
  let R : ℝ → ℝ → ℝ := fun b' c' ↦
    Real.sqrt 8 *
      (Polynomial.orthonormalJacobiPoly (0 : ℝ) 0 i).eval a *
      (Polynomial.orthonormalJacobiPoly ((2 * i + 1 : ℕ) : ℝ) 0 j).eval b' *
      (Polynomial.orthonormalJacobiPoly ((2 * i + 2 * j + 2 : ℕ) : ℝ) 0 k).eval c' *
      (Polynomial.orthonormalJacobiPoly (0 : ℝ) 0 q).eval d *
      (1 - b') ^ i * (1 - c') ^ (i + j)
  have hne : ∀ b' c' : ℝ, b' ≠ 1 → c' ≠ 1 → L b' c' = R b' c' := fun b' c' hb hc ↦ by
    let x := tetPrismCollapsedMap (toLp2 ![a, b', c', d])
    have hb1 : 1 - b' ≠ 0 := sub_ne_zero.mpr hb.symm
    have hc1 : 1 - c' ≠ 0 := sub_ne_zero.mpr hc.symm
    have hx0_val : x 0 = (a + 1) * (1 - b') * (1 - c') / 4 - 1 := by simp [x]
    have hx1_val : x 1 = (b' + 1) * (1 - c') / 2 - 1 := by simp [x]
    have hx2_val : x 2 = c' := by simp [x]
    have hx3_val : x 3 = d := by simp [x]
    have hx12 : x 1 + x 2 ≠ 0 := by
      have h : x 1 + x 2 = -(1 - b') * (1 - c') / 2 := by rw [hx1_val, hx2_val]; ring
      rw [h]; exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hb1) hc1) two_ne_zero
    have hx2 : 1 - x 2 ≠ 0 := by rw [hx2_val]; exact hc1
    have hform : tetPrismBasis i j k q x =
        Real.sqrt 8 *
          (Polynomial.orthonormalJacobiPoly (0 : ℝ) 0 i).eval
            (-2 * (1 + x 0) / (x 1 + x 2) - 1) *
          (Polynomial.orthonormalJacobiPoly ((2 * i + 1 : ℕ) : ℝ) 0 j).eval
            (2 * (1 + x 1) / (1 - x 2) - 1) *
          (Polynomial.orthonormalJacobiPoly ((2 * i + 2 * j + 2 : ℕ) : ℝ) 0 k).eval (x 2) *
          (Polynomial.orthonormalJacobiPoly (0 : ℝ) 0 q).eval (x 3) *
          (1 - (2 * (1 + x 1) / (1 - x 2) - 1)) ^ i * (1 - x 2) ^ (i + j) :=
      tetPrismBasis_eq_formula i j k q hx12 hx2
    have ha : -2 * (1 + x 0) / (x 1 + x 2) - 1 = a := by
      have h0 : 1 + x 0 = (a + 1) * (1 - b') * (1 - c') / 4 := by rw [hx0_val]; ring
      have h12 : x 1 + x 2 = -(1 - b') * (1 - c') / 2 := by rw [hx1_val, hx2_val]; ring
      rw [h0, h12]; field_simp [hb1, hc1]; ring
    have hb_eq : 2 * (1 + x 1) / (1 - x 2) - 1 = b' := by
      rw [hx1_val, hx2_val]; field_simp [hc1]; ring
    rw [ha, hb_eq, hx2_val, hx3_val] at hform
    exact hform
  have hL_cont_b : ∀ c' : ℝ, Continuous fun b' ↦ L b' c' := fun c' ↦
    (continuous_tetPrismBasis i j k q).comp <| continuous_tetPrismCollapsedMap.comp <|
      continuous_toLp2_vec4 continuous_const continuous_id continuous_const continuous_const
  have hR_cont_b : ∀ c' : ℝ, Continuous fun b' ↦ R b' c' := fun c' ↦ by
    dsimp only [R]
    have hpb := continuous_poly_eval (Polynomial.orthonormalJacobiPoly ((2 * i + 1 : ℕ) : ℝ) 0 j)
    fun_prop
  have hne_c : ∀ c' : ℝ, c' ≠ 1 → L b c' = R b c' := fun c' hc' ↦
    continuous_eq_of_ne_one (hL_cont_b c') (hR_cont_b c') (fun b' hb' ↦ hne b' c' hb' hc') b
  have hL_cont_c : Continuous fun c' ↦ L b c' :=
    (continuous_tetPrismBasis i j k q).comp <| continuous_tetPrismCollapsedMap.comp <|
      continuous_toLp2_vec4 continuous_const continuous_const continuous_id continuous_const
  have hR_cont_c : Continuous fun c' ↦ R b c' := by
    dsimp only [R]
    have hpc :=
      continuous_poly_eval (Polynomial.orthonormalJacobiPoly ((2 * i + 2 * j + 2 : ℕ) : ℝ) 0 k)
    fun_prop
  exact continuous_eq_of_ne_one hL_cont_c hR_cont_c hne_c c

/-- **Tetrahedral prism PKDO `L²`-orthonormality** (`main.tex` lines 389, 479):
`∫_{refTetPrism} ψ_{ijkq} ψ_{rstv} = δ_{ir} δ_{js} δ_{kt} δ_{qv}`. -/
theorem tetPrismBasis_orthonormal (i j k q r s t v : ℕ) :
    ∫ x in refTetPrism, tetPrismBasis i j k q x * tetPrismBasis r s t v x =
      if i = r ∧ j = s ∧ k = t ∧ q = v then 1 else 0 := by
  have hcont : Continuous fun x : EuclideanSpace ℝ (Fin 4) ↦
      tetPrismBasis i j k q x * tetPrismBasis r s t v x :=
    (continuous_tetPrismBasis i j k q).mul (continuous_tetPrismBasis r s t v)
  rw [setIntegral_refTetPrism_eq_collapsed hcont.continuousOn]
  have hfac : ∀ a b c d : ℝ,
      ((1 - b) * (1 - c) ^ 2 / 8) *
        (tetPrismBasis i j k q (tetPrismCollapsedMap (toLp2 ![a, b, c, d])) *
          tetPrismBasis r s t v (tetPrismCollapsedMap (toLp2 ![a, b, c, d]))) =
      ((Polynomial.orthonormalJacobiPoly 0 0 i).eval a *
        (Polynomial.orthonormalJacobiPoly 0 0 r).eval a) *
      ((1 - b) ^ (i + r + 1) *
        (Polynomial.orthonormalJacobiPoly ((2 * i + 1 : ℕ) : ℝ) 0 j).eval b *
        (Polynomial.orthonormalJacobiPoly ((2 * r + 1 : ℕ) : ℝ) 0 s).eval b) *
      ((1 - c) ^ (i + j + r + s + 2) *
        (Polynomial.orthonormalJacobiPoly ((2 * i + 2 * j + 2 : ℕ) : ℝ) 0 k).eval c *
        (Polynomial.orthonormalJacobiPoly ((2 * r + 2 * s + 2 : ℕ) : ℝ) 0 t).eval c) *
      ((Polynomial.orthonormalJacobiPoly 0 0 q).eval d *
        (Polynomial.orthonormalJacobiPoly 0 0 v).eval d) := fun a b c d ↦ by
    rw [tetPrismBasis_collapsed, tetPrismBasis_collapsed]
    have h8 : Real.sqrt 8 * Real.sqrt 8 = 8 := Real.mul_self_sqrt (by norm_num)
    have hbpow : (1 - b) * (1 - b) ^ i * (1 - b) ^ r = (1 - b) ^ (i + r + 1) := by
      rw [← pow_succ', ← pow_add]; congr 1; omega
    have hcpow : (1 - c) ^ 2 * (1 - c) ^ (i + j) * (1 - c) ^ (r + s) =
        (1 - c) ^ (i + j + r + s + 2) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    calc ((1 - b) * (1 - c) ^ 2 / 8) * _
        = (Real.sqrt 8 * Real.sqrt 8 / 8) *
            ((1 - b) * (1 - b) ^ i * (1 - b) ^ r) *
            ((1 - c) ^ 2 * (1 - c) ^ (i + j) * (1 - c) ^ (r + s)) *
            ((Polynomial.orthonormalJacobiPoly 0 0 i).eval a *
              (Polynomial.orthonormalJacobiPoly 0 0 r).eval a) *
            ((Polynomial.orthonormalJacobiPoly ((2 * i + 1 : ℕ) : ℝ) 0 j).eval b *
              (Polynomial.orthonormalJacobiPoly ((2 * r + 1 : ℕ) : ℝ) 0 s).eval b) *
            ((Polynomial.orthonormalJacobiPoly ((2 * i + 2 * j + 2 : ℕ) : ℝ) 0 k).eval c *
              (Polynomial.orthonormalJacobiPoly ((2 * r + 2 * s + 2 : ℕ) : ℝ) 0 t).eval c) *
            ((Polynomial.orthonormalJacobiPoly 0 0 q).eval d *
              (Polynomial.orthonormalJacobiPoly 0 0 v).eval d) := by ring
      _ = _ := by rw [h8, div_self (by norm_num), one_mul, hbpow, hcpow]; ring
  simp_rw [hfac, integral_iterated_mul_four]
  have ha : ∫ a in (-1 : ℝ)..1,
      (Polynomial.orthonormalJacobiPoly 0 0 i).eval a *
        (Polynomial.orthonormalJacobiPoly 0 0 r).eval a = if i = r then 1 else 0 := by
    simpa using orthonormalJacobiPoly_natCast_integral_mul 0 0 i r
  have hd : ∫ d in (-1 : ℝ)..1,
      (Polynomial.orthonormalJacobiPoly 0 0 q).eval d *
        (Polynomial.orthonormalJacobiPoly 0 0 v).eval d = if q = v then 1 else 0 := by
    simpa using orthonormalJacobiPoly_natCast_integral_mul 0 0 q v
  rw [ha, hd]
  by_cases hir : i = r
  · subst hir
    have hb : ∫ b in (-1 : ℝ)..1, (1 - b) ^ (i + i + 1) *
        (Polynomial.orthonormalJacobiPoly ((2 * i + 1 : ℕ) : ℝ) 0 j).eval b *
        (Polynomial.orthonormalJacobiPoly ((2 * i + 1 : ℕ) : ℝ) 0 s).eval b =
        if j = s then 1 else 0 := by
      have h := orthonormalJacobiPoly_natCast_integral_mul (2 * i + 1) 0 j s
      simpa [pow_zero, mul_one, show 2 * i + 1 = i + i + 1 by omega] using h
    rw [hb]
    by_cases hjs : j = s
    · subst hjs
      have hc : ∫ c in (-1 : ℝ)..1, (1 - c) ^ (i + j + i + j + 2) *
          (Polynomial.orthonormalJacobiPoly ((2 * i + 2 * j + 2 : ℕ) : ℝ) 0 k).eval c *
          (Polynomial.orthonormalJacobiPoly ((2 * i + 2 * j + 2 : ℕ) : ℝ) 0 t).eval c =
          if k = t then 1 else 0 := by
        have h := orthonormalJacobiPoly_natCast_integral_mul (2 * i + 2 * j + 2) 0 k t
        simpa [pow_zero, mul_one, show 2 * i + 2 * j + 2 = i + j + i + j + 2 by omega] using h
      rw [hc]
      by_cases hkt : k = t <;> by_cases hqv : q = v <;> simp [hkt, hqv]
    · simp [hjs]
  · simp [hir]

end TetPrismBasis

/-! ### 3. Pentatope PKDO Basis & Section 3.5 Prefactor Erratum (`main.tex` lines 549–553) -/

section PentatopeBasis

/-- Index set `0 ≤ i + j + k + q ≤ p` on `refPentatope`. -/
def pentatopeIndices (p : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (Finset.range (p + 1) ×ˢ Finset.range (p + 1) ×ˢ Finset.range (p + 1) ×ˢ
    Finset.range (p + 1)).filter fun x ↦ x.1 + x.2.1 + x.2.2.1 + x.2.2.2 ≤ p

@[simp, grind =]
theorem mem_pentatopeIndices_iff {p : ℕ} {idx : ℕ × ℕ × ℕ × ℕ} :
    idx ∈ pentatopeIndices p ↔ idx.1 + idx.2.1 + idx.2.2.1 + idx.2.2.2 ≤ p := by
  simp only [pentatopeIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    Nat.lt_succ_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨by omega, by omega, by omega, by omega⟩, h⟩⟩

/-- Exact DOF count `N_dof = (p + 1) * (p + 2) * (p + 3) * (p + 4) / 24` on `refPentatope`
(`main.tex` line 553). -/
theorem card_pentatopeIndices (p : ℕ) :
    (pentatopeIndices p).card = (p + 1) * (p + 2) * (p + 3) * (p + 4) / 24 := by
  have heq : (pentatopeIndices p).card = (MvPolynomial.principalLatticeFinset 4 p).card := by
    refine Finset.card_bij
      (fun x _ ↦ ![x.1, x.2.1, x.2.2.1, x.2.2.2])
      (fun x hx ↦ ?_) (fun x _ y _ h ↦ ?_) (fun z hz ↦ ?_)
    · rw [mem_pentatopeIndices_iff] at hx
      rw [MvPolynomial.mem_principalLatticeFinset_iff, Fin.sum_univ_four]
      exact hx
    · have h1 := congrFun h 0; have h2 := congrFun h 1
      have h3 := congrFun h 2; have h4 := congrFun h 3
      rcases x with ⟨x1, x2, x3, x4⟩; rcases y with ⟨y1, y2, y3, y4⟩
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1 h2 h3 h4
      subst h1 h2 h3 h4; rfl
    · rw [MvPolynomial.mem_principalLatticeFinset_iff, Fin.sum_univ_four] at hz
      refine ⟨(z 0, z 1, z 2, z 3), mem_pentatopeIndices_iff.mpr hz, ?_⟩
      ext i; fin_cases i <;> rfl
  have hlat := MvPolynomial.card_principalLatticeFinset 4 p
  have hchoose : (p + 4).choose 4 * 24 = (p + 4) * (p + 3) * (p + 2) * (p + 1) := by
    have h := Nat.descFactorial_eq_factorial_mul_choose (p + 4) 4
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, mul_one, Nat.factorial] at h
    have hsub : (p + 4 - 3) * ((p + 4 - 2) * ((p + 4 - 1) * (p + 4 - 0))) =
        (p + 1) * ((p + 2) * ((p + 3) * (p + 4))) := by
      have h1 : p + 4 - 3 = p + 1 := by omega
      have h2 : p + 4 - 2 = p + 2 := by omega
      have h3 : p + 4 - 1 = p + 3 := by omega
      have h4 : p + 4 - 0 = p + 4 := by omega
      rw [h1, h2, h3, h4]
    rw [hsub] at h
    linarith
  have hsymm : (4 + p).choose p = (p + 4).choose 4 := by
    rw [Nat.add_comm 4 p, ← Nat.choose_symm (by omega : p ≤ p + 4)]
    congr 1; omega
  have hmul : (pentatopeIndices p).card * 24 = (p + 1) * (p + 2) * (p + 3) * (p + 4) := by
    rw [heq, hlat, hsymm]
    linarith
  omega

/-- Denominator-free polynomial form of the **corrected** pentatope PKDO basis (with prefactor
`8 = √64`, replacing the factor `4` in `main.tex` line 549). -/
def pentatopeBasisPoly (i j k q : ℕ) : MvPolynomial (Fin 4) ℝ :=
  let Ua : MvPolynomial (Fin 4) ℝ :=
    MvPolynomial.C 3 + MvPolynomial.C 2 * MvPolynomial.X 0 +
      MvPolynomial.C 1 * MvPolynomial.X 1 + MvPolynomial.C 1 * MvPolynomial.X 2 +
      MvPolynomial.C 1 * MvPolynomial.X 3
  let Va : MvPolynomial (Fin 4) ℝ :=
    MvPolynomial.C (-1) + MvPolynomial.C 0 * MvPolynomial.X 0 +
      MvPolynomial.C (-1) * MvPolynomial.X 1 + MvPolynomial.C (-1) * MvPolynomial.X 2 +
      MvPolynomial.C (-1) * MvPolynomial.X 3
  let Ub : MvPolynomial (Fin 4) ℝ :=
    MvPolynomial.C 2 + MvPolynomial.C 0 * MvPolynomial.X 0 +
      MvPolynomial.C 2 * MvPolynomial.X 1 + MvPolynomial.C 1 * MvPolynomial.X 2 +
      MvPolynomial.C 1 * MvPolynomial.X 3
  let Vb : MvPolynomial (Fin 4) ℝ :=
    MvPolynomial.C 0 + MvPolynomial.C 0 * MvPolynomial.X 0 +
      MvPolynomial.C 0 * MvPolynomial.X 1 + MvPolynomial.C (-1) * MvPolynomial.X 2 +
      MvPolynomial.C (-1) * MvPolynomial.X 3
  let Uc : MvPolynomial (Fin 4) ℝ :=
    MvPolynomial.C 1 + MvPolynomial.C 0 * MvPolynomial.X 0 +
      MvPolynomial.C 0 * MvPolynomial.X 1 + MvPolynomial.C 2 * MvPolynomial.X 2 +
      MvPolynomial.C 1 * MvPolynomial.X 3
  let Vc : MvPolynomial (Fin 4) ℝ :=
    MvPolynomial.C 1 + MvPolynomial.C 0 * MvPolynomial.X 0 +
      MvPolynomial.C 0 * MvPolynomial.X 1 + MvPolynomial.C 0 * MvPolynomial.X 2 +
      MvPolynomial.C (-1) * MvPolynomial.X 3
  MvPolynomial.C ((8 : ℝ) * (2 : ℝ) ^ (2 * i + j)) *
    (homogSubst (Polynomial.orthonormalJacobiPoly 0 0 i) i Ua Va *
      homogSubst (Polynomial.orthonormalJacobiPoly ((2 * i + 1 : ℕ) : ℝ) 0 j) j Ub Vb *
      homogSubst (Polynomial.orthonormalJacobiPoly ((2 * i + 2 * j + 2 : ℕ) : ℝ) 0 k) k Uc Vc *
      univariateToMv4
        (Polynomial.orthonormalJacobiPoly ((2 * i + 2 * j + 2 * k + 3 : ℕ) : ℝ) 0 q) 3)

/-- Orthonormal PKDO basis function `\psi_{ijkq}` on `refPentatope` (with corrected normalizing
prefactor `8 = √64`). -/
def pentatopeBasis (i j k q : ℕ) (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  MvPolynomial.eval (x : Fin 4 → ℝ) (pentatopeBasisPoly i j k q)

/-- Verbatim `main.tex` line 549 formula with prefactor `4` instead of `8`, preserved for the
Section 3.5 erratum counterexample. -/
def pentatopeBasisPaperErratum (i j k q : ℕ) (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  (1 / 2 : ℝ) * pentatopeBasis i j k q x

theorem pentatopeBasis_def (i j k q : ℕ) (x : EuclideanSpace ℝ (Fin 4)) :
    pentatopeBasis i j k q x =
      MvPolynomial.eval (x : Fin 4 → ℝ) (pentatopeBasisPoly i j k q) := rfl

theorem pentatopeBasisPaperErratum_def (i j k q : ℕ) (x : EuclideanSpace ℝ (Fin 4)) :
    pentatopeBasisPaperErratum i j k q x = (1 / 2 : ℝ) * pentatopeBasis i j k q x := rfl

/-- Total-degree bound `(pentatopeBasisPoly i j k q).totalDegree ≤ i + j + k + q`. -/
theorem totalDegree_pentatopeBasisPoly_le (i j k q : ℕ) :
    (pentatopeBasisPoly i j k q).totalDegree ≤ i + j + k + q := by
  dsimp only [pentatopeBasisPoly]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine totalDegree_four_mul_le ?_ ?_ ?_ ?_
  · exact (totalDegree_homogSubst_le _ i totalDegree_linear_combo totalDegree_linear_combo).trans
      (by simp)
  · exact (totalDegree_homogSubst_le _ j totalDegree_linear_combo totalDegree_linear_combo).trans
      (by simp)
  · exact (totalDegree_homogSubst_le _ k totalDegree_linear_combo totalDegree_linear_combo).trans
      (by simp)
  · exact (totalDegree_univariateToMv4_le _ 3).trans
      (by simpa using (natDegree_orthonormalJacobiPoly_natCast (2 * i + 2 * j + 2 * k + 3) 0 q).le)

/-- `Papers.«arxiv-2012.08701».pentatopeBasis` is continuous on `EuclideanSpace ℝ (Fin 4)`. -/
theorem continuous_pentatopeBasis (i j k q : ℕ) : Continuous (pentatopeBasis i j k q) :=
  continuous_mvPoly_eval_fin4 (pentatopeBasisPoly i j k q)

/-- Constant mode `\psi_{0000} = √(3 / 2)` on `refPentatope`. -/
theorem pentatopeBasis_zero (x : EuclideanSpace ℝ (Fin 4)) :
    pentatopeBasis 0 0 0 0 x = Real.sqrt (3 / 2) := by
  rw [pentatopeBasis_def]
  dsimp only [pentatopeBasisPoly]
  simp only [mul_zero, add_zero, zero_add, pow_zero, mul_one, MvPolynomial.eval_mul,
    MvPolynomial.eval_C, eval_homogSubst_zero, eval_univariateToMv4]
  have hp0 : (Polynomial.orthonormalJacobiPoly (0 : ℝ) 0 0).coeff 0 = 1 / Real.sqrt 2 := by
    have h := coeff_zero_orthonormalJacobiPoly_zero 0
    simp only [Nat.cast_zero, zero_add, pow_one, div_one] at h
    exact h
  have hp1 : (Polynomial.orthonormalJacobiPoly ((1 : ℕ) : ℝ) 0 0).coeff 0 = 1 / Real.sqrt 2 := by
    rw [coeff_zero_orthonormalJacobiPoly_zero 1]; congr 2; norm_num
  have hp2 : (Polynomial.orthonormalJacobiPoly ((2 : ℕ) : ℝ) 0 0).coeff 0 =
      1 / Real.sqrt (8 / 3) := by
    rw [coeff_zero_orthonormalJacobiPoly_zero 2]; congr 2; norm_num
  have hp3 : ∀ t : ℝ,
      (Polynomial.orthonormalJacobiPoly ((3 : ℕ) : ℝ) 0 0).eval t = 1 / 2 := by
    intro t
    have h : ((2 : ℝ) ^ (3 + 1) / ((3 : ℕ) + 1 : ℝ)) = (2 : ℝ) ^ 2 := by norm_num
    rw [eval_orthonormalJacobiPoly_zero_val 3 t, h, Real.sqrt_sq (by norm_num)]
  rw [hp0, hp1, hp2, hp3]
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h83 : Real.sqrt (8 / 3 : ℝ) = 2 * Real.sqrt 2 / Real.sqrt 3 := by
    rw [Real.sqrt_div (by norm_num), show (8 : ℝ) = 2 ^ 2 * 2 by norm_num,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have h32 : Real.sqrt (3 / 2 : ℝ) = Real.sqrt 3 / Real.sqrt 2 := Real.sqrt_div (by norm_num) 2
  rw [h83, h32]
  have hs2 : Real.sqrt 2 ≠ 0 := by positivity
  have hs3 : Real.sqrt 3 ≠ 0 := by positivity
  field_simp [hs2, hs3]
  nlinarith [h2]

/-- On the open locus `x 1 + x 2 + x 3 + 1 ≠ 0`, `x 2 + x 3 ≠ 0`, `1 - x 3 ≠ 0`, `pentatopeBasis`
agrees with the collapsed-coordinate Jacobi formula of `main.tex` lines 549–553 (with factor `8`
instead of `4`). -/
theorem pentatopeBasis_eq_formula (i j k q : ℕ) {x : EuclideanSpace ℝ (Fin 4)}
    (hx123 : x 1 + x 2 + x 3 + 1 ≠ 0) (hx23 : x 2 + x 3 ≠ 0) (hx3 : 1 - x 3 ≠ 0) :
    let a := -2 * (x 0 + 1) / (x 1 + x 2 + x 3 + 1) - 1
    let b := -2 * (1 + x 1) / (x 2 + x 3) - 1
    let c := 2 * (1 + x 2) / (1 - x 3) - 1
    let d := x 3
    pentatopeBasis i j k q x =
      8 *
        (Polynomial.orthonormalJacobiPoly (0 : ℝ) 0 i).eval a *
        (Polynomial.orthonormalJacobiPoly ((2 * i + 1 : ℕ) : ℝ) 0 j).eval b *
        (Polynomial.orthonormalJacobiPoly ((2 * i + 2 * j + 2 : ℕ) : ℝ) 0 k).eval c *
        (Polynomial.orthonormalJacobiPoly ((2 * i + 2 * j + 2 * k + 3 : ℕ) : ℝ) 0 q).eval d *
        (1 - b) ^ i * (1 - c) ^ (i + j) * (1 - d) ^ (i + j + k) := by
  intro a b c d
  rw [pentatopeBasis_def]
  dsimp only [pentatopeBasisPoly]
  have hVa : MvPolynomial.eval (x : Fin 4 → ℝ)
      (MvPolynomial.C (-1) + MvPolynomial.C 0 * MvPolynomial.X 0 +
        MvPolynomial.C (-1) * MvPolynomial.X 1 + MvPolynomial.C (-1) * MvPolynomial.X 2 +
        MvPolynomial.C (-1) * MvPolynomial.X 3) = -(x 1 + x 2 + x 3 + 1) := by
    simp; ring
  have hVb : MvPolynomial.eval (x : Fin 4 → ℝ)
      (MvPolynomial.C 0 + MvPolynomial.C 0 * MvPolynomial.X 0 +
        MvPolynomial.C 0 * MvPolynomial.X 1 + MvPolynomial.C (-1) * MvPolynomial.X 2 +
        MvPolynomial.C (-1) * MvPolynomial.X 3) = -(x 2 + x 3) := by
    simp; ring
  have hVc : MvPolynomial.eval (x : Fin 4 → ℝ)
      (MvPolynomial.C 1 + MvPolynomial.C 0 * MvPolynomial.X 0 +
        MvPolynomial.C 0 * MvPolynomial.X 1 + MvPolynomial.C 0 * MvPolynomial.X 2 +
        MvPolynomial.C (-1) * MvPolynomial.X 3) = 1 - x 3 := by
    simp; ring
  have hUa : MvPolynomial.eval (x : Fin 4 → ℝ)
      (MvPolynomial.C 3 + MvPolynomial.C 2 * MvPolynomial.X 0 +
        MvPolynomial.C 1 * MvPolynomial.X 1 + MvPolynomial.C 1 * MvPolynomial.X 2 +
        MvPolynomial.C 1 * MvPolynomial.X 3) = 2 * x 0 + x 1 + x 2 + x 3 + 3 := by
    simp; ring
  have hUb : MvPolynomial.eval (x : Fin 4 → ℝ)
      (MvPolynomial.C 2 + MvPolynomial.C 0 * MvPolynomial.X 0 +
        MvPolynomial.C 2 * MvPolynomial.X 1 + MvPolynomial.C 1 * MvPolynomial.X 2 +
        MvPolynomial.C 1 * MvPolynomial.X 3) = 2 + 2 * x 1 + x 2 + x 3 := by
    simp
  have hUc : MvPolynomial.eval (x : Fin 4 → ℝ)
      (MvPolynomial.C 1 + MvPolynomial.C 0 * MvPolynomial.X 0 +
        MvPolynomial.C 0 * MvPolynomial.X 1 + MvPolynomial.C 2 * MvPolynomial.X 2 +
        MvPolynomial.C 1 * MvPolynomial.X 3) = 1 + 2 * x 2 + x 3 := by
    simp
  have hVane : -(x 1 + x 2 + x 3 + 1) ≠ 0 := neg_ne_zero.mpr hx123
  have hVbne : -(x 2 + x 3) ≠ 0 := neg_ne_zero.mpr hx23
  simp only [MvPolynomial.eval_mul, MvPolynomial.eval_C, eval_univariateToMv4]
  have hdeg_i : (Polynomial.orthonormalJacobiPoly (0 : ℝ) 0 i).natDegree ≤ i := by
    simpa using (natDegree_orthonormalJacobiPoly_natCast 0 0 i).le
  have hdeg_j : (Polynomial.orthonormalJacobiPoly ((2 * i + 1 : ℕ) : ℝ) 0 j).natDegree ≤ j := by
    simpa using (natDegree_orthonormalJacobiPoly_natCast (2 * i + 1) 0 j).le
  have hdeg_k :
      (Polynomial.orthonormalJacobiPoly ((2 * i + 2 * j + 2 : ℕ) : ℝ) 0 k).natDegree ≤ k := by
    simpa using (natDegree_orthonormalJacobiPoly_natCast (2 * i + 2 * j + 2) 0 k).le
  rw [eval_homogSubst _ hdeg_i _ _ (hVa.symm ▸ hVane),
    eval_homogSubst _ hdeg_j _ _ (hVb.symm ▸ hVbne),
    eval_homogSubst _ hdeg_k _ _ (hVc.symm ▸ hx3),
    hVa, hUa, hVb, hUb, hVc, hUc]
  have ha_eq : (2 * x 0 + x 1 + x 2 + x 3 + 3) / -(x 1 + x 2 + x 3 + 1) = a := by
    dsimp [a]; field_simp [hx123]; ring
  have hb_eq : (2 + 2 * x 1 + x 2 + x 3) / -(x 2 + x 3) = b := by
    dsimp [b]; field_simp [hx23]; ring
  have hc_eq : (1 + 2 * x 2 + x 3) / (1 - x 3) = c := by
    dsimp [c]; field_simp [hx3]; ring
  have h1b_eq : 1 - b = 2 * -(x 1 + x 2 + x 3 + 1) / -(x 2 + x 3) := by
    dsimp [b]; field_simp [hx23]; ring
  have h1c_eq : 1 - c = 2 * -(x 2 + x 3) / (1 - x 3) := by
    dsimp [c]; field_simp [hx3]; ring
  rw [ha_eq, hb_eq, hc_eq, h1b_eq, h1c_eq]
  have hpow : (-(x 1 + x 2 + x 3 + 1)) ^ i * (-(x 2 + x 3)) ^ j * (1 - x 3) ^ k *
      (2 : ℝ) ^ (2 * i + j) =
      (2 * -(x 1 + x 2 + x 3 + 1) / -(x 2 + x 3)) ^ i *
      (2 * -(x 2 + x 3) / (1 - x 3)) ^ (i + j) * (1 - x 3) ^ (i + j + k) := by
    rw [div_pow, div_pow, mul_pow, mul_pow, pow_add (2 : ℝ), pow_add (-(x 2 + x 3)),
      pow_add (1 - x 3) (i + j) k, pow_add (1 - x 3) i j]
    have hx23_pow : (-(x 2 + x 3)) ^ i ≠ 0 := pow_ne_zero i hVbne
    have hx3_pow1 : (1 - x 3) ^ i ≠ 0 := pow_ne_zero i hx3
    have hx3_pow2 : (1 - x 3) ^ j ≠ 0 := pow_ne_zero j hx3
    field_simp [hx23_pow, hx3_pow1, hx3_pow2]
    ring
  dsimp only [d]
  push_cast
  linear_combination (8 *
      (Polynomial.orthonormalJacobiPoly (0 : ℝ) 0 i).eval a *
      (Polynomial.orthonormalJacobiPoly (2 * (i : ℝ) + 1) 0 j).eval b *
      (Polynomial.orthonormalJacobiPoly (2 * (i : ℝ) + 2 * (j : ℝ) + 2) 0 k).eval c *
      (Polynomial.orthonormalJacobiPoly (2 * (i : ℝ) + 2 * (j : ℝ) + 2 * (k : ℝ) + 3) 0 q).eval
        (x 3)) * hpow

/-- Evaluation of `pentatopeBasis` along `pentatopeCollapsedMap (toLp2 ![a, b, c, d])` for all
`a, b, c, d : ℝ`. -/
theorem pentatopeBasis_collapsed (i j k q : ℕ) (a b c d : ℝ) :
    pentatopeBasis i j k q (pentatopeCollapsedMap (toLp2 ![a, b, c, d])) =
      8 *
        (Polynomial.orthonormalJacobiPoly (0 : ℝ) 0 i).eval a *
        (Polynomial.orthonormalJacobiPoly ((2 * i + 1 : ℕ) : ℝ) 0 j).eval b *
        (Polynomial.orthonormalJacobiPoly ((2 * i + 2 * j + 2 : ℕ) : ℝ) 0 k).eval c *
        (Polynomial.orthonormalJacobiPoly ((2 * i + 2 * j + 2 * k + 3 : ℕ) : ℝ) 0 q).eval d *
        (1 - b) ^ i * (1 - c) ^ (i + j) * (1 - d) ^ (i + j + k) := by
  let L : ℝ → ℝ → ℝ → ℝ := fun b' c' d' ↦
    pentatopeBasis i j k q (pentatopeCollapsedMap (toLp2 ![a, b', c', d']))
  let R : ℝ → ℝ → ℝ → ℝ := fun b' c' d' ↦
    8 *
      (Polynomial.orthonormalJacobiPoly (0 : ℝ) 0 i).eval a *
      (Polynomial.orthonormalJacobiPoly ((2 * i + 1 : ℕ) : ℝ) 0 j).eval b' *
      (Polynomial.orthonormalJacobiPoly ((2 * i + 2 * j + 2 : ℕ) : ℝ) 0 k).eval c' *
      (Polynomial.orthonormalJacobiPoly ((2 * i + 2 * j + 2 * k + 3 : ℕ) : ℝ) 0 q).eval d' *
      (1 - b') ^ i * (1 - c') ^ (i + j) * (1 - d') ^ (i + j + k)
  have hne : ∀ b' c' d' : ℝ, b' ≠ 1 → c' ≠ 1 → d' ≠ 1 → L b' c' d' = R b' c' d' :=
    fun b' c' d' hb hc hd ↦ by
    let x := pentatopeCollapsedMap (toLp2 ![a, b', c', d'])
    have hb1 : 1 - b' ≠ 0 := sub_ne_zero.mpr hb.symm
    have hc1 : 1 - c' ≠ 0 := sub_ne_zero.mpr hc.symm
    have hd1 : 1 - d' ≠ 0 := sub_ne_zero.mpr hd.symm
    have hx0_val : x 0 = (a + 1) * (1 - b') * (1 - c') * (1 - d') / 8 - 1 := by simp [x]
    have hx1_val : x 1 = (b' + 1) * (1 - c') * (1 - d') / 4 - 1 := by simp [x]
    have hx2_val : x 2 = (c' + 1) * (1 - d') / 2 - 1 := by simp [x]
    have hx3_val : x 3 = d' := by simp [x]
    have hx123 : x 1 + x 2 + x 3 + 1 ≠ 0 := by
      have h : x 1 + x 2 + x 3 + 1 = -(1 - b') * (1 - c') * (1 - d') / 4 := by
        rw [hx1_val, hx2_val, hx3_val]; ring
      rw [h]
      exact div_ne_zero
        (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hb1) hc1) hd1) (by norm_num)
    have hx23 : x 2 + x 3 ≠ 0 := by
      have h : x 2 + x 3 = -(1 - c') * (1 - d') / 2 := by rw [hx2_val, hx3_val]; ring
      rw [h]; exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hc1) hd1) two_ne_zero
    have hx3 : 1 - x 3 ≠ 0 := by rw [hx3_val]; exact hd1
    have hform : pentatopeBasis i j k q x =
        8 *
          (Polynomial.orthonormalJacobiPoly (0 : ℝ) 0 i).eval
            (-2 * (x 0 + 1) / (x 1 + x 2 + x 3 + 1) - 1) *
          (Polynomial.orthonormalJacobiPoly ((2 * i + 1 : ℕ) : ℝ) 0 j).eval
            (-2 * (1 + x 1) / (x 2 + x 3) - 1) *
          (Polynomial.orthonormalJacobiPoly ((2 * i + 2 * j + 2 : ℕ) : ℝ) 0 k).eval
            (2 * (1 + x 2) / (1 - x 3) - 1) *
          (Polynomial.orthonormalJacobiPoly ((2 * i + 2 * j + 2 * k + 3 : ℕ) : ℝ) 0 q).eval
            (x 3) *
          (1 - (-2 * (1 + x 1) / (x 2 + x 3) - 1)) ^ i *
          (1 - (2 * (1 + x 2) / (1 - x 3) - 1)) ^ (i + j) *
          (1 - x 3) ^ (i + j + k) :=
      pentatopeBasis_eq_formula i j k q hx123 hx23 hx3
    have ha : -2 * (x 0 + 1) / (x 1 + x 2 + x 3 + 1) - 1 = a := by
      have h0 : x 0 + 1 = (a + 1) * (1 - b') * (1 - c') * (1 - d') / 8 := by rw [hx0_val]; ring
      have h123 : x 1 + x 2 + x 3 + 1 = -(1 - b') * (1 - c') * (1 - d') / 4 := by
        rw [hx1_val, hx2_val, hx3_val]; ring
      rw [h0, h123]; field_simp [hb1, hc1, hd1]; ring
    have hb_eq : -2 * (1 + x 1) / (x 2 + x 3) - 1 = b' := by
      have h1 : 1 + x 1 = (b' + 1) * (1 - c') * (1 - d') / 4 := by rw [hx1_val]; ring
      have h23 : x 2 + x 3 = -(1 - c') * (1 - d') / 2 := by rw [hx2_val, hx3_val]; ring
      rw [h1, h23]; field_simp [hc1, hd1]; ring
    have hc_eq : 2 * (1 + x 2) / (1 - x 3) - 1 = c' := by
      rw [hx2_val, hx3_val]; field_simp [hd1]; ring
    rw [ha, hb_eq, hc_eq, hx3_val] at hform
    exact hform
  have hL_cont_b : ∀ c' d' : ℝ, Continuous fun b' ↦ L b' c' d' := fun c' d' ↦
    (continuous_pentatopeBasis i j k q).comp <| continuous_pentatopeCollapsedMap.comp <|
      continuous_toLp2_vec4 continuous_const continuous_id continuous_const continuous_const
  have hR_cont_b : ∀ c' d' : ℝ, Continuous fun b' ↦ R b' c' d' := fun c' d' ↦ by
    dsimp only [R]
    have hpb := continuous_poly_eval (Polynomial.orthonormalJacobiPoly ((2 * i + 1 : ℕ) : ℝ) 0 j)
    fun_prop
  have hne_c : ∀ c' d' : ℝ, c' ≠ 1 → d' ≠ 1 → L b c' d' = R b c' d' := fun c' d' hc' hd' ↦
    continuous_eq_of_ne_one (hL_cont_b c' d') (hR_cont_b c' d')
      (fun b' hb' ↦ hne b' c' d' hb' hc' hd') b
  have hL_cont_c : ∀ d' : ℝ, Continuous fun c' ↦ L b c' d' := fun d' ↦
    (continuous_pentatopeBasis i j k q).comp <| continuous_pentatopeCollapsedMap.comp <|
      continuous_toLp2_vec4 continuous_const continuous_const continuous_id continuous_const
  have hR_cont_c : ∀ d' : ℝ, Continuous fun c' ↦ R b c' d' := fun d' ↦ by
    dsimp only [R]
    have hpc :=
      continuous_poly_eval (Polynomial.orthonormalJacobiPoly ((2 * i + 2 * j + 2 : ℕ) : ℝ) 0 k)
    fun_prop
  have hne_d : ∀ d' : ℝ, d' ≠ 1 → L b c d' = R b c d' := fun d' hd' ↦
    continuous_eq_of_ne_one (hL_cont_c d') (hR_cont_c d') (fun c' hc' ↦ hne_c c' d' hc' hd') c
  have hL_cont_d : Continuous fun d' ↦ L b c d' :=
    (continuous_pentatopeBasis i j k q).comp <| continuous_pentatopeCollapsedMap.comp <|
      continuous_toLp2_vec4 continuous_const continuous_const continuous_const continuous_id
  have hR_cont_d : Continuous fun d' ↦ R b c d' := by
    dsimp only [R]
    have hpd := continuous_poly_eval
      (Polynomial.orthonormalJacobiPoly ((2 * i + 2 * j + 2 * k + 3 : ℕ) : ℝ) 0 q)
    fun_prop
  exact continuous_eq_of_ne_one hL_cont_d hR_cont_d hne_d d

/-- **Pentatope PKDO `L²`-orthonormality** (`main.tex` lines 389, 549 with repaired prefactor
`8 = √64`):
`∫_{refPentatope} ψ_{ijkq} ψ_{rstv} = δ_{ir} δ_{js} δ_{kt} δ_{qv}`. -/
theorem pentatopeBasis_orthonormal (i j k q r s t v : ℕ) :
    ∫ x in refPentatope, pentatopeBasis i j k q x * pentatopeBasis r s t v x =
      if i = r ∧ j = s ∧ k = t ∧ q = v then 1 else 0 := by
  have hcont : Continuous fun x : EuclideanSpace ℝ (Fin 4) ↦
      pentatopeBasis i j k q x * pentatopeBasis r s t v x :=
    (continuous_pentatopeBasis i j k q).mul (continuous_pentatopeBasis r s t v)
  rw [setIntegral_refPentatope_eq_collapsed hcont.continuousOn]
  have hfac : ∀ a b c d : ℝ,
      ((1 - b) * (1 - c) ^ 2 * (1 - d) ^ 3 / 64) *
        (pentatopeBasis i j k q (pentatopeCollapsedMap (toLp2 ![a, b, c, d])) *
          pentatopeBasis r s t v (pentatopeCollapsedMap (toLp2 ![a, b, c, d]))) =
      ((Polynomial.orthonormalJacobiPoly 0 0 i).eval a *
        (Polynomial.orthonormalJacobiPoly 0 0 r).eval a) *
      ((1 - b) ^ (i + r + 1) *
        (Polynomial.orthonormalJacobiPoly ((2 * i + 1 : ℕ) : ℝ) 0 j).eval b *
        (Polynomial.orthonormalJacobiPoly ((2 * r + 1 : ℕ) : ℝ) 0 s).eval b) *
      ((1 - c) ^ (i + j + r + s + 2) *
        (Polynomial.orthonormalJacobiPoly ((2 * i + 2 * j + 2 : ℕ) : ℝ) 0 k).eval c *
        (Polynomial.orthonormalJacobiPoly ((2 * r + 2 * s + 2 : ℕ) : ℝ) 0 t).eval c) *
      ((1 - d) ^ (i + j + k + r + s + t + 3) *
        (Polynomial.orthonormalJacobiPoly ((2 * i + 2 * j + 2 * k + 3 : ℕ) : ℝ) 0 q).eval d *
        (Polynomial.orthonormalJacobiPoly ((2 * r + 2 * s + 2 * t + 3 : ℕ) : ℝ) 0 v).eval d) :=
    fun a b c d ↦ by
    rw [pentatopeBasis_collapsed, pentatopeBasis_collapsed]
    have hbpow : (1 - b) * (1 - b) ^ i * (1 - b) ^ r = (1 - b) ^ (i + r + 1) := by
      rw [← pow_succ', ← pow_add]; congr 1; omega
    have hcpow : (1 - c) ^ 2 * (1 - c) ^ (i + j) * (1 - c) ^ (r + s) =
        (1 - c) ^ (i + j + r + s + 2) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have hdpow : (1 - d) ^ 3 * (1 - d) ^ (i + j + k) * (1 - d) ^ (r + s + t) =
        (1 - d) ^ (i + j + k + r + s + t + 3) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    calc ((1 - b) * (1 - c) ^ 2 * (1 - d) ^ 3 / 64) * _
        = ((1 - b) * (1 - b) ^ i * (1 - b) ^ r) *
            ((1 - c) ^ 2 * (1 - c) ^ (i + j) * (1 - c) ^ (r + s)) *
            ((1 - d) ^ 3 * (1 - d) ^ (i + j + k) * (1 - d) ^ (r + s + t)) *
            ((Polynomial.orthonormalJacobiPoly 0 0 i).eval a *
              (Polynomial.orthonormalJacobiPoly 0 0 r).eval a) *
            ((Polynomial.orthonormalJacobiPoly ((2 * i + 1 : ℕ) : ℝ) 0 j).eval b *
              (Polynomial.orthonormalJacobiPoly ((2 * r + 1 : ℕ) : ℝ) 0 s).eval b) *
            ((Polynomial.orthonormalJacobiPoly ((2 * i + 2 * j + 2 : ℕ) : ℝ) 0 k).eval c *
              (Polynomial.orthonormalJacobiPoly ((2 * r + 2 * s + 2 : ℕ) : ℝ) 0 t).eval c) *
            ((Polynomial.orthonormalJacobiPoly
                ((2 * i + 2 * j + 2 * k + 3 : ℕ) : ℝ) 0 q).eval d *
              (Polynomial.orthonormalJacobiPoly
                ((2 * r + 2 * s + 2 * t + 3 : ℕ) : ℝ) 0 v).eval d) := by ring
      _ = _ := by rw [hbpow, hcpow, hdpow]; ring
  simp_rw [hfac, integral_iterated_mul_four]
  have ha : ∫ a in (-1 : ℝ)..1,
      (Polynomial.orthonormalJacobiPoly 0 0 i).eval a *
        (Polynomial.orthonormalJacobiPoly 0 0 r).eval a = if i = r then 1 else 0 := by
    simpa using orthonormalJacobiPoly_natCast_integral_mul 0 0 i r
  rw [ha]
  by_cases hir : i = r
  · subst hir
    have hb : ∫ b in (-1 : ℝ)..1, (1 - b) ^ (i + i + 1) *
        (Polynomial.orthonormalJacobiPoly ((2 * i + 1 : ℕ) : ℝ) 0 j).eval b *
        (Polynomial.orthonormalJacobiPoly ((2 * i + 1 : ℕ) : ℝ) 0 s).eval b =
        if j = s then 1 else 0 := by
      have h := orthonormalJacobiPoly_natCast_integral_mul (2 * i + 1) 0 j s
      simpa [pow_zero, mul_one, show 2 * i + 1 = i + i + 1 by omega] using h
    rw [hb]
    by_cases hjs : j = s
    · subst hjs
      have hc : ∫ c in (-1 : ℝ)..1, (1 - c) ^ (i + j + i + j + 2) *
          (Polynomial.orthonormalJacobiPoly ((2 * i + 2 * j + 2 : ℕ) : ℝ) 0 k).eval c *
          (Polynomial.orthonormalJacobiPoly ((2 * i + 2 * j + 2 : ℕ) : ℝ) 0 t).eval c =
          if k = t then 1 else 0 := by
        have h := orthonormalJacobiPoly_natCast_integral_mul (2 * i + 2 * j + 2) 0 k t
        simpa [pow_zero, mul_one, show 2 * i + 2 * j + 2 = i + j + i + j + 2 by omega] using h
      rw [hc]
      by_cases hkt : k = t
      · subst hkt
        have hd : ∫ d in (-1 : ℝ)..1, (1 - d) ^ (i + j + k + i + j + k + 3) *
            (Polynomial.orthonormalJacobiPoly ((2 * i + 2 * j + 2 * k + 3 : ℕ) : ℝ) 0 q).eval d *
            (Polynomial.orthonormalJacobiPoly ((2 * i + 2 * j + 2 * k + 3 : ℕ) : ℝ) 0 v).eval d =
            if q = v then 1 else 0 := by
          have h := orthonormalJacobiPoly_natCast_integral_mul (2 * i + 2 * j + 2 * k + 3) 0 q v
          simpa [pow_zero, mul_one,
            show 2 * i + 2 * j + 2 * k + 3 = i + j + k + i + j + k + 3 by omega] using h
        rw [hd]
        by_cases hqv : q = v <;> simp [hqv]
      · simp [hkt]
    · simp [hjs]
  · simp [hir]

/-- **Section 3.5 Erratum Counterexample** (`main.tex:549`):
With the prefactor `4` printed in the source paper, the constant mode `\psi^{\mathrm{err}}_{0000}`
is identically `√(3 / 8)`, so its squared `L²` integral over `refPentatope` (volume `2 / 3`) is
`1 / 4 ≠ 1`, violating the `L²`-orthonormality condition (`main.tex:389`). -/
theorem pentatopeBasisPaperErratum_not_orthonormal :
    ∫ x in refPentatope,
        pentatopeBasisPaperErratum 0 0 0 0 x * pentatopeBasisPaperErratum 0 0 0 0 x = 1 / 4 ∧
      (1 / 4 : ℝ) ≠ 1 := by
  refine ⟨?_, by norm_num⟩
  have hfun : (fun x : EuclideanSpace ℝ (Fin 4) ↦
        pentatopeBasisPaperErratum 0 0 0 0 x * pentatopeBasisPaperErratum 0 0 0 0 x) =
      fun x ↦ (1 / 4 : ℝ) * (pentatopeBasis 0 0 0 0 x * pentatopeBasis 0 0 0 0 x) := by
    ext x; simp [pentatopeBasisPaperErratum_def]; ring
  rw [hfun, integral_const_mul, pentatopeBasis_orthonormal]
  norm_num

end PentatopeBasis

end Papers.arxiv_2012_08701
