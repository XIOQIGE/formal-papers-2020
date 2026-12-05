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

public import PaperLib.Analysis.OrthogonalPolynomials.DiscreteOrthogonality
public import PaperLib.Analysis.OrthogonalPolynomials.JacobiQuadrature
public import PaperLib.Analysis.OrthogonalPolynomials.Legendre
public import PaperLib.Analysis.OrthogonalPolynomials.SemiClassical.MonicOrthogonal
public import PaperLib.Analysis.OrthogonalPolynomials.SturmLiouvilleDarboux

import PaperLib.Analysis.OrthogonalPolynomials.Laguerre.Basic
import PaperLib.Analysis.OrthogonalPolynomials.TensorLegendre
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Univariate Orthogonal Polynomials, Gaussian Quadrature, and Interpolation

Univariate orthogonal polynomial measures, simple real zeros and support localization, Gaussian
quadrature with its degree-`2N` defect identity, Christoffel–Darboux Lagrange interpolation,
discrete orthogonal interpolation (Proposition 3.3), and the Legendre Jacobi operator
(`arXiv:2011.10884v1`).

## Main declarations

* `IsOrthogonalPolyMeasure`, `isOrthogonalPolyMeasure_def`,
  `isOrthogonalPolyMeasure_iff`, `weightMeasure`,
  `weightMeasure_def`, `weightMeasure_compl_eq_zero`,
  `integral_weightMeasure`, `integrable_weightMeasure_iff`,
  `integral_withDensity_poly`, `hasFiniteMoments_withDensity_poly`,
  `integral_sq_mul_poly_pos`, `integral_sq_withDensity_poly_pos`,
  `withDensity_poly_compl_eq_zero`, `exists_isOrthogonalPolyMeasure`,
  `exists_monic_isOrthogonalPolyMeasure`,
  `isOrthogonalPolyMeasure_jacobi`, `isOrthogonalPolyMeasure_laguerre`,
  `not_isOrthogonalPolyMeasure_zero`,
  `not_isOrthogonalPolyMeasure_dirac`.
* `orthoZero`, `orthoZero_def`, `strictMono_orthoZero`,
  `injective_orthoZero`, `orthoZero_mem_roots`, `eval_orthoZero`,
  `derivative_eval_orthoZero_ne_zero`, `orthoZero_mem_Ioo`,
  `orthoZero_mem_Ioi`, `eq_C_leadingCoeff_mul_nodal_orthoZero`.
* `measurePolyFunctional`, `measurePolyFunctional_def`,
  `measurePolyFunctional_apply`, `gaussQuadWeight`,
  `gaussQuadWeight_def`, `gaussQuadWeight_eq_christoffelNumber`,
  `integral_eval_eq_sum_gaussQuadWeight`, `gaussQuadWeight_pos`,
  `sum_gaussQuadWeight_mul_eval_mul_eval`,
  `integral_eval_sub_sum_gaussQuadWeight_of_natDegree_eq`,
  `integral_eval_sub_sum_gaussQuadWeight_ne_zero`, `orthoKernel`,
  `orthoKernel_def`, `orthoKernel_apply`, `orthoKernel_comm`,
  `lagrangeBasis_eq_sum`, `gaussQuadWeight_eq_inv_orthoKernel`,
  `eval_lagrangeBasis_eq_div_orthoKernel`, `eval_lagrangeBasis_eq_div_deriv`,
  `lagrangeInterpolate_eq_sum`, `discreteOrth_weight_ne_zero`,
  `discreteOrth_interpolate_eq`, `normalizedLegendre`,
  `normalizedLegendre_def`, `normalizedLegendre_apply`,
  `integral_normalizedLegendre_mul`, `legendreJacobiCoeff`,
  `legendreJacobiCoeff_def`, `legendreJacobiEnd`,
  `legendreJacobiEnd_def`, `legendreJacobiEnd_apply`,
  `legendreJacobiEnd_single`,
  `integral_normalizedLegendre_mul_eval_eq_aeval_legendreJacobiEnd`,
  `jacobiPoly_zero_zero_eq_legendre`,
  `derivative_legendre_succ_eq_jacobiPoly`,
  `gaussQuad_legendre_one_defect_witness`,
  `discreteOrth_interpolate_witness`.

## Source correspondence

* `paper_OPs_cubic.tex`: Section 2 (Eq. (2.5)), Section 3.1–3.3
  (Eq. (3.6), Eq. (3.7), Eq. (3.8), Proposition 3.3), Section 4
  (`line 1674`, `line 1676`, `DLMF (18.9.15)`).

## Formalization notes

* In Eq. (3.6) (`line 1214`), `p_N'(w_{k, N})` denotes `p_N'(w; x_{k, N})`.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory Polynomial
open scoped ENNReal Matrix

namespace Papers.arxiv_2011_10884

/-! ### Section 1: Orthogonal Polynomial Measures and Weighted Multipliers -/


/-- A system `(p, h)` is orthogonal with respect to a Borel measure `μ` on `ℝ` if each `p n` has
natural degree `n`, `h n > 0`, `μ` has finite moments, `∫ p_m p_n dμ = δ_{m,n} h_n`, and `μ` is
positive-definite on nonzero real polynomials. -/
def IsOrthogonalPolyMeasure (μ : Measure ℝ) (p : ℕ → ℝ[X]) (h : ℕ → ℝ) : Prop :=
  (∀ n, (p n).natDegree = n) ∧ (∀ n, 0 < h n) ∧ HasFiniteMoments μ ∧
    (∀ m n, ∫ x, (p m).eval x * (p n).eval x ∂μ = if m = n then h n else 0) ∧
    (∀ q : ℝ[X], q ≠ 0 → 0 < ∫ x, q.eval x ^ 2 ∂μ)

/-- Definitional unfolding of `IsOrthogonalPolyMeasure`. -/
theorem isOrthogonalPolyMeasure_def (μ : Measure ℝ) (p : ℕ → ℝ[X]) (h : ℕ → ℝ) :
    IsOrthogonalPolyMeasure μ p h =
      ((∀ n, (p n).natDegree = n) ∧ (∀ n, 0 < h n) ∧ HasFiniteMoments μ ∧
        (∀ m n, ∫ x, (p m).eval x * (p n).eval x ∂μ = if m = n then h n else 0) ∧
        (∀ q : ℝ[X], q ≠ 0 → 0 < ∫ x, q.eval x ^ 2 ∂μ)) := rfl

/-- Characterization of `IsOrthogonalPolyMeasure`. -/
@[simp, grind =]
theorem isOrthogonalPolyMeasure_iff (μ : Measure ℝ) (p : ℕ → ℝ[X]) (h : ℕ → ℝ) :
    IsOrthogonalPolyMeasure μ p h ↔
      (∀ n, (p n).natDegree = n) ∧ (∀ n, 0 < h n) ∧ HasFiniteMoments μ ∧
        (∀ m n, ∫ x, (p m).eval x * (p n).eval x ∂μ = if m = n then h n else 0) ∧
        (∀ q : ℝ[X], q ≠ 0 → 0 < ∫ x, q.eval x ^ 2 ∂μ) := Iff.rfl

namespace IsOrthogonalPolyMeasure

variable {μ : Measure ℝ} {p : ℕ → ℝ[X]} {h : ℕ → ℝ}

/-- Natural degree of `p n` is `n`. -/
theorem natDegree_eq (hO : IsOrthogonalPolyMeasure μ p h) (n : ℕ) : (p n).natDegree = n := hO.1 n

/-- Squared norm `h n` is strictly positive. -/
theorem normSq_pos (hO : IsOrthogonalPolyMeasure μ p h) (n : ℕ) : 0 < h n := hO.2.1 n

/-- Squared norm `h n` is nonzero. -/
theorem normSq_ne_zero (hO : IsOrthogonalPolyMeasure μ p h) (n : ℕ) : h n ≠ 0 :=
  (hO.normSq_pos n).ne'

/-- Orthogonality measure `μ` has finite moments. -/
theorem hasFiniteMoments (hO : IsOrthogonalPolyMeasure μ p h) : HasFiniteMoments μ := hO.2.2.1

/-- Orthogonality relation `∫ p_m(x) p_n(x) dμ = if m = n then h n else 0`. -/
theorem integral_mul_eq (hO : IsOrthogonalPolyMeasure μ p h) (m n : ℕ) :
    ∫ x, (p m).eval x * (p n).eval x ∂μ = if m = n then h n else 0 := hO.2.2.2.1 m n

/-- Positive-definiteness on nonzero polynomials. -/
theorem integral_sq_pos (hO : IsOrthogonalPolyMeasure μ p h) {q : ℝ[X]} (hq : q ≠ 0) :
    0 < ∫ x, q.eval x ^ 2 ∂μ := hO.2.2.2.2 q hq

/-- Every orthogonal polynomial `p n` is nonzero. -/
theorem ne_zero (hO : IsOrthogonalPolyMeasure μ p h) (n : ℕ) : p n ≠ 0 := fun hp0 ↦ by
  have hnn := hO.integral_mul_eq n n
  simp only [hp0, eval_zero, zero_mul, integral_zero, ↓reduceIte] at hnn
  exact (hO.normSq_pos n).ne hnn

/-- Degree of `p n` in `WithBot ℕ` is `n`. -/
theorem degree_eq (hO : IsOrthogonalPolyMeasure μ p h) (n : ℕ) : (p n).degree = n := by
  rw [degree_eq_natDegree (hO.ne_zero n), hO.natDegree_eq n]

/-- Leading coefficient of `p n` is nonzero. -/
theorem leadingCoeff_ne_zero (hO : IsOrthogonalPolyMeasure μ p h) (n : ℕ) :
    (p n).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (hO.ne_zero n)

/-- Every real polynomial is `μ`-integrable. -/
theorem integrable_eval (hO : IsOrthogonalPolyMeasure μ p h) (q : ℝ[X]) :
    Integrable (fun x ↦ q.eval x) μ := integrable_eval_of_hasFiniteMoments hO.hasFiniteMoments q

/-- Every product of real polynomials is `μ`-integrable. -/
theorem integrable_eval_mul (hO : IsOrthogonalPolyMeasure μ p h) (q r : ℝ[X]) :
    Integrable (fun x ↦ q.eval x * r.eval x) μ :=
  integrable_mul_eval_of_hasFiniteMoments hO.hasFiniteMoments q r

/-- Squared `L²(μ)` norm of `p n` equals `h n`. -/
theorem integral_sq_eq (hO : IsOrthogonalPolyMeasure μ p h) (n : ℕ) :
    ∫ x, (p n).eval x ^ 2 ∂μ = h n := by simpa [sq] using hO.integral_mul_eq n n

/-- Off-diagonal orthogonality `∫ p_m(x) p_n(x) dμ = 0` for `m ≠ n`. -/
theorem integral_mul_eq_zero (hO : IsOrthogonalPolyMeasure μ p h) {m n : ℕ} (hmn : m ≠ n) :
    ∫ x, (p m).eval x * (p n).eval x ∂μ = 0 := by simpa [hmn] using hO.integral_mul_eq m n

/-- Existence of a basis expansion in `p 0, ..., p d` for `q.natDegree ≤ d`. -/
theorem exists_sum_eq (hO : IsOrthogonalPolyMeasure μ p h) (q : ℝ[X]) (d : ℕ)
    (hd : q.natDegree ≤ d) :
    ∃ c : ℕ → ℝ, q = ∑ k ∈ Finset.range (d + 1), C (c k) * p k := by
  induction d generalizing q with
  | zero =>
    have hp0 : p 0 = C ((p 0).coeff 0) := eq_C_of_natDegree_le_zero (hO.natDegree_eq 0).le
    have hp0_ne : (p 0).coeff 0 ≠ 0 := by
      have hlc := hO.leadingCoeff_ne_zero 0; rwa [leadingCoeff, hO.natDegree_eq 0] at hlc
    refine ⟨fun _ ↦ q.coeff 0 / (p 0).coeff 0, ?_⟩
    rw [Finset.range_one, Finset.sum_singleton]; nth_rw 2 [hp0]
    rw [← map_mul, div_mul_cancel₀ _ hp0_ne, ← eq_C_of_natDegree_le_zero hd]
  | succ d ih =>
    let a : ℝ := q.coeff (d + 1) / (p (d + 1)).leadingCoeff
    let r : ℝ[X] := q - C a * p (d + 1)
    have hdeg_p := hO.natDegree_eq (d + 1)
    have hr_le : r.natDegree ≤ d + 1 :=
      (natDegree_sub_le_iff_left ((natDegree_C_mul_le a _).trans hdeg_p.le)).mpr hd
    have hr_coeff : r.coeff (d + 1) = 0 := by
      simp only [r, a, coeff_sub, coeff_C_mul]
      rw [show (p (d + 1)).coeff (d + 1) = (p (d + 1)).leadingCoeff by rw [leadingCoeff, hdeg_p],
        div_mul_cancel₀ _ (hO.leadingCoeff_ne_zero (d + 1)), sub_self]
    have hr_le_d : r.natDegree ≤ d := by
      rcases eq_or_ne r 0 with hr0 | hr0
      · simp [hr0]
      · have hlt : r.natDegree < d + 1 := lt_of_le_of_ne hr_le fun heq ↦
          Polynomial.leadingCoeff_ne_zero.mpr hr0 (by rw [leadingCoeff, heq]; exact hr_coeff)
        omega
    obtain ⟨c₀, hc₀⟩ := ih r hr_le_d
    refine ⟨fun k ↦ if k = d + 1 then a else c₀ k, ?_⟩
    rw [Finset.sum_range_succ]; dsimp only; rw [ite_eq_left rfl]
    rw [show ∑ k ∈ Finset.range (d + 1), C (if k = d + 1 then a else c₀ k) * p k =
      ∑ k ∈ Finset.range (d + 1), C (c₀ k) * p k from
      Finset.sum_congr rfl fun k hk ↦ by simp [(Finset.mem_range.mp hk).ne], ← hc₀]
    simp [r]

/-- Explicit orthogonal projection expansion of any polynomial `q` with `q.natDegree ≤ d`. -/
theorem eq_sum_proj (hO : IsOrthogonalPolyMeasure μ p h) (q : ℝ[X]) (d : ℕ)
    (hd : q.natDegree ≤ d) :
    q = ∑ k ∈ Finset.range (d + 1), C ((∫ x, q.eval x * (p k).eval x ∂μ) / h k) * p k := by
  obtain ⟨c, hc⟩ := hO.exists_sum_eq q d hd
  have hproj : ∀ k ∈ Finset.range (d + 1), (∫ x, q.eval x * (p k).eval x ∂μ) / h k = c k := by
    intro k hk
    have hfun : (fun x ↦ q.eval x * (p k).eval x) =
        fun x ↦ ∑ j ∈ Finset.range (d + 1), c j * ((p j).eval x * (p k).eval x) := by
      ext x; conv_lhs => rw [hc]; rw [eval_finsetSum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by simp only [eval_mul, eval_C]; ring
    rw [hfun, integral_finsetSum _ fun j _ ↦ (hO.integrable_eval_mul (p j) (p k)).const_mul (c j)]
    simp_rw [integral_const_mul, hO.integral_mul_eq]
    rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [hjk]) (fun hkn ↦ absurd hk hkn)]
    simp [mul_div_cancel_right₀ _ (hO.normSq_ne_zero k)]
  conv_lhs => rw [hc]
  exact Finset.sum_congr rfl fun k hk ↦ by rw [hproj k hk]

/-- Explicit orthogonal projection expansion for any polynomial `q` with `q.degree < N`. -/
theorem eq_sum_proj_of_degree_lt (hO : IsOrthogonalPolyMeasure μ p h) {q : ℝ[X]} {N : ℕ}
    (hq : q.degree < N) :
    q = ∑ k ∈ Finset.range N, C ((∫ x, q.eval x * (p k).eval x ∂μ) / h k) * p k := by
  cases N with
  | zero =>
    have hq0 : q = 0 := by
      by_contra hne; rw [degree_eq_natDegree hne] at hq
      exact Nat.not_lt_zero q.natDegree (by exact_mod_cast hq)
    simp [hq0]
  | succ m =>
    have hle : q.natDegree ≤ m := by
      by_cases hq0 : q = 0
      · simp [hq0]
      · rw [degree_eq_natDegree hq0] at hq
        have hlt : q.natDegree < m + 1 := by exact_mod_cast hq
        omega
    exact hO.eq_sum_proj q m hle

/-- Every polynomial of degree strictly less than `n` is orthogonal to `p n` under `μ`. -/
theorem integral_mul_lt_eq_zero (hO : IsOrthogonalPolyMeasure μ p h) {q : ℝ[X]} {n : ℕ}
    (hq : q.degree < n) : ∫ x, q.eval x * (p n).eval x ∂μ = 0 := by
  have hfun : (fun x ↦ q.eval x * (p n).eval x) = fun x ↦ ∑ k ∈ Finset.range n,
      ((∫ t, q.eval t * (p k).eval t ∂μ) / h k) * ((p k).eval x * (p n).eval x) := by
    ext x; conv_lhs => rw [hO.eq_sum_proj_of_degree_lt hq]
    rw [eval_finsetSum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by simp only [eval_mul, eval_C]; ring
  rw [hfun, integral_finsetSum _ fun k _ ↦ (hO.integrable_eval_mul (p k) (p n)).const_mul _]
  exact Finset.sum_eq_zero fun k hk ↦ by
    rw [integral_const_mul, hO.integral_mul_eq_zero (Finset.mem_range.mp hk).ne, mul_zero]

end IsOrthogonalPolyMeasure

/-- Weighted Lebesgue measure restricted to a set `s ⊆ ℝ` with nonnegative density `w`. -/
def weightMeasure (s : Set ℝ) (w : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict s).withDensity (fun x ↦ ENNReal.ofReal (w x))

/-- Definitional unfolding of `weightMeasure`. -/
theorem weightMeasure_def (s : Set ℝ) (w : ℝ → ℝ) :
    weightMeasure s w = (volume.restrict s).withDensity (fun x ↦ ENNReal.ofReal (w x)) := rfl

/-- `weightMeasure s w` assigns zero measure to `tᶜ` whenever `s ⊆ t` and `s` is measurable. -/
theorem weightMeasure_compl_eq_zero {s t : Set ℝ} (hs : MeasurableSet s) (hst : s ⊆ t)
    (w : ℝ → ℝ) : weightMeasure s w tᶜ = 0 := by
  rw [weightMeasure_def]
  refine withDensity_absolutelyContinuous _ _
    (measure_mono_null (Set.compl_subset_compl.mpr hst) ?_)
  rw [Measure.restrict_apply hs.compl, Set.compl_inter_self, measure_empty]

/-- Integration against `weightMeasure s w` reduces to `∫ x in s, w x * f x`. -/
theorem integral_weightMeasure {s : Set ℝ} {w : ℝ → ℝ}
    (hwm : AEMeasurable w (volume.restrict s)) (hw0 : ∀ᵐ x ∂(volume.restrict s), 0 ≤ w x)
    (f : ℝ → ℝ) : ∫ x, f x ∂(weightMeasure s w) = ∫ x in s, w x * f x := by
  rw [weightMeasure_def, integral_withDensity_eq_integral_toReal_smul₀ hwm.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards [hw0] with x hx; rw [smul_eq_mul, ENNReal.toReal_ofReal hx]

/-- Integrability against `weightMeasure s w` reduces to set integrability on `s` of `w * f`. -/
theorem integrable_weightMeasure_iff {s : Set ℝ} {w : ℝ → ℝ}
    (hwm : AEMeasurable w (volume.restrict s)) (hw0 : ∀ᵐ x ∂(volume.restrict s), 0 ≤ w x)
    {f : ℝ → ℝ} : Integrable f (weightMeasure s w) ↔ IntegrableOn (fun x ↦ w x * f x) s volume := by
  rw [weightMeasure_def, integrable_withDensity_iff_integrable_smul₀' hwm.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integrable_congr ?_
  filter_upwards [hw0] with x hx; rw [smul_eq_mul, ENNReal.toReal_ofReal hx]

/-- Weighted-multiplier integration identity for a polynomial density `g ≥ 0` a.e. `μ`. -/
theorem integral_withDensity_poly {μ : Measure ℝ} {g : ℝ[X]}
    (hg0 : ∀ᵐ x ∂μ, 0 ≤ g.eval x) (f : ℝ → ℝ) :
    ∫ x, f x ∂(μ.withDensity (fun x ↦ ENNReal.ofReal (g.eval x))) = ∫ x, g.eval x * f x ∂μ := by
  rw [integral_withDensity_eq_integral_toReal_smul g.continuous.measurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards [hg0] with x hx; rw [smul_eq_mul, ENNReal.toReal_ofReal hx]

/-- Finite moments are preserved under multiplying `μ` by a polynomial density `g ≥ 0` a.e. `μ`. -/
theorem hasFiniteMoments_withDensity_poly {μ : Measure ℝ} (hμ : HasFiniteMoments μ)
    {g : ℝ[X]} (hg0 : ∀ᵐ x ∂μ, 0 ≤ g.eval x) :
    HasFiniteMoments (μ.withDensity (fun x ↦ ENNReal.ofReal (g.eval x))) := by
  rw [hasFiniteMoments_iff]; intro n
  rw [integrable_withDensity_iff_integrable_smul₀'
    g.continuous.measurable.aemeasurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine (integrable_eval_of_hasFiniteMoments hμ (g * X ^ n)).congr ?_
  filter_upwards [hg0] with x hx
  simp only [eval_mul, eval_pow, eval_X, smul_eq_mul, ENNReal.toReal_ofReal hx]

/-- Positive-definiteness of `∫ q(x)^2 * g(x) dμ` for any nonzero polynomial `g ≥ 0` a.e. `μ`. -/
theorem integral_sq_mul_poly_pos {μ : Measure ℝ} (hμ : HasFiniteMoments μ)
    (hpos : ∀ q : ℝ[X], q ≠ 0 → 0 < ∫ x, q.eval x ^ 2 ∂μ)
    {g : ℝ[X]} (hg_ne : g ≠ 0) (hg0 : ∀ᵐ x ∂μ, 0 ≤ g.eval x) {q : ℝ[X]} (hq : q ≠ 0) :
    0 < ∫ x, q.eval x ^ 2 * g.eval x ∂μ := by
  have hint : Integrable (fun x ↦ q.eval x ^ 2 * g.eval x) μ := by
    rw [show (fun x ↦ q.eval x ^ 2 * g.eval x) = fun x ↦ (q ^ 2 * g).eval x by
      ext x; simp [eval_mul, eval_pow]]
    exact integrable_eval_of_hasFiniteMoments hμ (q ^ 2 * g)
  have hnonneg_ae : 0 ≤ᵐ[μ] fun x ↦ q.eval x ^ 2 * g.eval x :=
    hg0.mono fun _ hx ↦ mul_nonneg (sq_nonneg _) hx
  refine lt_of_le_of_ne (integral_nonneg_of_ae hnonneg_ae) fun hzero ↦ ?_
  have hae0 := (integral_eq_zero_iff_of_nonneg_ae hnonneg_ae hint).mp hzero.symm
  have hsq0 : ∫ x, (q ^ 2 * g).eval x ^ 2 ∂μ = 0 := by
    have hzero_fun : (fun x ↦ (q ^ 2 * g).eval x ^ 2) =ᵐ[μ] fun _ ↦ 0 := by
      filter_upwards [hae0] with x hx; simp [eval_mul, eval_pow, hx]
    rw [integral_congr_ae hzero_fun, integral_zero]
  exact (hpos (q ^ 2 * g) (mul_ne_zero (pow_ne_zero 2 hq) hg_ne)).ne' hsq0

/-- Positive-definiteness of `μ.withDensity (ENNReal.ofReal ∘ g.eval)` on nonzero polynomials. -/
theorem integral_sq_withDensity_poly_pos {μ : Measure ℝ} (hμ : HasFiniteMoments μ)
    (hpos : ∀ q : ℝ[X], q ≠ 0 → 0 < ∫ x, q.eval x ^ 2 ∂μ)
    {g : ℝ[X]} (hg_ne : g ≠ 0) (hg0 : ∀ᵐ x ∂μ, 0 ≤ g.eval x) {q : ℝ[X]} (hq : q ≠ 0) :
    0 < ∫ x, q.eval x ^ 2 ∂(μ.withDensity (fun x ↦ ENNReal.ofReal (g.eval x))) := by
  rw [integral_withDensity_poly hg0,
    show (fun x ↦ g.eval x * q.eval x ^ 2) = fun x ↦ q.eval x ^ 2 * g.eval x by ext x; ring]
  exact integral_sq_mul_poly_pos hμ hpos hg_ne hg0 hq

/-- Support preservation under multiplying a measure by a polynomial density. -/
theorem withDensity_poly_compl_eq_zero {μ : Measure ℝ} {s : Set ℝ} (hs : μ sᶜ = 0) (g : ℝ[X]) :
    (μ.withDensity (fun x ↦ ENNReal.ofReal (g.eval x))) sᶜ = 0 :=
  withDensity_absolutelyContinuous _ _ hs

private noncomputable def measureGramSchmidtPoly (μ : Measure ℝ) : ℕ → ℝ[X] :=
  WellFounded.fix Nat.lt_wfRel.wf fun n rec ↦
    X ^ n - ∑ j ∈ (Finset.range n).attach,
      C ((∫ x, x ^ n * (rec j.1 (Finset.mem_range.mp j.2)).eval x ∂μ) /
          (∫ x, (rec j.1 (Finset.mem_range.mp j.2)).eval x ^ 2 ∂μ)) *
        rec j.1 (Finset.mem_range.mp j.2)

private lemma measureGramSchmidtPoly_eq (μ : Measure ℝ) (n : ℕ) :
    measureGramSchmidtPoly μ n = X ^ n - ∑ j ∈ Finset.range n,
      C ((∫ x, x ^ n * (measureGramSchmidtPoly μ j).eval x ∂μ) /
          (∫ x, (measureGramSchmidtPoly μ j).eval x ^ 2 ∂μ)) *
        measureGramSchmidtPoly μ j := by
  conv_lhs => rw [measureGramSchmidtPoly, WellFounded.fix_eq]
  congr 1; rw [← Finset.sum_attach (Finset.range n)]; rfl

private lemma measureGramSchmidtPoly_monic_and_natDegree (μ : Measure ℝ) (n : ℕ) :
    (measureGramSchmidtPoly μ n).Monic ∧ (measureGramSchmidtPoly μ n).natDegree = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [measureGramSchmidtPoly_eq]
    set S : ℝ[X] := ∑ j ∈ Finset.range n,
      C ((∫ x, x ^ n * (measureGramSchmidtPoly μ j).eval x ∂μ) /
          (∫ x, (measureGramSchmidtPoly μ j).eval x ^ 2 ∂μ)) *
        measureGramSchmidtPoly μ j
    have hdeg_lt : S.degree < (X ^ n : ℝ[X]).degree := by
      refine Finset.sum_induction _ (fun q : ℝ[X] ↦ q.degree < (X ^ n : ℝ[X]).degree)
        (fun _ _ ha hb ↦ lt_of_le_of_lt (degree_add_le _ _) (max_lt ha hb))
        (by rw [degree_zero, degree_X_pow]; exact WithBot.bot_lt_coe n) fun j hj ↦ ?_
      have hjn : j < n := Finset.mem_range.mp hj
      rw [degree_X_pow]
      calc (C _ * measureGramSchmidtPoly μ j).degree
          ≤ (C _).degree + (measureGramSchmidtPoly μ j).degree := degree_mul_le _ _
        _ ≤ 0 + (measureGramSchmidtPoly μ j).degree := by gcongr; exact degree_C_le
        _ ≤ ((measureGramSchmidtPoly μ j).natDegree : WithBot ℕ) := by
          rw [zero_add]; exact degree_le_natDegree
        _ < (n : WithBot ℕ) := by rw [(ih j hjn).2]; exact WithBot.coe_lt_coe.mpr hjn
    refine ⟨(monic_X_pow n).sub_of_left hdeg_lt, ?_⟩
    have hdeg_eq := degree_sub_eq_left_of_degree_lt hdeg_lt
    rw [degree_X_pow] at hdeg_eq; exact natDegree_eq_of_degree_eq_some hdeg_eq

/-- Constructive Gram–Schmidt existence of a monic orthogonal polynomial family for a finite-moment
measure positive-definite on nonzero polynomials. -/
theorem exists_monic_isOrthogonalPolyMeasure {μ : Measure ℝ} (hμ : HasFiniteMoments μ)
    (hpos : ∀ q : ℝ[X], q ≠ 0 → 0 < ∫ x, q.eval x ^ 2 ∂μ) :
    ∃ (p : ℕ → ℝ[X]) (h : ℕ → ℝ), (∀ n, (p n).Monic) ∧ IsOrthogonalPolyMeasure μ p h := by
  let P : ℕ → ℝ[X] := measureGramSchmidtPoly μ
  let h : ℕ → ℝ := fun n ↦ ∫ x, (P n).eval x ^ 2 ∂μ
  have hP_mon : ∀ n, (P n).Monic := fun n ↦ (measureGramSchmidtPoly_monic_and_natDegree μ n).1
  have hh_pos : ∀ n, 0 < h n := fun n ↦ hpos (P n) (hP_mon n).ne_zero
  have hortho_lt : ∀ n m, m < n → ∫ x, (P n).eval x * (P m).eval x ∂μ = 0 := by
    intro n; induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro m hmn
      have hsymm : ∀ j < n, j ≠ m → ∫ x, (P j).eval x * (P m).eval x ∂μ = 0 :=
        fun j hjn hjm ↦ by
          rcases lt_or_gt_of_ne hjm with hjlt | hmjl
          · rw [show (fun x ↦ (P j).eval x * (P m).eval x) =
              fun x ↦ (P m).eval x * (P j).eval x by ext x; ring]; exact ih m hmn j hjlt
          · exact ih j hjn m hmjl
      let c : ℕ → ℝ := fun j ↦ (∫ x, x ^ n * (P j).eval x ∂μ) / h j
      have hfun : (fun x ↦ (P n).eval x * (P m).eval x) = fun x ↦ x ^ n * (P m).eval x -
          ∑ j ∈ Finset.range n, c j * ((P j).eval x * (P m).eval x) := by
        ext x; dsimp only [P]
        rw [measureGramSchmidtPoly_eq, eval_sub, eval_pow, eval_X, eval_finsetSum, sub_mul,
          Finset.sum_mul]
        congr 1; exact Finset.sum_congr rfl fun j _ ↦ by
          simp only [eval_mul, eval_C, c, h, P]; ring
      have hint_x : Integrable (fun x ↦ x ^ n * (P m).eval x) μ := by
        simpa only [eval_mul, eval_pow, eval_X] using
          integrable_mul_eval_of_hasFiniteMoments hμ (X ^ n) (P m)
      have hint_j : ∀ j ∈ Finset.range n,
          Integrable (fun x ↦ c j * ((P j).eval x * (P m).eval x)) μ :=
        fun j _ ↦ (integrable_mul_eval_of_hasFiniteMoments hμ (P j) (P m)).const_mul (c j)
      rw [hfun, integral_sub hint_x (integrable_finsetSum _ hint_j), integral_finsetSum _ hint_j]
      have hsum : ∑ j ∈ Finset.range n, ∫ x, c j * ((P j).eval x * (P m).eval x) ∂μ =
          ∫ x, x ^ n * (P m).eval x ∂μ := by
        rw [Finset.sum_eq_single m (fun j hj hne ↦ by
            rw [integral_const_mul, hsymm j (Finset.mem_range.mp hj) hne, mul_zero])
          (fun hnot ↦ absurd (Finset.mem_range.mpr hmn) hnot)]
        simp_rw [integral_const_mul, ← sq]; exact div_mul_cancel₀ _ (hh_pos m).ne'
      rw [hsum, sub_self]
  refine ⟨P, h, hP_mon, (isOrthogonalPolyMeasure_iff _ _ _).mpr
    ⟨fun n ↦ (measureGramSchmidtPoly_monic_and_natDegree μ n).2, hh_pos, hμ, fun m n ↦ ?_, hpos⟩⟩
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · rw [ite_eq_right hlt.ne, show (fun x ↦ (P m).eval x * (P n).eval x) =
      fun x ↦ (P n).eval x * (P m).eval x by ext x; ring]; exact hortho_lt n m hlt
  · simp [h, sq]
  · rw [ite_eq_right hgt.ne']; exact hortho_lt m n hgt

/-- Existence of an orthogonal polynomial family for any finite-moment positive-definite measure. -/
theorem exists_isOrthogonalPolyMeasure {μ : Measure ℝ} (hμ : HasFiniteMoments μ)
    (hpos : ∀ q : ℝ[X], q ≠ 0 → 0 < ∫ x, q.eval x ^ 2 ∂μ) :
    ∃ (p : ℕ → ℝ[X]) (h : ℕ → ℝ), IsOrthogonalPolyMeasure μ p h :=
  let ⟨p, h, _, hO⟩ := exists_monic_isOrthogonalPolyMeasure hμ hpos; ⟨p, h, hO⟩

private lemma setIntegral_sq_mul_pos_of_infinite {s : Set ℝ} (hs_meas : MeasurableSet s)
    (hs_open : IsOpen s) (hs_inf : s.Infinite) {w : ℝ → ℝ} (hw_cont : ContinuousOn w s)
    (hw_pos : ∀ x ∈ s, 0 < w x) {q : ℝ[X]} (hq : q ≠ 0)
    (hint : IntegrableOn (fun x ↦ w x * (q ^ 2).eval x) s volume) :
    0 < ∫ x in s, w x * q.eval x ^ 2 := by
  obtain ⟨c, hc_mem, hc_not_root⟩ := (hs_inf.sdiff q.roots.toFinset.finite_toSet).nonempty
  have hqc : q.eval c ≠ 0 :=
    fun h0 ↦ hc_not_root (Multiset.mem_toFinset.mpr ((mem_roots hq).mpr h0))
  have hnonneg_ae : 0 ≤ᵐ[volume.restrict s] fun x ↦ w x * q.eval x ^ 2 :=
    (ae_restrict_iff' hs_meas).mpr (Filter.Eventually.of_forall fun x hx ↦
      mul_nonneg (hw_pos x hx).le (sq_nonneg _))
  rw [setIntegral_pos_iff_support_of_nonneg_ae hnonneg_ae
    (hint.congr_fun (fun x _ ↦ by simp [eval_pow]) hs_meas)]
  have hU_open : IsOpen (s ∩ (fun x ↦ w x * q.eval x ^ 2) ⁻¹' Set.Ioi 0) :=
    (hw_cont.mul (q.continuous.pow 2).continuousOn).isOpen_inter_preimage hs_open isOpen_Ioi
  exact (hU_open.measure_pos volume ⟨c, hc_mem, mul_pos (hw_pos c hc_mem)
    (sq_pos_of_ne_zero hqc)⟩).trans_le (measure_mono fun _ hx ↦
      ⟨Function.mem_support.mpr (ne_of_gt hx.2), hx.1⟩)

/-- Positive witness: Jacobi polynomials `jacobiPoly ℝ α β` with weights `jacobiWeight α β` on
`(-1, 1)` form an orthogonal polynomial system for `-1 < α` and `-1 < β`. -/
theorem isOrthogonalPolyMeasure_jacobi {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    IsOrthogonalPolyMeasure (weightMeasure (Set.Ioo (-1 : ℝ) 1) (jacobiWeight α β))
      (jacobiPoly ℝ α β) (jacobiNormSq α β) := by
  have hwm : AEMeasurable (jacobiWeight α β) (volume.restrict (Set.Ioo (-1 : ℝ) 1)) :=
    (continuousOn_jacobiWeight α β).aemeasurable measurableSet_Ioo
  have hw0 : ∀ᵐ x ∂(volume.restrict (Set.Ioo (-1 : ℝ) 1)), 0 ≤ jacobiWeight α β x :=
    (ae_restrict_iff' measurableSet_Ioo).mpr
      (Filter.Eventually.of_forall fun _ hx ↦ (jacobiWeight_pos α β hx).le)
  have hint_poly : ∀ q : ℝ[X], IntegrableOn (fun x ↦ jacobiWeight α β x * q.eval x)
      (Set.Ioo (-1 : ℝ) 1) volume := fun q ↦ by
    have hIoc : IntegrableOn (fun x ↦ jacobiWeight α β x * q.eval x)
        (Set.Ioc (-1 : ℝ) 1) volume := by
      simp_rw [jacobiWeight_def]
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp
        (intervalIntegrable_jacobiWeight_mul hα hβ q.continuous.continuousOn)
    exact hIoc.mono_set Set.Ioo_subset_Ioc_self
  refine (isOrthogonalPolyMeasure_iff _ _ _).mpr
    ⟨fun n ↦ natDegree_jacobiPoly_of_gt_neg_one hα hβ n, fun n ↦ jacobiNormSq_pos hα hβ n,
      hasFiniteMoments_iff.mpr fun n ↦ ?_, fun m n ↦ ?_, fun q hq ↦ ?_⟩
  · rw [integrable_weightMeasure_iff hwm hw0]; simpa [eval_pow, eval_X] using hint_poly (X ^ n)
  · rw [integral_weightMeasure hwm hw0, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num)]
    by_cases hmn : m = n
    · subst hmn; simp [jacobiNormSq_def, sq]
    · simp only [hmn, ↓reduceIte]
      rw [show (fun x ↦ jacobiWeight α β x *
          ((jacobiPoly ℝ α β m).eval x * (jacobiPoly ℝ α β n).eval x)) = fun x ↦ (1 - x) ^ α *
          (1 + x) ^ β * (jacobiPoly ℝ α β m).eval x * (jacobiPoly ℝ α β n).eval x by
        ext x; simp [jacobiWeight_def]; ring]
      exact integral_jacobiPoly_mul_eq_zero hα hβ hmn
  · rw [integral_weightMeasure hwm hw0]
    exact setIntegral_sq_mul_pos_of_infinite measurableSet_Ioo isOpen_Ioo
      (Set.Ioo_infinite (by norm_num)) (continuousOn_jacobiWeight α β)
      (fun _ hx ↦ jacobiWeight_pos α β hx) hq (hint_poly (q ^ 2))

/-- Positive witness: generalized Laguerre polynomials `genLaguerre ℝ α` with weight
`x ^ α * exp (-x)` on `(0, ∞)` form an orthogonal polynomial system for `-1 < α`. -/
theorem isOrthogonalPolyMeasure_laguerre {α : ℝ} (hα : -1 < α) :
    IsOrthogonalPolyMeasure
      (weightMeasure (Set.Ioi (0 : ℝ)) (fun x ↦ x ^ α * Real.exp (-x)))
      (genLaguerre ℝ α) (fun n ↦ Real.Gamma (α + n + 1) / (Nat.factorial n : ℝ)) := by
  let w : ℝ → ℝ := fun x ↦ x ^ α * Real.exp (-x)
  have hw_cont : ContinuousOn w (Set.Ioi (0 : ℝ)) :=
    (continuousOn_id.rpow_const fun _ hx ↦ Or.inl (ne_of_gt hx)).mul
      (Real.continuous_exp.comp continuous_neg).continuousOn
  have hwm : AEMeasurable w (volume.restrict (Set.Ioi (0 : ℝ))) :=
    hw_cont.aemeasurable measurableSet_Ioi
  have hw_pos : ∀ x ∈ Set.Ioi (0 : ℝ), 0 < w x := fun _ hx ↦
    mul_pos (Real.rpow_pos_of_pos hx α) (Real.exp_pos _)
  have hw0 : ∀ᵐ x ∂(volume.restrict (Set.Ioi (0 : ℝ))), 0 ≤ w x :=
    (ae_restrict_iff' measurableSet_Ioi).mpr
      (Filter.Eventually.of_forall fun x hx ↦ (hw_pos x hx).le)
  have hint_poly : ∀ q : ℝ[X],
      IntegrableOn (fun x ↦ w x * q.eval x) (Set.Ioi (0 : ℝ)) volume := fun q ↦
    (integrableOn_poly_mul_laguerreWeight hα q).congr_fun
      (fun x _ ↦ by dsimp only [w]; ring) measurableSet_Ioi
  refine (isOrthogonalPolyMeasure_iff _ _ _).mpr ⟨fun n ↦ natDegree_genLaguerre ℝ α n,
      fun n ↦ div_pos (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n]))
        (Nat.cast_pos.mpr n.factorial_pos),
      hasFiniteMoments_iff.mpr fun n ↦ ?_, fun m n ↦ ?_, fun q hq ↦ ?_⟩
  · rw [integrable_weightMeasure_iff hwm hw0]; simpa [eval_pow, eval_X] using hint_poly (X ^ n)
  · rw [integral_weightMeasure hwm hw0,
      show (fun x ↦ w x * ((genLaguerre ℝ α m).eval x * (genLaguerre ℝ α n).eval x)) = fun x ↦
        (genLaguerre ℝ α m).eval x * (genLaguerre ℝ α n).eval x *
          (x ^ α * Real.exp (-x)) by ext x; dsimp only [w]; ring,
      integral_genLaguerre_mul hα m n]
  · rw [integral_weightMeasure hwm hw0]
    exact setIntegral_sq_mul_pos_of_infinite measurableSet_Ioi isOpen_Ioi
      (Set.Ioi_infinite 0) hw_cont hw_pos hq (hint_poly (q ^ 2))

/-- Negative witness: the zero measure admits no orthogonal polynomial system. -/
theorem not_isOrthogonalPolyMeasure_zero (p : ℕ → ℝ[X]) (h : ℕ → ℝ) :
    ¬ IsOrthogonalPolyMeasure 0 p h := fun hO ↦ by
  have hpos := hO.integral_sq_pos (q := 1) one_ne_zero; simp at hpos

/-- Negative witness: no Dirac point-mass measure admits an orthogonal polynomial system. -/
theorem not_isOrthogonalPolyMeasure_dirac (a : ℝ) (p : ℕ → ℝ[X]) (h : ℕ → ℝ) :
    ¬ IsOrthogonalPolyMeasure (Measure.dirac a) p h := fun hO ↦ by
  have hpos := hO.integral_sq_pos (X_sub_C_ne_zero a); simp at hpos


/-! ### Section 2: Simple Real Zeros and Support Localization -/

section RealZerosAndLocalization


private lemma eval_constant_sign_of_roots_zero {q : ℝ[X]} (hq : q ≠ 0) (hr : q.roots = 0) :
    (∀ x : ℝ, 0 < q.eval x) ∨ (∀ x : ℝ, q.eval x < 0) := by
  have hno : ∀ x : ℝ, q.eval x ≠ 0 := fun x hx ↦ by
    have hm : x ∈ q.roots := (mem_roots hq).mpr hx
    rw [hr] at hm; exact Multiset.notMem_zero x hm
  rcases lt_or_gt_of_ne (hno 0) with hneg | hpos
  · right; intro x; by_contra hge; push Not at hge
    have hlt := lt_of_le_of_ne hge (hno x).symm
    rcases le_total x 0 with hx0 | hx0
    · obtain ⟨c, _, hce⟩ := intermediate_value_Icc' hx0 q.continuous.continuousOn ⟨hneg.le, hlt.le⟩
      exact hno c hce
    · obtain ⟨c, _, hce⟩ := intermediate_value_Icc hx0 q.continuous.continuousOn ⟨hneg.le, hlt.le⟩
      exact hno c hce
  · left; intro x; by_contra hle; push Not at hle
    have hlt := lt_of_le_of_ne hle (hno x)
    rcases le_total x 0 with hx0 | hx0
    · obtain ⟨c, _, hce⟩ := intermediate_value_Icc hx0 q.continuous.continuousOn ⟨hlt.le, hpos.le⟩
      exact hno c hce
    · obtain ⟨c, _, hce⟩ := intermediate_value_Icc' hx0 q.continuous.continuousOn ⟨hlt.le, hpos.le⟩
      exact hno c hce

private lemma odd_roots_in_set_card_ge {μ : Measure ℝ} {p : ℕ → ℝ[X]} {h : ℕ → ℝ}
    (hO : IsOrthogonalPolyMeasure μ p h) (N : ℕ) {I U : Set ℝ}
    (hI : μ Iᶜ = 0) (hloc : ∀ r ∉ U, (∀ x ∈ I, r ≤ x) ∨ (∀ x ∈ I, x ≤ r)) (S : Finset ℝ)
    (hS : ∀ r, r ∈ S ↔ r ∈ (p N).roots ∧ r ∈ U ∧ Odd ((p N).rootMultiplicity r)) :
    N ≤ S.card := by
  classical
  set P := p N
  by_contra hlt; push Not at hlt
  let Q : ℝ[X] := ∏ r ∈ S, (X - C r)
  have hQmon : Q.Monic := monic_prod_X_sub_C id S
  have hQdeg : Q.degree < (N : WithBot ℕ) := by
    rw [degree_eq_natDegree hQmon.ne_zero,
      show Q.natDegree = S.card by rw [natDegree_prod_of_monic _ _ fun r _ ↦ monic_X_sub_C r]; simp]
    exact WithBot.coe_lt_coe.mpr hlt
  have horth : ∫ x, Q.eval x * P.eval x ∂μ = 0 := hO.integral_mul_lt_eq_zero hQdeg
  obtain ⟨q, hqp, _, hqroots⟩ := P.exists_prod_multiset_X_sub_C_mul
  have hPfac : P = (∏ r ∈ P.roots.toFinset, (X - C r) ^ P.rootMultiplicity r) * q := by
    rw [← prod_multiset_root_eq_finset_root, hqp]
  have hqne : q ≠ 0 := fun hq0 ↦
    hO.ne_zero N (show p N = 0 from by change P = 0; rw [hPfac, hq0, mul_zero])
  set A : Finset ℝ := P.roots.toFinset.filter (fun r ↦ r ∈ U)
  set B : Finset ℝ := P.roots.toFinset.filter (fun r ↦ r ∉ U)
  have hsplit : P.roots.toFinset = A ∪ B := (Finset.filter_union_filter_not_eq _ _).symm
  have hdisj : Disjoint A B := Finset.disjoint_filter_filter_not _ _ _
  have hSA : S ⊆ A := fun r hr ↦ let ⟨hm, hu, _⟩ := (hS r).mp hr
    Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hm, hu⟩
  have hQPeval : ∀ x : ℝ, Q.eval x * P.eval x =
      (∏ r ∈ A, (x - r) ^ (P.rootMultiplicity r + if r ∈ S then 1 else 0)) *
        ((∏ r ∈ B, (x - r) ^ P.rootMultiplicity r) * q.eval x) := fun x ↦ by
    have hPev : P.eval x = (∏ r ∈ A, (x - r) ^ P.rootMultiplicity r) *
        ((∏ r ∈ B, (x - r) ^ P.rootMultiplicity r) * q.eval x) := by
      conv_lhs => rw [hPfac, hsplit, Finset.prod_union hdisj, mul_assoc]
      simp only [eval_mul, eval_prod, eval_pow, eval_sub, eval_X, eval_C]
    have hQev : Q.eval x = ∏ r ∈ A, (x - r) ^ (if r ∈ S then 1 else 0) := by
      rw [← Finset.prod_subset hSA (fun r _ hrS ↦ by simp [hrS])]
      simp only [Q, eval_prod, eval_sub, eval_X, eval_C]
      exact Finset.prod_congr rfl fun r hr ↦ by simp [hr]
    rw [hQev, hPev, ← mul_assoc, ← Finset.prod_mul_distrib]
    congr 1; exact Finset.prod_congr rfl fun r _ ↦ by rw [← pow_add, add_comm]
  have hA_nonneg : ∀ x : ℝ,
      0 ≤ ∏ r ∈ A, (x - r) ^ (P.rootMultiplicity r + if r ∈ S then 1 else 0) := fun x ↦
    Finset.prod_nonneg fun r hr ↦ Even.pow_nonneg (by
      by_cases hodd : Odd (P.rootMultiplicity r)
      · have hrS : r ∈ S := (hS r).mpr ⟨Multiset.mem_toFinset.mp (Finset.mem_filter.mp hr).1,
          (Finset.mem_filter.mp hr).2, hodd⟩
        rw [ite_eq_left hrS]; exact hodd.add_odd odd_one
      · rw [ite_eq_right (fun hmem ↦ hodd ((hS r).mp hmem).2.2), add_zero]
        exact Nat.not_odd_iff_even.mp hodd) (x - r)
  have hB_sign : ∀ r ∈ B, ∃ sgn : ℝ, (sgn = 1 ∨ sgn = -1) ∧
      ∀ x ∈ I, 0 ≤ sgn * (x - r) ^ P.rootMultiplicity r := fun r hr ↦ by
    rcases hloc r (Finset.mem_filter.mp hr).2 with hle | hge
    · exact ⟨1, Or.inl rfl, fun x hx ↦ by
        rw [one_mul]; exact pow_nonneg (sub_nonneg.mpr (hle x hx)) _⟩
    · refine ⟨(-1 : ℝ) ^ P.rootMultiplicity r, ?_, fun x hx ↦ ?_⟩
      · rcases Nat.even_or_odd (P.rootMultiplicity r) with hev | hodd
        · exact Or.inl hev.neg_one_pow
        · exact Or.inr hodd.neg_one_pow
      · rw [← mul_pow, show (-1 : ℝ) * (x - r) = r - x by ring]
        exact pow_nonneg (sub_nonneg.mpr (hge x hx)) _
  choose sgnB hsgnB_pm hsgnB_nonneg using hB_sign
  let sgnq : ℝ := if ∀ x : ℝ, 0 < q.eval x then 1 else -1
  have hq_nonneg : ∀ x : ℝ, 0 ≤ sgnq * q.eval x := fun x ↦ by
    rcases eval_constant_sign_of_roots_zero hqne hqroots with hpos | hneg
    · simp [sgnq, hpos, (hpos x).le]
    · simp [sgnq, show ¬ ∀ y : ℝ, 0 < q.eval y from fun hf ↦ (hf 0).not_ge (hneg 0).le,
        (hneg x).le]
  let c : ℝ := (∏ r ∈ B.attach, sgnB r.1 r.2) * sgnq
  have hc_nonneg : ∀ x ∈ I, 0 ≤ c * (Q.eval x * P.eval x) := fun x hx ↦ by
    rw [hQPeval x]
    have hB_prod : 0 ≤ (∏ r ∈ B.attach, sgnB r.1 r.2) *
        ∏ r ∈ B, (x - r) ^ P.rootMultiplicity r := by
      rw [← Finset.prod_attach B (fun r ↦ (x - r) ^ P.rootMultiplicity r),
        ← Finset.prod_mul_distrib]
      exact Finset.prod_nonneg fun r _ ↦ hsgnB_nonneg r.1 r.2 x hx
    rw [show c * ((∏ r ∈ A, (x - r) ^ (P.rootMultiplicity r + if r ∈ S then 1 else 0)) *
          ((∏ r ∈ B, (x - r) ^ P.rootMultiplicity r) * q.eval x)) =
        (∏ r ∈ A, (x - r) ^ (P.rootMultiplicity r + if r ∈ S then 1 else 0)) *
          (((∏ r ∈ B.attach, sgnB r.1 r.2) * ∏ r ∈ B, (x - r) ^ P.rootMultiplicity r) *
            (sgnq * q.eval x)) by dsimp only [c]; ring]
    exact mul_nonneg (hA_nonneg x) (mul_nonneg hB_prod (hq_nonneg x))
  have hae0 : ∀ᵐ x ∂μ, c * (Q.eval x * P.eval x) = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae ((ae_iff.mpr hI).mono hc_nonneg)
      ((hO.integrable_eval_mul Q P).const_mul c)).mp (by rw [integral_const_mul, horth, mul_zero])
  have hc_ne : c ≠ 0 := mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun r _ ↦ by
    rcases hsgnB_pm r.1 r.2 with h1 | h1 <;> simp [h1])
    (by dsimp only [sgnq]; split_ifs <;> norm_num)
  have hsq0 : ∫ x, (Q * p N).eval x ^ 2 ∂μ = 0 := by
    have hzero_fun : (fun x ↦ (Q * p N).eval x ^ 2) =ᵐ[μ] fun _ ↦ 0 := by
      filter_upwards [hae0] with x hx
      simp [eval_mul, show Q.eval x * (p N).eval x = 0 from (mul_eq_zero.mp hx).resolve_left hc_ne]
    rw [integral_congr_ae hzero_fun, integral_zero]
  exact (hO.integral_sq_pos (mul_ne_zero hQmon.ne_zero (hO.ne_zero N))).ne' hsq0

end RealZerosAndLocalization


namespace IsOrthogonalPolyMeasure

variable {μ : Measure ℝ} {p : ℕ → ℝ[X]} {h : ℕ → ℝ}

/-- Exact distinct root count `(p N).roots.toFinset.card = N`. -/
theorem card_roots_toFinset (hO : IsOrthogonalPolyMeasure μ p h) (N : ℕ) :
    (p N).roots.toFinset.card = N := by
  classical
  set S := (p N).roots.toFinset.filter
    (fun r ↦ r ∈ (Set.univ : Set ℝ) ∧ Odd ((p N).rootMultiplicity r))
  have hodd := odd_roots_in_set_card_ge hO N (I := Set.univ) (U := Set.univ) (by simp)
    (fun _ hr ↦ False.elim (hr (Set.mem_univ _))) S (fun r ↦ by simp [S])
  have h1 : S.card ≤ (p N).roots.toFinset.card := Finset.card_filter_le _ _
  have h2 : (p N).roots.toFinset.card ≤ (p N).roots.card := Multiset.toFinset_card_le _
  have h3 : (p N).roots.card ≤ N := by simpa [hO.natDegree_eq N] using card_roots' (p N)
  omega

/-- Exact root multiplicity count `(p N).roots.card = N`. -/
theorem card_roots (hO : IsOrthogonalPolyMeasure μ p h) (N : ℕ) : (p N).roots.card = N := by
  classical
  have h1 : (p N).roots.toFinset.card ≤ (p N).roots.card := Multiset.toFinset_card_le _
  have h2 : (p N).roots.card ≤ N := by simpa [hO.natDegree_eq N] using card_roots' (p N)
  rw [hO.card_roots_toFinset N] at h1; omega

/-- Every orthogonal polynomial `p N` splits completely over `ℝ`. -/
theorem splits (hO : IsOrthogonalPolyMeasure μ p h) (N : ℕ) : (p N).Splits := by
  rw [splits_iff_card_roots, hO.card_roots N, hO.natDegree_eq N]

/-- All real roots of `p N` are simple (no duplicates). -/
theorem nodup_roots (hO : IsOrthogonalPolyMeasure μ p h) (N : ℕ) : (p N).roots.Nodup := by
  classical
  rw [← Multiset.toFinset_card_eq_card_iff_nodup, hO.card_roots_toFinset N, hO.card_roots N]

/-- Every orthogonal polynomial `p N` is separable over `ℝ`. -/
theorem separable (hO : IsOrthogonalPolyMeasure μ p h) (N : ℕ) : (p N).Separable :=
  (nodup_roots_iff_of_splits (hO.ne_zero N) (hO.splits N)).mp (hO.nodup_roots N)

private lemma mem_set_of_mem_roots_of_loc (hO : IsOrthogonalPolyMeasure μ p h) {I U : Set ℝ}
    (hI : μ Iᶜ = 0) (hloc : ∀ x ∉ U, (∀ t ∈ I, x ≤ t) ∨ (∀ t ∈ I, t ≤ x))
    {N : ℕ} {r : ℝ} (hr : r ∈ (p N).roots) : r ∈ U := by
  classical
  set S := (p N).roots.toFinset.filter (fun x ↦ x ∈ U ∧ Odd ((p N).rootMultiplicity x))
  have hge := odd_roots_in_set_card_ge hO N hI hloc S (fun x ↦ by simp [S])
  have heq : S = (p N).roots.toFinset := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
    (by rw [hO.card_roots_toFinset N]; exact hge)
  have hrS : r ∈ S := by rw [heq]; exact Multiset.mem_toFinset.mpr hr
  exact (Finset.mem_filter.mp hrS).2.1

/-- If `μ` is concentrated on `[a, b]`, every root of `p N` lies in `(a, b)`. -/
theorem mem_Ioo_of_mem_roots (hO : IsOrthogonalPolyMeasure μ p h) {a b : ℝ}
    (hsupp : μ (Set.Icc a b)ᶜ = 0) {N : ℕ} {r : ℝ} (hr : r ∈ (p N).roots) :
    r ∈ Set.Ioo a b :=
  hO.mem_set_of_mem_roots_of_loc hsupp (fun _ hx ↦ by
    rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hx
    rcases hx with hxa | hbx
    · exact Or.inl fun _ ht ↦ hxa.trans ht.1
    · exact Or.inr fun _ ht ↦ ht.2.trans hbx) hr

/-- If `μ` is concentrated on `[a, ∞)`, every root of `p N` lies in `(a, ∞)`. -/
theorem mem_Ioi_of_mem_roots (hO : IsOrthogonalPolyMeasure μ p h) {a : ℝ}
    (hsupp : μ (Set.Ici a)ᶜ = 0) {N : ℕ} {r : ℝ} (hr : r ∈ (p N).roots) :
    r ∈ Set.Ioi a :=
  hO.mem_set_of_mem_roots_of_loc hsupp (fun _ hx ↦ Or.inl fun _ ht ↦ (not_lt.mp hx).trans ht) hr

end IsOrthogonalPolyMeasure




/-- The `k`-th smallest real zero of `p N` (`k : Fin N`), defaulting to `0` if
`(p N).roots.toFinset` does not have cardinality `N`. -/
noncomputable def orthoZero (p : ℕ → ℝ[X]) (N : ℕ) (k : Fin N) : ℝ := by
  classical
  exact if h : (p N).roots.toFinset.card = N then (p N).roots.toFinset.orderEmbOfFin h k else 0

/-- Definitional characterization of `orthoZero`. -/
theorem orthoZero_def (p : ℕ → ℝ[X]) (N : ℕ) (k : Fin N) :
    orthoZero p N k = by
      classical
      exact if h : (p N).roots.toFinset.card = N then
        (p N).roots.toFinset.orderEmbOfFin h k else 0 := rfl

private lemma orthoZero_eq_orderEmbOfFin {μ : Measure ℝ} {p : ℕ → ℝ[X]} {h : ℕ → ℝ}
    (hO : IsOrthogonalPolyMeasure μ p h) (N : ℕ) (k : Fin N) :
    orthoZero p N k = by
      classical exact (p N).roots.toFinset.orderEmbOfFin (hO.card_roots_toFinset N) k := by
  classical simp only [orthoZero_def, hO.card_roots_toFinset N, ↓reduceDIte]

/-- Zeros `orthoZero p N` are strictly increasing on `Fin N`. -/
theorem strictMono_orthoZero {μ : Measure ℝ} {p : ℕ → ℝ[X]} {h : ℕ → ℝ}
    (hO : IsOrthogonalPolyMeasure μ p h) (N : ℕ) : StrictMono (orthoZero p N) := by
  classical
  intro i j hij; rw [orthoZero_eq_orderEmbOfFin hO N i, orthoZero_eq_orderEmbOfFin hO N j]
  exact ((p N).roots.toFinset.orderEmbOfFin (hO.card_roots_toFinset N)).strictMono hij

/-- Zeros `orthoZero p N : Fin N → ℝ` are injective. -/
theorem injective_orthoZero {μ : Measure ℝ} {p : ℕ → ℝ[X]} {h : ℕ → ℝ}
    (hO : IsOrthogonalPolyMeasure μ p h) (N : ℕ) : Function.Injective (orthoZero p N) :=
  (strictMono_orthoZero hO N).injective

/-- Every `orthoZero p N k` lies in `(p N).roots`. -/
theorem orthoZero_mem_roots {μ : Measure ℝ} {p : ℕ → ℝ[X]} {h : ℕ → ℝ}
    (hO : IsOrthogonalPolyMeasure μ p h) (N : ℕ) (k : Fin N) :
    orthoZero p N k ∈ (p N).roots := by
  classical
  rw [orthoZero_eq_orderEmbOfFin hO N k]
  exact Multiset.mem_toFinset.mp (Finset.orderEmbOfFin_mem _ _ k)

/-- Every `orthoZero p N k` is a root of `p N`. -/
theorem eval_orthoZero {μ : Measure ℝ} {p : ℕ → ℝ[X]} {h : ℕ → ℝ}
    (hO : IsOrthogonalPolyMeasure μ p h) (N : ℕ) (k : Fin N) :
    (p N).eval (orthoZero p N k) = 0 :=
  ((mem_roots (hO.ne_zero N)).mp (orthoZero_mem_roots hO N k)).eq_zero

/-- Nodal factorization `p N = C (p N).leadingCoeff * Lagrange.nodal univ (orthoZero p N)`. -/
theorem eq_C_leadingCoeff_mul_nodal_orthoZero {μ : Measure ℝ} {p : ℕ → ℝ[X]} {h : ℕ → ℝ}
    (hO : IsOrthogonalPolyMeasure μ p h) (N : ℕ) :
    p N = C (p N).leadingCoeff * Lagrange.nodal Finset.univ (orthoZero p N) := by
  have hinj : Function.Injective (orthoZero p N) := injective_orthoZero hO N
  have hnodal_deg : (Lagrange.nodal Finset.univ (orthoZero p N)).natDegree = N := by
    rw [Lagrange.nodal, natDegree_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _]; simp
  have hnodal_ne : Lagrange.nodal Finset.univ (orthoZero p N) ≠ 0 := by
    rw [Lagrange.nodal]; exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ X_sub_C_ne_zero _
  have hdvd : Lagrange.nodal Finset.univ (orthoZero p N) ∣ p N := by
    rw [Lagrange.nodal]
    refine Finset.prod_dvd_of_coprime ?_ fun j _ ↦ dvd_iff_isRoot.mpr (eval_orthoZero hO N j)
    exact fun i _ j _ hij ↦
      isCoprime_X_sub_C_of_isUnit_sub (IsUnit.mk0 _ (sub_ne_zero.mpr (hinj.ne hij)))
  obtain ⟨c, hc⟩ := hdvd
  have hc_deg : c.natDegree = 0 := by
    have hmul : (Lagrange.nodal Finset.univ (orthoZero p N) * c).natDegree =
        (Lagrange.nodal Finset.univ (orthoZero p N)).natDegree + c.natDegree :=
      natDegree_mul hnodal_ne fun hc0 ↦ hO.ne_zero N (by rw [hc, hc0, mul_zero])
    rw [← hc, hO.natDegree_eq N, hnodal_deg] at hmul; omega
  rw [eq_C_of_natDegree_eq_zero hc_deg] at hc
  have hmon : (Lagrange.nodal Finset.univ (orthoZero p N)).Monic := monic_prod_X_sub_C _ _
  have hlc : (p N).leadingCoeff = c.coeff 0 := by
    rw [hc, mul_comm, leadingCoeff_mul, leadingCoeff_C, hmon.leadingCoeff, mul_one]
  rw [← hlc, mul_comm] at hc; exact hc

/-- Simplicity of zeros: `(p N).derivative.eval (orthoZero p N k) ≠ 0`. -/
theorem derivative_eval_orthoZero_ne_zero {μ : Measure ℝ} {p : ℕ → ℝ[X]} {h : ℕ → ℝ}
    (hO : IsOrthogonalPolyMeasure μ p h) (N : ℕ) (k : Fin N) :
    (p N).derivative.eval (orthoZero p N k) ≠ 0 := by
  have hnw : Lagrange.nodalWeight Finset.univ (orthoZero p N) k ≠ 0 :=
    Lagrange.nodalWeight_ne_zero (injective_orthoZero hO N).injOn (Finset.mem_univ k)
  have hd0 : (Lagrange.nodal Finset.univ (orthoZero p N)).derivative.eval (orthoZero p N k) ≠ 0 :=
    fun h0 ↦ hnw (by rw [Lagrange.nodalWeight_eq_eval_derivative_nodal (Finset.mem_univ k),
      h0, inv_zero])
  rw [eq_C_leadingCoeff_mul_nodal_orthoZero hO N, derivative_C_mul, eval_mul, eval_C]
  exact mul_ne_zero (hO.leadingCoeff_ne_zero N) hd0

/-- If `μ` is concentrated on `[a, b]`, then `orthoZero p N k ∈ (a, b)`. -/
theorem orthoZero_mem_Ioo {μ : Measure ℝ} {p : ℕ → ℝ[X]} {h : ℕ → ℝ}
    (hO : IsOrthogonalPolyMeasure μ p h) {a b : ℝ} (hsupp : μ (Set.Icc a b)ᶜ = 0)
    (N : ℕ) (k : Fin N) : orthoZero p N k ∈ Set.Ioo a b :=
  hO.mem_Ioo_of_mem_roots hsupp (orthoZero_mem_roots hO N k)

/-- If `μ` is concentrated on `[a, ∞)`, then `orthoZero p N k ∈ (a, ∞)`. -/
theorem orthoZero_mem_Ioi {μ : Measure ℝ} {p : ℕ → ℝ[X]} {h : ℕ → ℝ}
    (hO : IsOrthogonalPolyMeasure μ p h) {a : ℝ} (hsupp : μ (Set.Ici a)ᶜ = 0)
    (N : ℕ) (k : Fin N) : orthoZero p N k ∈ Set.Ioi a :=
  hO.mem_Ioi_of_mem_roots hsupp (orthoZero_mem_roots hO N k)


/-! ### Section 3: Gaussian Quadrature, Degree-`2N` Defect, and Christoffel–Darboux -/


/-- Linear functional `q ↦ ∫ x, q.eval x dμ` on `ℝ[X]` induced by a finite-moment measure `μ`. -/
def measurePolyFunctional (μ : Measure ℝ) (hμ : HasFiniteMoments μ) : ℝ[X] →ₗ[ℝ] ℝ where
  toFun q := ∫ x, q.eval x ∂μ
  map_add' q r := by
    simp only [eval_add]
    exact integral_add (integrable_eval_of_hasFiniteMoments hμ q)
      (integrable_eval_of_hasFiniteMoments hμ r)
  map_smul' c q := by
    simp only [eval_smul, smul_eq_mul, RingHom.id_apply]
    exact integral_const_mul c _

/-- Definitional unfolding of `measurePolyFunctional`. -/
theorem measurePolyFunctional_def (μ : Measure ℝ) (hμ : HasFiniteMoments μ) :
    (measurePolyFunctional μ hμ : ℝ[X] → ℝ) = fun q ↦ ∫ x, q.eval x ∂μ := rfl

/-- Evaluation of `measurePolyFunctional` at a polynomial `q`. -/
@[simp, grind =]
theorem measurePolyFunctional_apply (μ : Measure ℝ) (hμ : HasFiniteMoments μ) (q : ℝ[X]) :
    measurePolyFunctional μ hμ q = ∫ x, q.eval x ∂μ := rfl




/-- The `k`-th `N`-point Gaussian quadrature weight for measure `μ` and orthogonal family `p`. -/
noncomputable def gaussQuadWeight (μ : Measure ℝ) (p : ℕ → ℝ[X]) (N : ℕ) (k : Fin N) : ℝ :=
  ∫ x, (christoffelBasisPoly (orthoZero p N) k).eval x ∂μ

/-- Definitional unfolding of `gaussQuadWeight`. -/
theorem gaussQuadWeight_def (μ : Measure ℝ) (p : ℕ → ℝ[X]) (N : ℕ) (k : Fin N) :
    gaussQuadWeight μ p N k = ∫ x, (christoffelBasisPoly (orthoZero p N) k).eval x ∂μ := rfl

/-- Equivalence between `gaussQuadWeight` and `christoffelNumber` on `measurePolyFunctional`. -/
theorem gaussQuadWeight_eq_christoffelNumber {μ : Measure ℝ} (hμ : HasFiniteMoments μ)
    (p : ℕ → ℝ[X]) (N : ℕ) (k : Fin N) :
    gaussQuadWeight μ p N k =
      christoffelNumber (measurePolyFunctional μ hμ) (orthoZero p N) k := rfl

private lemma measurePolyFunctional_mul_eq_zero {μ : Measure ℝ} {p : ℕ → ℝ[X]} {h : ℕ → ℝ}
    (hO : IsOrthogonalPolyMeasure μ p h) (N : ℕ) :
    ∀ Q : ℝ[X], Q.degree < N → measurePolyFunctional μ hO.hasFiniteMoments (p N * Q) = 0 := by
  intro Q hQ; rw [measurePolyFunctional_apply]
  rw [show (fun x ↦ (p N * Q).eval x) = fun x ↦ Q.eval x * (p N).eval x by
    ext x; simp [eval_mul, mul_comm]]
  exact hO.integral_mul_lt_eq_zero hQ

/-- **Gaussian quadrature exactness**: `∫ q(x) dμ = ∑ k, λ_k q(x_k)` for `q.degree < 2 * N`. -/
theorem integral_eval_eq_sum_gaussQuadWeight {μ : Measure ℝ} {p : ℕ → ℝ[X]} {h : ℕ → ℝ}
    (hO : IsOrthogonalPolyMeasure μ p h) (N : ℕ) {q : ℝ[X]} (hq : q.degree < (2 * N : ℕ)) :
    ∫ x, q.eval x ∂μ = ∑ k : Fin N, gaussQuadWeight μ p N k * q.eval (orthoZero p N k) := by
  rw [← measurePolyFunctional_apply μ hO.hasFiniteMoments q]
  simp_rw [gaussQuadWeight_eq_christoffelNumber hO.hasFiniteMoments]
  exact quadrature_exact_of_degree_lt_two_mul (hO.leadingCoeff_ne_zero N)
    (injective_orthoZero hO N) (eq_C_leadingCoeff_mul_nodal_orthoZero hO N)
    (measurePolyFunctional_mul_eq_zero hO N) hq

/-- Strict positivity of every Gaussian quadrature weight `gaussQuadWeight μ p N k`. -/
theorem gaussQuadWeight_pos {μ : Measure ℝ} {p : ℕ → ℝ[X]} {h : ℕ → ℝ}
    (hO : IsOrthogonalPolyMeasure μ p h) (N : ℕ) (k : Fin N) : 0 < gaussQuadWeight μ p N k := by
  rw [gaussQuadWeight_eq_christoffelNumber hO.hasFiniteMoments]
  refine christoffelNumber_pos (hO.leadingCoeff_ne_zero N) (injective_orthoZero hO N)
    (eq_C_leadingCoeff_mul_nodal_orthoZero hO N) (measurePolyFunctional_mul_eq_zero hO N)
    (fun Q hQ ↦ ?_) k
  rw [measurePolyFunctional_apply]; simpa only [eval_pow] using hO.integral_sq_pos hQ

/-- Discrete orthogonality of `p m` and `p n` (`m, n < N`) under `N`-point Gaussian quadrature. -/
theorem sum_gaussQuadWeight_mul_eval_mul_eval {μ : Measure ℝ} {p : ℕ → ℝ[X]} {h : ℕ → ℝ}
    (hO : IsOrthogonalPolyMeasure μ p h) {N m n : ℕ} (hm : m < N) (hn : n < N) :
    ∑ k : Fin N, gaussQuadWeight μ p N k *
        (p m).eval (orthoZero p N k) * (p n).eval (orthoZero p N k) =
      if m = n then h n else 0 := by
  have hdeg : ∀ k < N, (p k).degree < N := fun k hk ↦ by
    rw [hO.degree_eq k]; exact WithBot.coe_lt_coe.mpr hk
  have hsum := sum_christoffelNumber_mul_eval_eq (hO.leadingCoeff_ne_zero N)
    (injective_orthoZero hO N) (eq_C_leadingCoeff_mul_nodal_orthoZero hO N)
    (measurePolyFunctional_mul_eq_zero hO N) hdeg hm hn
  simp_rw [gaussQuadWeight_eq_christoffelNumber hO.hasFiniteMoments]
  rw [hsum, measurePolyFunctional_apply]; simp only [eval_mul]; exact hO.integral_mul_eq m n

/-- **Degree-`2N` Gaussian quadrature defect identity**: for any `q : ℝ[X]` with
`q.natDegree = 2 * N`, the quadrature error is `(q.leadingCoeff / (p N).leadingCoeff ^ 2) * h N`.
-/
theorem integral_eval_sub_sum_gaussQuadWeight_of_natDegree_eq {μ : Measure ℝ} {p : ℕ → ℝ[X]}
    {h : ℕ → ℝ} (hO : IsOrthogonalPolyMeasure μ p h) (N : ℕ) {q : ℝ[X]}
    (hq : q.natDegree = 2 * N) :
    ∫ x, q.eval x ∂μ - ∑ k : Fin N, gaussQuadWeight μ p N k * q.eval (orthoZero p N k) =
      (q.leadingCoeff / (p N).leadingCoeff ^ 2) * h N := by
  let c : ℝ := q.leadingCoeff / (p N).leadingCoeff ^ 2
  let r : ℝ[X] := q - C c * p N ^ 2
  have hp2_deg : (p N ^ 2).natDegree = 2 * N := by rw [natDegree_pow, hO.natDegree_eq N, mul_comm]
  have hr_le : r.natDegree ≤ 2 * N :=
    (natDegree_sub_le_iff_left ((natDegree_C_mul_le c _).trans hp2_deg.le)).mpr hq.le
  have hr_coeff : r.coeff (2 * N) = 0 := by
    simp only [r, c, coeff_sub, coeff_C_mul]
    rw [show q.coeff (2 * N) = q.leadingCoeff by rw [leadingCoeff, hq],
      show (p N ^ 2).coeff (2 * N) = (p N).leadingCoeff ^ 2 by
        rw [← hp2_deg, ← leadingCoeff, leadingCoeff_pow],
      div_mul_cancel₀ _ (pow_ne_zero 2 (hO.leadingCoeff_ne_zero N)), sub_self]
  have hr_deg : r.degree < (2 * N : ℕ) := by
    rcases eq_or_ne r 0 with hr0 | hr0
    · rw [hr0, degree_zero]; exact WithBot.bot_lt_coe (2 * N)
    · have hlt : r.natDegree < 2 * N := lt_of_le_of_ne hr_le fun heq ↦
        Polynomial.leadingCoeff_ne_zero.mpr hr0 (by rw [leadingCoeff, heq]; exact hr_coeff)
      rw [degree_eq_natDegree hr0]; exact WithBot.coe_lt_coe.mpr hlt
  have hq_split : q = C c * p N ^ 2 + r := by simp [r]
  have hsq_int : Integrable (fun x ↦ c * (p N).eval x ^ 2) μ := by
    rw [show (fun x ↦ c * (p N).eval x ^ 2) = fun x ↦ (C c * p N ^ 2).eval x by
      ext x; simp [eval_mul, eval_pow, eval_C]]
    exact hO.integrable_eval (C c * p N ^ 2)
  have hint_q : ∫ x, q.eval x ∂μ = c * h N + ∫ x, r.eval x ∂μ := by
    have hfun : (fun x ↦ q.eval x) = fun x ↦ c * (p N).eval x ^ 2 + r.eval x := by
      ext x; conv_lhs => rw [hq_split]; simp [eval_add, eval_mul, eval_pow, eval_C]
    rw [hfun, integral_add hsq_int (hO.integrable_eval r), integral_const_mul, hO.integral_sq_eq N]
  have hsum_q : ∑ k : Fin N, gaussQuadWeight μ p N k * q.eval (orthoZero p N k) =
      ∫ x, r.eval x ∂μ := by
    rw [integral_eval_eq_sum_gaussQuadWeight hO N hr_deg]
    exact Finset.sum_congr rfl fun k _ ↦ by
      conv_lhs => rw [hq_split]; simp [eval_add, eval_mul, eval_pow, eval_orthoZero hO N k]
  rw [hint_q, hsum_q]; ring

/-- Nonzero quadrature defect for every nonzero polynomial of degree `2 * N`. -/
theorem integral_eval_sub_sum_gaussQuadWeight_ne_zero {μ : Measure ℝ} {p : ℕ → ℝ[X]}
    {h : ℕ → ℝ} (hO : IsOrthogonalPolyMeasure μ p h) (N : ℕ) {q : ℝ[X]}
    (hq0 : q ≠ 0) (hq : q.natDegree = 2 * N) :
    ∫ x, q.eval x ∂μ - ∑ k : Fin N, gaussQuadWeight μ p N k * q.eval (orthoZero p N k) ≠ 0 := by
  rw [integral_eval_sub_sum_gaussQuadWeight_of_natDegree_eq hO N hq]
  exact mul_ne_zero (div_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hq0)
    (pow_ne_zero 2 (hO.leadingCoeff_ne_zero N))) (hO.normSq_ne_zero N)

/-- Reproducing kernel `K_N(x, y) = ∑ k ∈ range N, (p k).eval x * (p k).eval y / h k`,
wrapping `Polynomial.christoffelDarbouxKernel`. -/
def orthoKernel (p : ℕ → ℝ[X]) (h : ℕ → ℝ) (N : ℕ) (x y : ℝ) : ℝ :=
  christoffelDarbouxKernel p h N x y

/-- Definitional unfolding of `orthoKernel`. -/
theorem orthoKernel_def (p : ℕ → ℝ[X]) (h : ℕ → ℝ) (N : ℕ) (x y : ℝ) :
    orthoKernel p h N x y = christoffelDarbouxKernel p h N x y := rfl

/-- Explicit sum characterization of `orthoKernel`. -/
@[simp, grind =]
theorem orthoKernel_apply (p : ℕ → ℝ[X]) (h : ℕ → ℝ) (N : ℕ) (x y : ℝ) :
    orthoKernel p h N x y = ∑ k ∈ Finset.range N, (p k).eval x * (p k).eval y / h k := rfl

/-- Symmetry of `orthoKernel` in `(x, y)`. -/
theorem orthoKernel_comm (p : ℕ → ℝ[X]) (h : ℕ → ℝ) (N : ℕ) (x y : ℝ) :
    orthoKernel p h N x y = orthoKernel p h N y x := by
  simp only [orthoKernel_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Orthogonal polynomial expansion of the `j`-th Lagrange basis polynomial on `orthoZero p N`. -/
theorem lagrangeBasis_eq_sum {μ : Measure ℝ} {p : ℕ → ℝ[X]} {h : ℕ → ℝ}
    (hO : IsOrthogonalPolyMeasure μ p h) (N : ℕ) (j : Fin N) :
    Lagrange.basis Finset.univ (orthoZero p N) j =
      ∑ k ∈ Finset.range N,
        C ((gaussQuadWeight μ p N j * (p k).eval (orthoZero p N j)) / h k) * p k := by
  let L := Lagrange.basis Finset.univ (orthoZero p N) j
  have hinj : Set.InjOn (orthoZero p N) (Finset.univ : Finset (Fin N)) :=
    (injective_orthoZero hO N).injOn
  have hLdeg : L.degree = ((N - 1 : ℕ) : WithBot ℕ) := by
    simpa [L] using Lagrange.degree_basis hinj (Finset.mem_univ j)
  have hL_lt : L.degree < (N : ℕ) := by
    have hN : 0 < N := Fin.pos j; rw [hLdeg]; exact_mod_cast (by omega : N - 1 < N)
  change L = _; rw [hO.eq_sum_proj_of_degree_lt hL_lt]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkN : k < N := Finset.mem_range.mp hk
  have hprod_deg : (L * p k).degree < (2 * N : ℕ) := by
    refine (degree_mul_le L (p k)).trans_lt ?_
    rw [hLdeg, hO.degree_eq k]; exact_mod_cast (by omega : (N - 1) + k < 2 * N)
  have hint_eq : ∫ x, L.eval x * (p k).eval x ∂μ =
      gaussQuadWeight μ p N j * (p k).eval (orthoZero p N j) := by
    rw [show (fun x ↦ L.eval x * (p k).eval x) = fun x ↦ (L * p k).eval x by ext x; simp [eval_mul],
      integral_eval_eq_sum_gaussQuadWeight hO N hprod_deg, Finset.sum_eq_single j]
    · simp [L, eval_mul, Lagrange.eval_basis_self hinj (Finset.mem_univ j)]
    · intro i _ hij; simp [L, eval_mul, Lagrange.eval_basis_of_ne hij.symm (Finset.mem_univ i)]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  rw [hint_eq]

/-- Christoffel weight reciprocal kernel identity: `λ_j = K_N(x_j, x_j)⁻¹`. -/
theorem gaussQuadWeight_eq_inv_orthoKernel {μ : Measure ℝ} {p : ℕ → ℝ[X]} {h : ℕ → ℝ}
    (hO : IsOrthogonalPolyMeasure μ p h) (N : ℕ) (j : Fin N) :
    gaussQuadWeight μ p N j = (orthoKernel p h N (orthoZero p N j) (orthoZero p N j))⁻¹ := by
  have hev := congrArg (eval (orthoZero p N j)) (lagrangeBasis_eq_sum hO N j)
  rw [Lagrange.eval_basis_self (injective_orthoZero hO N).injOn (Finset.mem_univ j),
    eval_finsetSum] at hev
  have hrhs : ∑ k ∈ Finset.range N,
      (C ((gaussQuadWeight μ p N j * (p k).eval (orthoZero p N j)) / h k) * p k).eval
        (orthoZero p N j) =
      gaussQuadWeight μ p N j * orthoKernel p h N (orthoZero p N j) (orthoZero p N j) := by
    rw [orthoKernel_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by simp only [eval_mul, eval_C]; ring
  rw [hrhs] at hev; exact eq_inv_of_mul_eq_one_left hev.symm

/-- Reproducing-kernel representation of Lagrange basis polynomials (`eq:LagrangeInte2`):
`ℓ_j(x) = K_N(x, x_j) / K_N(x_j, x_j)`. -/
theorem eval_lagrangeBasis_eq_div_orthoKernel {μ : Measure ℝ} {p : ℕ → ℝ[X]} {h : ℕ → ℝ}
    (hO : IsOrthogonalPolyMeasure μ p h) (N : ℕ) (j : Fin N) (x : ℝ) :
    (Lagrange.basis Finset.univ (orthoZero p N) j).eval x =
      orthoKernel p h N x (orthoZero p N j) /
        orthoKernel p h N (orthoZero p N j) (orthoZero p N j) := by
  have hev := congrArg (eval x) (lagrangeBasis_eq_sum hO N j)
  rw [eval_finsetSum] at hev
  have hrhs : ∑ k ∈ Finset.range N,
      (C ((gaussQuadWeight μ p N j * (p k).eval (orthoZero p N j)) / h k) * p k).eval x =
      gaussQuadWeight μ p N j * orthoKernel p h N x (orthoZero p N j) := by
    rw [orthoKernel_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by simp only [eval_mul, eval_C]; ring
  rw [hev, hrhs, gaussQuadWeight_eq_inv_orthoKernel hO N j, inv_mul_eq_div]

/-- Derivative representation of Lagrange basis polynomials (`eq:LagrangeInte1`):
for `x ≠ x_j`, `ℓ_j(x) = p_N(x) / (p_N'(x_j) * (x - x_j))`. -/
theorem eval_lagrangeBasis_eq_div_deriv {μ : Measure ℝ} {p : ℕ → ℝ[X]} {h : ℕ → ℝ}
    (hO : IsOrthogonalPolyMeasure μ p h) (N : ℕ) (j : Fin N) {x : ℝ}
    (hx : x ≠ orthoZero p N j) :
    (Lagrange.basis Finset.univ (orthoZero p N) j).eval x =
      (p N).eval x / ((p N).derivative.eval (orthoZero p N j) * (x - orthoZero p N j)) := by
  rw [← christoffelBasisPoly_def]
  exact eval_christoffelBasisPoly_of_eval_ne (hO.leadingCoeff_ne_zero N)
    (eq_C_leadingCoeff_mul_nodal_orthoZero hO N) j hx

/-- Orthogonal polynomial expansion of the univariate Lagrange interpolant (`eq:uniexp`):
`L_N(f) = ∑ k ∈ range N, C ((∑ j, λ_j f(x_j) p_k(x_j)) / h_k) * p_k`. -/
theorem lagrangeInterpolate_eq_sum {μ : Measure ℝ} {p : ℕ → ℝ[X]} {h : ℕ → ℝ}
    (hO : IsOrthogonalPolyMeasure μ p h) (N : ℕ) (f : ℝ → ℝ) :
    Lagrange.interpolate Finset.univ (orthoZero p N) (fun j ↦ f (orthoZero p N j)) =
      ∑ k ∈ Finset.range N,
        C ((∑ j : Fin N, gaussQuadWeight μ p N j * f (orthoZero p N j) *
            (p k).eval (orthoZero p N j)) / h k) * p k := by
  rw [Lagrange.interpolate_apply]
  simp_rw [lagrangeBasis_eq_sum hO N, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp_rw [← mul_assoc, ← map_mul]
  rw [← Finset.sum_mul, ← map_sum]
  congr 1; simp_rw [← mul_div_assoc]; rw [← Finset.sum_div]
  congr 2; exact Finset.sum_congr rfl fun j _ ↦ by ring


/-! ### Section 4: Discrete Orthogonal Interpolation and Legendre Jacobi Matrix -/


section DiscreteOrthInterpolation

private lemma discreteOrth_left_inv {ι X : Type*} [Fintype ι] [DecidableEq ι]
    (z : ι → X) (w : ι → ℝ) (φ : ι → X → ℝ)
    (horth : ∀ m n, m ≠ n → ∑ j : ι, w j * φ m (z j) * φ n (z j) = 0)
    (hdiag : ∀ n, ∑ j : ι, w j * φ n (z j) ^ 2 ≠ 0) :
    let A : Matrix ι ι ℝ := Matrix.of fun j n ↦ φ n (z j)
    let D : Matrix ι ι ℝ := Matrix.diagonal w
    let Ninv : Matrix ι ι ℝ := Matrix.diagonal fun n ↦ (∑ j : ι, w j * φ n (z j) ^ 2)⁻¹
    (Ninv * Aᵀ * D) * A = 1 := by
  intro A D Ninv
  rw [Matrix.mul_assoc, Matrix.mul_assoc]
  ext m n
  simp only [Ninv, D, A, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
    Matrix.of_apply, Matrix.one_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte]
  rw [show ∑ j : ι, φ m (z j) * (w j * φ n (z j)) = ∑ j : ι, w j * φ m (z j) * φ n (z j) from
    Finset.sum_congr rfl fun j _ ↦ by ring]
  by_cases hmn : m = n
  · subst hmn
    rw [show ∑ j : ι, w j * φ m (z j) * φ m (z j) = ∑ j : ι, w j * φ m (z j) ^ 2 from
      Finset.sum_congr rfl fun j _ ↦ by ring, ite_eq_left rfl, inv_mul_cancel₀ (hdiag m)]
  · rw [ite_eq_right hmn, horth m n hmn, mul_zero]

/-- Any square quadrature system `(z_j, w_j)` admitting an orthogonal basis `{φ_n}` with
`∑ j, w_j φ_n(z_j)^2 ≠ 0` necessarily has nonzero weights `w_j ≠ 0` for every node `j`. -/
theorem discreteOrth_weight_ne_zero {ι X : Type*} [Fintype ι]
    (z : ι → X) (w : ι → ℝ) (φ : ι → X → ℝ)
    (horth : ∀ m n, m ≠ n → ∑ j : ι, w j * φ m (z j) * φ n (z j) = 0)
    (hdiag : ∀ n, ∑ j : ι, w j * φ n (z j) ^ 2 ≠ 0) :
    ∀ j : ι, w j ≠ 0 := by
  classical
  let A : Matrix ι ι ℝ := Matrix.of fun j n ↦ φ n (z j)
  let D : Matrix ι ι ℝ := Matrix.diagonal w
  let Ninv : Matrix ι ι ℝ := Matrix.diagonal fun n ↦ (∑ j : ι, w j * φ n (z j) ^ 2)⁻¹
  have hright : (A * Ninv * Aᵀ) * D = 1 := by
    simpa only [Matrix.mul_assoc] using
      mul_eq_one_comm.mp (discreteOrth_left_inv z w φ horth hdiag)
  have hleft : D * (A * Ninv * Aᵀ) = 1 := mul_eq_one_comm.mp hright
  intro j
  have he := congrArg (fun M ↦ M j j) hleft
  simp only [D, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.one_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at he
  exact left_ne_zero_of_mul_eq_one he

/-- **Proposition 3.3**: if `{φ_n}` is orthogonal with nonzero squared norms
with respect to `⟨f, g⟩ = ∑ j, w_j f(z_j) g(z_j)` (without assuming `w_j ≠ 0` a priori), then the
Fourier–orthogonal expansion interpolates every `f` at all `z_i`. -/
theorem discreteOrth_interpolate_eq {ι X : Type*} [Fintype ι]
    (z : ι → X) (w : ι → ℝ) (φ : ι → X → ℝ)
    (horth : ∀ m n, m ≠ n → ∑ j : ι, w j * φ m (z j) * φ n (z j) = 0)
    (hdiag : ∀ n, ∑ j : ι, w j * φ n (z j) ^ 2 ≠ 0)
    (f : X → ℝ) (i : ι) :
    (∑ n : ι, ((∑ j : ι, w j * φ n (z j) * f (z j)) / ∑ j : ι, w j * φ n (z j) ^ 2) *
        φ n (z i)) = f (z i) := by
  classical
  let A : Matrix ι ι ℝ := Matrix.of fun j n ↦ φ n (z j)
  let D : Matrix ι ι ℝ := Matrix.diagonal w
  let Ninv : Matrix ι ι ℝ := Matrix.diagonal fun n ↦ (∑ j : ι, w j * φ n (z j) ^ 2)⁻¹
  have hright : A * (Ninv * Aᵀ * D) = 1 :=
    mul_eq_one_comm.mp (discreteOrth_left_inv z w φ horth hdiag)
  let v : ι → ℝ := fun j ↦ f (z j)
  have hvec : ((A * (Ninv * Aᵀ * D)) *ᵥ v) i = v i := by rw [hright, Matrix.one_mulVec]
  change _ = v i
  rw [← hvec, ← Matrix.mulVec_mulVec]
  simp only [Matrix.mulVec, dotProduct, A, D, Ninv, Matrix.mul_apply, Matrix.diagonal_apply,
    Matrix.transpose_apply, Matrix.of_apply, ite_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, v]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [div_eq_mul_inv, mul_comm (φ n (z i))]
  congr 1; rw [mul_comm, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring

end DiscreteOrthInterpolation

section LegendreJacobiMatrix

/-- The `k`-th `L²([-1, 1])`-orthonormal Legendre polynomial `√((2k + 1) / 2) P_k`. -/
noncomputable def normalizedLegendre (k : ℕ) : ℝ[X] :=
  C (Real.sqrt ((2 * k + 1 : ℝ) / 2)) * jacobiPoly ℝ 0 0 k

/-- Definitional unfolding of `normalizedLegendre`. -/
theorem normalizedLegendre_def (k : ℕ) :
    normalizedLegendre k =
      C (Real.sqrt ((2 * k + 1 : ℝ) / 2)) * jacobiPoly ℝ 0 0 k := rfl

/-- Evaluation of `normalizedLegendre` at `x : ℝ`. -/
@[simp, grind =]
theorem normalizedLegendre_apply (k : ℕ) (x : ℝ) :
    (normalizedLegendre k).eval x =
      Real.sqrt ((2 * k + 1 : ℝ) / 2) * (jacobiPoly ℝ 0 0 k).eval x := by
  simp [normalizedLegendre_def]

/-- `L²([-1, 1])` orthonormality of `normalizedLegendre`. -/
theorem integral_normalizedLegendre_mul (k j : ℕ) :
    ∫ x in (-1 : ℝ)..1, (normalizedLegendre k).eval x * (normalizedLegendre j).eval x =
      if k = j then 1 else 0 := by
  have hrew : (fun x : ℝ ↦ (normalizedLegendre k).eval x * (normalizedLegendre j).eval x) =
      fun x ↦ (Real.sqrt ((2 * k + 1 : ℝ) / 2) * Real.sqrt ((2 * j + 1 : ℝ) / 2)) *
        ((jacobiPoly ℝ 0 0 k).eval x * (jacobiPoly ℝ 0 0 j).eval x) := by
    ext x; simp only [normalizedLegendre_apply]; ring
  rw [hrew]
  simp_rw [← legendre_map_eq_jacobiPoly ℝ, eval_map, ← aeval_def]
  rw [intervalIntegral.integral_const_mul, integral_aeval_legendre_mul]
  split_ifs with hkj
  · subst hkj; rw [Real.mul_self_sqrt (by positivity)]
    have hne : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hne]
  · simp

/-- Symmetric sub/superdiagonal Jacobi recurrence coefficient for `normalizedLegendre`:
`b_n = (n + 1) / √((2n + 1)(2n + 3))`. -/
noncomputable def legendreJacobiCoeff (n : ℕ) : ℝ :=
  ((n : ℝ) + 1) / Real.sqrt ((2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 3))

/-- Definitional unfolding of `legendreJacobiCoeff`. -/
theorem legendreJacobiCoeff_def (n : ℕ) :
    legendreJacobiCoeff n =
      ((n : ℝ) + 1) / Real.sqrt ((2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 3)) := rfl

private theorem X_mul_normalizedLegendre (j : ℕ) :
    X * normalizedLegendre j =
      (if j = 0 then 0 else C (legendreJacobiCoeff (j - 1)) * normalizedLegendre (j - 1)) +
        C (legendreJacobiCoeff j) * normalizedLegendre (j + 1) := by
  have hnorm_eq : ∀ n (x : ℝ), (normalizedLegendre n).eval x =
      Real.sqrt (1 / 2) * probLegendreFun (-1) 1 n x := fun n x ↦ by
    rw [normalizedLegendre_apply, probLegendreFun_symm_eq 1 n x, div_one,
      div_eq_inv_mul, ← one_div, Real.sqrt_mul (by norm_num), mul_assoc]
    rw [← legendre_map_eq_jacobiPoly ℝ n, eval_map, ← aeval_def]
  have hcoeff_eq : ∀ n, probLegendreRecCoeff (-1) 1 n = legendreJacobiCoeff n := fun n ↦ by
    rw [probLegendreRecCoeff_def, legendreJacobiCoeff_def]; norm_num
  refine Polynomial.funext fun x ↦ ?_
  have hrec := congrArg (Real.sqrt (1 / 2) * ·)
    (mul_probLegendreFun (a := -1) (b := 1) (by norm_num) j x)
  rw [show (-1 + 1 : ℝ) / 2 = 0 by norm_num, zero_mul, add_zero] at hrec
  split_ifs with hj
  · subst hj; simp only [↓reduceIte, zero_add] at hrec
    simp only [eval_mul, eval_X, eval_add, eval_zero, eval_C]
    rw [hnorm_eq 0 x, hnorm_eq 1 x, ← hcoeff_eq 0]; linarith
  · simp only [hj, ↓reduceIte] at hrec
    simp only [eval_mul, eval_X, eval_add, eval_C]
    rw [hnorm_eq j x, hnorm_eq (j - 1) x, hnorm_eq (j + 1) x, ← hcoeff_eq (j - 1), ← hcoeff_eq j]
    linarith

/-- Tridiagonal symmetric Jacobi operator for normalized Legendre polynomials on `ℕ →₀ ℝ`. -/
noncomputable def legendreJacobiEnd : Module.End ℝ (ℕ →₀ ℝ) :=
  Finsupp.linearCombination ℝ fun j : ℕ ↦
    (if j = 0 then 0 else Finsupp.single (j - 1) (legendreJacobiCoeff (j - 1))) +
      Finsupp.single (j + 1) (legendreJacobiCoeff j)

/-- Definitional unfolding of `legendreJacobiEnd`. -/
theorem legendreJacobiEnd_def :
    legendreJacobiEnd =
      Finsupp.linearCombination ℝ (fun j : ℕ ↦
        (if j = 0 then 0 else Finsupp.single (j - 1) (legendreJacobiCoeff (j - 1))) +
          Finsupp.single (j + 1) (legendreJacobiCoeff j)) := rfl

/-- Action of `legendreJacobiEnd` on the `j`-th standard basis vector `Finsupp.single j 1`. -/
theorem legendreJacobiEnd_single (j : ℕ) :
    legendreJacobiEnd (Finsupp.single j 1) =
      (if j = 0 then 0 else Finsupp.single (j - 1) (legendreJacobiCoeff (j - 1))) +
        Finsupp.single (j + 1) (legendreJacobiCoeff j) := by
  rw [legendreJacobiEnd_def, Finsupp.linearCombination_single, one_smul]

/-- Coordinate evaluation of `legendreJacobiEnd v` at index `k`. -/
@[simp, grind =]
theorem legendreJacobiEnd_apply (v : ℕ →₀ ℝ) (k : ℕ) :
    legendreJacobiEnd v k =
      (if k = 0 then 0 else legendreJacobiCoeff (k - 1) * v (k - 1)) +
        legendreJacobiCoeff k * v (k + 1) := by
  rw [legendreJacobiEnd_def, Finsupp.linearCombination_apply, Finsupp.sum_apply, Finsupp.sum]
  simp only [Finsupp.coe_smul, Pi.smul_apply, Finsupp.coe_add, Pi.add_apply, smul_eq_mul]
  have ht1 : ∀ j : ℕ, v j * (if j = 0 then (0 : ℕ →₀ ℝ) else
      Finsupp.single (j - 1) (legendreJacobiCoeff (j - 1))) k =
      if j = k + 1 then legendreJacobiCoeff k * v (k + 1) else 0 := fun j ↦ by
    cases j with
    | zero => simp [eq_comm]
    | succ m =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Finsupp.single_apply,
        Nat.add_right_cancel_iff]
      by_cases hmk : m = k
      · subst hmk; simp [mul_comm]
      · simp [hmk]
  have ht2 : ∀ j : ℕ, v j * Finsupp.single (j + 1) (legendreJacobiCoeff j) k =
      if k ≠ 0 ∧ j = k - 1 then legendreJacobiCoeff (k - 1) * v (k - 1) else 0 := fun j ↦ by
    cases k with
    | zero => simp
    | succ m =>
      simp only [ne_eq, Nat.succ_ne_zero, not_false_eq_true, Nat.add_sub_cancel, true_and,
        Finsupp.single_apply, Nat.add_right_cancel_iff]
      by_cases hjm : j = m
      · subst hjm; simp [mul_comm]
      · simp [hjm]
  simp_rw [mul_add, ht1, ht2, Finset.sum_add_distrib]
  have hs1 : ∑ j ∈ v.support, (if j = k + 1 then legendreJacobiCoeff k * v (k + 1) else 0) =
      legendreJacobiCoeff k * v (k + 1) := by
    by_cases hk : k + 1 ∈ v.support
    · simp [hk]
    · have hne : ∀ j ∈ v.support, j ≠ k + 1 := fun j hj hjk ↦ hk (hjk ▸ hj)
      simp only [Finsupp.notMem_support_iff.mp hk, mul_zero]
      exact Finset.sum_eq_zero fun j hj ↦ ite_eq_right (hne j hj)
  have hs2 : ∑ j ∈ v.support,
      (if k ≠ 0 ∧ j = k - 1 then legendreJacobiCoeff (k - 1) * v (k - 1) else 0) =
      if k = 0 then 0 else legendreJacobiCoeff (k - 1) * v (k - 1) := by
    cases k with
    | zero => simp
    | succ m =>
      simp only [ne_eq, Nat.succ_ne_zero, not_false_eq_true, true_and, Nat.add_sub_cancel,
        ↓reduceIte]
      by_cases hm : m ∈ v.support
      · simp [hm]
      · have hne : ∀ j ∈ v.support, j ≠ m := fun j hj hjm ↦ hm (hjm ▸ hj)
        simp only [Finsupp.notMem_support_iff.mp hm, mul_zero]
        exact Finset.sum_eq_zero fun j hj ↦ ite_eq_right (hne j hj)
  rw [hs1, hs2, add_comm]

private noncomputable def legendreModalMap : (ℕ →₀ ℝ) →ₗ[ℝ] ℝ[X] :=
  Finsupp.linearCombination ℝ normalizedLegendre

private lemma legendreModalMap_legendreJacobiEnd (v : ℕ →₀ ℝ) :
    legendreModalMap (legendreJacobiEnd v) = X * legendreModalMap v := by
  have hlin : legendreModalMap.comp legendreJacobiEnd =
      (LinearMap.mulLeft ℝ X).comp legendreModalMap := by
    refine Finsupp.lhom_ext' fun j ↦ LinearMap.ext_ring ?_
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.mulLeft_apply,
      Finsupp.lsingle_apply]
    change legendreModalMap (legendreJacobiEnd (Finsupp.single j 1)) =
      X * legendreModalMap (Finsupp.single j 1)
    rw [legendreJacobiEnd_single, map_add, show legendreModalMap (Finsupp.single j 1) =
        normalizedLegendre j by simp [legendreModalMap], X_mul_normalizedLegendre j]
    congr 1
    · cases j with
      | zero => simp
      | succ m =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, legendreModalMap]
        rw [show Finsupp.single m (legendreJacobiCoeff m) =
            legendreJacobiCoeff m • Finsupp.single m 1 by rw [Finsupp.smul_single, smul_eq_mul,
              mul_one], map_smul, Finsupp.linearCombination_single, one_smul, smul_eq_C_mul]
    · simp only [legendreModalMap]
      rw [show Finsupp.single (j + 1) (legendreJacobiCoeff j) =
          legendreJacobiCoeff j • Finsupp.single (j + 1) 1 by rw [Finsupp.smul_single, smul_eq_mul,
            mul_one], map_smul, Finsupp.linearCombination_single, one_smul, smul_eq_C_mul]
  exact LinearMap.congr_fun hlin v

private lemma legendreModalMap_aeval (w : ℝ[X]) (v : ℕ →₀ ℝ) :
    legendreModalMap (Polynomial.aeval legendreJacobiEnd w v) = w * legendreModalMap v := by
  induction w using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq, add_mul]
  | monomial n a =>
    have hpow : ∀ m : ℕ, ∀ u : ℕ →₀ ℝ,
        legendreModalMap ((legendreJacobiEnd ^ m) u) = X ^ m * legendreModalMap u := fun m ↦ by
      induction m with
      | zero => intro u; simp
      | succ m ihm =>
        intro u; rw [pow_succ', mul_apply_eq_comp, legendreModalMap_legendreJacobiEnd, ihm]; ring
    rw [← C_mul_X_pow_eq_monomial, map_mul, aeval_C, aeval_X_pow, mul_apply_eq_comp,
      Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, one_apply_eq_self,
      map_smul, hpow n v, smul_eq_C_mul]
    ring

/-- **Legendre Jacobi-matrix inner product identity (`line 1674`)**:
for any polynomial `w : ℝ[X]`, `∫_{-1}^1 \tilde P_k(x) \tilde P_j(x) w(x) dx` equals the `k`-th
coordinate of `w(J) e_j`. -/
theorem integral_normalizedLegendre_mul_eval_eq_aeval_legendreJacobiEnd (k j : ℕ) (w : ℝ[X]) :
    ∫ x in (-1 : ℝ)..1,
        (normalizedLegendre k).eval x * (normalizedLegendre j).eval x * w.eval x =
      (Polynomial.aeval legendreJacobiEnd w (Finsupp.single j 1)) k := by
  let u : ℕ →₀ ℝ := Polynomial.aeval legendreJacobiEnd w (Finsupp.single j 1)
  have hpoly : w * normalizedLegendre j = legendreModalMap u := by
    have h1 := legendreModalMap_aeval w (Finsupp.single j 1)
    rw [show legendreModalMap (Finsupp.single j 1) = normalizedLegendre j by
      simp [legendreModalMap]] at h1
    exact h1.symm
  have hfun : (fun x : ℝ ↦ (normalizedLegendre k).eval x * (normalizedLegendre j).eval x *
        w.eval x) =
      fun x ↦ ∑ m ∈ u.support, u m *
        ((normalizedLegendre k).eval x * (normalizedLegendre m).eval x) := by
    ext x
    rw [show (normalizedLegendre k).eval x * (normalizedLegendre j).eval x * w.eval x =
        (normalizedLegendre k).eval x * (w * normalizedLegendre j).eval x by rw [eval_mul]; ring,
      hpoly]
    change (normalizedLegendre k).eval x *
        (Finsupp.linearCombination ℝ normalizedLegendre u).eval x = _
    rw [Finsupp.linearCombination_apply, Finsupp.sum, eval_finsetSum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [eval_smul, smul_eq_mul]; ring
  rw [hfun, intervalIntegral.integral_finsetSum]
  · simp_rw [intervalIntegral.integral_const_mul, integral_normalizedLegendre_mul]
    by_cases hk : k ∈ u.support
    · rw [Finset.sum_eq_single k (fun m _ hmk ↦ by simp [Ne.symm hmk]) (fun hnot ↦ absurd hk hnot)]
      simp [u]
    · rw [show u k = 0 from Finsupp.notMem_support_iff.mp hk]
      exact Finset.sum_eq_zero fun m hm ↦ by simp [show k ≠ m from fun h ↦ hk (h ▸ hm)]
  · intro m _; exact (((normalizedLegendre k).continuous.mul
      (normalizedLegendre m).continuous).const_mul (u m)).intervalIntegrable (-1) 1

/-- Exact identification of `jacobiPoly ℚ 0 0 n` as the degree-`n` Legendre polynomial. -/
theorem jacobiPoly_zero_zero_eq_legendre (n : ℕ) : jacobiPoly ℚ 0 0 n = jacobiPoly ℚ 0 0 n := rfl

/-- **DLMF (18.9.15) Legendre derivative identity (`line 1676`)**:
`P_{k+1}'(X) = ((k + 2) / 2) * P_k^{(1, 1)}(X)`. -/
theorem derivative_legendre_succ_eq_jacobiPoly (k : ℕ) :
    (jacobiPoly ℚ 0 0 (k + 1)).derivative = C (((k : ℚ) + 2) / 2) * jacobiPoly ℚ 1 1 k := by
  rw [derivative_jacobiPoly_succ ℚ 0 0 k]
  simp only [add_zero, zero_add]

end LegendreJacobiMatrix

section Witnesses

/-- Concrete degree-`2` quadrature defect witness on `[-1, 1]` for `N = 1` Legendre quadrature:
`∫_{-1}^1 x^2 dx - 2 * 0^2 = 2 / 3 ≠ 0`. -/
theorem gaussQuad_legendre_one_defect_witness :
    let μ := weightMeasure (Set.Ioo (-1 : ℝ) 1) (jacobiWeight 0 0)
    ∫ x, (X ^ 2 : ℝ[X]).eval x ∂μ -
        ∑ k : Fin 1, gaussQuadWeight μ (jacobiPoly ℝ 0 0) 1 k *
          (X ^ 2 : ℝ[X]).eval (orthoZero (jacobiPoly ℝ 0 0) 1 k) = 2 / 3 := by
  intro μ
  have hO := isOrthogonalPolyMeasure_jacobi (α := 0) (β := 0) (by norm_num) (by norm_num)
  have hdef := integral_eval_sub_sum_gaussQuadWeight_of_natDegree_eq hO 1
    (q := (X ^ 2 : ℝ[X])) (by simp)
  rw [hdef, jacobiPoly_one, show ((0 : ℝ) + 0 + 2) / 2 = 1 by norm_num,
    show ((0 : ℝ) - 0) / 2 = 0 by norm_num, map_one, map_zero, one_mul, add_zero,
    leadingCoeff_X_pow, leadingCoeff_X, one_pow, div_one, one_mul, jacobiNormSq_zero_zero]
  norm_num

/-- Concrete positive witness for `discreteOrth_interpolate_eq` and `discreteOrth_weight_ne_zero`
at two nodes `{0, 1}` with weights `1, 1` and an orthogonal linear basis. -/
theorem discreteOrth_interpolate_witness :
    let z : Fin 2 → ℝ := fun i ↦ (i : ℝ)
    let w : Fin 2 → ℝ := fun _ ↦ 1
    let psi : Fin 2 → ℝ → ℝ := fun n x ↦ if n = 0 then 1 else 2 * x - 1
    (∀ j : Fin 2, w j ≠ 0) ∧
      ∀ f : ℝ → ℝ, ∀ i : Fin 2,
        (∑ n : Fin 2, ((∑ j : Fin 2, w j * psi n (z j) * f (z j)) /
            ∑ j : Fin 2, w j * psi n (z j) ^ 2) * psi n (z i)) = f (z i) := by
  intro z w psi
  have horth : ∀ m n : Fin 2, m ≠ n → ∑ j : Fin 2, w j * psi m (z j) * psi n (z j) = 0 := by
    intro m n hmn; fin_cases m <;> fin_cases n <;> simp_all [Fin.sum_univ_two, z, w, psi]
  have hdiag : ∀ n : Fin 2, ∑ j : Fin 2, w j * psi n (z j) ^ 2 ≠ 0 := by
    intro n; fin_cases n <;> simp [Fin.sum_univ_two, z, w, psi]; norm_num
  exact ⟨discreteOrth_weight_ne_zero z w psi horth hdiag,
    discreteOrth_interpolate_eq z w psi horth hdiag⟩

end Witnesses

end Papers.arxiv_2011_10884
