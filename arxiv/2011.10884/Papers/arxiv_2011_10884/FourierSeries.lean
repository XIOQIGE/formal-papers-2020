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

public import Papers.arxiv_2011_10884.OrthogonalBasis
public import TauCeti.MeasureTheory.Function.PolynomialMemLp

import TauCeti.Analysis.InnerProductSpace.PolynomialCompleteness

/-!
# Fourier Orthogonal Partial Sums and `L²` Convergence on Planar Cubic Curves

Formalizes Section 2.3 (Theorem 2.3, Eq. (2.11), Corollary 2.4) of Fasondini,
Olver, and Xu, *Orthogonal polynomials on planar cubic curves*
(`paper_OPs_cubic.tex`, lines 545–772).

## Main declarations

- `uniFourierPartialSum`, `uniFourierPartialSum_def`, `uniFourierPartialSum_zero`,
  `uniFourierPartialSum_succ`: univariate Fourier orthogonal partial sums `s_n(w; g)`.
- `curveFourierCoeff`, `curveFourierCoeff_def`, `curveFourierPartialSum`,
  `curveFourierPartialSum_def`, `curveFourierPartialSum_zero`, `curveFourierPartialSum_succ`:
  cubic curve Fourier orthogonal partial sums `S_n(w; f)`.
- `curveFourierPartialSum_eq_even_add_odd_zero`,
  `curveFourierPartialSum_eq_even_add_odd_even`,
  `curveFourierPartialSum_eq_even_add_odd_odd`,
  `integral_curveEval_curveFourierPartialSum_sq_even`,
  `integral_curveEval_curveFourierPartialSum_sq_odd`: splitting of `S_n(w; f)` into `s_{n_e}(f_e)`
  and `y s_{n_o}(f_o)` and Parseval norm identities (Theorem 2.3, Eq. (2.11)).
- `denseRange_polynomialEvalLp_iff`, `tendsto_integral_sub_uniFourierPartialSum_sq`,
  `tendsto_integral_sub_curveFourierPartialSum_sq`,
  `denseRange_polynomialEvalLp_of_exists_integrable_exp`,
  `tendsto_integral_sub_curveFourierPartialSum_sq_of_exists_integrable_exp`:
  `L²(γ, w)` convergence under polynomial density (Corollary 2.4) and its exponential-moment
  specialization.

## Source correspondence

- `paper_OPs_cubic.tex` §2.3 (Theorem 2.3, Eq. (2.11), Corollary 2.4):
  `uniFourierPartialSum`, `curveFourierPartialSum`,
  `curveFourierPartialSum_eq_even_add_odd_even`, `curveFourierPartialSum_eq_even_add_odd_odd`,
  `integral_curveEval_curveFourierPartialSum_sq_even`,
  `integral_curveEval_curveFourierPartialSum_sq_odd`,
  `tendsto_integral_sub_curveFourierPartialSum_sq`.

## Formalization notes

- **Partial sum notation clarifications (`lines 577, 680–684`)**: Line 577 prints
  `\wh f_{1,2} Y_{1,1}` for `\wh f_{1,1} Y_{1,1}`; line 680 prints `G_{3k+1}` for `F_{3k}`;
  line 683 prints upper limit `3m + 1` for `3m`; line 684 prints `s_{3m-2}(w; f_o, x)` for
  `s_{3m-2}(\phi w; f_o, x)`. Line 747 prints `s_n(w; f_o)` for `s_n(\phi w; f_o)`.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory Polynomial

namespace Papers.arxiv_2011_10884

private lemma algebraMap_C_mul_fs (φ : ℝ[X]) (c : ℝ) (r : ℝ[X]) :
    algebraMap ℝ[X] (CoordinateRing φ) (C c * r) =
      c • algebraMap ℝ[X] (CoordinateRing φ) r := by
  rw [map_mul, ← Polynomial.algebraMap_eq,
    ← IsScalarTower.algebraMap_apply ℝ ℝ[X] (CoordinateRing φ), ← Algebra.smul_def]

private lemma ae_nonneg_nonnegDomain_fs {μ : Measure ℝ} {φ : ℝ[X]}
    (hsupp : μ (nonnegDomain φ)ᶜ = 0) : ∀ᵐ x ∂μ, 0 ≤ φ.eval x :=
  (ae_iff.mpr hsupp).mono fun _ hx ↦ mem_nonnegDomain_iff.mp hx

private lemma sum_fin_orthSpaceDim_two_fs {α : Type*} [AddCommMonoid α]
    (g : Fin (orthSpaceDim 1) → α) :
    ∑ i : Fin (orthSpaceDim 1), g i = g 0 + g 1 := by
  change ∑ i : Fin 2, g (i.cast orthSpaceDim_one.symm) =
    g ((0 : Fin 2).cast orthSpaceDim_one.symm) + g ((1 : Fin 2).cast orthSpaceDim_one.symm)
  exact Fin.sum_univ_two (fun i : Fin 2 ↦ g (i.cast orthSpaceDim_one.symm))

/-! ### Fourier Orthogonal Partial Sums and `L²` Convergence (`thm:partsums`, `cor:psumconv`) -/

section FourierPartialSums

/-- Univariate `n`-th Fourier orthogonal partial sum `s_n(w; g) = ∑_{k=0}^n \wh g_k p_k`
(`line 554`). -/
def uniFourierPartialSum (μ : Measure ℝ) (p : ℕ → ℝ[X]) (h : ℕ → ℝ) (n : ℕ)
    (g : ℝ → ℝ) : ℝ[X] :=
  ∑ k ∈ Finset.range (n + 1), C ((∫ x, g x * (p k).eval x ∂μ) / h k) * p k

/-- Definitional unfolding of `uniFourierPartialSum`. -/
theorem uniFourierPartialSum_def (μ : Measure ℝ) (p : ℕ → ℝ[X]) (h : ℕ → ℝ) (n : ℕ)
    (g : ℝ → ℝ) :
    uniFourierPartialSum μ p h n g =
      ∑ k ∈ Finset.range (n + 1), C ((∫ x, g x * (p k).eval x ∂μ) / h k) * p k := rfl

/-- `s_0(w; g) = \wh g_0 p_0`. -/
@[simp] theorem uniFourierPartialSum_zero (μ : Measure ℝ) (p : ℕ → ℝ[X]) (h : ℕ → ℝ)
    (g : ℝ → ℝ) :
    uniFourierPartialSum μ p h 0 g = C ((∫ x, g x * (p 0).eval x ∂μ) / h 0) * p 0 := by
  simp [uniFourierPartialSum_def]

/-- Successor identity `s_{n+1}(w; g) = s_n(w; g) + \wh g_{n+1} p_{n+1}`. -/
theorem uniFourierPartialSum_succ (μ : Measure ℝ) (p : ℕ → ℝ[X]) (h : ℕ → ℝ) (n : ℕ)
    (g : ℝ → ℝ) :
    uniFourierPartialSum μ p h (n + 1) g =
      uniFourierPartialSum μ p h n g +
        C ((∫ x, g x * (p (n + 1)).eval x ∂μ) / h (n + 1)) * p (n + 1) := by
  simp [uniFourierPartialSum_def, Finset.sum_range_succ]

/-- Curve Fourier coefficient `\wh f_{k, i} = ⟨f, Y_{k, i}⟩_{γ, w} / H_{k, i}` (`line 568`). -/
def curveFourierCoeff (φ : ℝ[X]) (μ : Measure ℝ) (p q : ℕ → ℝ[X]) (hp hq : ℕ → ℝ)
    (f : ℝ × ℝ → ℝ) (k : ℕ) (i : Fin (orthSpaceDim k)) : ℝ :=
  (∫ pt, f pt * curveEval φ (curveOrthBasis φ p q k i) pt ∂(curveMeasure φ μ)) /
    curveOrthNormSq hp hq k i

/-- Definitional unfolding of `curveFourierCoeff`. -/
theorem curveFourierCoeff_def (φ : ℝ[X]) (μ : Measure ℝ) (p q : ℕ → ℝ[X]) (hp hq : ℕ → ℝ)
    (f : ℝ × ℝ → ℝ) (k : ℕ) (i : Fin (orthSpaceDim k)) :
    curveFourierCoeff φ μ p q hp hq f k i =
      (∫ pt, f pt * curveEval φ (curveOrthBasis φ p q k i) pt ∂(curveMeasure φ μ)) /
        curveOrthNormSq hp hq k i := rfl

/-- `n`-th Fourier orthogonal partial sum `S_n(w; f)` on the cubic curve (`line 577`). -/
def curveFourierPartialSum (φ : ℝ[X]) (μ : Measure ℝ) (p q : ℕ → ℝ[X]) (hp hq : ℕ → ℝ)
    (n : ℕ) (f : ℝ × ℝ → ℝ) : CoordinateRing φ :=
  ∑ k ∈ Finset.range (n + 1), ∑ i : Fin (orthSpaceDim k),
    curveFourierCoeff φ μ p q hp hq f k i • curveOrthBasis φ p q k i

/-- Definitional unfolding of `curveFourierPartialSum`. -/
theorem curveFourierPartialSum_def (φ : ℝ[X]) (μ : Measure ℝ) (p q : ℕ → ℝ[X]) (hp hq : ℕ → ℝ)
    (n : ℕ) (f : ℝ × ℝ → ℝ) :
    curveFourierPartialSum φ μ p q hp hq n f =
      ∑ k ∈ Finset.range (n + 1), ∑ i : Fin (orthSpaceDim k),
        curveFourierCoeff φ μ p q hp hq f k i • curveOrthBasis φ p q k i := rfl

/-- `S_0(w; f) = \wh f_0 Y_0`. -/
theorem curveFourierPartialSum_zero (φ : ℝ[X]) (μ : Measure ℝ) (p q : ℕ → ℝ[X]) (hp hq : ℕ → ℝ)
    (f : ℝ × ℝ → ℝ) :
    curveFourierPartialSum φ μ p q hp hq 0 f =
      curveFourierCoeff φ μ p q hp hq f 0 0 • curveOrthBasis φ p q 0 0 := by
  rw [curveFourierPartialSum_def, Finset.range_one, Finset.sum_singleton]
  change ∑ i : Fin 1, curveFourierCoeff φ μ p q hp hq f 0 (i.cast orthSpaceDim_zero.symm) •
    curveOrthBasis φ p q 0 (i.cast orthSpaceDim_zero.symm) = _
  rw [Fin.sum_univ_one]; rfl

/-- Successor identity `S_{n+1}(w; f) = S_n(w; f) + ∑_i \wh f_{n+1, i} Y_{n+1, i}`. -/
theorem curveFourierPartialSum_succ (φ : ℝ[X]) (μ : Measure ℝ) (p q : ℕ → ℝ[X]) (hp hq : ℕ → ℝ)
    (n : ℕ) (f : ℝ × ℝ → ℝ) :
    curveFourierPartialSum φ μ p q hp hq (n + 1) f =
      curveFourierPartialSum φ μ p q hp hq n f +
        ∑ i : Fin (orthSpaceDim (n + 1)),
          curveFourierCoeff φ μ p q hp hq f (n + 1) i • curveOrthBasis φ p q (n + 1) i := by
  simp [curveFourierPartialSum_def, Finset.sum_range_succ]

private lemma integral_mul_curveEval_algebraMap {φ : ℝ[X]} {μ : Measure ℝ}
    (hμ : HasFiniteMoments μ) (hsupp : μ (nonnegDomain φ)ᶜ = 0)
    {f : ℝ × ℝ → ℝ} (hf : MemLp f 2 (curveMeasure φ μ)) (r : ℝ[X]) :
    ∫ pt, f pt * curveEval φ (algebraMap ℝ[X] (CoordinateRing φ) r) pt ∂(curveMeasure φ μ) =
      2 * ∫ x, curveEvenPart φ f x * r.eval x ∂μ := by
  have hint : Integrable (fun pt : ℝ × ℝ ↦
      f pt * curveEval φ (algebraMap ℝ[X] (CoordinateRing φ) r) pt) (curveMeasure φ μ) := by
    simpa only [Pi.mul_def] using hf.integrable_mul
      (memLp_two_curveEval hμ hsupp (algebraMap ℝ[X] (CoordinateRing φ) r))
  have hbr := integrable_curveMeasure_iff.mp hint
  rw [integral_curveMeasure hint, ← integral_add hbr.1 hbr.2, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only [Pi.add_apply]; simp only [curveEval_algebraMap, curveEvenPart_apply]; ring

private lemma integral_mul_curveEval_algebraMap_mul_y {φ : ℝ[X]} {μ : Measure ℝ}
    (hμ : HasFiniteMoments μ) (hsupp : μ (nonnegDomain φ)ᶜ = 0)
    {f : ℝ × ℝ → ℝ} (hf : MemLp f 2 (curveMeasure φ μ)) (s : ℝ[X]) :
    ∫ pt, f pt * curveEval φ (algebraMap ℝ[X] (CoordinateRing φ) s * y φ) pt
        ∂(curveMeasure φ μ) =
      2 * ∫ x, curveOddPart φ f x * s.eval x ∂(mulWeightMeasure μ φ) := by
  have hint : Integrable (fun pt : ℝ × ℝ ↦
      f pt * curveEval φ (algebraMap ℝ[X] (CoordinateRing φ) s * y φ) pt) (curveMeasure φ μ) := by
    simpa only [Pi.mul_def] using hf.integrable_mul
      (memLp_two_curveEval hμ hsupp (algebraMap ℝ[X] (CoordinateRing φ) s * y φ))
  have hbr := integrable_curveMeasure_iff.mp hint
  rw [integral_curveMeasure hint, ← integral_add hbr.1 hbr.2,
    integral_mulWeightMeasure (ae_nonneg_nonnegDomain_fs hsupp), ← integral_const_mul]
  refine integral_congr_ae ((ae_nonneg_nonnegDomain_fs hsupp).mono fun x hx ↦ ?_)
  dsimp only [Pi.add_apply]; simp only [curveEval_algebraMap_mul_y, curveOddPart_apply]
  rcases eq_or_lt_of_le hx with h0 | hpos
  · simp [← h0]
  · have hs : Real.sqrt (φ.eval x) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    have hsq : Real.sqrt (φ.eval x) * Real.sqrt (φ.eval x) = φ.eval x := Real.mul_self_sqrt hx
    field_simp [hs]
    linear_combination (f (x, Real.sqrt (φ.eval x)) - f (x, -Real.sqrt (φ.eval x))) *
      s.eval x * hsq

private lemma curveFourierCoeff_even_term {φ : ℝ[X]} {μ : Measure ℝ} {p q : ℕ → ℝ[X]}
    {hp hq : ℕ → ℝ} (hOp : IsOrthogonalPolyMeasure μ p hp)
    (hsupp : μ (nonnegDomain φ)ᶜ = 0) {f : ℝ × ℝ → ℝ} (hf : MemLp f 2 (curveMeasure φ μ))
    {k : ℕ} {i : Fin (orthSpaceDim k)} {j : ℕ}
    (hB : curveOrthBasis φ p q k i = algebraMap ℝ[X] (CoordinateRing φ) (p j))
    (hH : curveOrthNormSq hp hq k i = 2 * hp j) :
    curveFourierCoeff φ μ p q hp hq f k i • curveOrthBasis φ p q k i =
      algebraMap ℝ[X] (CoordinateRing φ)
        (C ((∫ x, curveEvenPart φ f x * (p j).eval x ∂μ) / hp j) * p j) := by
  rw [curveFourierCoeff_def, hB, hH,
    integral_mul_curveEval_algebraMap hOp.hasFiniteMoments hsupp hf,
    mul_div_mul_left _ _ two_ne_zero, algebraMap_C_mul_fs]

private lemma curveFourierCoeff_odd_term {φ : ℝ[X]} {μ : Measure ℝ} {p q : ℕ → ℝ[X]}
    {hp hq : ℕ → ℝ} (hOp : IsOrthogonalPolyMeasure μ p hp)
    (hsupp : μ (nonnegDomain φ)ᶜ = 0) {f : ℝ × ℝ → ℝ} (hf : MemLp f 2 (curveMeasure φ μ))
    {k : ℕ} {i : Fin (orthSpaceDim k)} {j : ℕ}
    (hB : curveOrthBasis φ p q k i = algebraMap ℝ[X] (CoordinateRing φ) (q j) * y φ)
    (hH : curveOrthNormSq hp hq k i = 2 * hq j) :
    curveFourierCoeff φ μ p q hp hq f k i • curveOrthBasis φ p q k i =
      algebraMap ℝ[X] (CoordinateRing φ)
        (C ((∫ x, curveOddPart φ f x * (q j).eval x ∂(mulWeightMeasure μ φ)) / hq j) * q j) *
        y φ := by
  rw [curveFourierCoeff_def, hB, hH,
    integral_mul_curveEval_algebraMap_mul_y hOp.hasFiniteMoments hsupp hf,
    mul_div_mul_left _ _ two_ne_zero, ← smul_mul_assoc, algebraMap_C_mul_fs]

private lemma sum_fin_orthSpaceDim_three {φ : ℝ[X]} {n : ℕ} (hn : orthSpaceDim n = 3)
    (g : Fin (orthSpaceDim n) → CoordinateRing φ) :
    ∑ i : Fin (orthSpaceDim n), g i =
      g ⟨0, by omega⟩ + g ⟨1, by omega⟩ + g ⟨2, by omega⟩ := by
  have h1 : ∀ (k : ℕ) (hk : k = 3) (f : Fin k → CoordinateRing φ),
      ∑ i : Fin k, f i = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ := by
    intro k hk f; subst hk; rw [Fin.sum_univ_three]; rfl
  exact h1 (orthSpaceDim n) hn g

private lemma curveOrthBasis_two_mul_succ (φ : ℝ[X]) (p q : ℕ → ℝ[X]) {n k : ℕ}
    (hn : n = 2 * (k + 1)) (i : Fin (orthSpaceDim n)) :
    curveOrthBasis φ p q n i =
      ![algebraMap ℝ[X] (CoordinateRing φ) (p ((3 * k + 1) + 1 + 1)),
        algebraMap ℝ[X] (CoordinateRing φ) (p ((3 * k + 1) + 1)),
        algebraMap ℝ[X] (CoordinateRing φ) (q (3 * k + 1)) * y φ]
        (i.cast (orthSpaceDim_of_two_le (by omega))) := by
  subst hn; rw [congrFun (curveOrthBasis_even φ p q (by omega)) i]
  rw [show 3 * (k + 1) - 1 = (3 * k + 1) + 1 by omega,
    show 3 * (k + 1) - 2 = 3 * k + 1 by omega,
    show 3 * (k + 1) = (3 * k + 1) + 1 + 1 by omega]

private lemma curveOrthNormSq_two_mul_succ (hp hq : ℕ → ℝ) {n k : ℕ}
    (hn : n = 2 * (k + 1)) (i : Fin (orthSpaceDim n)) :
    curveOrthNormSq hp hq n i =
      ![2 * hp ((3 * k + 1) + 1 + 1), 2 * hp ((3 * k + 1) + 1), 2 * hq (3 * k + 1)]
        (i.cast (orthSpaceDim_of_two_le (by omega))) := by
  subst hn; rw [congrFun (curveOrthNormSq_even hp hq (by omega)) i]
  rw [show 3 * (k + 1) - 1 = (3 * k + 1) + 1 by omega,
    show 3 * (k + 1) - 2 = 3 * k + 1 by omega,
    show 3 * (k + 1) = (3 * k + 1) + 1 + 1 by omega]

private lemma curveOrthBasis_two_mul_succ_add_one (φ : ℝ[X]) (p q : ℕ → ℝ[X]) {n k : ℕ}
    (hn : n = 2 * (k + 1) + 1) (i : Fin (orthSpaceDim n)) :
    curveOrthBasis φ p q n i =
      ![algebraMap ℝ[X] (CoordinateRing φ) (p ((3 * k + 1) + 1 + 1 + 1)),
        algebraMap ℝ[X] (CoordinateRing φ) (q ((3 * k + 1) + 1 + 1)) * y φ,
        algebraMap ℝ[X] (CoordinateRing φ) (q ((3 * k + 1) + 1)) * y φ]
        (i.cast (orthSpaceDim_of_two_le (by omega))) := by
  subst hn; rw [congrFun (curveOrthBasis_odd φ p q (by omega)) i]
  rw [show 3 * (k + 1) - 1 = (3 * k + 1) + 1 by omega,
    show 3 * (k + 1) + 1 = (3 * k + 1) + 1 + 1 + 1 by omega,
    show 3 * (k + 1) = (3 * k + 1) + 1 + 1 by omega]

private lemma curveOrthNormSq_two_mul_succ_add_one (hp hq : ℕ → ℝ) {n k : ℕ}
    (hn : n = 2 * (k + 1) + 1) (i : Fin (orthSpaceDim n)) :
    curveOrthNormSq hp hq n i =
      ![2 * hp ((3 * k + 1) + 1 + 1 + 1), 2 * hq ((3 * k + 1) + 1 + 1),
        2 * hq ((3 * k + 1) + 1)]
        (i.cast (orthSpaceDim_of_two_le (by omega))) := by
  subst hn; rw [congrFun (curveOrthNormSq_odd hp hq (by omega)) i]
  rw [show 3 * (k + 1) - 1 = (3 * k + 1) + 1 by omega,
    show 3 * (k + 1) + 1 = (3 * k + 1) + 1 + 1 + 1 by omega,
    show 3 * (k + 1) = (3 * k + 1) + 1 + 1 by omega]

/-- **Theorem `thm:partsums` (`n = 0` base case)**:
`S_0(w; f)(x, y) = s_0(w; f_e)(x)`. -/
theorem curveFourierPartialSum_eq_even_add_odd_zero {φ : ℝ[X]} {μ : Measure ℝ}
    {p q : ℕ → ℝ[X]} {hp hq : ℕ → ℝ} (hOp : IsOrthogonalPolyMeasure μ p hp)
    (hsupp : μ (nonnegDomain φ)ᶜ = 0) {f : ℝ × ℝ → ℝ} (hf : MemLp f 2 (curveMeasure φ μ)) :
    curveFourierPartialSum φ μ p q hp hq 0 f =
      algebraMap ℝ[X] (CoordinateRing φ)
        (uniFourierPartialSum μ p hp 0 (curveEvenPart φ f)) := by
  rw [curveFourierPartialSum_zero, uniFourierPartialSum_zero]
  exact curveFourierCoeff_even_term hOp hsupp hf (curveOrthBasis_zero φ p q 0)
    (curveOrthNormSq_zero hp hq 0)

/-- **Theorem `thm:partsums` (odd partial sum, `line 608`)**:
`S_{2m+1}(w; f)(x, y) = s_{3m+1}(w; f_e)(x) + y * s_{3m}(φ w; f_o)(x)` for all `m : ℕ`. -/
theorem curveFourierPartialSum_eq_even_add_odd_odd {φ : ℝ[X]} {μ : Measure ℝ}
    {p q : ℕ → ℝ[X]} {hp hq : ℕ → ℝ} (hOp : IsOrthogonalPolyMeasure μ p hp)
    (hsupp : μ (nonnegDomain φ)ᶜ = 0) {f : ℝ × ℝ → ℝ} (hf : MemLp f 2 (curveMeasure φ μ))
    (m : ℕ) :
    curveFourierPartialSum φ μ p q hp hq (2 * m + 1) f =
      algebraMap ℝ[X] (CoordinateRing φ)
        (uniFourierPartialSum μ p hp (3 * m + 1) (curveEvenPart φ f)) +
      algebraMap ℝ[X] (CoordinateRing φ)
        (uniFourierPartialSum (mulWeightMeasure μ φ) q hq (3 * m) (curveOddPart φ f)) *
        y φ := by
  induction m with
  | zero =>
    have hB0 : curveOrthBasis φ p q 0 0 = algebraMap ℝ[X] (CoordinateRing φ) (p 0) :=
      curveOrthBasis_zero φ p q 0
    have hH0 : curveOrthNormSq hp hq 0 0 = 2 * hp 0 := curveOrthNormSq_zero hp hq 0
    rw [Nat.mul_zero, zero_add, curveFourierPartialSum_succ, curveFourierPartialSum_zero,
      sum_fin_orthSpaceDim_two_fs,
      curveFourierCoeff_even_term hOp hsupp hf hB0 hH0,
      curveFourierCoeff_even_term hOp hsupp hf (curveOrthBasis_one_zero φ p q)
        (curveOrthNormSq_one_zero hp hq),
      curveFourierCoeff_odd_term hOp hsupp hf (curveOrthBasis_one_one φ p q)
        (curveOrthNormSq_one_one hp hq),
      uniFourierPartialSum_succ, uniFourierPartialSum_zero,
      uniFourierPartialSum_zero, map_add]
    ring
  | succ m ih =>
    have h2m1 : 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 := by omega
    have h2m_eq : (2 * m + 1) + 1 = 2 * (m + 1) := by omega
    rw [h2m1, curveFourierPartialSum_succ, curveFourierPartialSum_succ, ih,
      sum_fin_orthSpaceDim_three (orthSpaceDim_of_two_le (by omega)),
      sum_fin_orthSpaceDim_three (orthSpaceDim_of_two_le (by omega)),
      curveFourierCoeff_even_term hOp hsupp hf
        (curveOrthBasis_two_mul_succ φ p q h2m_eq _)
        (curveOrthNormSq_two_mul_succ hp hq h2m_eq _),
      curveFourierCoeff_even_term hOp hsupp hf
        (curveOrthBasis_two_mul_succ φ p q h2m_eq _)
        (curveOrthNormSq_two_mul_succ hp hq h2m_eq _),
      curveFourierCoeff_odd_term hOp hsupp hf
        (curveOrthBasis_two_mul_succ φ p q h2m_eq _)
        (curveOrthNormSq_two_mul_succ hp hq h2m_eq _),
      curveFourierCoeff_even_term hOp hsupp hf
        (curveOrthBasis_two_mul_succ_add_one φ p q h2m1 _)
        (curveOrthNormSq_two_mul_succ_add_one hp hq h2m1 _),
      curveFourierCoeff_odd_term hOp hsupp hf
        (curveOrthBasis_two_mul_succ_add_one φ p q h2m1 _)
        (curveOrthNormSq_two_mul_succ_add_one hp hq h2m1 _),
      curveFourierCoeff_odd_term hOp hsupp hf
        (curveOrthBasis_two_mul_succ_add_one φ p q h2m1 _)
        (curveOrthNormSq_two_mul_succ_add_one hp hq h2m1 _),
      show 3 * (m + 1) + 1 = (3 * m + 1) + 1 + 1 + 1 by omega,
      show 3 * (m + 1) = (3 * m + 1) + 1 + 1 by omega,
      uniFourierPartialSum_succ _ p hp ((3 * m + 1) + 1 + 1),
      uniFourierPartialSum_succ _ p hp ((3 * m + 1) + 1),
      uniFourierPartialSum_succ _ p hp (3 * m + 1),
      uniFourierPartialSum_succ _ q hq ((3 * m + 1) + 1),
      uniFourierPartialSum_succ _ q hq (3 * m + 1),
      uniFourierPartialSum_succ _ q hq (3 * m)]
    simp only [map_add, add_mul]
    abel

/-- **Theorem `thm:partsums` (even partial sum, `line 607`)**:
For `1 ≤ m`, `S_{2m}(w; f)(x, y) = s_{3m}(w; f_e)(x) + y * s_{3m-2}(φ w; f_o)(x)`. -/
theorem curveFourierPartialSum_eq_even_add_odd_even {φ : ℝ[X]} {μ : Measure ℝ}
    {p q : ℕ → ℝ[X]} {hp hq : ℕ → ℝ} (hOp : IsOrthogonalPolyMeasure μ p hp)
    (hsupp : μ (nonnegDomain φ)ᶜ = 0) {f : ℝ × ℝ → ℝ} (hf : MemLp f 2 (curveMeasure φ μ))
    {m : ℕ} (hm : 1 ≤ m) :
    curveFourierPartialSum φ μ p q hp hq (2 * m) f =
      algebraMap ℝ[X] (CoordinateRing φ)
        (uniFourierPartialSum μ p hp (3 * m) (curveEvenPart φ f)) +
      algebraMap ℝ[X] (CoordinateRing φ)
        (uniFourierPartialSum (mulWeightMeasure μ φ) q hq (3 * m - 2) (curveOddPart φ f)) *
        y φ := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have h2k : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
  rw [h2k, curveFourierPartialSum_succ,
    curveFourierPartialSum_eq_even_add_odd_odd hOp hsupp hf k,
    sum_fin_orthSpaceDim_three (orthSpaceDim_of_two_le (by omega)),
    curveFourierCoeff_even_term hOp hsupp hf
      (curveOrthBasis_two_mul_succ φ p q h2k _)
      (curveOrthNormSq_two_mul_succ hp hq h2k _),
    curveFourierCoeff_even_term hOp hsupp hf
      (curveOrthBasis_two_mul_succ φ p q h2k _)
      (curveOrthNormSq_two_mul_succ hp hq h2k _),
    curveFourierCoeff_odd_term hOp hsupp hf
      (curveOrthBasis_two_mul_succ φ p q h2k _)
      (curveOrthNormSq_two_mul_succ hp hq h2k _)]
  have hsub2 : ((3 * k + 1) + 1 + 1) - 2 = 3 * k + 1 := by omega
  rw [show 3 * (k + 1) = (3 * k + 1) + 1 + 1 by omega, hsub2,
    uniFourierPartialSum_succ _ p hp ((3 * k + 1) + 1),
    uniFourierPartialSum_succ _ p hp (3 * k + 1),
    uniFourierPartialSum_succ _ q hq (3 * k)]
  simp only [map_add, add_mul]
  abel

private lemma memLp_eval_of_hasFiniteMoments {φ : ℝ[X]} {μ : Measure ℝ}
    (hμ : HasFiniteMoments μ) (hsupp : μ (nonnegDomain φ)ᶜ = 0) (r : ℝ[X]) :
    MemLp (fun x ↦ r.eval x) 2 μ := by
  have h1 := (memLp_curveMeasure_iff.mp (memLp_two_curveEval hμ hsupp
    (algebraMap ℝ[X] (CoordinateRing φ) r))).1
  rwa [show (fun x ↦ curveEval φ (algebraMap ℝ[X] (CoordinateRing φ) r)
      (x, Real.sqrt (φ.eval x))) = fun x ↦ r.eval x from
    funext fun x ↦ curveEval_algebraMap φ r _] at h1

private lemma integral_curveEval_add_mul_y_sq {φ : ℝ[X]} {μ : Measure ℝ}
    (hμ : HasFiniteMoments μ) (hsupp : μ (nonnegDomain φ)ᶜ = 0) (r s : ℝ[X]) :
    ∫ z, curveEval φ (algebraMap ℝ[X] (CoordinateRing φ) r +
        algebraMap ℝ[X] (CoordinateRing φ) s * y φ) z ^ 2 ∂(curveMeasure φ μ) =
      2 * ∫ x, r.eval x ^ 2 ∂μ + 2 * ∫ x, s.eval x ^ 2 ∂(mulWeightMeasure μ φ) := by
  have hr_mem : MemLp (fun x ↦ r.eval x) 2 μ := memLp_eval_of_hasFiniteMoments hμ hsupp r
  have hs_mem : MemLp (fun x ↦ s.eval x) 2 (mulWeightMeasure μ φ) := by
    have hφ0 := ae_nonneg_nonnegDomain_fs hsupp
    refine (memLp_two_iff_integrable_sq
      (s.continuous.aestronglyMeasurable.mono_ac
        (mulWeightMeasure_def μ φ ▸ withDensity_absolutelyContinuous _ _))).2 ?_
    rw [integrable_mulWeightMeasure_iff hφ0]
    exact (integrable_eval_of_hasFiniteMoments hμ (φ * s ^ 2)).congr
      (Filter.Eventually.of_forall fun x ↦ by simp [eval_mul, eval_pow])
  have h := integral_sub_curveAdd_sq_eq hsupp (f := 0) (g_e := fun x ↦ r.eval x)
    (g_o := fun x ↦ s.eval x) MemLp.zero hr_mem hs_mem
  have hlhs : (fun z : ℝ × ℝ ↦ ((0 : ℝ × ℝ → ℝ) z - (r.eval z.1 + z.2 * s.eval z.1)) ^ 2) =
      fun z ↦ curveEval φ (algebraMap ℝ[X] (CoordinateRing φ) r +
        algebraMap ℝ[X] (CoordinateRing φ) s * y φ) z ^ 2 := by
    ext z; simp only [Pi.zero_apply, zero_sub, neg_sq, curveEval_add, curveEval_algebraMap,
      curveEval_algebraMap_mul_y]; ring
  have hev0 : curveEvenPart φ 0 = 0 := by ext x; exact curveEvenPart_zero φ x
  have hod0 : curveOddPart φ 0 = 0 := by ext x; exact curveOddPart_zero φ x
  rw [hlhs, hev0, hod0] at h
  simpa using h

/-- **Theorem `thm:partsums` (`eq:norm-partialsum`, even case)**:
For `1 ≤ m`, `‖S_{2m}(w; f)‖²_{γ, w} = 2 ‖s_{3m}(w; f_e)‖²_w + 2 ‖s_{3m-2}(φ w; f_o)‖²_{φ w}`. -/
theorem integral_curveEval_curveFourierPartialSum_sq_even {φ : ℝ[X]} {μ : Measure ℝ}
    {p q : ℕ → ℝ[X]} {hp hq : ℕ → ℝ} (hOp : IsOrthogonalPolyMeasure μ p hp)
    (hsupp : μ (nonnegDomain φ)ᶜ = 0) {f : ℝ × ℝ → ℝ} (hf : MemLp f 2 (curveMeasure φ μ))
    {m : ℕ} (hm : 1 ≤ m) :
    ∫ z, curveEval φ (curveFourierPartialSum φ μ p q hp hq (2 * m) f) z ^ 2
        ∂(curveMeasure φ μ) =
      2 * ∫ x, (uniFourierPartialSum μ p hp (3 * m) (curveEvenPart φ f)).eval x ^ 2 ∂μ +
        2 * ∫ x, (uniFourierPartialSum (mulWeightMeasure μ φ) q hq (3 * m - 2)
          (curveOddPart φ f)).eval x ^ 2 ∂(mulWeightMeasure μ φ) := by
  rw [curveFourierPartialSum_eq_even_add_odd_even hOp hsupp hf hm]
  exact integral_curveEval_add_mul_y_sq hOp.hasFiniteMoments hsupp _ _

/-- **Theorem `thm:partsums` (`eq:norm-partialsum`, odd case)**:
`‖S_{2m+1}(w; f)‖²_{γ, w} = 2 ‖s_{3m+1}(w; f_e)‖²_w + 2 ‖s_{3m}(φ w; f_o)‖²_{φ w}`. -/
theorem integral_curveEval_curveFourierPartialSum_sq_odd {φ : ℝ[X]} {μ : Measure ℝ}
    {p q : ℕ → ℝ[X]} {hp hq : ℕ → ℝ} (hOp : IsOrthogonalPolyMeasure μ p hp)
    (hsupp : μ (nonnegDomain φ)ᶜ = 0) {f : ℝ × ℝ → ℝ} (hf : MemLp f 2 (curveMeasure φ μ))
    (m : ℕ) :
    ∫ z, curveEval φ (curveFourierPartialSum φ μ p q hp hq (2 * m + 1) f) z ^ 2
        ∂(curveMeasure φ μ) =
      2 * ∫ x, (uniFourierPartialSum μ p hp (3 * m + 1) (curveEvenPart φ f)).eval x ^ 2 ∂μ +
        2 * ∫ x, (uniFourierPartialSum (mulWeightMeasure μ φ) q hq (3 * m)
          (curveOddPart φ f)).eval x ^ 2 ∂(mulWeightMeasure μ φ) := by
  rw [curveFourierPartialSum_eq_even_add_odd_odd hOp hsupp hf m]
  exact integral_curveEval_add_mul_y_sq hOp.hasFiniteMoments hsupp _ _

private lemma dist_toLp_polynomialEvalLp_sq {ν : Measure ℝ} (hmom : HasFiniteMoments ν)
    {g : ℝ → ℝ} (hg : MemLp g 2 ν) (Q : ℝ[X]) :
    dist (hg.toLp g) (TauCeti.polynomialEvalLp ℝ (hasFiniteMoments_iff.mp hmom) Q) ^ 2 =
      ∫ x, (g x - Q.eval x) ^ 2 ∂ν := by
  rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (hg.toLp g)
      (TauCeti.polynomialEvalLp ℝ (hasFiniteMoments_iff.mp hmom) Q),
    hg.coeFn_toLp, TauCeti.coeFn_polynomialEvalLp ℝ (hasFiniteMoments_iff.mp hmom) Q] with
    x hxs hxg hxQ
  rw [hxs, Pi.sub_apply, hxg, hxQ, Algebra.algebraMap_self, RingHom.id_apply, RCLike.inner_apply,
    conj_trivial, sq]

private lemma dist_lp_polynomialEvalLp_sq {ν : Measure ℝ} (hmom : HasFiniteMoments ν)
    (G : Lp ℝ 2 ν) (Q : ℝ[X]) :
    dist G (TauCeti.polynomialEvalLp ℝ (hasFiniteMoments_iff.mp hmom) Q) ^ 2 =
      ∫ x, (G x - Q.eval x) ^ 2 ∂ν := by
  rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub G (TauCeti.polynomialEvalLp ℝ (hasFiniteMoments_iff.mp hmom) Q),
    TauCeti.coeFn_polynomialEvalLp ℝ (hasFiniteMoments_iff.mp hmom) Q] with x hxs hxQ
  rw [hxs, Pi.sub_apply, hxQ, Algebra.algebraMap_self, RingHom.id_apply, RCLike.inner_apply,
    conj_trivial, sq]

/-- Polynomials have dense range in `L²(ν)` if and only if every `g ∈ L²(ν)` is arbitrarily
closely approximated in `L²(ν)` norm-squared by polynomial evaluations. -/
theorem denseRange_polynomialEvalLp_iff {ν : Measure ℝ} (hmom : HasFiniteMoments ν) :
    DenseRange (TauCeti.polynomialEvalLp ℝ (hasFiniteMoments_iff.mp hmom)) ↔
      ∀ g : ℝ → ℝ, MemLp g 2 ν → ∀ ε : ℝ, 0 < ε →
        ∃ Q : ℝ[X], ∫ x, (g x - Q.eval x) ^ 2 ∂ν < ε := by
  rw [Metric.denseRange_iff]
  constructor
  · intro hdense g hg ε hε
    obtain ⟨Q, hQ⟩ := hdense (hg.toLp g) (Real.sqrt ε) (Real.sqrt_pos.mpr hε)
    refine ⟨Q, ?_⟩
    rw [← dist_toLp_polynomialEvalLp_sq hmom hg Q]
    calc dist (hg.toLp g) (TauCeti.polynomialEvalLp ℝ (hasFiniteMoments_iff.mp hmom) Q) ^ 2
        < (Real.sqrt ε) ^ 2 := pow_lt_pow_left₀ hQ dist_nonneg two_ne_zero
      _ = ε := Real.sq_sqrt hε.le
  · intro happrox G δ hδ
    obtain ⟨Q, hQ⟩ := happrox G (Lp.memLp G) (δ ^ 2) (sq_pos_of_pos hδ)
    refine ⟨Q, ?_⟩
    rw [← dist_lp_polynomialEvalLp_sq hmom G Q] at hQ
    exact lt_of_pow_lt_pow_left₀ 2 hδ.le hQ

/-- Univariate `L²` convergence of `uniFourierPartialSum` whenever polynomials are dense in
`L²(ν)`. -/
theorem tendsto_integral_sub_uniFourierPartialSum_sq {ν : Measure ℝ} {r : ℕ → ℝ[X]}
    {hr : ℕ → ℝ} (hO : IsOrthogonalPolyMeasure ν r hr)
    (hdense : DenseRange (TauCeti.polynomialEvalLp ℝ (hasFiniteMoments_iff.mp hO.hasFiniteMoments)))
    {g : ℝ → ℝ} (hg : MemLp g 2 ν) :
    Tendsto (fun n : ℕ ↦ ∫ x, (g x - (uniFourierPartialSum ν r hr n g).eval x) ^ 2 ∂ν)
      atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨Q, hQ⟩ := (denseRange_polynomialEvalLp_iff hO.hasFiniteMoments).mp hdense g hg ε hε
  refine ⟨Q.natDegree, fun n hn ↦ ?_⟩
  set S : ℝ[X] := uniFourierPartialSum ν r hr n g
  have hS_mem : MemLp (fun x ↦ S.eval x) 2 ν :=
    memLp_two_eval_of_hasFiniteMoments hO.hasFiniteMoments S
  have hQ_mem : MemLp (fun x ↦ Q.eval x) 2 ν :=
    memLp_two_eval_of_hasFiniteMoments hO.hasFiniteMoments Q
  have hSn_orth : ∀ k ∈ Finset.range (n + 1),
      ∫ x, (g x - S.eval x) * (r k).eval x ∂ν = 0 := by
    intro k hk
    have hrk_mem : MemLp (fun x ↦ (r k).eval x) 2 ν :=
      memLp_two_eval_of_hasFiniteMoments hO.hasFiniteMoments (r k)
    have hig : Integrable (fun x ↦ g x * (r k).eval x) ν := by
      simpa only [Pi.mul_def] using hg.integrable_mul hrk_mem
    have hiS : Integrable (fun x ↦ S.eval x * (r k).eval x) ν :=
      hO.integrable_eval_mul S (r k)
    have hsub : (fun x ↦ (g x - S.eval x) * (r k).eval x) =
        fun x ↦ g x * (r k).eval x - S.eval x * (r k).eval x := by ext x; ring
    rw [hsub, integral_sub hig hiS]
    have hSfun : (fun x ↦ S.eval x * (r k).eval x) = fun x ↦
        ∑ j ∈ Finset.range (n + 1),
          ((∫ t, g t * (r j).eval t ∂ν) / hr j) * ((r j).eval x * (r k).eval x) := by
      ext x; simp only [S, uniFourierPartialSum_def, eval_finsetSum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by simp only [eval_mul, eval_C]; ring
    have hS_int : ∫ x, S.eval x * (r k).eval x ∂ν = ∫ x, g x * (r k).eval x ∂ν := by
      rw [hSfun, integral_finsetSum _ fun j _ ↦ (hO.integrable_eval_mul (r j) (r k)).const_mul _]
      simp_rw [integral_const_mul, hO.integral_mul_eq]
      rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [hjk]) (fun hkn ↦ absurd hk hkn)]
      simp [div_mul_cancel₀ _ (hO.normSq_ne_zero k)]
    rw [hS_int, sub_self]
  obtain ⟨c, hc⟩ := hO.exists_sum_eq Q n hn
  let a : ℕ → ℝ := fun k ↦ (∫ t, g t * (r k).eval t ∂ν) / hr k - c k
  have hSQ_sum : ∀ x : ℝ, S.eval x - Q.eval x =
      ∑ k ∈ Finset.range (n + 1), a k * (r k).eval x := fun x ↦ by
    conv_lhs => rw [show S = uniFourierPartialSum ν r hr n g from rfl, uniFourierPartialSum_def, hc]
    simp only [eval_finsetSum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by simp only [a, eval_mul, eval_C]; ring
  have hgS_mem : MemLp (fun x ↦ g x - S.eval x) 2 ν := hg.sub hS_mem
  have hSQ_mem : MemLp (fun x ↦ S.eval x - Q.eval x) 2 ν := hS_mem.sub hQ_mem
  have hcross : ∫ x, (g x - S.eval x) * (S.eval x - Q.eval x) ∂ν = 0 := by
    have hfun : (fun x ↦ (g x - S.eval x) * (S.eval x - Q.eval x)) =
        fun x ↦ ∑ k ∈ Finset.range (n + 1), a k * ((g x - S.eval x) * (r k).eval x) := by
      ext x; rw [hSQ_sum x, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hfun, integral_finsetSum _ fun k _ ↦ (by
      simpa only [Pi.mul_def] using
        (hgS_mem.integrable_mul
          (memLp_two_eval_of_hasFiniteMoments hO.hasFiniteMoments (r k))).const_mul (a k))]
    exact Finset.sum_eq_zero fun k hk ↦ by rw [integral_const_mul, hSn_orth k hk, mul_zero]
  have hi1 : Integrable (fun x ↦ (g x - S.eval x) ^ 2) ν :=
    (memLp_two_iff_integrable_sq hgS_mem.aestronglyMeasurable).mp hgS_mem
  have hi2_base : Integrable (fun x ↦ (g x - S.eval x) * (S.eval x - Q.eval x)) ν := by
    simpa only [Pi.mul_def] using hgS_mem.integrable_mul hSQ_mem
  have hi2 : Integrable (fun x ↦ 2 * ((g x - S.eval x) * (S.eval x - Q.eval x))) ν :=
    hi2_base.const_mul 2
  have hi3 : Integrable (fun x ↦ (S.eval x - Q.eval x) ^ 2) ν :=
    (memLp_two_iff_integrable_sq hSQ_mem.aestronglyMeasurable).mp hSQ_mem
  have h12 := integral_add hi1 hi2
  have h123 := integral_add (hi1.add hi2) hi3
  dsimp only [Pi.add_apply] at h12 h123
  have hpyth : ∫ x, (g x - Q.eval x) ^ 2 ∂ν =
      ∫ x, (g x - S.eval x) ^ 2 ∂ν + ∫ x, (S.eval x - Q.eval x) ^ 2 ∂ν := by
    have hfun : (fun x ↦ (g x - Q.eval x) ^ 2) = fun x ↦
        ((g x - S.eval x) ^ 2 + 2 * ((g x - S.eval x) * (S.eval x - Q.eval x))) +
          (S.eval x - Q.eval x) ^ 2 := by ext x; ring
    rw [hfun, h123, h12, integral_const_mul, hcross, mul_zero, add_zero]
  have hle : ∫ x, (g x - S.eval x) ^ 2 ∂ν ≤ ∫ x, (g x - Q.eval x) ^ 2 ∂ν := by
    linarith [integral_nonneg (μ := ν) fun x ↦ sq_nonneg (S.eval x - Q.eval x)]
  have hnn : 0 ≤ ∫ x, (g x - S.eval x) ^ 2 ∂ν :=
    integral_nonneg (μ := ν) fun x ↦ sq_nonneg (g x - S.eval x)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  exact hle.trans_lt hQ

/-- **Corollary `cor:psumconv` (`L²(γ, w)` convergence of curve Fourier partial sums)**:
Whenever polynomials are dense in `L²(μ)` and in `L²(mulWeightMeasure μ φ)`, for every
`f ∈ L²(curveMeasure φ μ)`, `curveEval φ (curveFourierPartialSum φ μ p q hp hq n f)` converges
to `f` in `L²(curveMeasure φ μ)` as `n → ∞`. -/
theorem tendsto_integral_sub_curveFourierPartialSum_sq {φ : ℝ[X]} {μ : Measure ℝ}
    {p q : ℕ → ℝ[X]} {hp hq : ℕ → ℝ}
    (hOp : IsOrthogonalPolyMeasure μ p hp)
    (hOq : IsOrthogonalPolyMeasure (mulWeightMeasure μ φ) q hq)
    (hsupp : μ (nonnegDomain φ)ᶜ = 0)
    (hdense_μ :
      DenseRange (TauCeti.polynomialEvalLp ℝ (hasFiniteMoments_iff.mp hOp.hasFiniteMoments)))
    (hdense_φ :
      DenseRange (TauCeti.polynomialEvalLp ℝ (hasFiniteMoments_iff.mp hOq.hasFiniteMoments)))
    {f : ℝ × ℝ → ℝ} (hf : MemLp f 2 (curveMeasure φ μ)) :
    Tendsto (fun n : ℕ ↦
        ∫ z, (f z - curveEval φ (curveFourierPartialSum φ μ p q hp hq n f) z) ^ 2
          ∂(curveMeasure φ μ))
      atTop (nhds 0) := by
  have hfe := memLp_two_curveEvenPart hf
  have hfo := memLp_two_curveOddPart hf
  have hconv_e := tendsto_integral_sub_uniFourierPartialSum_sq hOp hdense_μ hfe
  have hconv_o := tendsto_integral_sub_uniFourierPartialSum_sq hOq hdense_φ hfo
  let ne : ℕ → ℕ := fun n ↦ if Even n then 3 * (n / 2) else 3 * (n / 2) + 1
  let no : ℕ → ℕ :=
    fun n ↦ if n = 0 then 0 else if Even n then 3 * (n / 2) - 2 else 3 * (n / 2)
  have hne_top : Tendsto ne atTop atTop :=
    tendsto_atTop.mpr fun b ↦
      eventually_atTop.mpr ⟨2 * b + 4, fun n hn ↦ by dsimp only [ne]; split_ifs <;> omega⟩
  have hno_top : Tendsto no atTop atTop :=
    tendsto_atTop.mpr fun b ↦
      eventually_atTop.mpr ⟨2 * b + 6, fun n hn ↦ by dsimp only [no]; split_ifs <;> omega⟩
  have hcomb : Tendsto (fun n : ℕ ↦
      2 * ∫ x, (curveEvenPart φ f x -
        (uniFourierPartialSum μ p hp (ne n) (curveEvenPart φ f)).eval x) ^ 2 ∂μ +
      2 * ∫ x, (curveOddPart φ f x - (uniFourierPartialSum (mulWeightMeasure μ φ) q hq (no n)
        (curveOddPart φ f)).eval x) ^ 2 ∂(mulWeightMeasure μ φ)) atTop (nhds 0) := by
    simpa using ((hconv_e.comp hne_top).const_mul 2).add ((hconv_o.comp hno_top).const_mul 2)
  have hmem_eval : ∀ r : ℝ[X], MemLp (fun x ↦ r.eval x) 2 μ :=
    memLp_eval_of_hasFiniteMoments hOp.hasFiniteMoments hsupp
  have hmem_eval_φ : ∀ s : ℝ[X], MemLp (fun x ↦ s.eval x) 2 (mulWeightMeasure μ φ) :=
    memLp_eval_of_hasFiniteMoments hOq.hasFiniteMoments (mulWeightMeasure_compl_eq_zero hsupp φ)
  have hrew : ∀ n : ℕ,
      ∫ z, (f z - curveEval φ (curveFourierPartialSum φ μ p q hp hq (n + 1) f) z) ^ 2
          ∂(curveMeasure φ μ) =
        2 * ∫ x, (curveEvenPart φ f x -
          (uniFourierPartialSum μ p hp (ne (n + 1)) (curveEvenPart φ f)).eval x) ^ 2 ∂μ +
        2 * ∫ x, (curveOddPart φ f x -
          (uniFourierPartialSum (mulWeightMeasure μ φ) q hq (no (n + 1))
            (curveOddPart φ f)).eval x) ^ 2 ∂(mulWeightMeasure μ φ) := by
    intro n
    rcases Nat.even_or_odd' (n + 1) with ⟨m, hm_eq | hm_eq⟩
    · have hm1 : 1 ≤ m := by omega
      have h2m0 : 2 * m ≠ 0 := by omega
      have hne_val : ne (n + 1) = 3 * m := by
        dsimp only [ne]; rw [hm_eq]
        simp only [even_two_mul m, ↓reduceIte, Nat.mul_div_right m zero_lt_two]
      have hno_val : no (n + 1) = 3 * m - 2 := by
        dsimp only [no]; rw [hm_eq]
        simp only [h2m0, even_two_mul m, ↓reduceIte, Nat.mul_div_right m zero_lt_two]
      rw [hne_val, hno_val, hm_eq, curveFourierPartialSum_eq_even_add_odd_even hOp hsupp hf hm1]
      have hsub := integral_sub_curveAdd_sq_eq hsupp hf
        (hmem_eval (uniFourierPartialSum μ p hp (3 * m) (curveEvenPart φ f)))
        (hmem_eval_φ (uniFourierPartialSum (mulWeightMeasure μ φ) q hq (3 * m - 2)
          (curveOddPart φ f)))
      have hfun : (fun z : ℝ × ℝ ↦ (f z -
            ((uniFourierPartialSum μ p hp (3 * m) (curveEvenPart φ f)).eval z.1 +
              z.2 * (uniFourierPartialSum (mulWeightMeasure μ φ) q hq (3 * m - 2)
                (curveOddPart φ f)).eval z.1)) ^ 2) =
          fun z ↦ (f z - curveEval φ
            (algebraMap ℝ[X] (CoordinateRing φ)
              (uniFourierPartialSum μ p hp (3 * m) (curveEvenPart φ f)) +
            algebraMap ℝ[X] (CoordinateRing φ)
              (uniFourierPartialSum (mulWeightMeasure μ φ) q hq (3 * m - 2)
                (curveOddPart φ f)) * y φ) z) ^ 2 := by
        ext z; rw [curveEval_add, curveEval_algebraMap, curveEval_algebraMap_mul_y, mul_comm z.2]
      rwa [hfun] at hsub
    · have hodd : ¬ Even (n + 1) := hm_eq ▸ Nat.not_even_two_mul_add_one m
      have hne0 : n + 1 ≠ 0 := by omega
      have hdiv : (n + 1) / 2 = m := by omega
      have hne_val : ne (n + 1) = 3 * m + 1 := by
        dsimp only [ne]; simp only [hodd, ↓reduceIte, hdiv]
      have hno_val : no (n + 1) = 3 * m := by
        dsimp only [no]; simp only [hne0, hodd, ↓reduceIte, hdiv]
      rw [hne_val, hno_val, hm_eq, curveFourierPartialSum_eq_even_add_odd_odd hOp hsupp hf m]
      have hsub := integral_sub_curveAdd_sq_eq hsupp hf
        (hmem_eval (uniFourierPartialSum μ p hp (3 * m + 1) (curveEvenPart φ f)))
        (hmem_eval_φ (uniFourierPartialSum (mulWeightMeasure μ φ) q hq (3 * m)
          (curveOddPart φ f)))
      have hfun : (fun z : ℝ × ℝ ↦ (f z -
            ((uniFourierPartialSum μ p hp (3 * m + 1) (curveEvenPart φ f)).eval z.1 +
              z.2 * (uniFourierPartialSum (mulWeightMeasure μ φ) q hq (3 * m)
                (curveOddPart φ f)).eval z.1)) ^ 2) =
          fun z ↦ (f z - curveEval φ
            (algebraMap ℝ[X] (CoordinateRing φ)
              (uniFourierPartialSum μ p hp (3 * m + 1) (curveEvenPart φ f)) +
            algebraMap ℝ[X] (CoordinateRing φ)
              (uniFourierPartialSum (mulWeightMeasure μ φ) q hq (3 * m)
                (curveOddPart φ f)) * y φ) z) ^ 2 := by
        ext z; rw [curveEval_add, curveEval_algebraMap, curveEval_algebraMap_mul_y, mul_comm z.2]
      rwa [hfun] at hsub
  rw [← tendsto_add_atTop_iff_nat 1]
  exact (hcomb.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ (hrew n).symm

/-- Any Borel measure on `ℝ` carrying a finite exponential moment has dense polynomial range in
`L²(ν)`. -/
theorem denseRange_polynomialEvalLp_of_exists_integrable_exp {ν : Measure ℝ}
    (hmom : HasFiniteMoments ν)
    (hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ ↦ Real.exp (a * |x|)) ν) :
    DenseRange (TauCeti.polynomialEvalLp ℝ (hasFiniteMoments_iff.mp hmom)) := by
  let K : Submodule ℝ (Lp ℝ 2 ν) :=
    LinearMap.range (TauCeti.polynomialEvalLp ℝ (hasFiniteMoments_iff.mp hmom))
  have hK_orth : Kᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro G hG
    have hmomG : ∀ n : ℕ, ∫ x, (algebraMap ℝ ℝ x) ^ n * G x ∂ν = 0 := fun n ↦ by
      have h0 := (Submodule.mem_orthogonal K G).mp hG _ ⟨X ^ n, rfl⟩
      rw [MeasureTheory.L2.inner_def] at h0
      rw [← h0]
      refine integral_congr_ae ?_
      filter_upwards [TauCeti.coeFn_polynomialEvalLp ℝ (hasFiniteMoments_iff.mp hmom) (X ^ n)]
        with x hx
      rw [hx, eval_pow, eval_X, RCLike.inner_apply, conj_trivial]
      simp only [Algebra.algebraMap_self, RingHom.id_apply, mul_comm]
    exact (Lp.eq_zero_iff_ae_eq_zero).mpr
      (TauCeti.ae_eq_zero_of_forall_moment_eq_zero_of_exists_integrable_exp hexp (Lp.memLp G) hmomG)
  have hclos : K.topologicalClosure = ⊤ :=
    Submodule.topologicalClosure_eq_top_iff.mpr hK_orth
  have hdenseK : Dense (K : Set (Lp ℝ 2 ν)) := by
    rw [Dense, ← Submodule.topologicalClosure_coe, hclos]; simp
  simpa only [DenseRange, K, LinearMap.coe_range] using hdenseK

/-- Exponential-moment specialization of `tendsto_integral_sub_curveFourierPartialSum_sq`:
`∃ a > 0, Integrable (fun x ↦ exp (a * |x|)) μ` guarantees polynomial density in both `L²(μ)` and
`L²(mulWeightMeasure μ φ)` and hence `L²(curveMeasure φ μ)` convergence. -/
theorem tendsto_integral_sub_curveFourierPartialSum_sq_of_exists_integrable_exp {φ : ℝ[X]}
    {μ : Measure ℝ} {p q : ℕ → ℝ[X]} {hp hq : ℕ → ℝ}
    (hOp : IsOrthogonalPolyMeasure μ p hp)
    (hOq : IsOrthogonalPolyMeasure (mulWeightMeasure μ φ) q hq)
    (hsupp : μ (nonnegDomain φ)ᶜ = 0)
    (hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ ↦ Real.exp (a * |x|)) μ)
    {f : ℝ × ℝ → ℝ} (hf : MemLp f 2 (curveMeasure φ μ)) :
    Tendsto (fun n : ℕ ↦
        ∫ z, (f z - curveEval φ (curveFourierPartialSum φ μ p q hp hq n f) z) ^ 2
          ∂(curveMeasure φ μ))
      atTop (nhds 0) :=
  tendsto_integral_sub_curveFourierPartialSum_sq hOp hOq hsupp
    (denseRange_polynomialEvalLp_of_exists_integrable_exp hOp.hasFiniteMoments hexp)
    (denseRange_polynomialEvalLp_of_exists_integrable_exp hOq.hasFiniteMoments
      (exists_integrable_exp_mulWeightMeasure_of_exists_integrable_exp hexp φ))
    hf

end FourierPartialSums

end Papers.arxiv_2011_10884
