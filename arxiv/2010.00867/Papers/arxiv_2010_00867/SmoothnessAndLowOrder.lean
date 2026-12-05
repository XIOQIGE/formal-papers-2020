module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Francesc Aràndiga, Dionisio F. Yáñez, "General adaptive rational interpolation with maximum
   order close to discontinuities", arXiv:2010.00867 (v1), https://arxiv.org/abs/2010.00867, DOI:
   https://doi.org/10.1016/j.amc.2021.126795. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2010_00867.StencilInterpolation

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Algebra.Polynomial

/-!
# Smoothness Indicators, Carrato–Ramponi Weights, and Order-4 Adaptive Rational Interpolation

Point-value smoothness indicators `I_k^{r,j}`, unit-grid reformulation, smooth `O(h^2)` and
discontinuous `Θ(1)` scaling, explicit `r = 3` and `r = 4` quadratic forms, Carrato–Ramponi
second-order adaptive rational interpolation, and Aràndiga fourth-order adaptive rational
interpolation (F. Aràndiga and D. F. Yáñez, *General adaptive rational interpolation with maximum
order close to discontinuities*, `arXiv:2010.00867v1`).

## Main declarations

* `Papers.arxiv_2010_00867.smoothnessIndicator`, `Papers.arxiv_2010_00867.unitStencilPoly`,
  `Papers.arxiv_2010_00867.smoothnessIndicator_eq_unit`: indicator and unit-grid formulation.
* `Papers.arxiv_2010_00867.smoothnessIndicator_le_of_contDiffOn`,
  `Papers.arxiv_2010_00867.smoothnessIndicator_isBigO_h_sq`,
  `Papers.arxiv_2010_00867.smoothnessIndicator_isBigO_one`,
  `Papers.arxiv_2010_00867.exists_pos_le_smoothnessIndicator_of_jump`: `O(h^2)` / `Θ(1)` bounds.
* `Papers.arxiv_2010_00867.deltaR3`, `Papers.arxiv_2010_00867.smoothnessIndicatorR3Formula`,
  `Papers.arxiv_2010_00867.smoothnessIndicator_r3_eq`, `Papers.arxiv_2010_00867.deltaR4`,
  `Papers.arxiv_2010_00867.smoothnessIndicatorR4Formula`,
  `Papers.arxiv_2010_00867.smoothnessIndicator_r4_eq`: explicit `r = 3, 4` quadratic forms.
* `Papers.arxiv_2010_00867.wenoIndicatorAlpha`, `Papers.arxiv_2010_00867.wenoIndicatorWeight`,
  `Papers.arxiv_2010_00867.sum_wenoIndicatorWeight`: indicator-based WENO weights.
* `Papers.arxiv_2010_00867.carratoRamponiWeight1`, `Papers.arxiv_2010_00867.carratoRamponiWeight2`,
  `Papers.arxiv_2010_00867.carratoRamponiApprox1`, `Papers.arxiv_2010_00867.carratoRamponiApprox2`,
  `Papers.arxiv_2010_00867.carratoRamponiRawWeight2Zero_not_sum_one_and_not_isBigO`:
  second-order rational weights, `O(h^2)` accuracy for any `α : ℝ`, and Eq. (11) counterexample.
* `Papers.arxiv_2010_00867.arandigaAlpha3`, `Papers.arxiv_2010_00867.arandigaWeight3`,
  `Papers.arxiv_2010_00867.arandigaApprox3`, `Papers.arxiv_2010_00867.arandigaAlpha4`,
  `Papers.arxiv_2010_00867.arandigaWeight4`, `Papers.arxiv_2010_00867.arandigaApprox4`:
  fourth-order (`r = 2`) adaptive rational weights and approximations.

## Source correspondence

* Section 2, Eq. (9) (lines 236–248, 268–340): indicator WENO weights, `I_k^{r,j}` scaling
  (`O(h^2)` and `Θ(1)`), and explicit `r = 3`, `r = 4` quadratic forms.
* Section 3, Eqs. (10)–(13) (lines 342–375): Carrato–Ramponi second-order and Aràndiga
  fourth-order adaptive rational weights and midpoint approximations.

## Formalization notes

* Section 3, Eq. (11) (line 355 of `arXiv:2010.00867v1`) prints `(f_i - f_{j+1})^2` in
  `\omega_{2,0}` instead of `(f_j - f_{j+1})^2`; replacing `i` with `j` restores
  `\omega_{2,0} + \omega_{2,1} = 1` and `O(h^2)` accuracy (`carratoRamponiWeight2`, contrasted with
  `carratoRamponiRawWeight2Zero_not_sum_one_and_not_isBigO`). See `README.md`.
-/

public section

open scoped Nat Topology

namespace Papers.arxiv_2010_00867

/-! ### 1. Point-Value Smoothness Indicators and Unit-Grid Reformulation -/

section SmoothnessIndicator

/-- Point-value smoothness indicator `I_k^{r,j}` of `f` on `stencilIndex j r k`. -/
@[expose] noncomputable def smoothnessIndicator (f : ℝ → ℝ) (x₀ h : ℝ) (j : ℤ) (r k : ℕ) : ℝ :=
  ∑ l ∈ Finset.Icc 1 r, ∫ x in gridNode x₀ h (j - 1)..gridNode x₀ h j,
    h ^ (2 * l - 1) * ((Polynomial.derivative^[l] (stencilPoly f x₀ h j r k)).eval x) ^ 2

theorem smoothnessIndicator_def (f : ℝ → ℝ) (x₀ h : ℝ) (j : ℤ) (r k : ℕ) :
    smoothnessIndicator f x₀ h j r k = ∑ l ∈ Finset.Icc 1 r,
      ∫ x in gridNode x₀ h (j - 1)..gridNode x₀ h j, h ^ (2 * l - 1) *
        ((Polynomial.derivative^[l] (stencilPoly f x₀ h j r k)).eval x) ^ 2 := rfl

/-- Unit-grid Lagrange interpolant on `{k - r, …, k}` with values `g : ℤ → ℝ`. -/
@[expose] noncomputable def unitStencilPoly (g : ℤ → ℝ) (r k : ℕ) : Polynomial ℝ :=
  Lagrange.interpolate (Finset.Icc ((k : ℤ) - (r : ℤ)) (k : ℤ)) (fun m : ℤ ↦ (m : ℝ)) g

theorem unitStencilPoly_def (g : ℤ → ℝ) (r k : ℕ) :
    unitStencilPoly g r k = Lagrange.interpolate
      (Finset.Icc ((k : ℤ) - (r : ℤ)) (k : ℤ)) (fun m : ℤ ↦ (m : ℝ)) g := rfl

/-- Nonnegativity of `smoothnessIndicator` for `0 ≤ h`. -/
theorem smoothnessIndicator_nonneg {f : ℝ → ℝ} {x₀ h : ℝ} (hh : 0 ≤ h) (j : ℤ) (r k : ℕ) :
    0 ≤ smoothnessIndicator f x₀ h j r k :=
  Finset.sum_nonneg fun _ _ ↦ intervalIntegral.integral_nonneg
    (gridNode_mono hh (by omega)) fun _ _ ↦ mul_nonneg (pow_nonneg hh _) (sq_nonneg _)

/-- Vanishing of `smoothnessIndicator` on constant functions when `h ≠ 0`. -/
@[simp]
theorem smoothnessIndicator_const {x₀ h : ℝ} (hh : h ≠ 0) (c : ℝ) (j : ℤ) (r k : ℕ) :
    smoothnessIndicator (fun _ ↦ c) x₀ h j r k = 0 := by
  refine Finset.sum_eq_zero fun l hl ↦ ?_
  have hpoly : stencilPoly (fun _ ↦ c) x₀ h j r k = Polynomial.C c := by
    simpa using stencilPoly_eq_of_degree_lt (P := Polynomial.C c) hh
      (Polynomial.degree_C_le.trans_lt (WithBot.coe_lt_coe.mpr (Nat.zero_lt_succ r)))
  simp [hpoly, Polynomial.iterate_derivative_C (Finset.mem_Icc.mp hl).1]

private lemma unit_grid_injOn (s : Set ℤ) : Set.InjOn (fun m : ℤ ↦ (m : ℝ)) s :=
  Int.cast_injective.injOn

private lemma card_unit_stencil (r k : ℕ) :
    (Finset.Icc ((k : ℤ) - (r : ℤ)) (k : ℤ)).card = r + 1 := by
  have hc := Int.card_Icc_of_le (a := (k : ℤ) - (r : ℤ)) (b := (k : ℤ)) (by omega); omega

/-- Affine relation between `unitStencilPoly` and `stencilPoly` for `h ≠ 0`. -/
theorem stencilPoly_comp_affine {f : ℝ → ℝ} {x₀ h : ℝ} (hh : h ≠ 0) (j : ℤ) (r k : ℕ) :
    (stencilPoly f x₀ h j r k).comp
        (Polynomial.C h * Polynomial.X + Polynomial.C (gridNode x₀ h j)) =
      unitStencilPoly (fun m ↦ f (gridNode x₀ h (j + m))) r k := by
  set q : Polynomial ℝ := Polynomial.C h * Polynomial.X + Polynomial.C (gridNode x₀ h j)
  have hq_nat : q.natDegree ≤ 1 := (Polynomial.natDegree_add_le _ _).trans (max_le
    ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le)
    (by rw [Polynomial.natDegree_C]; exact Nat.zero_le 1))
  have hdeg : ((stencilPoly f x₀ h j r k).comp q).degree <
      ((Finset.Icc ((k : ℤ) - (r : ℤ)) (k : ℤ)).card : WithBot ℕ) := by
    rw [card_unit_stencil]
    by_cases hc : (stencilPoly f x₀ h j r k).comp q = 0
    · rw [hc, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
    · rw [← Polynomial.natDegree_lt_iff_degree_lt hc]
      have hsp : (stencilPoly f x₀ h j r k).natDegree < r + 1 := by
        by_cases h0 : stencilPoly f x₀ h j r k = 0
        · simp [h0]
        · exact (Polynomial.natDegree_lt_iff_degree_lt h0).mpr (degree_stencilPoly_lt _ _ _ _ _ _)
      exact (Polynomial.natDegree_comp_le.trans (Nat.mul_le_mul_left _ hq_nat)).trans_lt
        (by simpa using hsp)
  rw [unitStencilPoly_def]
  refine Lagrange.eq_interpolate_of_eval_eq _ (unit_grid_injOn _) hdeg fun m hm ↦ ?_
  rw [Finset.mem_Icc] at hm
  rw [Polynomial.eval_comp, show q.eval (m : ℝ) = gridNode x₀ h (j + m) by
      simp [q, gridNode_apply]; ring,
    stencilPoly_eval_gridNode hh (mem_stencilIndex.mpr (by omega))]

private lemma iterate_derivative_comp_affine (p : Polynomial ℝ) (a b : ℝ) (l : ℕ) :
    Polynomial.derivative^[l] (p.comp (Polynomial.C a * Polynomial.X + Polynomial.C b)) =
      Polynomial.C (a ^ l) *
        (Polynomial.derivative^[l] p).comp (Polynomial.C a * Polynomial.X + Polynomial.C b) := by
  induction l generalizing p with
  | zero => simp
  | succ l ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, Polynomial.derivative_mul,
      Polynomial.derivative_C, zero_mul, zero_add, Polynomial.derivative_comp,
      show Polynomial.derivative (Polynomial.C a * Polynomial.X + Polynomial.C b) =
        Polynomial.C a by simp]
    simp only [pow_succ, Polynomial.C_mul]; ring

/-- Scale-invariant unit-grid formula for `smoothnessIndicator` when `0 < h`. -/
theorem smoothnessIndicator_eq_unit {f : ℝ → ℝ} {x₀ h : ℝ} (hh : 0 < h) (j : ℤ) (r k : ℕ) :
    smoothnessIndicator f x₀ h j r k = ∑ l ∈ Finset.Icc 1 r, ∫ u in (-1 : ℝ)..0,
      ((Polynomial.derivative^[l]
        (unitStencilPoly (fun m ↦ f (gridNode x₀ h (j + m))) r k)).eval u) ^ 2 := by
  rw [smoothnessIndicator_def]; refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
  set P := stencilPoly f x₀ h j r k
  have hderiv : Polynomial.derivative^[l]
      (unitStencilPoly (fun m ↦ f (gridNode x₀ h (j + m))) r k) =
      Polynomial.C (h ^ l) * (Polynomial.derivative^[l] P).comp
        (Polynomial.C h * Polynomial.X + Polynomial.C (gridNode x₀ h j)) := by
    rw [← stencilPoly_comp_affine hh.ne' j r k]; exact iterate_derivative_comp_affine P h _ l
  have hsub : ∫ x in gridNode x₀ h (j - 1)..gridNode x₀ h j,
      h ^ (2 * l - 1) * ((Polynomial.derivative^[l] P).eval x) ^ 2 =
      h * ∫ u in (-1 : ℝ)..0, h ^ (2 * l - 1) *
        ((Polynomial.derivative^[l] P).eval (h * u + gridNode x₀ h j)) ^ 2 := by
    have hint := intervalIntegral.integral_comp_mul_add
      (fun x ↦ h ^ (2 * l - 1) * ((Polynomial.derivative^[l] P).eval x) ^ 2)
      hh.ne' (gridNode x₀ h j) (a := (-1 : ℝ)) (b := 0)
    rw [show h * (-1 : ℝ) + gridNode x₀ h j = gridNode x₀ h (j - 1) by simp [gridNode_apply]; ring,
      show h * (0 : ℝ) + gridNode x₀ h j = gridNode x₀ h j by simp [gridNode_apply]] at hint
    rw [hint, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hh.ne', one_mul]
  rw [hsub, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  have hq : (Polynomial.C h * Polynomial.X + Polynomial.C (gridNode x₀ h j)).eval u =
      h * u + gridNode x₀ h j := by
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  rw [hderiv, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, hq, mul_pow, ← pow_mul,
    ← mul_assoc, show h * h ^ (2 * l - 1) = h ^ (l * 2) by
      nth_rw 1 [← pow_one h]; rw [← pow_add]; congr 1; omega]

end SmoothnessIndicator

/-! ### 2. Smooth `O(h^2)` Scaling and Discontinuous `Θ(1)` Behavior -/

section SmoothnessScaling

private lemma unitStencilPoly_sub_const (g : ℤ → ℝ) (c : ℝ) (r k : ℕ) :
    unitStencilPoly (fun m ↦ g m - c) r k = unitStencilPoly g r k - Polynomial.C c := by
  rw [unitStencilPoly_def, unitStencilPoly_def]
  have hlin := (Lagrange.interpolate (Finset.Icc ((k : ℤ) - (r : ℤ)) (k : ℤ))
    (fun m : ℤ ↦ (m : ℝ))).map_sub g (fun _ ↦ c)
  change (Lagrange.interpolate (Finset.Icc ((k : ℤ) - (r : ℤ)) (k : ℤ))
      (fun m : ℤ ↦ (m : ℝ))) (g - fun _ ↦ c) = _ at hlin
  rw [show (fun m ↦ g m - c) = g - fun _ ↦ c from rfl, hlin]; congr 1; symm
  refine Lagrange.eq_interpolate_of_eval_eq _ (unit_grid_injOn _) ?_ (fun m _ ↦ by simp)
  rw [card_unit_stencil]
  exact Polynomial.degree_C_le.trans_lt (WithBot.coe_lt_coe.mpr (Nat.succ_pos r))

private lemma unitStencilPoly_eval_deriv_sq_mono_bound (r k : ℕ) :
    ∃ B ≥ 0, ∀ (v : ℤ → ℝ),
      (∀ m ∈ Finset.Icc ((k : ℤ) - (r : ℤ)) (k : ℤ), |v m| ≤ 1) →
      ∑ l ∈ Finset.Icc 1 r, ∫ u in (-1 : ℝ)..0,
        ((Polynomial.derivative^[l] (unitStencilPoly v r k)).eval u) ^ 2 ≤ B := by
  set S : Finset ℤ := Finset.Icc ((k : ℤ) - (r : ℤ)) (k : ℤ)
  refine ⟨∑ l ∈ Finset.Icc 1 r, (S.card : ℝ) * ∑ m ∈ S, ∫ u in (-1 : ℝ)..0,
    ((Polynomial.derivative^[l] (Lagrange.basis S (fun n : ℤ ↦ (n : ℝ)) m)).eval u) ^ 2,
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ ↦
      intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _), fun v hv ↦ ?_⟩
  refine Finset.sum_le_sum fun l _ ↦ ?_
  have hder : Polynomial.derivative^[l] (unitStencilPoly v r k) = ∑ m ∈ S, Polynomial.C (v m) *
      Polynomial.derivative^[l] (Lagrange.basis S (fun n : ℤ ↦ (n : ℝ)) m) := by
    rw [unitStencilPoly_def, Lagrange.interpolate_apply, Polynomial.iterate_derivative_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Polynomial.iterate_derivative_C_mul _ _ _
  have hint1 : IntervalIntegrable (fun u ↦
      ((Polynomial.derivative^[l] (unitStencilPoly v r k)).eval u) ^ 2)
      MeasureTheory.volume (-1) 0 := ((Polynomial.continuous _).pow 2).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun u ↦ (S.card : ℝ) * ∑ m ∈ S, ((Polynomial.derivative^[l]
      (Lagrange.basis S (fun n : ℤ ↦ (n : ℝ)) m)).eval u) ^ 2) MeasureTheory.volume (-1) 0 :=
    (continuous_const.mul (continuous_finsetSum S fun _ _ ↦
      (Polynomial.continuous _).pow 2)).intervalIntegrable _ _
  refine (intervalIntegral.integral_mono_on (by norm_num) hint1 hint2 fun u _ ↦ ?_).trans_eq ?_
  · rw [hder, Polynomial.eval_finsetSum]
    refine (sq_sum_le_card_mul_sum_sq (s := S)).trans (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun m hm ↦ ?_) (Nat.cast_nonneg _))
    simp only [Polynomial.eval_mul, Polynomial.eval_C, mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _)
      (by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hv m hm) 2)
  · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
    exact fun _ _ ↦ ((Polynomial.continuous _).pow 2).intervalIntegrable _ _

private lemma unitStencilPoly_quadratic_scale (v : ℤ → ℝ) (c : ℝ) (r k : ℕ) :
    (∑ l ∈ Finset.Icc 1 r, ∫ u in (-1 : ℝ)..0,
      ((Polynomial.derivative^[l] (unitStencilPoly (fun m ↦ c * v m) r k)).eval u) ^ 2) =
    c ^ 2 * ∑ l ∈ Finset.Icc 1 r, ∫ u in (-1 : ℝ)..0,
      ((Polynomial.derivative^[l] (unitStencilPoly v r k)).eval u) ^ 2 := by
  have hlin : unitStencilPoly (fun m ↦ c * v m) r k = Polynomial.C c * unitStencilPoly v r k := by
    rw [unitStencilPoly_def, unitStencilPoly_def]
    simpa [Polynomial.C_eq_algebraMap, Algebra.smul_def] using (Lagrange.interpolate
      (Finset.Icc ((k : ℤ) - (r : ℤ)) (k : ℤ)) (fun m : ℤ ↦ (m : ℝ))).map_smul c v
  rw [hlin, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  simp only [Polynomial.iterate_derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C, mul_pow,
    intervalIntegral.integral_const_mul]

/-- Explicit `O(h^2)` upper bound on `smoothnessIndicator` for `C^1` functions on `[A, B]`. -/
theorem smoothnessIndicator_le_of_contDiffOn {f : ℝ → ℝ} {A B : ℝ} {r k : ℕ}
    (hAB : A < B) (hr : 1 ≤ r) (hkr : k < r) (hf : ContDiffOn ℝ 1 f (Set.Icc A B)) :
    ∃ C ≥ 0, ∀ (x₀ h : ℝ) (j : ℤ), 0 < h →
      Set.Icc (gridNode x₀ h (j + (k : ℤ) - (r : ℤ))) (gridNode x₀ h (j + (k : ℤ))) ⊆
        Set.Icc A B →
      smoothnessIndicator f x₀ h j r k ≤ C * h ^ 2 := by
  obtain ⟨y₀, _, hy₀⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hAB.le)
    (hf.continuousOn_derivWithin (uniqueDiffOn_Icc hAB) le_rfl).abs
  set M : ℝ := |derivWithin f (Set.Icc A B) y₀|
  obtain ⟨B₀, _, hbound⟩ := unitStencilPoly_eval_deriv_sq_mono_bound r k
  refine ⟨(M * (r : ℝ)) ^ 2 * B₀, by positivity, fun x₀ h j hh hsub ↦ ?_⟩
  rw [smoothnessIndicator_eq_unit hh j r k]
  have hsum_eq : (∑ l ∈ Finset.Icc 1 r, ∫ u in (-1 : ℝ)..0, ((Polynomial.derivative^[l]
      (unitStencilPoly (fun m ↦ f (gridNode x₀ h (j + m))) r k)).eval u) ^ 2) =
      ∑ l ∈ Finset.Icc 1 r, ∫ u in (-1 : ℝ)..0, ((Polynomial.derivative^[l] (unitStencilPoly
        (fun m ↦ f (gridNode x₀ h (j + m)) - f (gridNode x₀ h j)) r k)).eval u) ^ 2 :=
    Finset.sum_congr rfl fun l hl ↦ by rw [unitStencilPoly_sub_const,
      Polynomial.iterate_derivative_sub, Polynomial.iterate_derivative_C (Finset.mem_Icc.mp hl).1,
      sub_zero]
  rw [hsum_eq]
  have hj_mem : gridNode x₀ h j ∈ Set.Icc A B :=
    hsub ⟨gridNode_mono hh.le (by omega), gridNode_mono hh.le (by omega)⟩
  have hdiff : ∀ m ∈ Finset.Icc ((k : ℤ) - (r : ℤ)) (k : ℤ),
      |f (gridNode x₀ h (j + m)) - f (gridNode x₀ h j)| ≤ M * (r : ℝ) * h := fun m hm ↦ by
    rw [Finset.mem_Icc] at hm
    have hjm : gridNode x₀ h (j + m) ∈ Set.Icc A B :=
      hsub ⟨gridNode_mono hh.le (by omega), gridNode_mono hh.le (by omega)⟩
    have hmvt := (convex_Icc A B).norm_image_sub_le_of_norm_derivWithin_le
      (hf.differentiableOn one_ne_zero) (fun y hy ↦ isMaxOn_iff.mp hy₀ y hy) hj_mem hjm
    simp only [Real.norm_eq_abs] at hmvt
    have hdist : |gridNode x₀ h (j + m) - gridNode x₀ h j| ≤ (r : ℝ) * h := by
      rw [gridNode_sub_gridNode, show ((j + m : ℤ) : ℝ) - (j : ℝ) = (m : ℝ) by
        exact_mod_cast (by omega : j + m - j = m), abs_mul, abs_of_pos hh]
      exact mul_le_mul_of_nonneg_right (abs_le.mpr
        ⟨by exact_mod_cast (by omega : -(r : ℤ) ≤ m),
         by exact_mod_cast (by omega : m ≤ (r : ℤ))⟩) hh.le
    exact hmvt.trans ((mul_le_mul_of_nonneg_left hdist (abs_nonneg _)).trans_eq (by ring))
  by_cases hM : M = 0
  · have hzero : ∀ m ∈ Finset.Icc ((k : ℤ) - (r : ℤ)) (k : ℤ),
        f (gridNode x₀ h (j + m)) - f (gridNode x₀ h j) = 0 := fun m hm ↦ by
      have hle := hdiff m hm; rw [hM, zero_mul, zero_mul] at hle; exact abs_nonpos_iff.mp hle
    have hpoly0 :
        unitStencilPoly (fun m ↦ f (gridNode x₀ h (j + m)) - f (gridNode x₀ h j)) r k = 0 := by
      rw [unitStencilPoly_def, Lagrange.interpolate_eq_of_values_eq_on _ _ hzero]
      simp [Lagrange.interpolate_apply]
    simp only [hpoly0, Polynomial.iterate_derivative_zero, Polynomial.eval_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, intervalIntegral.integral_zero,
      Finset.sum_const_zero]; positivity
  · set Sscale : ℝ := M * (r : ℝ) * h
    have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
    have hS_pos : 0 < Sscale := mul_pos (mul_pos (lt_of_le_of_ne (abs_nonneg _)
      (Ne.symm hM)) hr_pos) hh
    set v : ℤ → ℝ := fun m ↦ (f (gridNode x₀ h (j + m)) - f (gridNode x₀ h j)) / Sscale
    rw [show (fun m ↦ f (gridNode x₀ h (j + m)) - f (gridNode x₀ h j)) = fun m ↦ Sscale * v m by
      ext m; simp [v, mul_div_cancel₀ _ hS_pos.ne'], unitStencilPoly_quadratic_scale]
    refine (mul_le_mul_of_nonneg_left (hbound v fun m hm ↦ ?_) (sq_nonneg _)).trans_eq
      (by simp only [Sscale]; ring)
    rw [abs_div, abs_of_pos hS_pos, div_le_one hS_pos]; exact hdiff m hm

/-- Smooth `O(h^2)` asymptotic scaling of `smoothnessIndicator` as `h → 0^+` on any `C^1` interval.
-/
theorem smoothnessIndicator_isBigO_h_sq {f : ℝ → ℝ} {A B : ℝ} {r k : ℕ}
    {x₀ : ℝ → ℝ} {j : ℝ → ℤ} (hAB : A < B) (hr : 1 ≤ r) (hkr : k < r)
    (hf : ContDiffOn ℝ 1 f (Set.Icc A B))
    (hsub : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      Set.Icc (gridNode (x₀ h) h (j h + (k : ℤ) - (r : ℤ)))
        (gridNode (x₀ h) h (j h + (k : ℤ))) ⊆ Set.Icc A B) :
    (fun h ↦ smoothnessIndicator f (x₀ h) h (j h) r k) =O[𝓝[>] (0 : ℝ)] fun h ↦ h ^ 2 := by
  obtain ⟨C, _, hC⟩ := smoothnessIndicator_le_of_contDiffOn hAB hr hkr hf
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [self_mem_nhdsWithin, hsub] with h hh hs
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (smoothnessIndicator_nonneg hh.le _ _ _),
    abs_of_pos (sq_pos_of_pos hh)]
  exact hC (x₀ h) h (j h) hh hs

/-- Uniform `O(1)` upper bound on `smoothnessIndicator` as `h → 0^+` for bounded data. -/
theorem smoothnessIndicator_isBigO_one {f : ℝ → ℝ} {A B M : ℝ} {r k : ℕ}
    {x₀ : ℝ → ℝ} {j : ℝ → ℤ} (hf : ∀ x ∈ Set.Icc A B, |f x| ≤ M)
    (hsub : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      Set.Icc (gridNode (x₀ h) h (j h + (k : ℤ) - (r : ℤ)))
        (gridNode (x₀ h) h (j h + (k : ℤ))) ⊆ Set.Icc A B) :
    (fun h ↦ smoothnessIndicator f (x₀ h) h (j h) r k) =O[𝓝[>] (0 : ℝ)] fun _ ↦ (1 : ℝ) := by
  obtain ⟨B₀, _, hbound⟩ := unitStencilPoly_eval_deriv_sq_mono_bound r k
  set M₀ : ℝ := max M 1; have hM₀ : 0 < M₀ := by positivity
  refine Asymptotics.IsBigO.of_bound (M₀ ^ 2 * B₀) ?_
  filter_upwards [self_mem_nhdsWithin, hsub] with h hh hs
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one, mul_one,
    abs_of_nonneg (smoothnessIndicator_nonneg hh.le _ _ _),
    smoothnessIndicator_eq_unit hh (j h) r k]
  set v : ℤ → ℝ := fun m ↦ f (gridNode (x₀ h) h (j h + m)) / M₀
  rw [show (fun m ↦ f (gridNode (x₀ h) h (j h + m))) = fun m ↦ M₀ * v m by
    ext m; simp [v, mul_div_cancel₀ _ hM₀.ne'], unitStencilPoly_quadratic_scale]
  refine mul_le_mul_of_nonneg_left (hbound v fun m hm ↦ ?_) (sq_nonneg _)
  rw [Finset.mem_Icc] at hm; rw [abs_div, abs_of_pos hM₀, div_le_one hM₀]
  exact (hf _ (hs ⟨gridNode_mono hh.le (by omega), gridNode_mono hh.le (by omega)⟩)).trans
    (le_max_left _ _)

/-- Uniform `O(1)` upper bound on `smoothnessIndicator` for `HasIsolatedStencilJump`. -/
theorem HasIsolatedStencilJump.smoothnessIndicator_isBigO_one {f : ℝ → ℝ} {A B x_d : ℝ}
    {r k n : ℕ} {x₀ : ℝ → ℝ} {j : ℝ → ℤ} (hf : HasIsolatedStencilJump f A B x_d n)
    (hsub : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      Set.Icc (gridNode (x₀ h) h (j h + (k : ℤ) - (r : ℤ)))
        (gridNode (x₀ h) h (j h + (k : ℤ))) ⊆ Set.Icc A B) :
    (fun h ↦ smoothnessIndicator f (x₀ h) h (j h) r k) =O[𝓝[>] (0 : ℝ)] fun _ ↦ (1 : ℝ) := by
  obtain ⟨hAB, _, f_L, f_R, hfL, hfR, _, heqL, heqR, hval⟩ := hf
  obtain ⟨yL, _, hyL⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hAB.le) hfL.continuousOn.abs
  obtain ⟨yR, _, hyR⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hAB.le) hfR.continuousOn.abs
  refine Papers.arxiv_2010_00867.smoothnessIndicator_isBigO_one
    (M := max |f_L yL| |f_R yR|) (fun x hx ↦ ?_) hsub
  rcases lt_trichotomy x x_d with hlt | rfl | hgt
  · rw [heqL ⟨hx.1, hlt⟩]; exact (isMaxOn_iff.mp hyL x hx).trans (le_max_left _ _)
  · rcases hval with hL | hR
    · rw [hL]; exact (isMaxOn_iff.mp hyL x hx).trans (le_max_left _ _)
    · rw [hR]; exact (isMaxOn_iff.mp hyR x hx).trans (le_max_right _ _)
  · rw [heqR ⟨hgt, hx.2⟩]; exact (isMaxOn_iff.mp hyR x hx).trans (le_max_right _ _)

private lemma poly_eq_zero_of_integral_sq_eq_zero {q : Polynomial ℝ}
    (hq : ∫ u in (-1 : ℝ)..0, (q.eval u) ^ 2 = 0) : q = 0 := by
  by_contra hne
  obtain ⟨u₀, hu₀⟩ := ((Set.Ioo_infinite (by norm_num : (-1 : ℝ) < 0)).sdiff
    (Polynomial.finite_setOfPred_isRoot hne)).nonempty
  have hc : Continuous fun u ↦ (q.eval u) ^ 2 := (Polynomial.continuous _).pow 2
  obtain ⟨δ, _, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem
    (hc.continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds (sq_pos_of_ne_zero hu₀.2)))
    (isOpen_Ioo.mem_nhds hu₀.1))
  set a₁ : ℝ := u₀ - δ / 2; set b₁ : ℝ := u₀ + δ / 2
  have hpos : 0 < ∫ u in a₁..b₁, (q.eval u) ^ 2 :=
    intervalIntegral.intervalIntegral_pos_of_pos_on (hc.intervalIntegrable a₁ b₁) (fun u hu ↦
      (hball (Metric.mem_ball.mpr (by
        rw [Real.dist_eq]; have h1 := hu.1; have h2 := hu.2; dsimp [a₁] at h1
        dsimp [b₁] at h2; exact abs_lt.mpr ⟨by linarith, by linarith⟩))).1)
      (by dsimp [a₁, b₁]; linarith)
  have ha₁ : (-1 : ℝ) ≤ a₁ := (hball (Metric.mem_ball.mpr (by
    rw [Real.dist_eq]; dsimp [a₁]; rw [abs_of_neg (by linarith)]; linarith))).2.1.le
  have hb₁ : b₁ ≤ 0 := (hball (Metric.mem_ball.mpr (by
    rw [Real.dist_eq]; dsimp [b₁]; rw [abs_of_pos (by linarith)]; linarith))).2.2.le
  have hge := intervalIntegral.integral_mono_interval ha₁ (by dsimp [a₁, b₁]; linarith) hb₁
    (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
    (hc.intervalIntegrable (μ := MeasureTheory.volume) (-1) 0)
  linarith

private lemma exists_pos_unit_sphere_lower_bound {r k : ℕ} (hr : 1 ≤ r) :
    ∃ c > 0, ∀ w : Fin (r + 1) → ℝ, w ⟨0, Nat.zero_lt_succ r⟩ = 0 →
      c * ‖w‖ ^ 2 ≤ ∑ l ∈ Finset.Icc 1 r, ∫ u in (-1 : ℝ)..0,
        ((Polynomial.derivative^[l] (unitStencilPoly (fun m ↦
          if h : (0 : ℤ) ≤ m - ((k : ℤ) - (r : ℤ)) ∧ m - ((k : ℤ) - (r : ℤ)) < (r + 1 : ℤ)
          then w ⟨(m - ((k : ℤ) - (r : ℤ))).toNat, by omega⟩ else 0) r k)).eval u) ^ 2 := by
  let evalW : (Fin (r + 1) → ℝ) → ℤ → ℝ := fun w m ↦
    if h : (0 : ℤ) ≤ m - ((k : ℤ) - (r : ℤ)) ∧ m - ((k : ℤ) - (r : ℤ)) < (r + 1 : ℤ)
    then w ⟨(m - ((k : ℤ) - (r : ℤ))).toNat, by omega⟩ else 0
  let Q : (Fin (r + 1) → ℝ) → ℝ := fun w ↦ ∑ l ∈ Finset.Icc 1 r,
    ∫ u in (-1 : ℝ)..0, ((Polynomial.derivative^[l] (unitStencilPoly (evalW w) r k)).eval u) ^ 2
  set Sset : Finset ℤ := Finset.Icc ((k : ℤ) - (r : ℤ)) (k : ℤ)
  have hQ_cont : Continuous Q := by
    have hQ_eq : ∀ w : Fin (r + 1) → ℝ, Q w = ∑ l ∈ Finset.Icc 1 r,
        ∑ m ∈ Sset, ∑ n ∈ Sset, evalW w m * evalW w n * ∫ u in (-1 : ℝ)..0,
          (Polynomial.derivative^[l] (Lagrange.basis Sset (fun t : ℤ ↦ (t : ℝ)) m)).eval u *
          (Polynomial.derivative^[l] (Lagrange.basis Sset (fun t : ℤ ↦ (t : ℝ)) n)).eval u :=
      fun w ↦ Finset.sum_congr rfl fun l _ ↦ by
      have hder : Polynomial.derivative^[l] (unitStencilPoly (evalW w) r k) = ∑ m ∈ Sset,
          Polynomial.C (evalW w m) *
            Polynomial.derivative^[l] (Lagrange.basis Sset (fun t : ℤ ↦ (t : ℝ)) m) := by
        rw [unitStencilPoly_def, Lagrange.interpolate_apply, Polynomial.iterate_derivative_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Polynomial.iterate_derivative_C_mul _ _ _
      have hsq : ∀ u : ℝ, ((Polynomial.derivative^[l] (unitStencilPoly (evalW w) r k)).eval u) ^ 2 =
          ∑ m ∈ Sset, ∑ n ∈ Sset, (evalW w m * evalW w n) *
            ((Polynomial.derivative^[l] (Lagrange.basis Sset (fun t : ℤ ↦ (t : ℝ)) m)).eval u *
            (Polynomial.derivative^[l] (Lagrange.basis Sset (fun t : ℤ ↦ (t : ℝ)) n)).eval u) :=
        fun u ↦ by
        rw [hder, Polynomial.eval_finsetSum, sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by simp [Polynomial.eval_mul]; ring
      simp_rw [hsq]; rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [intervalIntegral.integral_finsetSum]
        · exact Finset.sum_congr rfl fun _ _ ↦ intervalIntegral.integral_const_mul _ _
        · exact fun _ _ ↦ (continuous_const.mul ((Polynomial.continuous _).mul
            (Polynomial.continuous _))).intervalIntegrable _ _
      · exact fun _ _ ↦ (continuous_finsetSum Sset fun _ _ ↦ continuous_const.mul
          ((Polynomial.continuous _).mul (Polynomial.continuous _))).intervalIntegrable _ _
    have hev : ∀ p : ℤ, Continuous fun w : Fin (r + 1) → ℝ ↦ evalW w p := fun p ↦ by
      dsimp only [evalW]; split_ifs
      · exact continuous_apply _
      · exact continuous_const
    exact (continuous_finsetSum _ fun _ _ ↦ continuous_finsetSum _ fun m _ ↦
      continuous_finsetSum _ fun n _ ↦ ((hev m).mul (hev n)).mul continuous_const).congr
      fun w ↦ (hQ_eq w).symm
  let K : Set (Fin (r + 1) → ℝ) := Metric.sphere (0 : Fin (r + 1) → ℝ) 1 ∩
    {w | w ⟨0, Nat.zero_lt_succ r⟩ = 0}
  have hK_ne : K.Nonempty := by
    let e : Fin (r + 1) → ℝ := fun i ↦ if i.1 = 1 then 1 else 0
    refine ⟨e, ?_, by simp [e]⟩
    rw [Metric.mem_sphere, dist_zero_right, Pi.norm_def]
    have hsup : (Finset.univ.sup fun i : Fin (r + 1) ↦ ‖e i‖₊) = 1 := by
      refine le_antisymm (Finset.sup_le fun i _ ↦ by dsimp [e]; split_ifs <;> simp) ?_
      have h1 := Finset.le_sup (f := fun i : Fin (r + 1) ↦ ‖e i‖₊)
        (Finset.mem_univ (⟨1, by omega⟩ : Fin (r + 1)))
      simpa [e] using h1
    rw [hsup]; norm_num
  obtain ⟨w_min, hw_min_mem, hw_min⟩ := ((isCompact_sphere (0 : Fin (r + 1) → ℝ) 1).inter_right
    (isClosed_eq (continuous_apply _) continuous_const)).exists_isMinOn hK_ne hQ_cont.continuousOn
  have hQ_pos : ∀ w ∈ K, 0 < Q w := fun w hw ↦ by
    by_contra hle
    have hQ0 : Q w = 0 := le_antisymm (not_lt.mp hle) (Finset.sum_nonneg fun _ _ ↦
      intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _)
    set P : Polynomial ℝ := unitStencilPoly (evalW w) r k
    have hint0 : ∫ u in (-1 : ℝ)..0, (P.derivative.eval u) ^ 2 = 0 := by
      have h1 := Finset.single_le_sum (f := fun l ↦ ∫ u in (-1 : ℝ)..0,
        ((Polynomial.derivative^[l] (unitStencilPoly (evalW w) r k)).eval u) ^ 2)
        (fun _ _ ↦ intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _)
        (Finset.mem_Icc.mpr ⟨le_rfl, hr⟩)
      have h0 : 0 ≤ ∫ u in (-1 : ℝ)..0, (P.derivative.eval u) ^ 2 :=
        intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
      simp only [Function.iterate_one] at h1; linarith
    have hP_const : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero
      (Polynomial.derivative_eq_zero.mp (poly_eq_zero_of_integral_sq_eq_zero hint0))
    have hval0 : evalW w ((k : ℤ) - (r : ℤ)) = 0 := by
      dsimp only [evalW]; rw [dite_eq_left (by omega)]
      have hw0 : w ⟨0, Nat.zero_lt_succ r⟩ = 0 := hw.2
      convert hw0 using 2; exact Fin.ext (by simp)
    have hw_zero : w = 0 := by
      ext i
      have hm1 := Lagrange.eval_interpolate_at_node (evalW w) (unit_grid_injOn _)
        (Finset.mem_Icc.mpr (by omega) : (k : ℤ) - (r : ℤ) + (i.1 : ℤ) ∈ Sset)
      have hm0 := Lagrange.eval_interpolate_at_node (evalW w) (unit_grid_injOn _)
        (Finset.mem_Icc.mpr (by omega) : (k : ℤ) - (r : ℤ) ∈ Sset)
      change P.eval _ = evalW w _ at hm1 hm0; rw [hP_const, Polynomial.eval_C] at hm1 hm0
      dsimp only [evalW] at hm1; rw [dite_eq_left (by omega)] at hm1
      simpa [show (((k : ℤ) - (r : ℤ) + (i.1 : ℤ)) - ((k : ℤ) - (r : ℤ))).toNat = i.1 by omega]
        using hm1.symm.trans (hm0.trans hval0)
    have hn := hw.1; rw [Metric.mem_sphere, dist_zero_right, hw_zero, norm_zero] at hn; linarith
  refine ⟨Q w_min, hQ_pos w_min hw_min_mem, fun w hw0 ↦ ?_⟩
  by_cases hwn : ‖w‖ = 0
  · rw [hwn, zero_pow two_ne_zero, mul_zero]
    exact Finset.sum_nonneg fun _ _ ↦
      intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
  · have hnorm_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hwn)
    let u : Fin (r + 1) → ℝ := ‖w‖⁻¹ • w
    have hu_mem : u ∈ K := ⟨by rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hnorm_pos), inv_mul_cancel₀ hnorm_pos.ne'],
      by change ‖w‖⁻¹ * w ⟨0, Nat.zero_lt_succ r⟩ = 0; rw [hw0, mul_zero]⟩
    have hscale : Q w = ‖w‖ ^ 2 * Q u := by
      have hweq : evalW w = fun m ↦ ‖w‖ * evalW u m := by
        ext m; dsimp only [evalW, u]; split_ifs
        · change w _ = ‖w‖ * (‖w‖⁻¹ * w _)
          rw [← mul_assoc, mul_inv_cancel₀ hnorm_pos.ne', one_mul]
        · simp
      change (∑ l ∈ Finset.Icc 1 r, ∫ t in (-1 : ℝ)..0, ((Polynomial.derivative^[l]
          (unitStencilPoly (evalW w) r k)).eval t) ^ 2) = ‖w‖ ^ 2 * ∑ l ∈ Finset.Icc 1 r,
        ∫ t in (-1 : ℝ)..0, ((Polynomial.derivative^[l] (unitStencilPoly (evalW u) r k)).eval t) ^ 2
      rw [hweq, unitStencilPoly_quadratic_scale]
    change Q w_min * ‖w‖ ^ 2 ≤ Q w; rw [hscale, mul_comm (Q w_min)]
    exact mul_le_mul_of_nonneg_left (isMinOn_iff.mp hw_min u hu_mem) (sq_nonneg _)

/-- Discontinuous `Θ(1)` lower bound on `smoothnessIndicator` across an isolated jump inside
`[x_{j+m₀-1}, x_{j+m₀}]` with exterior one-sided continuity at the cell endpoints. -/
theorem exists_pos_le_smoothnessIndicator_of_jump {f : ℝ → ℝ} {A B x_d : ℝ} {r k n : ℕ}
    {x₀ : ℝ → ℝ} {j : ℝ → ℤ} {m₀ : ℤ}
    (hf : HasIsolatedStencilJump f A B x_d n) (hr : 1 ≤ r)
    (hm₀_lo : (k : ℤ) - (r : ℤ) + 1 ≤ m₀) (hm₀_hi : m₀ ≤ (k : ℤ))
    (hsub : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      A < gridNode (x₀ h) h (j h + (k : ℤ) - (r : ℤ)) ∧
      gridNode (x₀ h) h (j h + (k : ℤ)) < B ∧
      x_d ∈ Set.Icc (gridNode (x₀ h) h (j h + m₀ - 1)) (gridNode (x₀ h) h (j h + m₀)) ∧
      ContinuousWithinAt f (Set.Iic (gridNode (x₀ h) h (j h + m₀ - 1)))
        (gridNode (x₀ h) h (j h + m₀ - 1)) ∧
      ContinuousWithinAt f (Set.Ici (gridNode (x₀ h) h (j h + m₀)))
        (gridNode (x₀ h) h (j h + m₀))) :
    ∃ c > 0, ∀ᶠ h in 𝓝[>] (0 : ℝ), c ≤ smoothnessIndicator f (x₀ h) h (j h) r k := by
  obtain ⟨hAB, hxd_AB, f_L, f_R, hfL, hfR, hne_LR, heqL, heqR, _⟩ := hf
  set Δ : ℝ := |f_R x_d - f_L x_d|
  have hΔ4 : 0 < Δ / 4 := div_pos (abs_pos.mpr (sub_ne_zero.mpr hne_LR.symm)) (by norm_num)
  obtain ⟨c₀, hc₀_pos, hc₀⟩ := exists_pos_unit_sphere_lower_bound (r := r) (k := k) hr
  refine ⟨c₀ * (Δ / 4) ^ 2, by positivity, ?_⟩
  have hbm : ∀ (g : ℝ → ℝ), ContinuousOn g (Set.Icc A B) →
      ∀ᶠ x in 𝓝 x_d, |g x - g x_d| < Δ / 4 := fun g hg ↦
    Filter.Eventually.mono ((hg.continuousAt (Icc_mem_nhds hxd_AB.1 hxd_AB.2)).tendsto
      (Metric.ball_mem_nhds (g x_d) hΔ4)) fun _ hx ↦ by
      simpa [Metric.mem_ball, Real.dist_eq] using hx
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (hbm f_L hfL.continuousOn) (hbm f_R hfR.continuousOn))
  filter_upwards [self_mem_nhdsWithin, hsub, nhdsWithin_le_nhds (Iio_mem_nhds
    (by positivity : 0 < δ / ((r : ℝ) + 1)))] with h hh hsub_h hδ_h
  rcases hsub_h with ⟨hA_lt, hB_lt, hxd_cell, hca, hcb⟩
  set a_c := gridNode (x₀ h) h (j h + m₀ - 1); set b_c := gridNode (x₀ h) h (j h + m₀)
  have hAa : A < a_c := hA_lt.trans_le (gridNode_mono hh.le (by omega))
  have hab : a_c < b_c := gridNode_strictMono hh (by omega)
  have hbB : b_c < B := (gridNode_mono hh.le (by omega)).trans_lt hB_lt
  have hf_L_a : f a_c = f_L a_c := tendsto_nhds_unique (hca.mono Set.Iio_subset_Iic_self).tendsto
    (((hfL.continuousOn.continuousWithinAt ⟨hAa.le, (hab.trans hbB).le⟩).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (Ioo_mem_nhdsLT hAa) fun _ hy ↦ ⟨hy.1.le, hy.2.le.trans
        (hab.trans hbB).le⟩)).tendsto.congr' (Filter.eventuallyEq_of_mem (Ioo_mem_nhdsLT hAa)
        fun _ hy ↦ heqL ⟨hy.1.le, hy.2.trans_le hxd_cell.1⟩).symm)
  have hf_R_b : f b_c = f_R b_c := tendsto_nhds_unique (hcb.mono Set.Ioi_subset_Ici_self).tendsto
    (((hfR.continuousOn.continuousWithinAt ⟨(hAa.trans hab).le, hbB.le⟩).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (Ioo_mem_nhdsGT hbB) fun _ hy ↦ ⟨(hAa.trans hab).le.trans hy.1.le,
        hy.2.le⟩)).tendsto.congr' (Filter.eventuallyEq_of_mem (Ioo_mem_nhdsGT hbB)
        fun _ hy ↦ heqR ⟨hxd_cell.2.trans_lt hy.1, hy.2.le⟩).symm)
  have hgap : Δ / 2 ≤ |f b_c - f a_c| := by
    have hba : b_c - a_c = h := by simp [a_c, b_c]; ring
    have hhδ : h < δ := lt_of_lt_of_le hδ_h
      (div_le_self hδ_pos.le (by linarith [show (0 : ℝ) ≤ r from Nat.cast_nonneg r]))
    have ha_fL : |f_L a_c - f_L x_d| < Δ / 4 := (hδ (Metric.mem_ball.mpr (by
      rw [Real.dist_eq, abs_of_nonpos (by linarith [hxd_cell.1])]; linarith [hxd_cell.2, hba]))).1
    have hb_fR : |f_R b_c - f_R x_d| < Δ / 4 := (hδ (Metric.mem_ball.mpr (by
      rw [Real.dist_eq, abs_of_nonneg (by linarith [hxd_cell.2])]; linarith [hxd_cell.1, hba]))).2
    rw [hf_L_a, hf_R_b]
    have htri : Δ ≤ |f_R b_c - f_L a_c| + |f_R b_c - f_R x_d| + |f_L a_c - f_L x_d| := by
      rw [show Δ = |f_R x_d - f_L x_d| from rfl, show f_R x_d - f_L x_d =
        (f_R b_c - f_L a_c) - (f_R b_c - f_R x_d) + (f_L a_c - f_L x_d) by ring]
      exact (abs_add_le _ _).trans (by linarith [abs_sub (f_R b_c - f_L a_c) (f_R b_c - f_R x_d)])
    linarith
  set x_left := gridNode (x₀ h) h (j h + (k : ℤ) - (r : ℤ))
  let w : Fin (r + 1) → ℝ :=
    fun i ↦ f (gridNode (x₀ h) h (j h + (k : ℤ) - (r : ℤ) + (i.1 : ℤ))) - f x_left
  set i_a : Fin (r + 1) := ⟨(m₀ - 1 - ((k : ℤ) - (r : ℤ))).toNat, by omega⟩
  set i_b : Fin (r + 1) := ⟨(m₀ - ((k : ℤ) - (r : ℤ))).toNat, by omega⟩
  have hdiff_ab : w i_b - w i_a = f b_c - f a_c := by
    simp only [w, a_c, b_c, i_a, i_b]
    rw [show j h + (k : ℤ) - (r : ℤ) + ((m₀ - ((k : ℤ) - (r : ℤ))).toNat : ℤ) = j h + m₀ by omega,
      show j h + (k : ℤ) - (r : ℤ) + ((m₀ - 1 - ((k : ℤ) - (r : ℤ))).toNat : ℤ) =
        j h + m₀ - 1 by omega]; ring
  have hnorm_sq : (Δ / 4) ^ 2 ≤ ‖w‖ ^ 2 := by
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    have htri : Δ / 2 ≤ |w i_b| + |w i_a| := (hdiff_ab ▸ hgap).trans (abs_sub (w i_b) (w i_a))
    have hnb : |w i_b| ≤ ‖w‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm w i_b
    have hna : |w i_a| ≤ ‖w‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm w i_a
    linarith
  rw [smoothnessIndicator_eq_unit hh (j h) r k]
  refine (mul_le_mul_of_nonneg_left hnorm_sq hc₀_pos.le).trans
    ((hc₀ w (by simp [w, x_left])).trans_eq ?_)
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hsub_c : Polynomial.derivative^[l]
      (unitStencilPoly (fun m ↦ f (gridNode (x₀ h) h (j h + m))) r k) = Polynomial.derivative^[l]
        (unitStencilPoly (fun m ↦ f (gridNode (x₀ h) h (j h + m)) - f x_left) r k) := by
    rw [unitStencilPoly_sub_const, Polynomial.iterate_derivative_sub,
      Polynomial.iterate_derivative_C (Finset.mem_Icc.mp hl).1, sub_zero]
  rw [hsub_c, show unitStencilPoly (fun m ↦ f (gridNode (x₀ h) h (j h + m)) - f x_left) r k =
      unitStencilPoly (fun m ↦ if hm : (0 : ℤ) ≤ m - ((k : ℤ) - (r : ℤ)) ∧
        m - ((k : ℤ) - (r : ℤ)) < (r + 1 : ℤ) then w ⟨(m - ((k : ℤ) - (r : ℤ))).toNat, by omega⟩
        else 0) r k by
      rw [unitStencilPoly_def, unitStencilPoly_def]
      refine Lagrange.interpolate_eq_of_values_eq_on _ _ fun m hm ↦ ?_
      rw [Finset.mem_Icc] at hm
      rw [dite_eq_left (by omega : (0 : ℤ) ≤ m - ((k : ℤ) - (r : ℤ)) ∧
        m - ((k : ℤ) - (r : ℤ)) < (r + 1 : ℤ))]
      simp only [w]; congr 3; omega]

end SmoothnessScaling

/-! ### 3. Explicit Smoothness Indicator Formulas for `r = 3` and `r = 4` -/

section ExplicitFormulas

/-- Linear combinations `\delta_s^k` for the explicit `r = 3` smoothness indicator. -/
@[expose] noncomputable def deltaR3 (f : ℝ → ℝ) (x₀ h : ℝ) (j : ℤ) (k s : ℕ) : ℝ :=
  let v : ℤ → ℝ := fun m ↦ f (gridNode x₀ h (j + m))
  match k, s with
  | 0, 1 => -(1 / 3) * v (-3) + (3 / 2) * v (-2) - 3 * v (-1) + (11 / 6) * v 0
  | 0, 2 => -(1 / 2) * v (-3) + 2 * v (-2) - (5 / 2) * v (-1) + v 0
  | 0, 3 => -(1 / 6) * v (-3) + (1 / 2) * v (-2) - (1 / 2) * v (-1) + (1 / 6) * v 0
  | 1, 1 => (1 / 6) * v (-2) - v (-1) + (1 / 2) * v 0 + (1 / 3) * v 1
  | 1, 2 => (1 / 2) * v (-1) - v 0 + (1 / 2) * v 1
  | 1, 3 => -(1 / 6) * v (-2) + (1 / 2) * v (-1) - (1 / 2) * v 0 + (1 / 6) * v 1
  | 2, 1 => -(1 / 3) * v (-1) - (1 / 2) * v 0 + v 1 - (1 / 6) * v 2
  | 2, 2 => (1 / 2) * v (-1) - v 0 + (1 / 2) * v 1
  | 2, 3 => -(1 / 6) * v (-1) + (1 / 2) * v 0 - (1 / 2) * v 1 + (1 / 6) * v 2
  | _, _ => 0

theorem deltaR3_def (f : ℝ → ℝ) (x₀ h : ℝ) (j : ℤ) (k s : ℕ) :
    deltaR3 f x₀ h j k s = let v : ℤ → ℝ := fun m ↦ f (gridNode x₀ h (j + m))
      match k, s with
      | 0, 1 => -(1 / 3) * v (-3) + (3 / 2) * v (-2) - 3 * v (-1) + (11 / 6) * v 0
      | 0, 2 => -(1 / 2) * v (-3) + 2 * v (-2) - (5 / 2) * v (-1) + v 0
      | 0, 3 => -(1 / 6) * v (-3) + (1 / 2) * v (-2) - (1 / 2) * v (-1) + (1 / 6) * v 0
      | 1, 1 => (1 / 6) * v (-2) - v (-1) + (1 / 2) * v 0 + (1 / 3) * v 1
      | 1, 2 => (1 / 2) * v (-1) - v 0 + (1 / 2) * v 1
      | 1, 3 => -(1 / 6) * v (-2) + (1 / 2) * v (-1) - (1 / 2) * v 0 + (1 / 6) * v 1
      | 2, 1 => -(1 / 3) * v (-1) - (1 / 2) * v 0 + v 1 - (1 / 6) * v 2
      | 2, 2 => (1 / 2) * v (-1) - v 0 + (1 / 2) * v 1
      | 2, 3 => -(1 / 6) * v (-1) + (1 / 2) * v 0 - (1 / 2) * v 1 + (1 / 6) * v 2
      | _, _ => 0 := rfl

/-- Explicit quadratic form for the `r = 3` smoothness indicator `I_k^{3,j}`. -/
@[expose]
noncomputable def smoothnessIndicatorR3Formula (f : ℝ → ℝ) (x₀ h : ℝ) (j : ℤ) (k : ℕ) : ℝ :=
  let d1 := deltaR3 f x₀ h j k 1; let d2 := deltaR3 f x₀ h j k 2; let d3 := deltaR3 f x₀ h j k 3
  d1 ^ 2 - 2 * d1 * d2 + 2 * d1 * d3 + (16 / 3) * d2 ^ 2 - 15 * d2 * d3 + (249 / 5) * d3 ^ 2

theorem smoothnessIndicatorR3Formula_def (f : ℝ → ℝ) (x₀ h : ℝ) (j : ℤ) (k : ℕ) :
    smoothnessIndicatorR3Formula f x₀ h j k =
      let d1 := deltaR3 f x₀ h j k 1; let d2 := deltaR3 f x₀ h j k 2; let d3 := deltaR3 f x₀ h j k 3
      d1 ^ 2 - 2 * d1 * d2 + 2 * d1 * d3 + (16 / 3) * d2 ^ 2 - 15 * d2 * d3 +
        (249 / 5) * d3 ^ 2 := rfl

/-- Linear combinations `\delta_s^k` for the explicit `r = 4` smoothness indicator. -/
@[expose] noncomputable def deltaR4 (f : ℝ → ℝ) (x₀ h : ℝ) (j : ℤ) (k s : ℕ) : ℝ :=
  let v : ℤ → ℝ := fun m ↦ f (gridNode x₀ h (j + m))
  match k, s with
  | 0, 1 => (1 / 6) * (v 0 - 4 * v (-1) + 6 * v (-2) - 4 * v (-3) + v (-4))
  | 0, 2 => (1 / 4) * (5 * v 0 - 18 * v (-1) + 24 * v (-2) - 14 * v (-3) + 3 * v (-4))
  | 0, 3 => (1 / 12) * (35 * v 0 - 104 * v (-1) + 114 * v (-2) - 56 * v (-3) + 11 * v (-4))
  | 0, 4 => (1 / 12) * (25 * v 0 - 48 * v (-1) + 36 * v (-2) - 16 * v (-3) + 3 * v (-4))
  | 1, 1 => (1 / 6) * (v 1 - 4 * v 0 + 6 * v (-1) - 4 * v (-2) + v (-3))
  | 1, 2 => (1 / 4) * (3 * v 1 - 10 * v 0 + 12 * v (-1) - 6 * v (-2) + v (-3))
  | 1, 3 => (1 / 12) * (11 * v 1 - 20 * v 0 + 6 * v (-1) + 4 * v (-2) - v (-3))
  | 1, 4 => (1 / 12) * (3 * v 1 + 10 * v 0 - 18 * v (-1) + 6 * v (-2) - v (-3))
  | 2, 1 => (1 / 6) * (v 2 - 4 * v 1 + 6 * v 0 - 4 * v (-1) + v (-2))
  | 2, 2 => (1 / 4) * (v 2 - 2 * v 1 + 2 * v (-1) - v (-2))
  | 2, 3 => (1 / 12) * (-v 2 + 16 * v 1 - 30 * v 0 + 16 * v (-1) - v (-2))
  | 2, 4 => (1 / 12) * (-v 2 + 8 * v 1 - 8 * v (-1) + v (-2))
  | 3, 1 => (1 / 6) * (v 3 - 4 * v 2 + 6 * v 1 - 4 * v 0 + v (-1))
  | 3, 2 => (1 / 4) * (-v 3 + 6 * v 2 - 12 * v 1 + 10 * v 0 - 3 * v (-1))
  | 3, 3 => (1 / 12) * (-v 3 + 4 * v 2 + 6 * v 1 - 20 * v 0 + 11 * v (-1))
  | 3, 4 => (1 / 12) * (v 3 - 6 * v 2 + 18 * v 1 - 10 * v 0 - 3 * v (-1))
  | _, _ => 0

theorem deltaR4_def (f : ℝ → ℝ) (x₀ h : ℝ) (j : ℤ) (k s : ℕ) :
    deltaR4 f x₀ h j k s = let v : ℤ → ℝ := fun m ↦ f (gridNode x₀ h (j + m))
      match k, s with
      | 0, 1 => (1 / 6) * (v 0 - 4 * v (-1) + 6 * v (-2) - 4 * v (-3) + v (-4))
      | 0, 2 => (1 / 4) * (5 * v 0 - 18 * v (-1) + 24 * v (-2) - 14 * v (-3) + 3 * v (-4))
      | 0, 3 => (1 / 12) * (35 * v 0 - 104 * v (-1) + 114 * v (-2) - 56 * v (-3) + 11 * v (-4))
      | 0, 4 => (1 / 12) * (25 * v 0 - 48 * v (-1) + 36 * v (-2) - 16 * v (-3) + 3 * v (-4))
      | 1, 1 => (1 / 6) * (v 1 - 4 * v 0 + 6 * v (-1) - 4 * v (-2) + v (-3))
      | 1, 2 => (1 / 4) * (3 * v 1 - 10 * v 0 + 12 * v (-1) - 6 * v (-2) + v (-3))
      | 1, 3 => (1 / 12) * (11 * v 1 - 20 * v 0 + 6 * v (-1) + 4 * v (-2) - v (-3))
      | 1, 4 => (1 / 12) * (3 * v 1 + 10 * v 0 - 18 * v (-1) + 6 * v (-2) - v (-3))
      | 2, 1 => (1 / 6) * (v 2 - 4 * v 1 + 6 * v 0 - 4 * v (-1) + v (-2))
      | 2, 2 => (1 / 4) * (v 2 - 2 * v 1 + 2 * v (-1) - v (-2))
      | 2, 3 => (1 / 12) * (-v 2 + 16 * v 1 - 30 * v 0 + 16 * v (-1) - v (-2))
      | 2, 4 => (1 / 12) * (-v 2 + 8 * v 1 - 8 * v (-1) + v (-2))
      | 3, 1 => (1 / 6) * (v 3 - 4 * v 2 + 6 * v 1 - 4 * v 0 + v (-1))
      | 3, 2 => (1 / 4) * (-v 3 + 6 * v 2 - 12 * v 1 + 10 * v 0 - 3 * v (-1))
      | 3, 3 => (1 / 12) * (-v 3 + 4 * v 2 + 6 * v 1 - 20 * v 0 + 11 * v (-1))
      | 3, 4 => (1 / 12) * (v 3 - 6 * v 2 + 18 * v 1 - 10 * v 0 - 3 * v (-1))
      | _, _ => 0 := rfl

/-- Explicit quadratic form for the `r = 4` smoothness indicator `I_k^{4,j}`. -/
@[expose]
noncomputable def smoothnessIndicatorR4Formula (f : ℝ → ℝ) (x₀ h : ℝ) (j : ℤ) (k : ℕ) : ℝ :=
  let d1 := deltaR4 f x₀ h j k 1; let d2 := deltaR4 f x₀ h j k 2
  let d3 := deltaR4 f x₀ h j k 3; let d4 := deltaR4 f x₀ h j k 4
  (1748 / 35) * d1 ^ 2 + (83 / 15) * d2 ^ 2 + (4 / 3) * d3 ^ 2 + d4 ^ 2 -
    (46 / 3) * d1 * d2 + (12 / 5) * d1 * d3 - (1 / 2) * d1 * d4 -
    (5 / 2) * d2 * d3 + (2 / 3) * d2 * d4 - d3 * d4

theorem smoothnessIndicatorR4Formula_def (f : ℝ → ℝ) (x₀ h : ℝ) (j : ℤ) (k : ℕ) :
    smoothnessIndicatorR4Formula f x₀ h j k =
      let d1 := deltaR4 f x₀ h j k 1; let d2 := deltaR4 f x₀ h j k 2
      let d3 := deltaR4 f x₀ h j k 3; let d4 := deltaR4 f x₀ h j k 4
      (1748 / 35) * d1 ^ 2 + (83 / 15) * d2 ^ 2 + (4 / 3) * d3 ^ 2 + d4 ^ 2 -
        (46 / 3) * d1 * d2 + (12 / 5) * d1 * d3 - (1 / 2) * d1 * d4 -
        (5 / 2) * d2 * d3 + (2 / 3) * d2 * d4 - d3 * d4 := rfl

private lemma integral_poly_deg6 (c0 c1 c2 c3 c4 c5 c6 : ℝ) :
    ∫ u in (-1 : ℝ)..0, (c0 + c1 * u + c2 * u ^ 2 + c3 * u ^ 3 +
        c4 * u ^ 4 + c5 * u ^ 5 + c6 * u ^ 6) =
      c0 - c1 / 2 + c2 / 3 - c3 / 4 + c4 / 5 - c5 / 6 + c6 / 7 := by
  have hi : ∀ (m : ℕ) (a : ℝ),
      IntervalIntegrable (fun u : ℝ ↦ a * u ^ m) MeasureTheory.volume (-1) 0 :=
    fun m a ↦ (continuous_const.mul (continuous_pow m)).intervalIntegrable _ _
  rw [show (fun u : ℝ ↦ c0 + c1 * u + c2 * u ^ 2 + c3 * u ^ 3 + c4 * u ^ 4 + c5 * u ^ 5 +
      c6 * u ^ 6) = fun u : ℝ ↦ c0 * u ^ 0 + c1 * u ^ 1 + c2 * u ^ 2 + c3 * u ^ 3 +
      c4 * u ^ 4 + c5 * u ^ 5 + c6 * u ^ 6 by ext u; simp]
  rw [intervalIntegral.integral_add ((hi 0 c0 |>.add (hi 1 c1) |>.add (hi 2 c2) |>.add
      (hi 3 c3) |>.add (hi 4 c4) |>.add (hi 5 c5))) (hi 6 c6),
    intervalIntegral.integral_add ((hi 0 c0 |>.add (hi 1 c1) |>.add (hi 2 c2) |>.add
      (hi 3 c3) |>.add (hi 4 c4))) (hi 5 c5),
    intervalIntegral.integral_add ((hi 0 c0 |>.add (hi 1 c1) |>.add (hi 2 c2) |>.add
      (hi 3 c3))) (hi 4 c4),
    intervalIntegral.integral_add ((hi 0 c0 |>.add (hi 1 c1) |>.add (hi 2 c2))) (hi 3 c3),
    intervalIntegral.integral_add ((hi 0 c0 |>.add (hi 1 c1))) (hi 2 c2),
    intervalIntegral.integral_add (hi 0 c0) (hi 1 c1)]
  simp only [intervalIntegral.integral_const_mul, integral_pow]; norm_num; ring

private lemma eval_iterate_deriv_C_mul_X_pow (c : ℝ) (n l : ℕ) (u : ℝ) :
    (Polynomial.derivative^[l] (Polynomial.C c * Polynomial.X ^ n)).eval u =
      c * (n.descFactorial l : ℝ) * u ^ (n - l) := by
  rw [Polynomial.iterate_derivative_C_mul, Polynomial.iterate_derivative_X_pow_eq_smul]
  simp [Polynomial.eval_smul, smul_eq_mul]; ring

private lemma eval_iterate_deriv_deg4 (c0 c1 c2 c3 c4 : ℝ) (l : ℕ) (u : ℝ) :
    (Polynomial.derivative^[l] (Polynomial.C c0 + Polynomial.C c1 * Polynomial.X +
      Polynomial.C c2 * Polynomial.X ^ 2 + Polynomial.C c3 * Polynomial.X ^ 3 +
      Polynomial.C c4 * Polynomial.X ^ 4)).eval u =
    c0 * (Nat.descFactorial 0 l : ℝ) * u ^ (0 - l) +
      c1 * (Nat.descFactorial 1 l : ℝ) * u ^ (1 - l) +
      c2 * (Nat.descFactorial 2 l : ℝ) * u ^ (2 - l) +
      c3 * (Nat.descFactorial 3 l : ℝ) * u ^ (3 - l) +
      c4 * (Nat.descFactorial 4 l : ℝ) * u ^ (4 - l) := by
  let coeff : Fin 5 → ℝ := ![c0, c1, c2, c3, c4]
  have hsum : Polynomial.C c0 + Polynomial.C c1 * Polynomial.X +
      Polynomial.C c2 * Polynomial.X ^ 2 + Polynomial.C c3 * Polynomial.X ^ 3 +
      Polynomial.C c4 * Polynomial.X ^ 4 =
      ∑ i : Fin 5, Polynomial.C (coeff i) * Polynomial.X ^ (i : ℕ) := by
    rw [Fin.sum_univ_five]; simp [coeff]
  rw [hsum, Polynomial.iterate_derivative_sum, Polynomial.eval_finsetSum, Fin.sum_univ_five]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, eval_iterate_deriv_C_mul_X_pow, coeff,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rfl

private lemma unit_poly_integral_deg4 (a0 d1 d2 d3 d4 : ℝ) :
    (∑ l ∈ Finset.Icc 1 4, ∫ u in (-1 : ℝ)..0, ((Polynomial.derivative^[l]
      (Polynomial.C a0 + Polynomial.C d4 * Polynomial.X +
        Polynomial.C (d3 / 2) * Polynomial.X ^ 2 + Polynomial.C (d2 / 3) * Polynomial.X ^ 3 +
        Polynomial.C (d1 / 4) * Polynomial.X ^ 4)).eval u) ^ 2) =
      (1748 / 35) * d1 ^ 2 + (83 / 15) * d2 ^ 2 + (4 / 3) * d3 ^ 2 + d4 ^ 2 -
        (46 / 3) * d1 * d2 + (12 / 5) * d1 * d3 - (1 / 2) * d1 * d4 -
        (5 / 2) * d2 * d3 + (2 / 3) * d2 * d4 - d3 * d4 := by
  rw [show Finset.Icc 1 4 = ({1, 2, 3, 4} : Finset ℕ) by decide, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp_rw [eval_iterate_deriv_deg4]
  norm_num [Nat.descFactorial_succ, Nat.descFactorial_zero]
  rw [show (fun u : ℝ ↦ (d4 + d3 * u + d2 * u ^ 2 + d1 * u ^ 3) ^ 2) = fun u ↦ d4 ^ 2 +
      (2 * d3 * d4) * u + (d3 ^ 2 + 2 * d2 * d4) * u ^ 2 + (2 * d2 * d3 + 2 * d1 * d4) * u ^ 3 +
      (d2 ^ 2 + 2 * d1 * d3) * u ^ 4 + (2 * d1 * d2) * u ^ 5 + (d1 ^ 2) * u ^ 6 by ext u; ring,
    show (fun u : ℝ ↦ (d3 + d2 / 3 * 6 * u + d1 / 4 * 12 * u ^ 2) ^ 2) = fun u ↦ d3 ^ 2 +
      (4 * d2 * d3) * u + (4 * d2 ^ 2 + 6 * d1 * d3) * u ^ 2 + (12 * d1 * d2) * u ^ 3 +
      (9 * d1 ^ 2) * u ^ 4 + 0 * u ^ 5 + 0 * u ^ 6 by ext u; ring,
    show (fun u : ℝ ↦ (d2 / 3 * 6 + d1 / 4 * 24 * u) ^ 2) = fun u ↦ 4 * d2 ^ 2 +
      (24 * d1 * d2) * u + (36 * d1 ^ 2) * u ^ 2 + 0 * u ^ 3 + 0 * u ^ 4 + 0 * u ^ 5 +
      0 * u ^ 6 by ext u; ring,
    integral_poly_deg6, integral_poly_deg6, integral_poly_deg6]
  ring

private lemma degree_C_mul_X_pow_le (a : ℝ) (k : ℕ) :
    (Polynomial.C a * Polynomial.X ^ k).degree ≤ (k : WithBot ℕ) :=
  (Polynomial.degree_mul_le _ _).trans <| by
    simpa using add_le_add (Polynomial.degree_C_le (a := a)) (Polynomial.degree_X_pow_le (R := ℝ) k)

private lemma degree_cubic_lt_four (c0 c1 c2 c3 : ℝ) :
    (Polynomial.C c0 + Polynomial.C c1 * Polynomial.X + Polynomial.C c2 * Polynomial.X ^ 2 +
      Polynomial.C c3 * Polynomial.X ^ 3).degree < ((4 : ℕ) : WithBot ℕ) := by
  have h1 : (Polynomial.C c0 + Polynomial.C c1 * Polynomial.X).degree ≤ 1 :=
    (Polynomial.degree_add_le _ _).trans (max_le (Polynomial.degree_C_le.trans (by decide))
      ((Polynomial.degree_C_mul_X_le _).trans (by decide)))
  have h2 : (Polynomial.C c0 + Polynomial.C c1 * Polynomial.X +
      Polynomial.C c2 * Polynomial.X ^ 2).degree ≤ 2 :=
    (Polynomial.degree_add_le _ _).trans
      (max_le (h1.trans (by decide)) (degree_C_mul_X_pow_le c2 2))
  exact ((Polynomial.degree_add_le _ _).trans
    (max_le (h2.trans (by decide)) (degree_C_mul_X_pow_le c3 3))).trans_lt (by decide)

private lemma degree_quartic_lt_five (c0 c1 c2 c3 c4 : ℝ) :
    (Polynomial.C c0 + Polynomial.C c1 * Polynomial.X + Polynomial.C c2 * Polynomial.X ^ 2 +
      Polynomial.C c3 * Polynomial.X ^ 3 + Polynomial.C c4 * Polynomial.X ^ 4).degree <
      ((5 : ℕ) : WithBot ℕ) :=
  (Polynomial.degree_add_le _ _).trans_lt (max_lt
    ((degree_cubic_lt_four c0 c1 c2 c3).trans (by decide))
    ((degree_C_mul_X_pow_le c4 4).trans_lt (by decide)))

/-- Exactness of the explicit `r = 3` smoothness indicator quadratic form (`k = 0, 1, 2`). -/
theorem smoothnessIndicator_r3_eq {f : ℝ → ℝ} {x₀ h : ℝ} (hh : 0 < h) (j : ℤ)
    {k : ℕ} (hk : k < 3) :
    smoothnessIndicator f x₀ h j 3 k = smoothnessIndicatorR3Formula f x₀ h j k := by
  rw [smoothnessIndicator_eq_unit hh j 3 k, smoothnessIndicatorR3Formula_def]
  set v : ℤ → ℝ := fun m ↦ f (gridNode x₀ h (j + m))
  set d1 := deltaR3 f x₀ h j k 1; set d2 := deltaR3 f x₀ h j k 2; set d3 := deltaR3 f x₀ h j k 3
  set Q : Polynomial ℝ := Polynomial.C (v 0) + Polynomial.C d1 * Polynomial.X +
    Polynomial.C d2 * Polynomial.X ^ 2 + Polynomial.C d3 * Polynomial.X ^ 3
  have hunit : unitStencilPoly v 3 k = Q := by
    symm; rw [unitStencilPoly_def]
    refine Lagrange.eq_interpolate_of_eval_eq _ (unit_grid_injOn _) ?_ fun m hm ↦ ?_
    · rw [card_unit_stencil]; exact degree_cubic_lt_four _ _ _ _
    · rw [Finset.mem_Icc] at hm
      simp only [Q, d1, d2, d3, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, Polynomial.eval_pow, deltaR3_def]
      interval_cases k
      · have hmem : m = -3 ∨ m = -2 ∨ m = -1 ∨ m = 0 := by omega
        rcases hmem with rfl | rfl | rfl | rfl <;>
          first | (dsimp only [v]; norm_num; done) | (dsimp only [v]; norm_num; ring)
      · have hmem : m = -2 ∨ m = -1 ∨ m = 0 ∨ m = 1 := by omega
        rcases hmem with rfl | rfl | rfl | rfl <;>
          first | (dsimp only [v]; norm_num; done) | (dsimp only [v]; norm_num; ring)
      · have hmem : m = -1 ∨ m = 0 ∨ m = 1 ∨ m = 2 := by omega
        rcases hmem with rfl | rfl | rfl | rfl <;>
          first | (dsimp only [v]; norm_num; done) | (dsimp only [v]; norm_num; ring)
  rw [hunit]
  have hQ_eq : Q = Polynomial.C (v 0) + Polynomial.C d1 * Polynomial.X +
      Polynomial.C (2 * d2 / 2) * Polynomial.X ^ 2 + Polynomial.C (3 * d3 / 3) * Polynomial.X ^ 3 +
      Polynomial.C (0 / 4) * Polynomial.X ^ 4 := by
    simp only [Q, zero_div, Polynomial.C_0, zero_mul, add_zero,
      mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0),
      mul_div_cancel_left₀ _ (by norm_num : (3 : ℝ) ≠ 0)]
  have h4zero : Polynomial.derivative^[4] Q = 0 := Polynomial.iterate_derivative_eq_zero (by
    by_cases hQ0 : Q = 0
    · simp [hQ0]
    · exact (Polynomial.natDegree_lt_iff_degree_lt hQ0).mpr (degree_cubic_lt_four (v 0) d1 d2 d3))
  have hsplit : (∑ l ∈ Finset.Icc 1 3, ∫ u in (-1 : ℝ)..0,
      ((Polynomial.derivative^[l] Q).eval u) ^ 2) =
      ∑ l ∈ Finset.Icc 1 4, ∫ u in (-1 : ℝ)..0, ((Polynomial.derivative^[l] Q).eval u) ^ 2 := by
    rw [show Finset.Icc 1 4 = insert 4 (Finset.Icc 1 3) by decide, Finset.sum_insert (by decide),
      h4zero]; simp
  rw [hsplit, hQ_eq, unit_poly_integral_deg4]; ring

/-- Exactness of the explicit `r = 4` smoothness indicator quadratic form (`k = 0, 1, 2, 3`). -/
theorem smoothnessIndicator_r4_eq {f : ℝ → ℝ} {x₀ h : ℝ} (hh : 0 < h) (j : ℤ)
    {k : ℕ} (hk : k < 4) :
    smoothnessIndicator f x₀ h j 4 k = smoothnessIndicatorR4Formula f x₀ h j k := by
  rw [smoothnessIndicator_eq_unit hh j 4 k, smoothnessIndicatorR4Formula_def]
  set v : ℤ → ℝ := fun m ↦ f (gridNode x₀ h (j + m))
  set Q : Polynomial ℝ := Polynomial.C (v 0) + Polynomial.C (deltaR4 f x₀ h j k 4) * Polynomial.X +
    Polynomial.C (deltaR4 f x₀ h j k 3 / 2) * Polynomial.X ^ 2 +
    Polynomial.C (deltaR4 f x₀ h j k 2 / 3) * Polynomial.X ^ 3 +
    Polynomial.C (deltaR4 f x₀ h j k 1 / 4) * Polynomial.X ^ 4
  have hunit : unitStencilPoly v 4 k = Q := by
    symm; rw [unitStencilPoly_def]
    refine Lagrange.eq_interpolate_of_eval_eq _ (unit_grid_injOn _) ?_ fun m hm ↦ ?_
    · rw [card_unit_stencil]; exact degree_quartic_lt_five _ _ _ _ _
    · rw [Finset.mem_Icc] at hm
      simp only [Q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, Polynomial.eval_pow, deltaR4_def]
      interval_cases k
      · have hmem : m = -4 ∨ m = -3 ∨ m = -2 ∨ m = -1 ∨ m = 0 := by omega
        rcases hmem with rfl | rfl | rfl | rfl | rfl <;>
          first | (dsimp only [v]; norm_num; done) | (dsimp only [v]; norm_num; ring)
      · have hmem : m = -3 ∨ m = -2 ∨ m = -1 ∨ m = 0 ∨ m = 1 := by omega
        rcases hmem with rfl | rfl | rfl | rfl | rfl <;>
          first | (dsimp only [v]; norm_num; done) | (dsimp only [v]; norm_num; ring)
      · have hmem : m = -2 ∨ m = -1 ∨ m = 0 ∨ m = 1 ∨ m = 2 := by omega
        rcases hmem with rfl | rfl | rfl | rfl | rfl <;>
          first | (dsimp only [v]; norm_num; done) | (dsimp only [v]; norm_num; ring)
      · have hmem : m = -1 ∨ m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
        rcases hmem with rfl | rfl | rfl | rfl | rfl <;>
          first | (dsimp only [v]; norm_num; done) | (dsimp only [v]; norm_num; ring)
  rw [hunit]
  exact unit_poly_integral_deg4 (v 0) (deltaR4 f x₀ h j k 1)
    (deltaR4 f x₀ h j k 2) (deltaR4 f x₀ h j k 3) (deltaR4 f x₀ h j k 4)

end ExplicitFormulas

/-! ### 4. General Indicator-Based WENO Weights -/

section WenoWeights

/-- Unnormalized WENO nonlinear weight `\alpha_k^j = c_k / (\varepsilon + I_k^{r,j})^t`. -/
@[expose] noncomputable def wenoIndicatorAlpha (f : ℝ → ℝ) (x₀ h : ℝ) (j : ℤ) (r : ℕ)
    (c : ℕ → ℝ) (ε : ℝ) (t k : ℕ) : ℝ :=
  c k / (ε + smoothnessIndicator f x₀ h j r k) ^ t

theorem wenoIndicatorAlpha_def (f : ℝ → ℝ) (x₀ h : ℝ) (j : ℤ) (r : ℕ)
    (c : ℕ → ℝ) (ε : ℝ) (t k : ℕ) :
    wenoIndicatorAlpha f x₀ h j r c ε t k = c k / (ε + smoothnessIndicator f x₀ h j r k) ^ t :=
  rfl

/-- Normalized WENO nonlinear weight `\omega_k^j = \alpha_k^j / \sum_{\xi=0}^{r-1} \alpha_\xi^j`. -/
@[expose] noncomputable def wenoIndicatorWeight (f : ℝ → ℝ) (x₀ h : ℝ) (j : ℤ) (r : ℕ)
    (c : ℕ → ℝ) (ε : ℝ) (t k : ℕ) : ℝ :=
  wenoIndicatorAlpha f x₀ h j r c ε t k /
    ∑ ξ ∈ Finset.range r, wenoIndicatorAlpha f x₀ h j r c ε t ξ

theorem wenoIndicatorWeight_def (f : ℝ → ℝ) (x₀ h : ℝ) (j : ℤ) (r : ℕ)
    (c : ℕ → ℝ) (ε : ℝ) (t k : ℕ) :
    wenoIndicatorWeight f x₀ h j r c ε t k = wenoIndicatorAlpha f x₀ h j r c ε t k /
      ∑ ξ ∈ Finset.range r, wenoIndicatorAlpha f x₀ h j r c ε t ξ := rfl

/-- Nonnegativity of `wenoIndicatorAlpha` when `0 ≤ c k`, `0 ≤ ε`, and `0 ≤ h`. -/
theorem wenoIndicatorAlpha_nonneg {f : ℝ → ℝ} {x₀ h : ℝ} {j : ℤ} {r : ℕ}
    {c : ℕ → ℝ} {ε : ℝ} {t k : ℕ} (hε : 0 ≤ ε) (hh : 0 ≤ h) (hc : 0 ≤ c k) :
    0 ≤ wenoIndicatorAlpha f x₀ h j r c ε t k :=
  div_nonneg hc (pow_nonneg (add_nonneg hε (smoothnessIndicator_nonneg hh j r k)) t)

/-- Nonnegativity of `wenoIndicatorWeight` when `0 < ε`, `0 ≤ h`, and `∀ ξ < r, 0 ≤ c ξ`. -/
theorem wenoIndicatorWeight_nonneg {f : ℝ → ℝ} {x₀ h : ℝ} {j : ℤ} {r : ℕ}
    {c : ℕ → ℝ} {ε : ℝ} {t k : ℕ} (hε : 0 < ε) (hh : 0 ≤ h)
    (hc : ∀ ξ < r, 0 ≤ c ξ) (hk : k < r) :
    0 ≤ wenoIndicatorWeight f x₀ h j r c ε t k :=
  div_nonneg (wenoIndicatorAlpha_nonneg hε.le hh (hc k hk))
    (Finset.sum_nonneg fun ξ hξ ↦ wenoIndicatorAlpha_nonneg hε.le hh
      (hc ξ (Finset.mem_range.mp hξ)))

/-- Partition of unity for `wenoIndicatorWeight` when `0 < ε`, `0 ≤ h`, `∀ k < r, 0 ≤ c k`, and
`∑ k ∈ Finset.range r, c k = 1`. -/
theorem sum_wenoIndicatorWeight {f : ℝ → ℝ} {x₀ h : ℝ} {j : ℤ} {r : ℕ}
    {c : ℕ → ℝ} {ε : ℝ} {t : ℕ} (hε : 0 < ε) (hh : 0 ≤ h)
    (hc_nonneg : ∀ k < r, 0 ≤ c k) (hc_sum : ∑ k ∈ Finset.range r, c k = 1) :
    ∑ k ∈ Finset.range r, wenoIndicatorWeight f x₀ h j r c ε t k = 1 := by
  have hex : ∃ k₀ ∈ Finset.range r, c k₀ ≠ 0 := by
    by_contra hnone; push Not at hnone
    have h0 : ∑ k ∈ Finset.range r, c k = 0 := Finset.sum_eq_zero hnone; linarith
  obtain ⟨k₀, hk₀_mem, hk₀_ne⟩ := hex
  have hα_pos : 0 < wenoIndicatorAlpha f x₀ h j r c ε t k₀ :=
    div_pos (lt_of_le_of_ne (hc_nonneg k₀ (Finset.mem_range.mp hk₀_mem)) hk₀_ne.symm)
      (pow_pos (add_pos_of_pos_of_nonneg hε (smoothnessIndicator_nonneg hh j r k₀)) t)
  have hden_pos : 0 < ∑ ξ ∈ Finset.range r, wenoIndicatorAlpha f x₀ h j r c ε t ξ :=
    hα_pos.trans_le (Finset.single_le_sum
      (fun ξ hξ ↦ wenoIndicatorAlpha_nonneg hε.le hh (hc_nonneg ξ (Finset.mem_range.mp hξ)))
      hk₀_mem)
  simp only [wenoIndicatorWeight_def, ← Finset.sum_div]; exact div_self hden_pos.ne'

end WenoWeights

/-! ### 5. Carrato–Ramponi Second-Order Adaptive Rational Interpolation -/

section CarratoRamponi

/-- First Carrato–Ramponi adaptive rational weight family `\omega_{1,k}` (`k = 0, 1`). -/
@[expose] noncomputable def carratoRamponiWeight1 (f : ℝ → ℝ) (x₀ h α : ℝ) (j : ℤ) (k : ℕ) : ℝ :=
  let a := (f (gridNode x₀ h (j - 1)) - f (gridNode x₀ h (j + 1))) ^ 2
  let b := (f (gridNode x₀ h (j - 2)) - f (gridNode x₀ h j)) ^ 2
  if k = 0 then (1 + α * a) / (2 + α * (b + a))
  else if k = 1 then (1 + α * b) / (2 + α * (b + a)) else 0

theorem carratoRamponiWeight1_def (f : ℝ → ℝ) (x₀ h α : ℝ) (j : ℤ) (k : ℕ) :
    carratoRamponiWeight1 f x₀ h α j k =
      let a := (f (gridNode x₀ h (j - 1)) - f (gridNode x₀ h (j + 1))) ^ 2
      let b := (f (gridNode x₀ h (j - 2)) - f (gridNode x₀ h j)) ^ 2
      if k = 0 then (1 + α * a) / (2 + α * (b + a))
      else if k = 1 then (1 + α * b) / (2 + α * (b + a)) else 0 := rfl

/-- Second Carrato–Ramponi adaptive rational weight family `\omega_{2,k}` (`k = 0, 1`), using the
repaired `f_j` index in `\omega_{2,0}`. -/
@[expose] noncomputable def carratoRamponiWeight2 (f : ℝ → ℝ) (x₀ h α : ℝ) (j : ℤ) (k : ℕ) : ℝ :=
  let a := (f (gridNode x₀ h (j - 1)) - f (gridNode x₀ h (j + 1))) ^ 2 +
    (f (gridNode x₀ h j) - f (gridNode x₀ h (j + 1))) ^ 2
  let b := (f (gridNode x₀ h (j - 1)) - f (gridNode x₀ h (j - 2))) ^ 2 +
    (f (gridNode x₀ h j) - f (gridNode x₀ h (j - 2))) ^ 2
  if k = 0 then (1 + α * a) / (2 + α * (a + b))
  else if k = 1 then (1 + α * b) / (2 + α * (a + b)) else 0

theorem carratoRamponiWeight2_def (f : ℝ → ℝ) (x₀ h α : ℝ) (j : ℤ) (k : ℕ) :
    carratoRamponiWeight2 f x₀ h α j k =
      let a := (f (gridNode x₀ h (j - 1)) - f (gridNode x₀ h (j + 1))) ^ 2 +
        (f (gridNode x₀ h j) - f (gridNode x₀ h (j + 1))) ^ 2
      let b := (f (gridNode x₀ h (j - 1)) - f (gridNode x₀ h (j - 2))) ^ 2 +
        (f (gridNode x₀ h j) - f (gridNode x₀ h (j - 2))) ^ 2
      if k = 0 then (1 + α * a) / (2 + α * (a + b))
      else if k = 1 then (1 + α * b) / (2 + α * (a + b)) else 0 := rfl

/-- First Carrato–Ramponi midpoint approximation `\omega_{1,0} f_{j-1} + \omega_{1,1} f_j`. -/
@[expose] noncomputable def carratoRamponiApprox1 (f : ℝ → ℝ) (x₀ h α : ℝ) (j : ℤ) : ℝ :=
  carratoRamponiWeight1 f x₀ h α j 0 * f (gridNode x₀ h (j - 1)) +
    carratoRamponiWeight1 f x₀ h α j 1 * f (gridNode x₀ h j)

theorem carratoRamponiApprox1_def (f : ℝ → ℝ) (x₀ h α : ℝ) (j : ℤ) :
    carratoRamponiApprox1 f x₀ h α j = carratoRamponiWeight1 f x₀ h α j 0 *
      f (gridNode x₀ h (j - 1)) + carratoRamponiWeight1 f x₀ h α j 1 * f (gridNode x₀ h j) := rfl

/-- Second Carrato–Ramponi midpoint approximation `\omega_{2,0} f_{j-1} + \omega_{2,1} f_j`. -/
@[expose] noncomputable def carratoRamponiApprox2 (f : ℝ → ℝ) (x₀ h α : ℝ) (j : ℤ) : ℝ :=
  carratoRamponiWeight2 f x₀ h α j 0 * f (gridNode x₀ h (j - 1)) +
    carratoRamponiWeight2 f x₀ h α j 1 * f (gridNode x₀ h j)

theorem carratoRamponiApprox2_def (f : ℝ → ℝ) (x₀ h α : ℝ) (j : ℤ) :
    carratoRamponiApprox2 f x₀ h α j = carratoRamponiWeight2 f x₀ h α j 0 *
      f (gridNode x₀ h (j - 1)) + carratoRamponiWeight2 f x₀ h α j 1 * f (gridNode x₀ h j) := rfl

/-- Nonnegativity of `carratoRamponiWeight1` when `0 ≤ α`. -/
theorem carratoRamponiWeight1_nonneg {f : ℝ → ℝ} {x₀ h α : ℝ} (hα : 0 ≤ α) (j : ℤ) (k : ℕ) :
    0 ≤ carratoRamponiWeight1 f x₀ h α j k := by
  rw [carratoRamponiWeight1_def]
  split_ifs <;> [exact div_nonneg (by positivity) (by positivity);
    exact div_nonneg (by positivity) (by positivity); exact le_rfl]

/-- Partition of unity for `carratoRamponiWeight1` whenever the denominator is nonzero. -/
theorem carratoRamponiWeight1_sum_eq_one {f : ℝ → ℝ} {x₀ h α : ℝ} {j : ℤ}
    (hden : 2 + α * ((f (gridNode x₀ h (j - 2)) - f (gridNode x₀ h j)) ^ 2 +
      (f (gridNode x₀ h (j - 1)) - f (gridNode x₀ h (j + 1))) ^ 2) ≠ 0) :
    carratoRamponiWeight1 f x₀ h α j 0 + carratoRamponiWeight1 f x₀ h α j 1 = 1 := by
  simp only [carratoRamponiWeight1_def, ↓reduceIte, one_ne_zero]
  rw [← add_div, div_eq_one_iff_eq hden]; ring

/-- Partition of unity for `carratoRamponiWeight1` when `0 ≤ α`. -/
theorem carratoRamponiWeight1_sum_eq_one_of_nonneg {f : ℝ → ℝ} {x₀ h α : ℝ} (hα : 0 ≤ α) (j : ℤ) :
    carratoRamponiWeight1 f x₀ h α j 0 + carratoRamponiWeight1 f x₀ h α j 1 = 1 :=
  carratoRamponiWeight1_sum_eq_one (by positivity)

/-- Nonnegativity of `carratoRamponiWeight2` when `0 ≤ α`. -/
theorem carratoRamponiWeight2_nonneg {f : ℝ → ℝ} {x₀ h α : ℝ} (hα : 0 ≤ α) (j : ℤ) (k : ℕ) :
    0 ≤ carratoRamponiWeight2 f x₀ h α j k := by
  rw [carratoRamponiWeight2_def]
  split_ifs <;> [exact div_nonneg (by positivity) (by positivity);
    exact div_nonneg (by positivity) (by positivity); exact le_rfl]

/-- Partition of unity for `carratoRamponiWeight2` whenever the denominator is nonzero. -/
theorem carratoRamponiWeight2_sum_eq_one {f : ℝ → ℝ} {x₀ h α : ℝ} {j : ℤ}
    (hden : 2 + α * (((f (gridNode x₀ h (j - 1)) - f (gridNode x₀ h (j + 1))) ^ 2 +
      (f (gridNode x₀ h j) - f (gridNode x₀ h (j + 1))) ^ 2) +
      ((f (gridNode x₀ h (j - 1)) - f (gridNode x₀ h (j - 2))) ^ 2 +
      (f (gridNode x₀ h j) - f (gridNode x₀ h (j - 2))) ^ 2)) ≠ 0) :
    carratoRamponiWeight2 f x₀ h α j 0 + carratoRamponiWeight2 f x₀ h α j 1 = 1 := by
  simp only [carratoRamponiWeight2_def, ↓reduceIte, one_ne_zero]
  rw [← add_div, div_eq_one_iff_eq hden]; ring

/-- Partition of unity for `carratoRamponiWeight2` when `0 ≤ α`. -/
theorem carratoRamponiWeight2_sum_eq_one_of_nonneg {f : ℝ → ℝ} {x₀ h α : ℝ} (hα : 0 ≤ α) (j : ℤ) :
    carratoRamponiWeight2 f x₀ h α j 0 + carratoRamponiWeight2 f x₀ h α j 1 = 1 :=
  carratoRamponiWeight2_sum_eq_one (by positivity)

private lemma exists_lipschitz_sq_bound_of_contDiffOn_two {f : ℝ → ℝ} {A B : ℝ}
    (hAB : A < B) (hf : ContDiffOn ℝ 2 f (Set.Icc A B)) :
    ∃ C ≥ 0, ∀ (x₀ h : ℝ) (j : ℤ), 0 < h →
      Set.Icc (gridNode x₀ h (j - 2)) (gridNode x₀ h (j + 1)) ⊆ Set.Icc A B →
      ∀ m n : ℤ, j - 2 ≤ m → m ≤ j + 1 → j - 2 ≤ n → n ≤ j + 1 →
        (f (gridNode x₀ h m) - f (gridNode x₀ h n)) ^ 2 ≤ C * h ^ 2 := by
  have hf1 : ContDiffOn ℝ 1 f (Set.Icc A B) := hf.of_le (by norm_cast)
  obtain ⟨y₀, _, hy₀⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hAB.le)
    (hf1.continuousOn_derivWithin (uniqueDiffOn_Icc hAB) le_rfl).abs
  set M : ℝ := |derivWithin f (Set.Icc A B) y₀|
  refine ⟨9 * M ^ 2, by positivity, fun x₀ h j hh hsub m n hm₁ hm₂ hn₁ hn₂ ↦ ?_⟩
  have hmvt := (convex_Icc A B).norm_image_sub_le_of_norm_derivWithin_le
    (hf1.differentiableOn one_ne_zero) (fun z hz ↦ isMaxOn_iff.mp hy₀ z hz)
    (hsub ⟨gridNode_mono hh.le hn₁, gridNode_mono hh.le hn₂⟩)
    (hsub ⟨gridNode_mono hh.le hm₁, gridNode_mono hh.le hm₂⟩)
  simp only [Real.norm_eq_abs] at hmvt
  have hdx : |gridNode x₀ h m - gridNode x₀ h n| ≤ 3 * h := by
    rw [gridNode_sub_gridNode, abs_mul, abs_of_pos hh]
    exact mul_le_mul_of_nonneg_right (abs_le.mpr
      ⟨by exact_mod_cast (by omega : -(3 : ℤ) ≤ m - n),
       by exact_mod_cast (by omega : m - n ≤ 3)⟩) hh.le
  have habs : |f (gridNode x₀ h m) - f (gridNode x₀ h n)| ≤ 3 * M * h :=
    hmvt.trans (by nlinarith [abs_nonneg (derivWithin f (Set.Icc A B) y₀)])
  rw [← sq_abs (f (gridNode x₀ h m) - f (gridNode x₀ h n))]
  exact (pow_le_pow_left₀ (abs_nonneg _) habs 2).trans_eq (by ring)

private lemma midpoint_trapezoid_error_bound_of_contDiffOn_two {f : ℝ → ℝ} {A B : ℝ}
    (hAB : A < B) (hf : ContDiffOn ℝ 2 f (Set.Icc A B)) :
    ∃ K ≥ 0, ∀ (x₀ h : ℝ) (j : ℤ), 0 < h →
      Set.Icc (gridNode x₀ h (j - 2)) (gridNode x₀ h (j + 1)) ⊆ Set.Icc A B →
      |(f (gridNode x₀ h (j - 1)) + f (gridNode x₀ h j)) / 2 - f (gridMidpoint x₀ h j)| ≤
        K * h ^ 2 := by
  obtain ⟨y₂, _, hy₂⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hAB.le)
    (hf.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hAB)).abs
  set M₂ : ℝ := |iteratedDerivWithin 2 f (Set.Icc A B) y₂|
  refine ⟨M₂ / 8, by positivity, fun x₀ h j hh hsub ↦ ?_⟩
  set xL := gridNode x₀ h (j - 1); set xR := gridNode x₀ h j; set xm := gridMidpoint x₀ h j
  have hxL_lt : xL < xm := gridNode_sub_one_lt_gridMidpoint hh j
  have hxm_lt : xm < xR := gridMidpoint_lt_gridNode hh j
  have hxL_AB : xL ∈ Set.Icc A B :=
    hsub ⟨gridNode_mono hh.le (by omega), gridNode_mono hh.le (by omega)⟩
  have hxR_AB : xR ∈ Set.Icc A B :=
    hsub ⟨gridNode_mono hh.le (by omega), gridNode_mono hh.le (by omega)⟩
  have hxm_Ioo : xm ∈ Set.Ioo A B := ⟨(hsub (Set.left_mem_Icc.mpr (gridNode_mono hh.le
      (by omega)))).1.trans_lt ((gridNode_strictMono hh (by omega)).trans hxL_lt),
    (hxm_lt.trans (gridNode_strictMono hh (by omega))).trans_le
      (hsub (Set.right_mem_Icc.mpr (gridNode_mono hh.le (by omega)))).2⟩
  have htay : ∀ x : ℝ, xm ≠ x → x ∈ Set.Icc A B →
      |f x - (f xm + deriv f xm * (x - xm))| ≤ M₂ * (x - xm) ^ 2 / 2 := fun x hne hx_AB ↦ by
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hne
      (by exact_mod_cast hf.mono (Set.uIcc_subset_Icc ⟨hxm_Ioo.1.le, hxm_Ioo.2.le⟩ hx_AB) :
        ContDiffOn ℝ ((1 : ℕ) + 1 : ℕ) f (Set.uIcc xm x))
    have hder1 : iteratedDerivWithin 1 f (Set.uIcc xm x) xm = deriv f xm := by
      rw [iteratedDerivWithin_one]
      exact ((hf.contDiffAt (Icc_mem_nhds hxm_Ioo.1 hxm_Ioo.2)).differentiableAt
        (by norm_num)).hasDerivAt.hasDerivWithinAt.derivWithin
        ((uniqueDiffOn_uIcc hne) xm Set.left_mem_uIcc)
    rw [taylorWithinEval_succ, taylor_within_zero_eval, hder1, smul_eq_mul] at hξ_eq
    simp only [Nat.cast_zero, zero_add, Nat.factorial_zero, Nat.cast_one, mul_one, inv_one,
      one_mul, pow_one] at hξ_eq
    have hξ_Ioo : ξ ∈ Set.Ioo A B := by
      rcases le_or_gt xm x with hle | hlt
      · rw [Set.uIoo_of_le hle] at hξ_mem
        exact ⟨hxm_Ioo.1.trans hξ_mem.1, hξ_mem.2.trans_le hx_AB.2⟩
      · rw [Set.uIoo_of_ge hlt.le] at hξ_mem
        exact ⟨hx_AB.1.trans_lt hξ_mem.1, hξ_mem.2.trans hxm_Ioo.2⟩
    have hder2 : iteratedDeriv 2 f ξ = iteratedDerivWithin 2 f (Set.Icc A B) ξ :=
      (iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hAB)
        (hf.contDiffAt (Icc_mem_nhds hξ_Ioo.1 hξ_Ioo.2)) ⟨hξ_Ioo.1.le, hξ_Ioo.2.le⟩).symm
    rw [show (1 + 1 : ℕ) = 2 from rfl, hder2, show (2 : ℕ).factorial = 2 from rfl] at hξ_eq
    rw [show f x - (f xm + deriv f xm * (x - xm)) =
      f x - (f xm + (x - xm) * deriv f xm) by ring, hξ_eq]
    norm_num
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_nonneg (sq_nonneg (x - xm))]
    have hle := isMaxOn_iff.mp hy₂ ξ ⟨hξ_Ioo.1.le, hξ_Ioo.2.le⟩; gcongr
  have hL := htay xL hxL_lt.ne' hxL_AB; have hR := htay xR hxm_lt.ne hxR_AB
  rw [show xL - xm = -h / 2 by simp [xL, xm, gridNode_apply, gridMidpoint_apply]; ring] at hL
  rw [show xR - xm = h / 2 by simp [xR, xm, gridNode_apply, gridMidpoint_apply]; ring] at hR
  rw [show (f xL + f xR) / 2 - f xm = ((f xL - (f xm + deriv f xm * (-h / 2))) +
      (f xR - (f xm + deriv f xm * (h / 2)))) / 2 by ring,
    abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc |(f xL - (f xm + deriv f xm * (-h / 2))) + (f xR - (f xm + deriv f xm * (h / 2)))| / 2
      ≤ (M₂ * (-h / 2) ^ 2 / 2 + M₂ * (h / 2) ^ 2 / 2) / 2 := by
        have := (abs_add_le _ _).trans (add_le_add hL hR); gcongr
    _ = M₂ / 8 * h ^ 2 := by ring

private lemma rational_pair_weight_sub_half_isBigO {a b : ℝ → ℝ} {α B : ℝ} (hB : 0 ≤ B)
    (ha_nonneg : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 ≤ a h)
    (hb_nonneg : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 ≤ b h)
    (ha_bd : ∀ᶠ h in 𝓝[>] (0 : ℝ), a h ≤ B * h ^ 2)
    (hb_bd : ∀ᶠ h in 𝓝[>] (0 : ℝ), b h ≤ B * h ^ 2) (k : ℕ) :
    (fun h ↦ (if k = 0 then (1 + α * a h) / (2 + α * (a h + b h))
      else if k = 1 then (1 + α * b h) / (2 + α * (a h + b h)) else 0) -
      if k < 2 then (1 / 2 : ℝ) else 0) =O[𝓝[>] (0 : ℝ)] fun h ↦ h ^ 2 := by
  have hsmall : ∀ᶠ h in 𝓝[>] (0 : ℝ), |α| * (2 * B * h ^ 2) ≤ 1 := by
    have hc : Continuous fun h : ℝ ↦ |α| * (2 * B * h ^ 2) := by fun_prop
    have ht : Filter.Tendsto (fun h : ℝ ↦ |α| * (2 * B * h ^ 2)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using
        tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0 : ℝ)) (hc.continuousAt (x := 0))
    exact ht (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1))
  refine Asymptotics.IsBigO.of_bound (|α| * B) ?_
  filter_upwards [self_mem_nhdsWithin, ha_nonneg, hb_nonneg, ha_bd, hb_bd, hsmall]
    with h hh ha0 hb0 ha1 hb1 hsm
  have hstep : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x ≤ B * h ^ 2 → y ≤ B * h ^ 2 →
      |(1 + α * x) / (2 + α * (x + y)) - 1 / 2| ≤ |α| * B * h ^ 2 := fun x y hx0 hy0 hx1 hy1 ↦ by
    have hden : 1 ≤ 2 + α * (x + y) := by
      have hbd : |α * (x + y)| ≤ 1 := by
        rw [abs_mul, abs_of_nonneg (add_nonneg hx0 hy0)]
        have htwo : 2 * B * h ^ 2 = B * h ^ 2 + B * h ^ 2 := by ring
        exact (mul_le_mul_of_nonneg_left (add_le_add hx1 hy1) (abs_nonneg _)).trans (htwo ▸ hsm)
      linarith [(abs_le.mp hbd).1]
    have hpos : 0 < 2 + α * (x + y) := by linarith
    rw [show (1 + α * x) / (2 + α * (x + y)) - 1 / 2 = α * (x - y) / (2 * (2 + α * (x + y))) by
        field_simp [hpos.ne']; ring, abs_div, abs_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hpos]
    have hxy : |x - y| ≤ 2 * B * h ^ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    calc |α| * |x - y| / (2 * (2 + α * (x + y))) ≤ |α| * (2 * B * h ^ 2) / (2 * 1) := by gcongr
      _ = |α| * B * h ^ 2 := by ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (sq_pos_of_pos hh)]
  rcases k with _ | _ | k
  · simpa only [↓reduceIte, Nat.reduceLT] using hstep (a h) (b h) ha0 hb0 ha1 hb1
  · change |(1 + α * b h) / (2 + α * (a h + b h)) - 1 / 2| ≤ |α| * B * h ^ 2
    rw [add_comm (a h) (b h)]; exact hstep (b h) (a h) hb0 ha0 hb1 ha1
  · simp only [show k + 2 ≠ 0 by omega, show k + 2 ≠ 1 by omega, show ¬(k + 2 < 2) by omega,
      ↓reduceIte, sub_self, abs_zero]
    exact mul_nonneg (mul_nonneg (abs_nonneg _) hB) (sq_nonneg _)

/-- Asymptotic `O(h^2)` convergence of `carratoRamponiWeight1` to `1 / 2` for arbitrary `α : ℝ`. -/
theorem carratoRamponiWeight1_sub_half_isBigO {f : ℝ → ℝ} {A B α : ℝ} {x₀ : ℝ → ℝ} {j : ℝ → ℤ}
    (hAB : A < B) (hf : ContDiffOn ℝ 2 f (Set.Icc A B))
    (hsub : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      Set.Icc (gridNode (x₀ h) h (j h - 2)) (gridNode (x₀ h) h (j h + 1)) ⊆ Set.Icc A B)
    (k : ℕ) :
    (fun h ↦ carratoRamponiWeight1 f (x₀ h) h α (j h) k -
      if k < 2 then (1 / 2 : ℝ) else 0) =O[𝓝[>] (0 : ℝ)] fun h ↦ h ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := exists_lipschitz_sq_bound_of_contDiffOn_two hAB hf
  let a : ℝ → ℝ := fun h ↦ (f (gridNode (x₀ h) h (j h - 1)) - f (gridNode (x₀ h) h (j h + 1))) ^ 2
  let b : ℝ → ℝ := fun h ↦ (f (gridNode (x₀ h) h (j h - 2)) - f (gridNode (x₀ h) h (j h))) ^ 2
  have hgoal := rational_pair_weight_sub_half_isBigO (a := a) (b := b) (α := α) hC0
    (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
    (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
    (by filter_upwards [self_mem_nhdsWithin, hsub] with h hh hs
        exact hC _ h _ hh hs _ _ (by omega) (by omega) (by omega) (by omega))
    (by filter_upwards [self_mem_nhdsWithin, hsub] with h hh hs
        exact hC _ h _ hh hs _ _ (by omega) (by omega) (by omega) (by omega)) k
  refine hgoal.congr' (Filter.Eventually.of_forall fun h ↦ ?_)
    (Filter.Eventually.of_forall fun _ ↦ rfl)
  simp only [carratoRamponiWeight1_def, a, b, add_comm]

/-- Asymptotic `O(h^2)` convergence of `carratoRamponiWeight2` to `1 / 2` for arbitrary `α : ℝ`. -/
theorem carratoRamponiWeight2_sub_half_isBigO {f : ℝ → ℝ} {A B α : ℝ} {x₀ : ℝ → ℝ} {j : ℝ → ℤ}
    (hAB : A < B) (hf : ContDiffOn ℝ 2 f (Set.Icc A B))
    (hsub : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      Set.Icc (gridNode (x₀ h) h (j h - 2)) (gridNode (x₀ h) h (j h + 1)) ⊆ Set.Icc A B)
    (k : ℕ) :
    (fun h ↦ carratoRamponiWeight2 f (x₀ h) h α (j h) k -
      if k < 2 then (1 / 2 : ℝ) else 0) =O[𝓝[>] (0 : ℝ)] fun h ↦ h ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := exists_lipschitz_sq_bound_of_contDiffOn_two hAB hf
  let a : ℝ → ℝ := fun h ↦ (f (gridNode (x₀ h) h (j h - 1)) - f (gridNode (x₀ h) h (j h + 1))) ^ 2 +
    (f (gridNode (x₀ h) h (j h)) - f (gridNode (x₀ h) h (j h + 1))) ^ 2
  let b : ℝ → ℝ := fun h ↦ (f (gridNode (x₀ h) h (j h - 1)) - f (gridNode (x₀ h) h (j h - 2))) ^ 2 +
    (f (gridNode (x₀ h) h (j h)) - f (gridNode (x₀ h) h (j h - 2))) ^ 2
  have hgoal := rational_pair_weight_sub_half_isBigO (a := a) (b := b) (α := α) (B := 2 * C)
    (by positivity)
    (Filter.Eventually.of_forall fun _ ↦ by dsimp [a]; positivity)
    (Filter.Eventually.of_forall fun _ ↦ by dsimp [b]; positivity)
    (by filter_upwards [self_mem_nhdsWithin, hsub] with h hh hs
        exact (add_le_add (hC _ h _ hh hs (j h - 1) (j h + 1) (by omega) (by omega) (by omega)
          (by omega)) (hC _ h _ hh hs (j h) (j h + 1) (by omega) (by omega) (by omega)
          (by omega))).trans_eq (by ring))
    (by filter_upwards [self_mem_nhdsWithin, hsub] with h hh hs
        exact (add_le_add (hC _ h _ hh hs (j h - 1) (j h - 2) (by omega) (by omega) (by omega)
          (by omega)) (hC _ h _ hh hs (j h) (j h - 2) (by omega) (by omega) (by omega)
          (by omega))).trans_eq (by ring)) k
  refine hgoal.congr' (Filter.Eventually.of_forall fun h ↦ ?_)
    (Filter.Eventually.of_forall fun _ ↦ rfl)
  simp only [carratoRamponiWeight2_def, a, b]

private lemma rational_pair_approx_isBigO {f : ℝ → ℝ} {A B : ℝ} {x₀ : ℝ → ℝ} {j : ℝ → ℤ}
    (hAB : A < B) (hf : ContDiffOn ℝ 2 f (Set.Icc A B))
    (hsub : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      Set.Icc (gridNode (x₀ h) h (j h - 2)) (gridNode (x₀ h) h (j h + 1)) ⊆ Set.Icc A B)
    {w : ℝ → ℕ → ℝ}
    (hw0 : (fun h ↦ w h 0 - 1 / 2) =O[𝓝[>] (0 : ℝ)] fun h ↦ h ^ 2)
    (hw1 : (fun h ↦ w h 1 - 1 / 2) =O[𝓝[>] (0 : ℝ)] fun h ↦ h ^ 2) :
    (fun h ↦ w h 0 * f (gridNode (x₀ h) h (j h - 1)) +
      w h 1 * f (gridNode (x₀ h) h (j h)) - f (gridMidpoint (x₀ h) h (j h)))
      =O[𝓝[>] (0 : ℝ)] fun h ↦ h ^ 2 := by
  obtain ⟨K_trap, _, hK_trap⟩ := midpoint_trapezoid_error_bound_of_contDiffOn_two hAB hf
  obtain ⟨y, _, hy⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr hAB.le) hf.continuousOn.abs
  have htrap : (fun h ↦ (f (gridNode (x₀ h) h (j h - 1)) + f (gridNode (x₀ h) h (j h))) / 2 -
      f (gridMidpoint (x₀ h) h (j h))) =O[𝓝[>] (0 : ℝ)] fun h ↦ h ^ 2 :=
    Asymptotics.IsBigO.of_bound K_trap (by
      filter_upwards [self_mem_nhdsWithin, hsub] with h hh hs
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (sq_pos_of_pos hh)]
      exact hK_trap _ h _ hh hs)
  have hmul : ∀ (g : ℝ → ℝ) (idx : ℝ → ℤ), (∀ h, j h - 2 ≤ idx h ∧ idx h ≤ j h + 1) →
      (g =O[𝓝[>] (0 : ℝ)] fun h ↦ h ^ 2) →
      (fun h ↦ g h * f (gridNode (x₀ h) h (idx h))) =O[𝓝[>] (0 : ℝ)] fun h ↦ h ^ 2 :=
    fun g idx hidx hg ↦ by
    obtain ⟨C₀, hC₀⟩ := Asymptotics.isBigO_iff.mp hg
    refine Asymptotics.IsBigO.of_bound (C₀ * |f y|) ?_
    filter_upwards [self_mem_nhdsWithin, hsub, hC₀] with h hh hs h0
    have hmem := hs ⟨gridNode_mono hh.le (hidx h).1, gridNode_mono hh.le (hidx h).2⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at h0 ⊢; rw [abs_mul]
    exact (mul_le_mul h0 (isMaxOn_iff.mp hy _ hmem) (abs_nonneg _)
      (le_trans (abs_nonneg _) h0)).trans_eq (by ring)
  rw [show (fun h ↦ w h 0 * f (gridNode (x₀ h) h (j h - 1)) +
      w h 1 * f (gridNode (x₀ h) h (j h)) - f (gridMidpoint (x₀ h) h (j h))) =
      fun h ↦ ((w h 0 - 1 / 2) * f (gridNode (x₀ h) h (j h - 1)) +
        (w h 1 - 1 / 2) * f (gridNode (x₀ h) h (j h))) +
        ((f (gridNode (x₀ h) h (j h - 1)) + f (gridNode (x₀ h) h (j h))) / 2 -
        f (gridMidpoint (x₀ h) h (j h))) by ext h; ring]
  exact ((hmul _ (fun h ↦ j h - 1) (fun _ ↦ ⟨by omega, by omega⟩) hw0).add
    (hmul _ j (fun _ ↦ ⟨by omega, by omega⟩) hw1)).add htrap

/-- Second-order `O(h^2)` midpoint accuracy of `carratoRamponiApprox1` for arbitrary `α : ℝ`. -/
theorem carratoRamponiApprox1_isBigO {f : ℝ → ℝ} {A B α : ℝ} {x₀ : ℝ → ℝ} {j : ℝ → ℤ}
    (hAB : A < B) (hf : ContDiffOn ℝ 2 f (Set.Icc A B))
    (hsub : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      Set.Icc (gridNode (x₀ h) h (j h - 2)) (gridNode (x₀ h) h (j h + 1)) ⊆ Set.Icc A B) :
    (fun h ↦ carratoRamponiApprox1 f (x₀ h) h α (j h) - f (gridMidpoint (x₀ h) h (j h)))
      =O[𝓝[>] (0 : ℝ)] fun h ↦ h ^ 2 := by
  have hw0 := carratoRamponiWeight1_sub_half_isBigO hAB hf hsub 0 (α := α)
  have hw1 := carratoRamponiWeight1_sub_half_isBigO hAB hf hsub 1 (α := α)
  simp only [Nat.reduceLT, ↓reduceIte, Nat.one_lt_ofNat] at hw0 hw1
  simpa [carratoRamponiApprox1_def] using rational_pair_approx_isBigO hAB hf hsub hw0 hw1

/-- Second-order `O(h^2)` midpoint accuracy of `carratoRamponiApprox2` for arbitrary `α : ℝ`. -/
theorem carratoRamponiApprox2_isBigO {f : ℝ → ℝ} {A B α : ℝ} {x₀ : ℝ → ℝ} {j : ℝ → ℤ}
    (hAB : A < B) (hf : ContDiffOn ℝ 2 f (Set.Icc A B))
    (hsub : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      Set.Icc (gridNode (x₀ h) h (j h - 2)) (gridNode (x₀ h) h (j h + 1)) ⊆ Set.Icc A B) :
    (fun h ↦ carratoRamponiApprox2 f (x₀ h) h α (j h) - f (gridMidpoint (x₀ h) h (j h)))
      =O[𝓝[>] (0 : ℝ)] fun h ↦ h ^ 2 := by
  have hw0 := carratoRamponiWeight2_sub_half_isBigO hAB hf hsub 0 (α := α)
  have hw1 := carratoRamponiWeight2_sub_half_isBigO hAB hf hsub 1 (α := α)
  simp only [Nat.reduceLT, ↓reduceIte, Nat.one_lt_ofNat] at hw0 hw1
  simpa [carratoRamponiApprox2_def] using rational_pair_approx_isBigO hAB hf hsub hw0 hw1

/-- Unrepaired ratio expression for `\omega_{2,0}` using `f (gridNode x₀ h i)` in place of
`f (gridNode x₀ h j)` in the numerator. -/
@[expose] noncomputable def carratoRamponiRawWeight2Zero (f : ℝ → ℝ) (x₀ h α : ℝ) (i j : ℤ) : ℝ :=
  (1 + α * ((f (gridNode x₀ h (j - 1)) - f (gridNode x₀ h (j + 1))) ^ 2 +
    (f (gridNode x₀ h i) - f (gridNode x₀ h (j + 1))) ^ 2)) /
  (2 + α * (((f (gridNode x₀ h (j - 1)) - f (gridNode x₀ h (j + 1))) ^ 2 +
    (f (gridNode x₀ h j) - f (gridNode x₀ h (j + 1))) ^ 2) +
    ((f (gridNode x₀ h (j - 1)) - f (gridNode x₀ h (j - 2))) ^ 2 +
    (f (gridNode x₀ h j) - f (gridNode x₀ h (j - 2))) ^ 2)))

theorem carratoRamponiRawWeight2Zero_def (f : ℝ → ℝ) (x₀ h α : ℝ) (i j : ℤ) :
    carratoRamponiRawWeight2Zero f x₀ h α i j =
      (1 + α * ((f (gridNode x₀ h (j - 1)) - f (gridNode x₀ h (j + 1))) ^ 2 +
        (f (gridNode x₀ h i) - f (gridNode x₀ h (j + 1))) ^ 2)) /
      (2 + α * (((f (gridNode x₀ h (j - 1)) - f (gridNode x₀ h (j + 1))) ^ 2 +
        (f (gridNode x₀ h j) - f (gridNode x₀ h (j + 1))) ^ 2) +
        ((f (gridNode x₀ h (j - 1)) - f (gridNode x₀ h (j - 2))) ^ 2 +
        (f (gridNode x₀ h j) - f (gridNode x₀ h (j - 2))) ^ 2))) := rfl

/-- Counterexample witnessing that replacing `(f_j - f_{j+1})^2` literally by `(f_i - f_{j+1})^2`
breaks both `\omega_{2,0} + \omega_{2,1} = 1` and `O(h^2)` midpoint accuracy for `f x = x` on
`[0, 1]` with `α = 1`, `x₀ = 0`, `i = 0`, and `j h = ⌊1 / (2 * h)⌋`. -/
theorem carratoRamponiRawWeight2Zero_not_sum_one_and_not_isBigO :
    let f : ℝ → ℝ := id
    let j : ℝ → ℤ := fun h ↦ ⌊1 / (2 * h)⌋
    (∀ᶠ h in 𝓝[>] (0 : ℝ),
      Set.Icc (gridNode 0 h (j h - 2)) (gridNode 0 h (j h + 1)) ⊆ Set.Icc (0 : ℝ) 1 ∧
      carratoRamponiRawWeight2Zero f 0 h 1 0 (j h) +
        carratoRamponiWeight2 f 0 h 1 (j h) 1 ≠ 1) ∧
    ¬ ((fun h ↦
        carratoRamponiRawWeight2Zero f 0 h 1 0 (j h) * f (gridNode 0 h (j h - 1)) +
        carratoRamponiWeight2 f 0 h 1 (j h) 1 * f (gridNode 0 h (j h)) -
        f (gridMidpoint 0 h (j h))) =O[𝓝[>] (0 : ℝ)] fun h ↦ h ^ 2) := by
  intro f j
  have h_props : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h ∧ h < (1 / 100 : ℝ) ∧
      Set.Icc (gridNode 0 h (j h - 2)) (gridNode 0 h (j h + 1)) ⊆ Set.Icc (0 : ℝ) 1 ∧
      carratoRamponiRawWeight2Zero f 0 h 1 0 (j h) +
        carratoRamponiWeight2 f 0 h 1 (j h) 1 ≠ 1 ∧
      (1 / 32 : ℝ) ≤ |carratoRamponiRawWeight2Zero f 0 h 1 0 (j h) * f (gridNode 0 h (j h - 1)) +
        carratoRamponiWeight2 f 0 h 1 (j h) 1 * f (gridNode 0 h (j h)) -
        f (gridMidpoint 0 h (j h))| := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 100))] with h hh h100
    have hh0 : 0 < h := hh; have hh100 : h < 1 / 100 := h100
    set xj : ℝ := ((j h : ℤ) : ℝ) * h
    have hjh_ge : 1 / 2 - h ≤ xj := by
      calc 1 / 2 - h = (1 / (2 * h) - 1) * h := by field_simp [hh0.ne']
        _ ≤ xj := mul_le_mul_of_nonneg_right
          (by linarith [Int.lt_floor_add_one (1 / (2 * h))]) hh0.le
    have hjh_le : xj ≤ 1 / 2 := by
      calc xj ≤ (1 / (2 * h)) * h := mul_le_mul_of_nonneg_right (Int.floor_le _) hh0.le
        _ = 1 / 2 := by field_simp [hh0.ne']
    have hsub : Set.Icc (gridNode 0 h (j h - 2)) (gridNode 0 h (j h + 1)) ⊆ Set.Icc (0 : ℝ) 1 := by
      intro x hx; simp only [gridNode_apply, zero_add, Int.cast_sub, Int.cast_add, Int.cast_one,
        Int.cast_ofNat] at hx
      have hlo : (0 : ℝ) ≤ (↑(j h) - 2) * h := by
        have : (↑(j h) - 2) * h = xj - 2 * h := by simp [xj]; ring
        linarith
      have hhi : (↑(j h) + 1) * h ≤ 1 := by
        have : (↑(j h) + 1) * h = xj + h := by simp [xj]; ring
        linarith
      exact ⟨hlo.trans hx.1, hx.2.trans hhi⟩
    have hden_pos : 0 < 2 + 10 * h ^ 2 := by positivity
    have hden_eq : 2 + 1 * (((((↑(j h) - 1) * h - (↑(j h) + 1) * h) ^ 2 +
        (↑(j h) * h - (↑(j h) + 1) * h) ^ 2) + (((↑(j h) - 1) * h - (↑(j h) - 2) * h) ^ 2 +
        (↑(j h) * h - (↑(j h) - 2) * h) ^ 2))) = 2 + 10 * h ^ 2 := by ring
    have hsum_ne : carratoRamponiRawWeight2Zero f 0 h 1 0 (j h) +
        carratoRamponiWeight2 f 0 h 1 (j h) 1 ≠ 1 := by
      rw [carratoRamponiRawWeight2Zero_def, carratoRamponiWeight2_def]; dsimp only
      simp only [f, id_eq, gridNode_apply, zero_add, Int.cast_zero, zero_mul, zero_sub,
        Int.cast_sub, Int.cast_add, Int.cast_one, Int.cast_ofNat, one_ne_zero, ↓reduceIte, hden_eq]
      intro heq
      have h1 := congrArg (· * (2 + 10 * h ^ 2)) heq
      field_simp [hden_pos.ne'] at h1
      have hdiff : (xj + h) ^ 2 > h ^ 2 := by nlinarith
      simp only [xj] at hdiff; nlinarith
    have herr_lb : (1 / 32 : ℝ) ≤ |carratoRamponiRawWeight2Zero f 0 h 1 0 (j h) *
        f (gridNode 0 h (j h - 1)) + carratoRamponiWeight2 f 0 h 1 (j h) 1 *
        f (gridNode 0 h (j h)) - f (gridMidpoint 0 h (j h))| := by
      rw [carratoRamponiRawWeight2Zero_def, carratoRamponiWeight2_def]; dsimp only
      simp only [f, id_eq, gridNode_apply, gridMidpoint_apply, zero_add, Int.cast_zero, zero_mul,
        zero_sub, Int.cast_sub, Int.cast_add, Int.cast_one, Int.cast_ofNat, one_ne_zero, ↓reduceIte,
        hden_eq]
      rw [show (1 + 1 * (((↑(j h) - 1) * h - (↑(j h) + 1) * h) ^ 2 +
          (-((↑(j h) + 1) * h)) ^ 2)) / (2 + 10 * h ^ 2) * ((↑(j h) - 1) * h) +
          (1 + 1 * (((↑(j h) - 1) * h - (↑(j h) - 2) * h) ^ 2 +
          (↑(j h) * h - (↑(j h) - 2) * h) ^ 2)) / (2 + 10 * h ^ 2) * (↑(j h) * h) -
          (↑(j h) - 1 / 2) * h = ((xj + h) ^ 2 - h ^ 2) * (xj - h) / (2 + 10 * h ^ 2) by
        field_simp [hden_pos.ne']; simp only [xj]; ring, abs_div, abs_of_pos hden_pos]
      have hnum_ge : (1 / 10 : ℝ) ≤ |((xj + h) ^ 2 - h ^ 2) * (xj - h)| :=
        (by nlinarith : (1 / 10 : ℝ) ≤ ((xj + h) ^ 2 - h ^ 2) * (xj - h)).trans (le_abs_self _)
      have hden_le : 2 + 10 * h ^ 2 ≤ (3 : ℝ) := by nlinarith
      calc (1 / 32 : ℝ) ≤ (1 / 10 : ℝ) / 3 := by norm_num
        _ ≤ |((xj + h) ^ 2 - h ^ 2) * (xj - h)| / (2 + 10 * h ^ 2) := by gcongr
    exact ⟨hh0, hh100, hsub, hsum_ne, herr_lb⟩
  refine ⟨Filter.Eventually.mono h_props fun _ hh ↦ ⟨hh.2.2.1, hh.2.2.2.1⟩, fun hbig ↦ ?_⟩
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hbig
  have hc : Continuous fun h : ℝ ↦ |C| * h ^ 2 := by fun_prop
  have ht : Filter.Tendsto (fun h : ℝ ↦ |C| * h ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0 : ℝ)) (hc.continuousAt (x := 0))
  obtain ⟨h, ⟨hh, _, _, _, herr⟩, ⟨hC_h, hlt⟩⟩ :=
    (h_props.and (hC.and (ht (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 32))))).exists
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (sq_pos_of_pos hh)] at hC_h
  have hle : C * h ^ 2 ≤ |C| * h ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg h)
  have hlt' : |C| * h ^ 2 < 1 / 32 := hlt
  linarith

end CarratoRamponi

/-! ### 6. Aràndiga Order-4 Rational Interpolation (`r = 2`) -/

section ArandigaOrderFour

/-- Unnormalized fourth-order (`r = 2`) rational weight `\alpha_{3,k}`. -/
@[expose] noncomputable def arandigaAlpha3 (f : ℝ → ℝ) (x₀ h ε : ℝ) (j : ℤ) (t k : ℕ) : ℝ :=
  if k < 2 then (1 / 2 : ℝ) / (ε + smoothnessIndicator f x₀ h j 2 k) ^ t else 0
theorem arandigaAlpha3_def (f : ℝ → ℝ) (x₀ h ε : ℝ) (j : ℤ) (t k : ℕ) :
    arandigaAlpha3 f x₀ h ε j t k =
      if k < 2 then (1 / 2 : ℝ) / (ε + smoothnessIndicator f x₀ h j 2 k) ^ t else 0 := rfl

/-- Normalized fourth-order (`r = 2`) rational weight `\omega_{3,k}`. -/
@[expose] noncomputable def arandigaWeight3 (f : ℝ → ℝ) (x₀ h ε : ℝ) (j : ℤ) (t k : ℕ) : ℝ :=
  arandigaAlpha3 f x₀ h ε j t k /
    (arandigaAlpha3 f x₀ h ε j t 0 + arandigaAlpha3 f x₀ h ε j t 1)
theorem arandigaWeight3_def (f : ℝ → ℝ) (x₀ h ε : ℝ) (j : ℤ) (t k : ℕ) :
    arandigaWeight3 f x₀ h ε j t k = arandigaAlpha3 f x₀ h ε j t k /
      (arandigaAlpha3 f x₀ h ε j t 0 + arandigaAlpha3 f x₀ h ε j t 1) := rfl

/-- Fourth-order (`r = 2`) rational midpoint approximation using `\omega_{3,k}`. -/
@[expose] noncomputable def arandigaApprox3 (f : ℝ → ℝ) (x₀ h ε : ℝ) (j : ℤ) (t : ℕ) : ℝ :=
  arandigaWeight3 f x₀ h ε j t 0 * (stencilPoly f x₀ h j 2 0).eval (gridMidpoint x₀ h j) +
    arandigaWeight3 f x₀ h ε j t 1 * (stencilPoly f x₀ h j 2 1).eval (gridMidpoint x₀ h j)
theorem arandigaApprox3_def (f : ℝ → ℝ) (x₀ h ε : ℝ) (j : ℤ) (t : ℕ) :
    arandigaApprox3 f x₀ h ε j t =
      arandigaWeight3 f x₀ h ε j t 0 * (stencilPoly f x₀ h j 2 0).eval (gridMidpoint x₀ h j) +
        arandigaWeight3 f x₀ h ε j t 1 * (stencilPoly f x₀ h j 2 1).eval (gridMidpoint x₀ h j) :=
  rfl

/-- Unnormalized fourth-order (`r = 2`) parameter-free rational weight `\alpha_{4,k}`. -/
@[expose] noncomputable def arandigaAlpha4 (f : ℝ → ℝ) (x₀ h : ℝ) (j : ℤ) (t k : ℕ) : ℝ :=
  if k < 2 then 1 + h ^ (-(2 * (t : ℤ))) * (smoothnessIndicator f x₀ h j 2 k) ^ t else 0
theorem arandigaAlpha4_def (f : ℝ → ℝ) (x₀ h : ℝ) (j : ℤ) (t k : ℕ) :
    arandigaAlpha4 f x₀ h j t k =
      if k < 2 then 1 + h ^ (-(2 * (t : ℤ))) * (smoothnessIndicator f x₀ h j 2 k) ^ t else 0 :=
  rfl

/-- Normalized fourth-order (`r = 2`) parameter-free rational weight `\omega_{4,k}`. -/
@[expose] noncomputable def arandigaWeight4 (f : ℝ → ℝ) (x₀ h : ℝ) (j : ℤ) (t k : ℕ) : ℝ :=
  arandigaAlpha4 f x₀ h j t k /
    (arandigaAlpha4 f x₀ h j t 0 + arandigaAlpha4 f x₀ h j t 1)
theorem arandigaWeight4_def (f : ℝ → ℝ) (x₀ h : ℝ) (j : ℤ) (t k : ℕ) :
    arandigaWeight4 f x₀ h j t k = arandigaAlpha4 f x₀ h j t k /
      (arandigaAlpha4 f x₀ h j t 0 + arandigaAlpha4 f x₀ h j t 1) := rfl

/-- Fourth-order (`r = 2`) parameter-free rational midpoint approximation using `\omega_{4,k}`. -/
@[expose] noncomputable def arandigaApprox4 (f : ℝ → ℝ) (x₀ h : ℝ) (j : ℤ) (t : ℕ) : ℝ :=
  arandigaWeight4 f x₀ h j t 0 * (stencilPoly f x₀ h j 2 0).eval (gridMidpoint x₀ h j) +
    arandigaWeight4 f x₀ h j t 1 * (stencilPoly f x₀ h j 2 1).eval (gridMidpoint x₀ h j)
theorem arandigaApprox4_def (f : ℝ → ℝ) (x₀ h : ℝ) (j : ℤ) (t : ℕ) :
    arandigaApprox4 f x₀ h j t =
      arandigaWeight4 f x₀ h j t 0 * (stencilPoly f x₀ h j 2 0).eval (gridMidpoint x₀ h j) +
        arandigaWeight4 f x₀ h j t 1 * (stencilPoly f x₀ h j 2 1).eval (gridMidpoint x₀ h j) :=
  rfl

/-- Equivalence between `arandigaApprox3` and `wenoApprox` at `r = 2`. -/
theorem arandigaApprox3_eq_wenoApprox (f : ℝ → ℝ) (x₀ h ε : ℝ) (j : ℤ) (t : ℕ) :
    arandigaApprox3 f x₀ h ε j t = wenoApprox f x₀ h j 2 (arandigaWeight3 f x₀ h ε j t) := by
  simp [arandigaApprox3_def, wenoApprox_def, Finset.sum_range_succ]

/-- Equivalence between `arandigaApprox4` and `wenoApprox` at `r = 2`. -/
theorem arandigaApprox4_eq_wenoApprox (f : ℝ → ℝ) (x₀ h : ℝ) (j : ℤ) (t : ℕ) :
    arandigaApprox4 f x₀ h j t = wenoApprox f x₀ h j 2 (arandigaWeight4 f x₀ h j t) := by
  simp [arandigaApprox4_def, wenoApprox_def, Finset.sum_range_succ]

/-- Positivity of `arandigaAlpha3` when `0 < ε`, `0 ≤ h`, and `k < 2`. -/
theorem arandigaAlpha3_pos {f : ℝ → ℝ} {x₀ h ε : ℝ} {j : ℤ} {t k : ℕ}
    (hε : 0 < ε) (hh : 0 ≤ h) (hk : k < 2) : 0 < arandigaAlpha3 f x₀ h ε j t k := by
  rw [arandigaAlpha3_def, ite_eq_left hk]
  exact div_pos (by norm_num) (pow_pos (add_pos_of_pos_of_nonneg hε
    (smoothnessIndicator_nonneg hh j 2 k)) t)
/-- Positivity of `arandigaWeight3` when `0 < ε`, `0 ≤ h`, and `k < 2`. -/
theorem arandigaWeight3_pos {f : ℝ → ℝ} {x₀ h ε : ℝ} {j : ℤ} {t k : ℕ}
    (hε : 0 < ε) (hh : 0 ≤ h) (hk : k < 2) : 0 < arandigaWeight3 f x₀ h ε j t k :=
  div_pos (arandigaAlpha3_pos hε hh hk)
    (add_pos (arandigaAlpha3_pos hε hh (by omega)) (arandigaAlpha3_pos hε hh (by omega)))
/-- Partition of unity for `arandigaWeight3` when `0 < ε` and `0 ≤ h`. -/
theorem arandigaWeight3_sum_eq_one {f : ℝ → ℝ} {x₀ h ε : ℝ} {j : ℤ} {t : ℕ}
    (hε : 0 < ε) (hh : 0 ≤ h) :
    arandigaWeight3 f x₀ h ε j t 0 + arandigaWeight3 f x₀ h ε j t 1 = 1 := by
  have hden : arandigaAlpha3 f x₀ h ε j t 0 + arandigaAlpha3 f x₀ h ε j t 1 ≠ 0 :=
    (add_pos (arandigaAlpha3_pos hε hh (by omega)) (arandigaAlpha3_pos hε hh (by omega))).ne'
  rw [arandigaWeight3_def, arandigaWeight3_def, ← add_div, div_self hden]
/-- Positivity of `arandigaAlpha4` (`≥ 1`) when `0 < h` and `k < 2`. -/
theorem arandigaAlpha4_pos {f : ℝ → ℝ} {x₀ h : ℝ} {j : ℤ} {t k : ℕ}
    (hh : 0 < h) (hk : k < 2) : 0 < arandigaAlpha4 f x₀ h j t k := by
  rw [arandigaAlpha4_def, ite_eq_left hk]
  have hnonneg : 0 ≤ h ^ (-(2 * (t : ℤ))) * (smoothnessIndicator f x₀ h j 2 k) ^ t :=
    mul_nonneg (zpow_nonneg hh.le _) (pow_nonneg (smoothnessIndicator_nonneg hh.le j 2 k) t)
  linarith
/-- Positivity of `arandigaWeight4` when `0 < h` and `k < 2`. -/
theorem arandigaWeight4_pos {f : ℝ → ℝ} {x₀ h : ℝ} {j : ℤ} {t k : ℕ}
    (hh : 0 < h) (hk : k < 2) : 0 < arandigaWeight4 f x₀ h j t k :=
  div_pos (arandigaAlpha4_pos hh hk)
    (add_pos (arandigaAlpha4_pos hh (by omega)) (arandigaAlpha4_pos hh (by omega)))
/-- Partition of unity for `arandigaWeight4` when `0 < h`. -/
theorem arandigaWeight4_sum_eq_one {f : ℝ → ℝ} {x₀ h : ℝ} {j : ℤ} {t : ℕ} (hh : 0 < h) :
    arandigaWeight4 f x₀ h j t 0 + arandigaWeight4 f x₀ h j t 1 = 1 := by
  have hden : arandigaAlpha4 f x₀ h j t 0 + arandigaAlpha4 f x₀ h j t 1 ≠ 0 :=
    (add_pos (arandigaAlpha4_pos hh (by omega)) (arandigaAlpha4_pos hh (by omega))).ne'
  rw [arandigaWeight4_def, arandigaWeight4_def, ← add_div, div_self hden]
end ArandigaOrderFour
end Papers.arxiv_2010_00867
