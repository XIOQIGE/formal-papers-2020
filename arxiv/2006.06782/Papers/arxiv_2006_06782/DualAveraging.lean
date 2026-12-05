/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: You-Lin Chen, Sen Na, Mladen Kolar,
   "Convergence Analysis of Accelerated Stochastic Gradient Descent Under the Growth Condition",
   arXiv:2006.06782, https://arxiv.org/abs/2006.06782, DOI:
   https://doi.org/10.1287/moor.2021.0293. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2006_06782.ConvexConjugate
public import Papers.arxiv_2006_06782.Robustness

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Accelerated Dual Averaging (DAM+): Implicit Resolution, Equivalence, and Gap Regularity

Formalization of Section 4.1 of Chen–Na–Kolar (`arXiv:2006.06782v4`): the Accelerated Dual
Averaging (DAM+) regularizer calculus, implicit-step resolution, online-form equivalence
(`Proposition 4.1`), primal–dual lower and upper bounds (`Lemma 4.1`), pathwise one-step gap
inequalities (`Lemma 4.2`), and shared filtered stochastic gap measurability and integrability
bridges on real inner product spaces and Hilbert spaces:

1. **DAM+ regularizer, closed-form conjugate gradient, and implicit-step resolution**: cumulative
   weights `adaWeightSum`, schedule generator `adaScheduleWeight`, regularizer modulus
   `adaModulus`, multi-center quadratic regularizer `adaReg`, closed-form conjugate gradient
   `adaConjGrad`, conjugate monotonicity, conjugate Bregman divergence, and explicit resolution
   `adaExplicitStep` of the implicit `x_k` coupling equation.
2. **Online equivalence (`Proposition 4.1`)**: `prop_adam_other_equiv`, proving exact iterate and
   dual-variable equivalence between the past-conjugate scheme (4.5) and the online scheme (4.6).
3. **Dual-averaging lower/upper bounds (`Lemma 4.1`, `Lemma 4.2`)**: `adaLowerBound`,
   `adaUpperBound`, `adaGap`, primal infimum equivalence, suboptimality domination
   `f (y_k) - f x_star ≤ G_k`, telescoping identities, and pathwise one-step gap bounds
   `adaGap_one_le` and `adaGap_step_le`.
4. **Shared stochastic gap definitions and `L^2` regularity bridges**: shifted filtration
   `adaShiftFiltration`, samplewise gap `adaStochGap`, gradient/objective/inner-product `MemLp`
   and `Integrable` bridges, general `stronglyMeasurable_and_integrable_adaStochGap`, and inductive
   ADA iterate/gap regularity `ada_memLp_and_gap_integrable`.

## Main declarations

- **Regularizer and implicit resolution**: `adaWeightSum`, `adaScheduleWeight`, `adaModulus`,
  `adaReg`, `adaBarycenter`, `adaConjGrad`, `adaReg_eq_adaQuadReg_add_const`, `convexConj_adaReg`,
  `convexConj_adaReg_eq_inner_sub`, `hasFDerivAt_convexConj_adaReg`, `gradient_convexConj_adaReg`,
  `convexConj_adaReg_le_pred`, `convexConj_adaReg_zero_at_zero`,
  `bregmanDivergence_convexConj_adaReg`, `adaExplicitStep`, `adaImplicitDenom_eq_and_pos`,
  `ada_implicit_step_iff`.
- **Online equivalence (`Proposition 4.1`)**: `prop_adam_other_equiv`.
- **Dual-averaging bounds (`Lemma 4.1`, `Lemma 4.2`)**: `adaDualPoint`, `adaLowerBound`,
  `adaUpperBound`, `adaGap`, `adaLowerBound_eq_primal_ciInf`, `adaLowerBound_le`,
  `sub_le_adaGap_of_isMinOn`, `mul_adaLowerBound_one`, `mul_adaLowerBound_sub_pred`,
  `adaUpperBound_step_le`, `adaGap_one_le`, `adaGap_step_le`.
- **Shared stochastic gap and `L^2` regularity**: `adaShiftFiltration`, `adaStochGap`,
  `memLp_grad_of_memLp`, `integrable_obj_of_memLp`, `integrable_inner_memLp_two`,
  `stronglyMeasurable_and_integrable_adaStochGap`, `ada_memLp_and_gap_integrable`.

## Source correspondence

Read against `main.tex` (arXiv:2006.06782v4):
- Section 4.1, eqs. (4.3)–(4.4) (`DAM+` and closed-form conjugate gradient): `adaWeightSum`,
  `adaScheduleWeight`, `adaModulus`, `adaReg`, `adaConjGrad`, `convexConj_adaReg`,
  `gradient_convexConj_adaReg`, `convexConj_adaReg_le_pred`, `bregmanDivergence_convexConj_adaReg`,
  `adaExplicitStep`, `ada_implicit_step_iff`.
- Section 4.1, `Proposition 4.1` (eqs. (4.5)–(4.6)): `prop_adam_other_equiv`.
- Section 4.1, `Lemma 4.1` and `Lemma 4.2`: `adaLowerBound`, `adaUpperBound`, `adaGap`,
  `adaLowerBound_eq_primal_ciInf`, `adaLowerBound_le`, `sub_le_adaGap_of_isMinOn`,
  `mul_adaLowerBound_sub_pred`, `adaUpperBound_step_le`, `adaGap_one_le`, `adaGap_step_le`.
-/

@[expose] public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2006_06782

/-! ### Section 1: ADA Regularizer, Closed-Form Conjugate, and Implicit-Step Resolution -/

section AdaRegularizer

/-- Cumulative dual-averaging weight `A_k = ∑ i ∈ Finset.Icc 1 k, a i`. -/
def adaWeightSum (a : ℕ → ℝ) (k : ℕ) : ℝ := ∑ i ∈ Finset.Icc 1 k, a i

theorem adaWeightSum_def (a : ℕ → ℝ) (k : ℕ) :
    adaWeightSum a k = ∑ i ∈ Finset.Icc 1 k, a i := rfl

@[simp, grind =]
theorem adaWeightSum_zero (a : ℕ → ℝ) : adaWeightSum a 0 = 0 := by simp [adaWeightSum_def]

@[simp, grind =]
theorem adaWeightSum_one (a : ℕ → ℝ) : adaWeightSum a 1 = a 1 := by simp [adaWeightSum_def]

/-- Step decomposition `A_k = A_{k - 1} + a_k` for `1 ≤ k`. -/
theorem adaWeightSum_eq_add_of_one_le (a : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    adaWeightSum a k = adaWeightSum a (k - 1) + a k := by
  rw [adaWeightSum_def, adaWeightSum_def,
    show k = (k - 1) + 1 by omega, Finset.sum_Icc_succ_top (by omega),
    show k - 1 + 1 = k by omega]

theorem adaWeightSum_nonneg {a : ℕ → ℝ} {k : ℕ} (ha : ∀ i ∈ Finset.Icc 1 k, 0 ≤ a i) :
    0 ≤ adaWeightSum a k := Finset.sum_nonneg ha

theorem adaWeightSum_pos {a : ℕ → ℝ} {k : ℕ} (hk : 1 ≤ k) (ha1 : 0 < a 1)
    (ha : ∀ i ∈ Finset.Icc 1 k, 0 ≤ a i) : 0 < adaWeightSum a k :=
  lt_of_lt_of_le ha1 (Finset.single_le_sum ha (Finset.mem_Icc.mpr ⟨le_rfl, hk⟩))

/-- Constructive ADA weight sequence realizing any prescribed ratio sequence
`a k / adaWeightSum a k = r k` for all `k ≥ 2`: `a 0 = 0`, `a 1 = 1`, and
`a (n + 2) = r (n + 2) * ∏ i ∈ Finset.Icc 2 (n + 2), (1 - r i)⁻¹`. -/
def adaScheduleWeight (r : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | n + 2 => r (n + 2) * ∏ i ∈ Finset.Icc 2 (n + 2), (1 - r i)⁻¹

theorem adaScheduleWeight_def (r : ℕ → ℝ) :
    adaScheduleWeight r = fun k ↦ match k with
      | 0 => 0
      | 1 => 1
      | n + 2 => r (n + 2) * ∏ i ∈ Finset.Icc 2 (n + 2), (1 - r i)⁻¹ := rfl

@[simp, grind =]
theorem adaScheduleWeight_zero (r : ℕ → ℝ) : adaScheduleWeight r 0 = 0 := rfl

@[simp, grind =]
theorem adaScheduleWeight_one (r : ℕ → ℝ) : adaScheduleWeight r 1 = 1 := rfl

@[simp, grind =]
theorem adaScheduleWeight_add_two (r : ℕ → ℝ) (n : ℕ) :
    adaScheduleWeight r (n + 2) = r (n + 2) * ∏ i ∈ Finset.Icc 2 (n + 2), (1 - r i)⁻¹ := rfl

/-- Closed-form cumulative sum `adaWeightSum (adaScheduleWeight r) (n + 1)` equals
`∏ i ∈ Finset.Icc 2 (n + 1), (1 - r i)⁻¹` whenever `r i ≠ 1` on `2 ≤ i ≤ n + 1`. -/
theorem adaWeightSum_adaScheduleWeight {r : ℕ → ℝ} {n : ℕ}
    (hr : ∀ i ∈ Finset.Icc 2 (n + 1), r i ≠ 1) :
    adaWeightSum (adaScheduleWeight r) (n + 1) = ∏ i ∈ Finset.Icc 2 (n + 1), (1 - r i)⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hprev : ∀ i ∈ Finset.Icc 2 (n + 1), r i ≠ 1 := fun i hi ↦
      hr i (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1,
        have := (Finset.mem_Icc.mp hi).2; by omega⟩)
    have hne : 1 - r (n + 2) ≠ 0 := sub_ne_zero.mpr (Ne.symm
      (hr (n + 2) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)))
    have hprod_step : ∏ i ∈ Finset.Icc 2 (n + 2), (1 - r i)⁻¹ =
        (∏ i ∈ Finset.Icc 2 (n + 1), (1 - r i)⁻¹) * (1 - r (n + 2))⁻¹ :=
      Finset.prod_Icc_succ_top (a := 2) (b := n + 1) (by omega) _
    rw [adaWeightSum_eq_add_of_one_le _ (by omega), show n + 2 - 1 = n + 1 by omega, ih hprev,
      adaScheduleWeight_add_two, hprod_step]
    set P := ∏ i ∈ Finset.Icc 2 (n + 1), (1 - r i)⁻¹
    linear_combination -P * inv_mul_cancel₀ hne

/-- Exact ratio identity `adaScheduleWeight r (n + 2) / adaWeightSum (adaScheduleWeight r) (n + 2) =
r (n + 2)` when `r i ≠ 1` for `2 ≤ i ≤ n + 2`. -/
theorem adaScheduleWeight_div_adaWeightSum {r : ℕ → ℝ} {n : ℕ}
    (hr : ∀ i ∈ Finset.Icc 2 (n + 2), r i ≠ 1) :
    adaScheduleWeight r (n + 2) / adaWeightSum (adaScheduleWeight r) (n + 2) = r (n + 2) := by
  rw [adaWeightSum_adaScheduleWeight hr, adaScheduleWeight_add_two]
  have hprod_ne : (∏ i ∈ Finset.Icc 2 (n + 2), (1 - r i)⁻¹) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i hi ↦ inv_ne_zero (sub_ne_zero.mpr (Ne.symm (hr i hi)))
  exact mul_div_cancel_right₀ (r (n + 2)) hprod_ne

theorem adaScheduleWeight_pos {r : ℕ → ℝ} {n : ℕ}
    (hr : ∀ i ∈ Finset.Icc 2 (n + 2), 0 < r i ∧ r i < 1) :
    0 < adaScheduleWeight r (n + 2) := by
  rw [adaScheduleWeight_add_two]
  refine mul_pos (hr (n + 2) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)).1
    (Finset.prod_pos fun i hi ↦ inv_pos.mpr ?_)
  linarith [(hr i hi).2]

/-- Total curvature modulus `M_k = A_k * m + m_0` of the ADA regularizer `φ_k`. -/
def adaModulus (m m0 : ℝ) (a : ℕ → ℝ) (k : ℕ) : ℝ := adaWeightSum a k * m + m0

theorem adaModulus_def (m m0 : ℝ) (a : ℕ → ℝ) (k : ℕ) :
    adaModulus m m0 a k = adaWeightSum a k * m + m0 := rfl

@[simp, grind =]
theorem adaModulus_apply (m m0 : ℝ) (a : ℕ → ℝ) (k : ℕ) :
    adaModulus m m0 a k = adaWeightSum a k * m + m0 := rfl

@[grind =]
theorem adaModulus_zero (m m0 : ℝ) (a : ℕ → ℝ) : adaModulus m m0 a 0 = m0 := by simp

/-- Multi-center quadratic regularizer
`φ_k(u) = ∑_{i=1}^k (a_i * m / 2) ‖u - x_i‖ ^ 2 + (m_0 / 2) ‖u - x_0‖ ^ 2`. -/
def adaReg {E : Type*} [NormedAddCommGroup E] (m m0 : ℝ) (a : ℕ → ℝ) (x0 : E) (x : ℕ → E)
    (k : ℕ) (u : E) : ℝ :=
  ∑ i ∈ Finset.Icc 1 k, adaQuadReg (a i * m) (x i) u + adaQuadReg m0 x0 u

theorem adaReg_def {E : Type*} [NormedAddCommGroup E] (m m0 : ℝ) (a : ℕ → ℝ) (x0 : E) (x : ℕ → E)
    (k : ℕ) :
    adaReg m m0 a x0 x k =
      fun u ↦ ∑ i ∈ Finset.Icc 1 k, adaQuadReg (a i * m) (x i) u + adaQuadReg m0 x0 u := rfl

@[simp, grind =]
theorem adaReg_apply {E : Type*} [NormedAddCommGroup E] (m m0 : ℝ) (a : ℕ → ℝ) (x0 : E)
    (x : ℕ → E) (k : ℕ) (u : E) :
    adaReg m m0 a x0 x k u =
      ∑ i ∈ Finset.Icc 1 k, adaQuadReg (a i * m) (x i) u + adaQuadReg m0 x0 u := rfl

/-- Weighted barycenter `(A_k m + m_0)⁻¹ • (∑_{i=1}^k (a_i m) • x_i + m_0 • x_0)` of `adaReg`. -/
def adaBarycenter {E : Type*} [AddCommGroup E] [Module ℝ E] (m m0 : ℝ) (a : ℕ → ℝ) (x0 : E)
    (x : ℕ → E) (k : ℕ) : E :=
  (adaModulus m m0 a k)⁻¹ • (∑ i ∈ Finset.Icc 1 k, (a i * m) • x i + m0 • x0)

theorem adaBarycenter_def {E : Type*} [AddCommGroup E] [Module ℝ E] (m m0 : ℝ) (a : ℕ → ℝ)
    (x0 : E) (x : ℕ → E) (k : ℕ) :
    adaBarycenter m m0 a x0 x k =
      (adaModulus m m0 a k)⁻¹ • (∑ i ∈ Finset.Icc 1 k, (a i * m) • x i + m0 • x0) := rfl

/-- Closed-form conjugate gradient
`∇φ_k^\star(z) = (A_k m + m_0)⁻¹ • (z + ∑_{i=1}^k (a_i m) • x_i + m_0 • x_0)`. -/
def adaConjGrad {E : Type*} [AddCommGroup E] [Module ℝ E] (m m0 : ℝ) (a : ℕ → ℝ) (x0 : E)
    (x : ℕ → E) (k : ℕ) (z : E) : E :=
  (adaWeightSum a k * m + m0)⁻¹ • (z + ∑ i ∈ Finset.Icc 1 k, (a i * m) • x i + m0 • x0)

theorem adaConjGrad_def {E : Type*} [AddCommGroup E] [Module ℝ E] (m m0 : ℝ) (a : ℕ → ℝ) (x0 : E)
    (x : ℕ → E) (k : ℕ) :
    adaConjGrad m m0 a x0 x k = fun z ↦
      (adaWeightSum a k * m + m0)⁻¹ • (z + ∑ i ∈ Finset.Icc 1 k, (a i * m) • x i + m0 • x0) := rfl

@[simp, grind =]
theorem adaConjGrad_apply {E : Type*} [AddCommGroup E] [Module ℝ E] (m m0 : ℝ) (a : ℕ → ℝ)
    (x0 : E) (x : ℕ → E) (k : ℕ) (z : E) :
    adaConjGrad m m0 a x0 x k z =
      (adaWeightSum a k * m + m0)⁻¹ • (z + ∑ i ∈ Finset.Icc 1 k, (a i * m) • x i + m0 • x0) := rfl

private lemma adaQuadConjGrad_barycenter_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m m0 : ℝ) (a : ℕ → ℝ) (x0 : E) (x : ℕ → E) (k : ℕ) (z : E) :
    adaQuadConjGrad (adaModulus m m0 a k) (adaBarycenter m m0 a x0 x k) z =
      adaConjGrad m m0 a x0 x k z := by
  rw [adaQuadConjGrad_apply, adaBarycenter_def, adaConjGrad_apply, adaModulus_apply, ← smul_add]
  congr 1; abel

section InnerProduct
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Parallel-axis reduction of `adaReg` to a single quadratic regularizer centered at
`adaBarycenter` whenever `adaModulus m m0 a k ≠ 0`. -/
theorem adaReg_eq_adaQuadReg_add_const {m m0 : ℝ} {a : ℕ → ℝ} (x0 : E) (x : ℕ → E) {k : ℕ}
    (hM : adaModulus m m0 a k ≠ 0) (u : E) :
    adaReg m m0 a x0 x k u =
      adaQuadReg (adaModulus m m0 a k) (adaBarycenter m m0 a x0 x k) u +
        adaReg m m0 a x0 x k (adaBarycenter m m0 a x0 x k) := by
  have hsum : ∑ i ∈ Finset.Icc 1 k, (a i * m) + m0 = adaModulus m m0 a k := by
    rw [← Finset.sum_mul, ← adaWeightSum_def, adaModulus_apply]
  simpa only [adaReg_apply, adaBarycenter_def, hsum] using
    sum_adaQuadReg_eq_adaQuadReg_add_const (Finset.Icc 1 k) (fun i ↦ a i * m) x m0 x0
      (hsum ▸ hM) u

private lemma fenchelConjugate_adaReg_eq {m m0 : ℝ} {a : ℕ → ℝ} (x0 : E) (x : ℕ → E) {k : ℕ}
    (hM : 0 < adaModulus m m0 a k) (z : E) :
    TauCeti.fenchelConjugate (innerₗ E) (fun u ↦ (adaReg m m0 a x0 x k u : EReal)) z =
      ((adaQuadConj (adaModulus m m0 a k) (adaBarycenter m m0 a x0 x k) z -
        adaReg m m0 a x0 x k (adaBarycenter m m0 a x0 x k) : ℝ) : EReal) := by
  have heq : (fun u ↦ (adaReg m m0 a x0 x k u : EReal)) = fun u ↦
      (adaQuadReg (adaModulus m m0 a k) (adaBarycenter m m0 a x0 x k) u : EReal) +
        (adaReg m m0 a x0 x k (adaBarycenter m m0 a x0 x k) : EReal) := by
    ext u; rw [adaReg_eq_adaQuadReg_add_const x0 x hM.ne' u, EReal.coe_add]
  rw [heq, TauCeti.fenchelConjugate_add_const, fenchelConjugate_adaQuadReg hM, ← EReal.coe_sub]

/-- Closed-form Legendre–Fenchel conjugate of `adaReg` for `0 < adaModulus m m0 a k`. -/
theorem convexConj_adaReg {m m0 : ℝ} {a : ℕ → ℝ} (x0 : E) (x : ℕ → E) {k : ℕ}
    (hM : 0 < adaModulus m m0 a k) (z : E) :
    convexConj (adaReg m m0 a x0 x k) z =
      adaQuadConj (adaModulus m m0 a k) (adaBarycenter m m0 a x0 x k) z -
        adaReg m m0 a x0 x k (adaBarycenter m m0 a x0 x k) := by
  rw [convexConj_apply, fenchelConjugate_adaReg_eq x0 x hM z, EReal.toReal_coe]

/-- Exact evaluation `convexConj (adaReg ...) z = ⟪z, adaConjGrad ... z⟫_ℝ - adaReg ... (...)`
and global maximizer property for `0 < adaModulus m m0 a k`. -/
theorem convexConj_adaReg_eq_inner_sub {m m0 : ℝ} {a : ℕ → ℝ} (x0 : E) (x : ℕ → E) {k : ℕ}
    (hM : 0 < adaModulus m m0 a k) (z : E) :
    IsMaxOn (fun u ↦ ⟪z, u⟫_ℝ - adaReg m m0 a x0 x k u) Set.univ
        (adaConjGrad m m0 a x0 x k z) ∧
      convexConj (adaReg m m0 a x0 x k) z =
        ⟪z, adaConjGrad m m0 a x0 x k z⟫_ℝ -
          adaReg m m0 a x0 x k (adaConjGrad m m0 a x0 x k z) := by
  set M := adaModulus m m0 a k
  set xBar := adaBarycenter m m0 a x0 x k
  set c := adaReg m m0 a x0 x k xBar
  have hobj : ∀ u, ⟪z, u⟫_ℝ - adaReg m m0 a x0 x k u =
      (⟪z, u⟫_ℝ - adaQuadReg M xBar u) - c := fun u ↦ by
    rw [adaReg_eq_adaQuadReg_add_const x0 x hM.ne' u]; ring
  have hmax : IsMaxOn (fun u ↦ ⟪z, u⟫_ℝ - adaReg m m0 a x0 x k u) Set.univ
      (adaConjGrad m m0 a x0 x k z) := by
    rw [← adaQuadConjGrad_barycenter_eq, isMaxOn_iff]
    intro u hu
    rw [hobj u, hobj (adaQuadConjGrad M xBar z)]
    linarith [(isMaxOn_iff.mp (isMaxOn_inner_sub_adaQuadReg hM xBar z)) u hu]
  refine ⟨hmax, ?_⟩
  rw [convexConj_adaReg x0 x hM z, hobj (adaConjGrad m m0 a x0 x k z),
    ← adaQuadConjGrad_barycenter_eq,
    inner_sub_adaQuadReg_eq_conj_sub_sq hM.ne' xBar z (adaQuadConjGrad M xBar z),
    sub_self, norm_zero]
  ring

/-- Fréchet derivative of `convexConj (adaReg m m0 a x0 x k)` with closed-form gradient
`adaConjGrad m m0 a x0 x k z` for `0 < adaModulus m m0 a k`. -/
theorem hasFDerivAt_convexConj_adaReg {m m0 : ℝ} {a : ℕ → ℝ} (x0 : E) (x : ℕ → E) {k : ℕ}
    (hM : 0 < adaModulus m m0 a k) (z : E) :
    HasFDerivAt (convexConj (adaReg m m0 a x0 x k))
      (innerSL ℝ (adaConjGrad m m0 a x0 x k z)) z := by
  have hfun : convexConj (adaReg m m0 a x0 x k) = fun w ↦
      adaQuadConj (adaModulus m m0 a k) (adaBarycenter m m0 a x0 x k) w -
        adaReg m m0 a x0 x k (adaBarycenter m m0 a x0 x k) :=
    funext (convexConj_adaReg x0 x hM)
  rw [hfun, ← adaQuadConjGrad_barycenter_eq]
  exact (hasFDerivAt_adaQuadConj hM (adaBarycenter m m0 a x0 x k) z).sub_const _

/-- On a real Hilbert space, `gradient (convexConj (adaReg m m0 a x0 x k)) z` equals the
closed-form expression `adaConjGrad m m0 a x0 x k z` when `0 < adaModulus m m0 a k`. -/
theorem gradient_convexConj_adaReg [CompleteSpace E] {m m0 : ℝ} {a : ℕ → ℝ} (x0 : E) (x : ℕ → E)
    {k : ℕ} (hM : 0 < adaModulus m m0 a k) (z : E) :
    gradient (convexConj (adaReg m m0 a x0 x k)) z = adaConjGrad m m0 a x0 x k z :=
  (hasGradientAt_iff_hasFDerivAt_innerSL.mpr (hasFDerivAt_convexConj_adaReg x0 x hM z)).gradient

/-- Order-reversing monotonicity `φ_k^\star(z) ≤ φ_{k - 1}^\star(z)` for `1 ≤ k`, `0 ≤ a k * m`,
and `0 < adaModulus m m0 a (k - 1)`. -/
theorem convexConj_adaReg_le_pred {m m0 : ℝ} {a : ℕ → ℝ} (x0 : E) (x : ℕ → E) {k : ℕ}
    (hk : 1 ≤ k) (hak : 0 ≤ a k * m) (hMprev : 0 < adaModulus m m0 a (k - 1)) (z : E) :
    convexConj (adaReg m m0 a x0 x k) z ≤ convexConj (adaReg m m0 a x0 x (k - 1)) z := by
  refine convexConj_le_convexConj_of_le (fun u ↦ ?_) ?_
  · have hsum_step : ∑ i ∈ Finset.Icc 1 k, adaQuadReg (a i * m) (x i) u =
        ∑ i ∈ Finset.Icc 1 (k - 1), adaQuadReg (a i * m) (x i) u +
          adaQuadReg (a k * m) (x k) u := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega]
      rw [Finset.sum_Icc_succ_top (by omega), show k - 1 + 1 = k by omega]
    rw [adaReg_apply, adaReg_apply, hsum_step]
    have hnn : 0 ≤ adaQuadReg (a k * m) (x k) u := by
      rw [adaQuadReg_apply]; positivity
    linarith
  · rw [fenchelConjugate_adaReg_eq x0 x hMprev z]
    exact EReal.coe_ne_top _

/-- At `z = 0` and `k = 0`, `convexConj (adaReg m m0 a x0 x 0) 0 = 0` for all `0 ≤ m0` (including
`m0 = 0`), and `convexConj (adaReg m m0 a x0 x 1) 0 ≤ 0` when `0 ≤ a 1 * m`. -/
theorem convexConj_adaReg_zero_at_zero {m m0 : ℝ} (hm0 : 0 ≤ m0) (a : ℕ → ℝ) (x0 : E)
    (x : ℕ → E) :
    convexConj (adaReg m m0 a x0 x 0) 0 = 0 ∧
      (0 ≤ a 1 * m → convexConj (adaReg m m0 a x0 x 1) 0 ≤ 0) := by
  have hfc0 : TauCeti.fenchelConjugate (innerₗ E)
      (fun u ↦ (adaReg m m0 a x0 x 0 u : EReal)) 0 = 0 := by
    refine le_antisymm (TauCeti.fenchelConjugate_le (innerₗ E) fun u ↦ ?_) ?_
    · rw [innerₗ_apply_apply, inner_zero_right, adaReg_apply,
        Finset.Icc_eq_empty_of_lt Nat.zero_lt_one, Finset.sum_empty, zero_add, adaQuadReg_apply,
        ← EReal.coe_sub, ← EReal.coe_zero, EReal.coe_le_coe_iff]
      have hnn : 0 ≤ m0 / 2 * ‖u - x0‖ ^ 2 := by positivity
      linarith
    · have h0 : adaReg m m0 a x0 x 0 x0 = 0 := by simp [adaReg_apply, adaQuadReg_apply]
      simpa only [innerₗ_apply_apply, inner_zero_right, h0, EReal.coe_zero, sub_zero] using
        TauCeti.sub_le_fenchelConjugate (innerₗ E)
          (fun u ↦ (adaReg m m0 a x0 x 0 u : EReal)) x0 0
  have hc0 : convexConj (adaReg m m0 a x0 x 0) 0 = 0 := by
    rw [convexConj_apply, hfc0, EReal.toReal_zero]
  refine ⟨hc0, fun ha1 ↦ hc0 ▸ convexConj_le_convexConj_of_le (fun u ↦ ?_) (by rw [hfc0]; simp)⟩
  simp only [adaReg_apply, Finset.Icc_self, Finset.sum_singleton,
    Finset.Icc_eq_empty_of_lt Nat.zero_lt_one, Finset.sum_empty, zero_add, adaQuadReg_apply]
  have hnn : 0 ≤ a 1 * m / 2 * ‖u - x 1‖ ^ 2 := by positivity
  linarith

/-- Closed-form Bregman divergence of the dual regularizer:
`bregmanDivergence (convexConj (adaReg m m0 a x0 x k)) z w = ‖z - w‖ ^ 2 / (2 * M_k)` for
`0 < adaModulus m m0 a k`. -/
@[grind =]
theorem bregmanDivergence_convexConj_adaReg {m m0 : ℝ} {a : ℕ → ℝ} (x0 : E) (x : ℕ → E) {k : ℕ}
    (hM : 0 < adaModulus m m0 a k) (z w : E) :
    bregmanDivergence (convexConj (adaReg m m0 a x0 x k)) z w =
      ‖z - w‖ ^ 2 / (2 * adaModulus m m0 a k) := by
  rw [bregmanDivergence_eq_of_hasFDerivAt (hasFDerivAt_convexConj_adaReg x0 x hM w),
    convexConj_adaReg x0 x hM z, convexConj_adaReg x0 x hM w,
    ← adaQuadConjGrad_barycenter_eq,
    ← bregmanDivergence_adaQuadConj hM (adaBarycenter m m0 a x0 x k) z w,
    bregmanDivergence_eq_of_hasFDerivAt
      (hasFDerivAt_adaQuadConj hM (adaBarycenter m m0 a x0 x k) w)]
  ring

end InnerProduct

/-- Explicit resolution of the implicit `x_k` coupling equation in ADA, depending only on
`y (k - 1)`, `z (k - 1)`, `x0`, and `x 1, ..., x (k - 1)`. -/
def adaExplicitStep {E : Type*} [AddCommGroup E] [Module ℝ E] (m m0 : ℝ) (a : ℕ → ℝ) (x0 : E)
    (x y z : ℕ → E) (k : ℕ) : E :=
  (adaWeightSum a k * adaModulus m m0 a k - (a k) ^ 2 * m)⁻¹ •
    ((adaWeightSum a (k - 1) * adaModulus m m0 a k) • y (k - 1) +
      a k • (z (k - 1) + ∑ i ∈ Finset.Icc 1 (k - 1), (a i * m) • x i + m0 • x0))

theorem adaExplicitStep_def {E : Type*} [AddCommGroup E] [Module ℝ E] (m m0 : ℝ) (a : ℕ → ℝ)
    (x0 : E) (x y z : ℕ → E) (k : ℕ) :
    adaExplicitStep m m0 a x0 x y z k =
      (adaWeightSum a k * adaModulus m m0 a k - (a k) ^ 2 * m)⁻¹ •
        ((adaWeightSum a (k - 1) * adaModulus m m0 a k) • y (k - 1) +
          a k • (z (k - 1) + ∑ i ∈ Finset.Icc 1 (k - 1), (a i * m) • x i + m0 • x0)) := rfl

/-- `adaExplicitStep` at index `k` depends on `x` solely through `x 1, ..., x (k - 1)`. -/
theorem adaExplicitStep_congr {E : Type*} [AddCommGroup E] [Module ℝ E] (m m0 : ℝ) (a : ℕ → ℝ)
    (x0 : E) {x x' : ℕ → E} (y z : ℕ → E) {k : ℕ}
    (hx : ∀ i ∈ Finset.Icc 1 (k - 1), x i = x' i) :
    adaExplicitStep m m0 a x0 x y z k = adaExplicitStep m m0 a x0 x' y z k := by
  rw [adaExplicitStep_def, adaExplicitStep_def,
    Finset.sum_congr rfl fun i hi ↦ by rw [hx i hi]]

/-- Algebraic factorization `A_k * M_k - a_k ^ 2 * m = (A_k ^ 2 - a_k ^ 2) * m + A_k * m_0`, and
strict positivity for `k ≥ 2` (`0 < a 1`, `a i ≥ 0`, `m > 0`, `m_0 ≥ 0`) or `k = 1`
(`0 < a 1`, `m_0 > 0`). -/
theorem adaImplicitDenom_eq_and_pos (m m0 : ℝ) (a : ℕ → ℝ) (k : ℕ) :
    adaWeightSum a k * adaModulus m m0 a k - (a k) ^ 2 * m =
      ((adaWeightSum a k) ^ 2 - (a k) ^ 2) * m + adaWeightSum a k * m0 ∧
      (2 ≤ k → 0 < a 1 → (∀ i ∈ Finset.Icc 1 k, 0 ≤ a i) → 0 < m → 0 ≤ m0 →
        0 < adaWeightSum a k * adaModulus m m0 a k - (a k) ^ 2 * m) ∧
      (k = 1 → 0 < a 1 → 0 < m0 →
        0 < adaWeightSum a k * adaModulus m m0 a k - (a k) ^ 2 * m) := by
  have hid : adaWeightSum a k * adaModulus m m0 a k - (a k) ^ 2 * m =
      ((adaWeightSum a k) ^ 2 - (a k) ^ 2) * m + adaWeightSum a k * m0 := by
    rw [adaModulus_apply]; ring
  refine ⟨hid, fun hk ha1 ha hm hm0 ↦ ?_, fun hk ha1 hm0 ↦ ?_⟩
  · rw [hid, adaWeightSum_eq_add_of_one_le a (by omega)]
    have hprev : 0 < adaWeightSum a (k - 1) :=
      adaWeightSum_pos (by omega) ha1 fun i hi ↦
        ha i (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1,
          have := (Finset.mem_Icc.mp hi).2; by omega⟩)
    have hak : 0 ≤ a k := ha k (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    have hsq : 0 < ((adaWeightSum a (k - 1) + a k) ^ 2 - (a k) ^ 2) * m :=
      mul_pos (by nlinarith) hm
    have hlin : 0 ≤ (adaWeightSum a (k - 1) + a k) * m0 := by positivity
    linarith
  · subst hk; rw [hid, adaWeightSum_one]; nlinarith

/-- Equivalence between the implicit ADA step
`x k = (A_{k-1} / A_k) • y (k - 1) + (a k / A_k) • adaConjGrad m m0 a x0 x k (z (k - 1))`
and the explicit formula `x k = adaExplicitStep m m0 a x0 x y z k`. -/
theorem ada_implicit_step_iff {E : Type*} [AddCommGroup E] [Module ℝ E] {m m0 : ℝ} {a : ℕ → ℝ}
    {x0 : E} {x y z : ℕ → E} {k : ℕ} (hk : 1 ≤ k) (hAk : adaWeightSum a k ≠ 0)
    (hMk : adaModulus m m0 a k ≠ 0)
    (hD : adaWeightSum a k * adaModulus m m0 a k - (a k) ^ 2 * m ≠ 0) :
    x k = (adaWeightSum a (k - 1) / adaWeightSum a k) • y (k - 1) +
        (a k / adaWeightSum a k) • adaConjGrad m m0 a x0 x k (z (k - 1)) ↔
      x k = adaExplicitStep m m0 a x0 x y z k := by
  set Ak := adaWeightSum a k
  set Ak1 := adaWeightSum a (k - 1)
  set Mk := adaModulus m m0 a k
  set D := Ak * Mk - (a k) ^ 2 * m
  set S := ∑ i ∈ Finset.Icc 1 (k - 1), (a i * m) • x i
  have hsum_split : ∑ i ∈ Finset.Icc 1 k, (a i * m) • x i = S + (a k * m) • x k := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega]
    rw [Finset.sum_Icc_succ_top (by omega), show k - 1 + 1 = k by omega]
  have hAM_ne : Ak * Mk ≠ 0 := mul_ne_zero hAk hMk
  have hrhs_scale : (Ak * Mk) • ((Ak1 / Ak) • y (k - 1) +
      (a k / Ak) • adaConjGrad m m0 a x0 x k (z (k - 1))) =
      (Ak1 * Mk) • y (k - 1) + a k • (z (k - 1) + S + m0 • x0) + ((a k) ^ 2 * m) • x k := by
    rw [adaConjGrad_apply, show adaWeightSum a k * m + m0 = Mk from rfl, hsum_split, smul_add,
      smul_smul, smul_smul, smul_smul]
    have hc1 : Ak * Mk * (Ak1 / Ak) = Ak1 * Mk := by field_simp [hAk]
    have hc2 : Ak * Mk * (a k / Ak) * Mk⁻¹ = a k := by field_simp [hAk, hMk]
    rw [hc1, hc2, show z (k - 1) + (S + (a k * m) • x k) + m0 • x0 =
      (z (k - 1) + S + m0 • x0) + (a k * m) • x k by abel, smul_add, smul_smul,
      show a k * (a k * m) = (a k) ^ 2 * m by ring]
    abel
  constructor
  · intro hx
    have hmul : (Ak * Mk) • x k = (Ak1 * Mk) • y (k - 1) +
        a k • (z (k - 1) + S + m0 • x0) + ((a k) ^ 2 * m) • x k := by
      conv_lhs => rw [hx]
      exact hrhs_scale
    have hDx : D • x k = (Ak1 * Mk) • y (k - 1) + a k • (z (k - 1) + S + m0 • x0) := by
      rw [show D = Ak * Mk - (a k) ^ 2 * m from rfl, sub_smul, hmul, add_sub_cancel_right]
    rw [adaExplicitStep_def, ← hDx, inv_smul_smul₀ hD]
  · intro hx
    have hDx : D • x k = (Ak1 * Mk) • y (k - 1) + a k • (z (k - 1) + S + m0 • x0) := by
      rw [hx, adaExplicitStep_def, smul_inv_smul₀ hD]
    have hAMx : (Ak * Mk) • x k = (Ak * Mk) • ((Ak1 / Ak) • y (k - 1) +
        (a k / Ak) • adaConjGrad m m0 a x0 x k (z (k - 1))) := by
      rw [hrhs_scale, ← hDx, show D = Ak * Mk - (a k) ^ 2 * m from rfl, sub_smul, sub_add_cancel]
    calc
      x k = (Ak * Mk)⁻¹ • ((Ak * Mk) • x k) := (inv_smul_smul₀ hAM_ne _).symm
      _ = (Ak1 / Ak) • y (k - 1) + (a k / Ak) • adaConjGrad m m0 a x0 x k (z (k - 1)) := by
        rw [hAMx, inv_smul_smul₀ hAM_ne]

end AdaRegularizer

/-! ### Section 2: Repaired Lower Bound, Erratum Counterexample, Upper Bound, and Pathwise Gap -/

section AdaBounds

/-- Cumulative negative weighted stochastic gradient `z_k = - ∑_{i=1}^k a_i • (g (x i) + ξ i)`
solving `z_0 = 0` and `z_k = z_{k - 1} - a_k • ω_k`. -/
def adaDualPoint {E : Type*} [AddCommGroup E] [Module ℝ E] (a : ℕ → ℝ) (g : E → E)
    (x ξ : ℕ → E) (k : ℕ) : E :=
  -∑ i ∈ Finset.Icc 1 k, a i • (g (x i) + ξ i)

theorem adaDualPoint_def {E : Type*} [AddCommGroup E] [Module ℝ E] (a : ℕ → ℝ) (g : E → E)
    (x ξ : ℕ → E) (k : ℕ) :
    adaDualPoint a g x ξ k = -∑ i ∈ Finset.Icc 1 k, a i • (g (x i) + ξ i) := rfl

@[simp, grind =]
theorem adaDualPoint_zero {E : Type*} [AddCommGroup E] [Module ℝ E] (a : ℕ → ℝ) (g : E → E)
    (x ξ : ℕ → E) : adaDualPoint a g x ξ 0 = 0 := by simp [adaDualPoint_def]

/-- Recursion `z_k = z_{k - 1} - a_k • (g (x k) + ξ k)` for `1 ≤ k`. -/
theorem adaDualPoint_eq_sub_of_one_le {E : Type*} [AddCommGroup E] [Module ℝ E] (a : ℕ → ℝ)
    (g : E → E) (x ξ : ℕ → E) {k : ℕ} (hk : 1 ≤ k) :
    adaDualPoint a g x ξ k = adaDualPoint a g x ξ (k - 1) - a k • (g (x k) + ξ k) := by
  rw [adaDualPoint_def, adaDualPoint_def, show k = (k - 1) + 1 by omega,
    Finset.sum_Icc_succ_top (by omega), show k - 1 + 1 = k by omega]
  abel

/-- Primal upper bound `U_k = f (y k)`. -/
def adaUpperBound {E : Type*} (f : E → ℝ) (y : ℕ → E) (k : ℕ) : ℝ := f (y k)

theorem adaUpperBound_def {E : Type*} (f : E → ℝ) (y : ℕ → E) (k : ℕ) :
    adaUpperBound f y k = f (y k) := rfl

@[simp, grind =]
theorem adaUpperBound_apply {E : Type*} (f : E → ℝ) (y : ℕ → E) (k : ℕ) :
    adaUpperBound f y k = f (y k) := rfl

section InnerProductBounds
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Repaired dual-averaging lower bound `L_k`, incorporating `- (m_0 / 2) * ‖x_star - x0‖ ^ 2`
inside `A_k * L_k`. -/
def adaLowerBound (m m0 : ℝ) (f : E → ℝ) (g : E → E) (a : ℕ → ℝ) (x_star x0 : E)
    (x ξ : ℕ → E) (k : ℕ) : ℝ :=
  (adaWeightSum a k)⁻¹ *
    (∑ i ∈ Finset.Icc 1 k, a i * (f (x i) - ⟪ξ i, x_star⟫_ℝ - ⟪g (x i), x i⟫_ℝ) -
      (m0 / 2) * ‖x_star - x0‖ ^ 2 -
      convexConj (adaReg m m0 a x0 x k) (adaDualPoint a g x ξ k))

theorem adaLowerBound_def (m m0 : ℝ) (f : E → ℝ) (g : E → E) (a : ℕ → ℝ) (x_star x0 : E)
    (x ξ : ℕ → E) (k : ℕ) :
    adaLowerBound m m0 f g a x_star x0 x ξ k =
      (adaWeightSum a k)⁻¹ *
        (∑ i ∈ Finset.Icc 1 k, a i * (f (x i) - ⟪ξ i, x_star⟫_ℝ - ⟪g (x i), x i⟫_ℝ) -
          (m0 / 2) * ‖x_star - x0‖ ^ 2 -
          convexConj (adaReg m m0 a x0 x k) (adaDualPoint a g x ξ k)) := rfl

@[simp, grind =]
theorem adaLowerBound_apply (m m0 : ℝ) (f : E → ℝ) (g : E → E) (a : ℕ → ℝ) (x_star x0 : E)
    (x ξ : ℕ → E) (k : ℕ) :
    adaLowerBound m m0 f g a x_star x0 x ξ k =
      (adaWeightSum a k)⁻¹ *
        (∑ i ∈ Finset.Icc 1 k, a i * (f (x i) - ⟪ξ i, x_star⟫_ℝ - ⟪g (x i), x i⟫_ℝ) -
          (m0 / 2) * ‖x_star - x0‖ ^ 2 -
          convexConj (adaReg m m0 a x0 x k) (adaDualPoint a g x ξ k)) := rfl

/-- Primal–dual optimality gap `G_k = U_k - L_k`. -/
def adaGap (m m0 : ℝ) (f : E → ℝ) (g : E → E) (a : ℕ → ℝ) (x_star x0 : E)
    (x y ξ : ℕ → E) (k : ℕ) : ℝ :=
  adaUpperBound f y k - adaLowerBound m m0 f g a x_star x0 x ξ k

theorem adaGap_def (m m0 : ℝ) (f : E → ℝ) (g : E → E) (a : ℕ → ℝ) (x_star x0 : E)
    (x y ξ : ℕ → E) (k : ℕ) :
    adaGap m m0 f g a x_star x0 x y ξ k =
      adaUpperBound f y k - adaLowerBound m m0 f g a x_star x0 x ξ k := rfl

@[simp, grind =]
theorem adaGap_apply (m m0 : ℝ) (f : E → ℝ) (g : E → E) (a : ℕ → ℝ) (x_star x0 : E)
    (x y ξ : ℕ → E) (k : ℕ) :
    adaGap m m0 f g a x_star x0 x y ξ k =
      adaUpperBound f y k - adaLowerBound m m0 f g a x_star x0 x ξ k := rfl

private lemma ada_primal_obj_eq {m m0 : ℝ} (g : E → E) (a : ℕ → ℝ) (x0 : E) (x ξ : ℕ → E)
    (k : ℕ) (u : E) :
    ∑ i ∈ Finset.Icc 1 k, a i * (⟪g (x i) + ξ i, u - x i⟫_ℝ + (m / 2) * ‖u - x i‖ ^ 2) +
        (m0 / 2) * ‖u - x0‖ ^ 2 =
      -(⟪adaDualPoint a g x ξ k, u⟫_ℝ - adaReg m m0 a x0 x k u) -
        ∑ i ∈ Finset.Icc 1 k, a i * ⟪g (x i) + ξ i, x i⟫_ℝ := by
  rw [adaDualPoint_def, inner_neg_left, sum_inner, adaReg_apply]
  simp only [adaQuadReg_apply, real_inner_smul_left, inner_sub_right, mul_add, mul_sub,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hquad : ∑ i ∈ Finset.Icc 1 k, a i * (m / 2 * ‖u - x i‖ ^ 2) =
      ∑ i ∈ Finset.Icc 1 k, a i * m / 2 * ‖u - x i‖ ^ 2 :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hquad]; ring

/-- Equivalence between `adaLowerBound` and the repaired primal infimum expression when
`0 < adaModulus m m0 a k`. -/
theorem adaLowerBound_eq_primal_ciInf {m m0 : ℝ} (f : E → ℝ) (g : E → E) {a : ℕ → ℝ}
    (x_star x0 : E) (x ξ : ℕ → E) {k : ℕ} (hM : 0 < adaModulus m m0 a k) :
    adaLowerBound m m0 f g a x_star x0 x ξ k =
      (adaWeightSum a k)⁻¹ *
        (∑ i ∈ Finset.Icc 1 k, a i * (f (x i) - ⟪ξ i, x_star - x i⟫_ℝ) -
          (m0 / 2) * ‖x_star - x0‖ ^ 2 +
          ⨅ u : E, (∑ i ∈ Finset.Icc 1 k,
            a i * (⟪g (x i) + ξ i, u - x i⟫_ℝ + (m / 2) * ‖u - x i‖ ^ 2) +
              (m0 / 2) * ‖u - x0‖ ^ 2)) := by
  obtain ⟨hmax, hval⟩ := convexConj_adaReg_eq_inner_sub x0 x hM (adaDualPoint a g x ξ k)
  rw [isMaxOn_iff] at hmax
  set uMin := adaConjGrad m m0 a x0 x k (adaDualPoint a g x ξ k)
  set S_inner := ∑ i ∈ Finset.Icc 1 k, a i * ⟪g (x i) + ξ i, x i⟫_ℝ
  have hinf : (⨅ u : E, (∑ i ∈ Finset.Icc 1 k,
      a i * (⟪g (x i) + ξ i, u - x i⟫_ℝ + (m / 2) * ‖u - x i‖ ^ 2) +
        (m0 / 2) * ‖u - x0‖ ^ 2)) =
      -convexConj (adaReg m m0 a x0 x k) (adaDualPoint a g x ξ k) - S_inner := by
    refine ciInf_eq_of_forall_ge_of_forall_gt_exists_lt (fun u ↦ ?_) (fun w hw ↦ ⟨uMin, ?_⟩)
    · rw [ada_primal_obj_eq, hval]; linarith [hmax u (mem_univ u)]
    · rw [ada_primal_obj_eq, ← hval]; linarith
  rw [hinf, adaLowerBound_apply]
  congr 1
  have hcancel : ∑ i ∈ Finset.Icc 1 k, a i * (f (x i) - ⟪ξ i, x_star - x i⟫_ℝ) - S_inner =
      ∑ i ∈ Finset.Icc 1 k, a i * (f (x i) - ⟪ξ i, x_star⟫_ℝ - ⟪g (x i), x i⟫_ℝ) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sub_right, inner_add_left]; ring
  linarith

/-- Pointwise dual-averaging lower bound `adaLowerBound ... k ≤ f x_star` for any `x_star : E`
under `m`-strong convexity, `a_i ≥ 0` on `1 ≤ i ≤ k`, `0 < A_k`, and `0 < M_k`. -/
theorem adaLowerBound_le {m m0 : ℝ} {f : E → ℝ} {g : E → E} {a : ℕ → ℝ} (x_star x0 : E)
    (x ξ : ℕ → E) {k : ℕ} (hf : StrongConvexOn Set.univ m f)
    (hd : ∀ u : E, HasFDerivAt f (innerSL ℝ (g u)) u) (ha : ∀ i ∈ Finset.Icc 1 k, 0 ≤ a i)
    (hAk : 0 < adaWeightSum a k) (hMk : 0 < adaModulus m m0 a k) :
    adaLowerBound m m0 f g a x_star x0 x ξ k ≤ f x_star := by
  obtain ⟨hmax, hval⟩ := convexConj_adaReg_eq_inner_sub x0 x hMk (adaDualPoint a g x ξ k)
  have hconj_ge : ⟪adaDualPoint a g x ξ k, x_star⟫_ℝ - adaReg m m0 a x0 x k x_star ≤
      convexConj (adaReg m m0 a x0 x k) (adaDualPoint a g x ξ k) := by
    rw [hval]; exact (isMaxOn_iff.mp hmax) x_star (mem_univ x_star)
  have hsum_le : ∑ i ∈ Finset.Icc 1 k,
      a i * (f (x i) + ⟪g (x i), x_star - x i⟫_ℝ + (m / 2) * ‖x_star - x i‖ ^ 2) ≤
      adaWeightSum a k * f x_star := by
    rw [adaWeightSum_def, Finset.sum_mul]
    exact Finset.sum_le_sum fun i hi ↦
      mul_le_mul_of_nonneg_left (strongConvexOn_quad_lower_bound hf hd (x i) x_star) (ha i hi)
  have hsplit : ∀ i, a i * (f (x i) + ⟪g (x i), x_star - x i⟫_ℝ + (m / 2) * ‖x_star - x i‖ ^ 2) =
      a i * (f (x i) - ⟪ξ i, x_star - x i⟫_ℝ) +
        a i * (⟪g (x i) + ξ i, x_star - x i⟫_ℝ + (m / 2) * ‖x_star - x i‖ ^ 2) := fun i ↦ by
    rw [inner_add_left]; ring
  simp_rw [hsplit] at hsum_le
  rw [Finset.sum_add_distrib] at hsum_le
  have hprim := ada_primal_obj_eq (m := m) (m0 := m0) g a x0 x ξ k x_star
  have hcancel : ∑ i ∈ Finset.Icc 1 k, a i * (f (x i) - ⟪ξ i, x_star - x i⟫_ℝ) -
      ∑ i ∈ Finset.Icc 1 k, a i * ⟪g (x i) + ξ i, x i⟫_ℝ =
      ∑ i ∈ Finset.Icc 1 k, a i * (f (x i) - ⟪ξ i, x_star⟫_ℝ - ⟪g (x i), x i⟫_ℝ) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sub_right, inner_add_left]; ring
  rw [adaLowerBound_apply, inv_mul_le_iff₀ hAk]
  linarith

/-- Pointwise suboptimality domination `0 ≤ f (y k) - f x_star ∧ f (y k) - f x_star ≤ adaGap ... k`
at a global minimizer `IsMinOn f Set.univ x_star`. -/
theorem sub_le_adaGap_of_isMinOn {m m0 : ℝ} {f : E → ℝ} {g : E → E} {a : ℕ → ℝ} {x_star : E}
    (x0 : E) (x y ξ : ℕ → E) {k : ℕ} (hf : StrongConvexOn Set.univ m f)
    (hd : ∀ u : E, HasFDerivAt f (innerSL ℝ (g u)) u) (hmin : IsMinOn f Set.univ x_star)
    (ha : ∀ i ∈ Finset.Icc 1 k, 0 ≤ a i) (hAk : 0 < adaWeightSum a k)
    (hMk : 0 < adaModulus m m0 a k) :
    0 ≤ f (y k) - f x_star ∧ f (y k) - f x_star ≤ adaGap m m0 f g a x_star x0 x y ξ k := by
  have hmin_y : f x_star ≤ f (y k) := (isMinOn_iff.mp hmin) (y k) (mem_univ _)
  have hlb := adaLowerBound_le x_star x0 x ξ hf hd ha hAk hMk
  rw [adaGap_apply, adaUpperBound_apply]
  exact ⟨sub_nonneg.mpr hmin_y, by linarith⟩

/-- Base `k = 1` identity for `A_1 * L_1` when `a 1 ≠ 0`. -/
theorem mul_adaLowerBound_one {m m0 : ℝ} (f : E → ℝ) (g : E → E) {a : ℕ → ℝ} (x_star x0 : E)
    (x ξ : ℕ → E) (ha1 : a 1 ≠ 0) :
    adaWeightSum a 1 * adaLowerBound m m0 f g a x_star x0 x ξ 1 =
      a 1 * f (x 1) - a 1 * ⟪ξ 1, x_star⟫_ℝ - a 1 * ⟪g (x 1), x 1⟫_ℝ -
        (m0 / 2) * ‖x_star - x0‖ ^ 2 -
        convexConj (adaReg m m0 a x0 x 1) (adaDualPoint a g x ξ 1) := by
  rw [adaLowerBound_apply, adaWeightSum_one, mul_inv_cancel_left₀ ha1, Finset.Icc_self,
    Finset.sum_singleton]
  ring

/-- Exact telescoping identity for `A_k * L_k - A_{k - 1} * L_{k - 1}` when `2 ≤ k`,
`adaWeightSum a k ≠ 0`, and `adaWeightSum a (k - 1) ≠ 0`. -/
theorem mul_adaLowerBound_sub_pred {m m0 : ℝ} (f : E → ℝ) (g : E → E) {a : ℕ → ℝ}
    (x_star x0 : E) (x ξ : ℕ → E) {k : ℕ} (hk : 2 ≤ k) (hAk : adaWeightSum a k ≠ 0)
    (hAk1 : adaWeightSum a (k - 1) ≠ 0) :
    adaWeightSum a k * adaLowerBound m m0 f g a x_star x0 x ξ k -
        adaWeightSum a (k - 1) * adaLowerBound m m0 f g a x_star x0 x ξ (k - 1) =
      a k * f (x k) - a k * ⟪ξ k, x_star⟫_ℝ - a k * ⟪g (x k), x k⟫_ℝ -
        convexConj (adaReg m m0 a x0 x k) (adaDualPoint a g x ξ k) +
        convexConj (adaReg m m0 a x0 x (k - 1)) (adaDualPoint a g x ξ (k - 1)) := by
  rw [adaLowerBound_apply, adaLowerBound_apply, mul_inv_cancel_left₀ hAk,
    mul_inv_cancel_left₀ hAk1]
  conv_lhs =>
    arg 1; arg 1; arg 1
    rw [show k = (k - 1) + 1 by omega]
  rw [Finset.sum_Icc_succ_top (by omega), show k - 1 + 1 = k by omega]
  ring

/-- Upper-bound step inequality for `A_k * U_k - A_{k - 1} * U_{k - 1}` (`1 ≤ k`) along the ADA
coupling step. -/
theorem adaUpperBound_step_le {m m0 : ℝ} {f : E → ℝ} {g : E → E} {a : ℕ → ℝ} {x0 : E}
    {x y ξ : ℕ → E} {k : ℕ} (hk : 1 ≤ k) (hf_conv : ConvexOn ℝ Set.univ f)
    (hd : ∀ u : E, HasFDerivAt f (innerSL ℝ (g u)) u) (hAk1_nn : 0 ≤ adaWeightSum a (k - 1))
    (hAk : adaWeightSum a k ≠ 0)
    (hx : x k = (adaWeightSum a (k - 1) / adaWeightSum a k) • y (k - 1) +
      (a k / adaWeightSum a k) • adaConjGrad m m0 a x0 x k (adaDualPoint a g x ξ (k - 1))) :
    adaWeightSum a k * adaUpperBound f y k - adaWeightSum a (k - 1) * adaUpperBound f y (k - 1) ≤
      a k * f (x k) + adaWeightSum a k * (f (y k) - f (x k)) +
        a k * ⟪g (x k),
          adaConjGrad m m0 a x0 x k (adaDualPoint a g x ξ (k - 1)) - x k⟫_ℝ := by
  set Ak := adaWeightSum a k
  set Ak1 := adaWeightSum a (k - 1)
  set v := adaConjGrad m m0 a x0 x k (adaDualPoint a g x ξ (k - 1))
  have hAk_eq : Ak = Ak1 + a k := adaWeightSum_eq_add_of_one_le a hk
  have hcouple : Ak1 • (x k - y (k - 1)) = a k • (v - x k) := by
    have hmul : Ak • x k = Ak1 • y (k - 1) + a k • v := by
      calc
        Ak • x k = Ak • ((Ak1 / Ak) • y (k - 1) + (a k / Ak) • v) := by rw [← hx]
        _ = Ak1 • y (k - 1) + a k • v := by
          rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hAk, mul_div_cancel₀ _ hAk]
    rw [hAk_eq, add_smul] at hmul
    rw [smul_sub, smul_sub]
    calc
      Ak1 • x k - Ak1 • y (k - 1) = (Ak1 • x k + a k • x k) - Ak1 • y (k - 1) - a k • x k := by
        abel
      _ = a k • v - a k • x k := by rw [hmul, add_sub_cancel_left]
  have hconv_tan := hf_conv.add_inner_le_of_hasFDerivAt (hd (x k)) (y (k - 1))
  have hstep : Ak1 * (f (x k) - f (y (k - 1))) ≤ a k * ⟪g (x k), v - x k⟫_ℝ := by
    calc
      Ak1 * (f (x k) - f (y (k - 1))) ≤ Ak1 * (-⟪g (x k), y (k - 1) - x k⟫_ℝ) :=
        mul_le_mul_of_nonneg_left (by linarith) hAk1_nn
      _ = ⟪g (x k), Ak1 • (x k - y (k - 1))⟫_ℝ := by
        rw [real_inner_smul_right, show x k - y (k - 1) = -(y (k - 1) - x k) by abel,
          inner_neg_right]
      _ = a k * ⟪g (x k), v - x k⟫_ℝ := by rw [hcouple, real_inner_smul_right]
  rw [adaUpperBound_apply, adaUpperBound_apply]
  linarith [show Ak * f (y k) - Ak1 * f (y (k - 1)) =
    a k * f (x k) + Ak * (f (y k) - f (x k)) + Ak1 * (f (x k) - f (y (k - 1))) by
    rw [hAk_eq]; ring]

private lemma smooth_step_sub_le {L ηk : ℝ} {f : E → ℝ} {g : E → E} {xk yk ξk : E}
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (hy : yk = xk - ηk • (g xk + ξk)) :
    f yk - f xk ≤ -ηk * (1 - L * ηk / 2) * ‖g xk + ξk‖ ^ 2 + ηk * ⟪ξk, g xk + ξk⟫_ℝ := by
  set ω := g xk + ξk
  have hup := hsmooth.apply_le_add_inner_add_div_norm_sq xk yk
  have hdiff : yk - xk = -(ηk • ω) := by rw [hy]; abel
  have hin : ⟪g xk, yk - xk⟫_ℝ = -ηk * ‖ω‖ ^ 2 + ηk * ⟪ξk, ω⟫_ℝ := by
    rw [hdiff, show g xk = ω - ξk by simp [ω], inner_neg_right, real_inner_smul_right,
      inner_sub_left, real_inner_self_eq_norm_sq]
    ring
  have hnsq : ‖yk - xk‖ ^ 2 = ηk ^ 2 * ‖ω‖ ^ 2 := by
    rw [hdiff, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [hin, hnsq] at hup
  linarith

/-- Base `k = 1` pathwise gap inequality for `A_1 * G_1`. -/
theorem adaGap_one_le {m L m0 : ℝ} {f : E → ℝ} {g : E → E} {a η : ℕ → ℝ} (x_star x0 : E)
    {x y ξ : ℕ → E} (hm : 0 ≤ m) (hm0 : 0 ≤ m0) (hf : StrongConvexOn Set.univ m f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (ha1 : 0 < a 1) (hM1 : 0 < adaModulus m m0 a 1)
    (hx1 : x 1 = (adaWeightSum a 0 / adaWeightSum a 1) • y 0 +
      (a 1 / adaWeightSum a 1) • adaConjGrad m m0 a x0 x 1 (adaDualPoint a g x ξ 0))
    (hy1 : y 1 = x 1 - η 1 • (g (x 1) + ξ 1)) :
    adaWeightSum a 1 * adaGap m m0 f g a x_star x0 x y ξ 1 ≤
      (m0 / 2) * ‖x_star - x0‖ ^ 2 +
        (-adaWeightSum a 1 * η 1 * (1 - L * η 1 / 2) + (a 1) ^ 2 / (2 * adaModulus m m0 a 1)) *
          ‖g (x 1) + ξ 1‖ ^ 2 +
        adaWeightSum a 1 * η 1 * ⟪ξ 1, g (x 1) + ξ 1⟫_ℝ +
        a 1 * ⟪ξ 1, x_star - adaConjGrad m m0 a x0 x 1 0⟫_ℝ := by
  have hf_conv : ConvexOn ℝ Set.univ f := strongConvexOn_convexOn hf hm
  have hAk_pos : 0 < adaWeightSum a 1 := by simpa using ha1
  have hub := adaUpperBound_step_le (Nat.le_refl 1) hf_conv hsmooth.hasFDerivAt
    (by rw [Nat.sub_self, adaWeightSum_zero]) hAk_pos.ne' hx1
  simp only [Nat.sub_self, adaWeightSum_zero, zero_mul, sub_zero, adaDualPoint_zero] at hub
  have hlb := mul_adaLowerBound_one (m := m) (m0 := m0) f g x_star x0 x ξ ha1.ne'
  set ω := g (x 1) + ξ 1
  set v0 := adaConjGrad m m0 a x0 x 1 0
  have hz1 : adaDualPoint a g x ξ 1 = -(a 1 • ω) := by
    simpa [adaDualPoint_zero, ω] using adaDualPoint_eq_sub_of_one_le a g x ξ (Nat.le_refl 1)
  have hmono : convexConj (adaReg m m0 a x0 x 1) 0 ≤ 0 :=
    (convexConj_adaReg_zero_at_zero hm0 a x0 x).2 (mul_nonneg ha1.le hm)
  have hbreg : convexConj (adaReg m m0 a x0 x 1) (adaDualPoint a g x ξ 1) -
      convexConj (adaReg m m0 a x0 x 1) 0 - ⟪v0, adaDualPoint a g x ξ 1 - 0⟫_ℝ =
      (a 1) ^ 2 / (2 * adaModulus m m0 a 1) * ‖ω‖ ^ 2 := by
    have hb := bregmanDivergence_convexConj_adaReg x0 x hM1 (adaDualPoint a g x ξ 1) 0
    rw [bregmanDivergence_eq_of_hasFDerivAt (hasFDerivAt_convexConj_adaReg x0 x hM1 0),
      innerSL_apply_apply] at hb
    rw [hb, hz1, sub_zero, norm_neg, norm_smul, Real.norm_of_nonneg ha1.le, mul_pow]
    ring
  have hin_rew : a 1 * ⟪g (x 1), v0 - x 1⟫_ℝ + a 1 * ⟪ξ 1, x_star⟫_ℝ + a 1 * ⟪g (x 1), x 1⟫_ℝ =
      a 1 * ⟪ξ 1, x_star - v0⟫_ℝ - ⟪v0, adaDualPoint a g x ξ 1 - 0⟫_ℝ := by
    rw [hz1, sub_zero, show g (x 1) = ω - ξ 1 by simp [ω], inner_sub_right, inner_sub_left,
      inner_sub_right, inner_neg_right, real_inner_smul_right, real_inner_comm v0 ω]
    ring
  have hsm := mul_le_mul_of_nonneg_left (smooth_step_sub_le hsmooth hy1) hAk_pos.le
  rw [adaGap_apply, mul_sub]
  linarith

/-- Pathwise one-step gap inequality for `A_k * G_k - A_{k - 1} * G_{k - 1}` (`2 ≤ k`). -/
theorem adaGap_step_le {m L m0 : ℝ} {f : E → ℝ} {g : E → E} {a η : ℕ → ℝ} (x_star x0 : E)
    {x y ξ : ℕ → E} {k : ℕ} (hk : 2 ≤ k) (hm : 0 ≤ m) (hf : StrongConvexOn Set.univ m f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (hAk1 : 0 < adaWeightSum a (k - 1))
    (hak : 0 ≤ a k) (hMk1 : 0 < adaModulus m m0 a (k - 1)) (hMk : 0 < adaModulus m m0 a k)
    (hx : x k = (adaWeightSum a (k - 1) / adaWeightSum a k) • y (k - 1) +
      (a k / adaWeightSum a k) • adaConjGrad m m0 a x0 x k (adaDualPoint a g x ξ (k - 1)))
    (hy : y k = x k - η k • (g (x k) + ξ k)) :
    adaWeightSum a k * adaGap m m0 f g a x_star x0 x y ξ k -
        adaWeightSum a (k - 1) * adaGap m m0 f g a x_star x0 x y ξ (k - 1) ≤
      (-adaWeightSum a k * η k * (1 - L * η k / 2) + (a k) ^ 2 / (2 * adaModulus m m0 a k)) *
          ‖g (x k) + ξ k‖ ^ 2 +
        adaWeightSum a k * η k * ⟪ξ k, g (x k) + ξ k⟫_ℝ +
        a k * ⟪ξ k, x_star - adaConjGrad m m0 a x0 x k (adaDualPoint a g x ξ (k - 1))⟫_ℝ := by
  have hf_conv : ConvexOn ℝ Set.univ f := strongConvexOn_convexOn hf hm
  have hAk : 0 < adaWeightSum a k := by
    rw [adaWeightSum_eq_add_of_one_le a (by omega)]; linarith
  have hub := adaUpperBound_step_le (by omega) hf_conv hsmooth.hasFDerivAt hAk1.le hAk.ne' hx
  have hlb := mul_adaLowerBound_sub_pred (m := m) (m0 := m0) f g x_star x0 x ξ hk hAk.ne' hAk1.ne'
  set zk := adaDualPoint a g x ξ k
  set zk1 := adaDualPoint a g x ξ (k - 1)
  set ω := g (x k) + ξ k
  set vk1 := adaConjGrad m m0 a x0 x k zk1
  have hzk_sub : zk - zk1 = -(a k • ω) := by
    have hrec := adaDualPoint_eq_sub_of_one_le a g x ξ (k := k) (by omega)
    dsimp only [zk, zk1, ω] at hrec ⊢
    rw [hrec]; abel
  have hmono := convexConj_adaReg_le_pred x0 x (by omega) (mul_nonneg hak hm) hMk1 zk1
  have hbreg : convexConj (adaReg m m0 a x0 x k) zk - convexConj (adaReg m m0 a x0 x k) zk1 -
      ⟪vk1, zk - zk1⟫_ℝ = (a k) ^ 2 / (2 * adaModulus m m0 a k) * ‖ω‖ ^ 2 := by
    have hb := bregmanDivergence_convexConj_adaReg x0 x hMk zk zk1
    rw [bregmanDivergence_eq_of_hasFDerivAt (hasFDerivAt_convexConj_adaReg x0 x hMk zk1),
      innerSL_apply_apply] at hb
    rw [hb, hzk_sub, norm_neg, norm_smul, Real.norm_of_nonneg hak, mul_pow]
    ring
  have hin_rew : a k * ⟪g (x k), vk1 - x k⟫_ℝ + a k * ⟪ξ k, x_star⟫_ℝ + a k * ⟪g (x k), x k⟫_ℝ =
      a k * ⟪ξ k, x_star - vk1⟫_ℝ - ⟪vk1, zk - zk1⟫_ℝ := by
    rw [hzk_sub, show g (x k) = ω - ξ k by simp [ω], inner_sub_right, inner_sub_left,
      inner_sub_right, inner_neg_right, real_inner_smul_right, real_inner_comm vk1 ω]
    ring
  have hsm := mul_le_mul_of_nonneg_left (smooth_step_sub_le hsmooth hy) hAk.le
  rw [adaGap_apply, adaGap_apply]
  linarith

end InnerProductBounds
end AdaBounds

/-! ### Section 3: Shared Stochastic Gap Definitions and `L²` Regularity Bridges -/

section AdaStochastic

/-- Shifted discrete-time filtration `n ↦ 𝒢 (n + d)`. -/
def adaShiftFiltration {Ω : Type*} {mΩ : MeasurableSpace Ω} (𝒢 : Filtration ℕ mΩ) (d : ℕ) :
    Filtration ℕ mΩ where
  seq n := 𝒢 (n + d)
  mono' _ _ hij := 𝒢.mono (Nat.add_le_add_right hij d)
  le' n := 𝒢.le (n + d)

theorem adaShiftFiltration_def {Ω : Type*} {mΩ : MeasurableSpace Ω} (𝒢 : Filtration ℕ mΩ)
    (d : ℕ) : (adaShiftFiltration 𝒢 d : ℕ → MeasurableSpace Ω) = fun n ↦ 𝒢 (n + d) := rfl

@[simp, grind =]
theorem adaShiftFiltration_apply {Ω : Type*} {mΩ : MeasurableSpace Ω} (𝒢 : Filtration ℕ mΩ)
    (d n : ℕ) : adaShiftFiltration 𝒢 d n = 𝒢 (n + d) := rfl

/-- Samplewise primal–dual gap `G_k(s)` along a stochastic trajectory `(x, y)` with oracle noise
`ε`. -/
def adaStochGap {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (m m0 : ℝ)
    (f : E → ℝ) (g : E → E) (a : ℕ → ℝ) (x_star x0 : E) (x y : ℕ → Ω → E)
    (ε : ℕ → E → Ω → E) (k : ℕ) (s : Ω) : ℝ :=
  adaGap m m0 f g a x_star x0 (fun i ↦ x i s) (fun i ↦ y i s) (fun i ↦ ε i (x i s) s) k

theorem adaStochGap_def {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (m m0 : ℝ)
    (f : E → ℝ) (g : E → E) (a : ℕ → ℝ) (x_star x0 : E) (x y : ℕ → Ω → E)
    (ε : ℕ → E → Ω → E) (k : ℕ) :
    adaStochGap m m0 f g a x_star x0 x y ε k = fun s ↦
      adaGap m m0 f g a x_star x0 (fun i ↦ x i s) (fun i ↦ y i s) (fun i ↦ ε i (x i s) s) k := rfl

@[simp, grind =]
theorem adaStochGap_apply {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (m m0 : ℝ)
    (f : E → ℝ) (g : E → E) (a : ℕ → ℝ) (x_star x0 : E) (x y : ℕ → Ω → E)
    (ε : ℕ → E → Ω → E) (k : ℕ) (s : Ω) :
    adaStochGap m m0 f g a x_star x0 x y ε k s =
      adaGap m m0 f g a x_star x0 (fun i ↦ x i s) (fun i ↦ y i s) (fun i ↦ ε i (x i s) s) k := rfl

section StochasticHelpers
variable {Ω E : Type*} [mΩ : MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Sub-σ-algebra strong measurability and `L²` integrability of `s ↦ g (w s)` for an
`L`-Lipschitz gradient `g` evaluated at `w ∈ L²(μ)` on a finite measure space. -/
theorem memLp_grad_of_memLp {μ : Measure Ω} [IsFiniteMeasure μ] {m_sub : MeasurableSpace Ω}
    (hle : m_sub ≤ mΩ) {L : ℝ} {f : E → ℝ} {g : E → E} (hsmooth : TauCeti.HasLipschitzGrad L f g)
    {w : Ω → E} (hw_meas : StronglyMeasurable[m_sub] w) (hw_mem : MemLp w 2 μ) :
    StronglyMeasurable[m_sub] (fun s ↦ g (w s)) ∧ MemLp (fun s ↦ g (w s)) 2 μ := by
  have hg_meas : StronglyMeasurable[m_sub] (fun s ↦ g (w s)) :=
    hsmooth.continuous_grad.comp_stronglyMeasurable hw_meas
  have hsub_meas : StronglyMeasurable[m_sub] (fun s ↦ g (w s) - g 0) :=
    hg_meas.sub stronglyMeasurable_const
  have hsub_mem : MemLp (fun s ↦ g (w s) - g 0) 2 μ :=
    hw_mem.of_le_mul (c := L) (hsub_meas.mono hle).aestronglyMeasurable
      (Eventually.of_forall fun s ↦ by simpa only [sub_zero] using hsmooth.lipschitz (w s) 0)
  have heq : (fun s ↦ g (w s)) = fun s ↦ (g (w s) - g 0) + g 0 := by ext s; abel
  exact ⟨hg_meas, heq ▸ hsub_mem.add (memLp_const (g 0))⟩

/-- Sub-σ-algebra strong measurability and Bochner integrability of `s ↦ f (w s)` for a convex
`L`-smooth potential `f` evaluated at `w ∈ L²(μ)` on a finite measure space. -/
theorem integrable_obj_of_memLp {μ : Measure Ω} [IsFiniteMeasure μ]
    {m_sub : MeasurableSpace Ω} (hle : m_sub ≤ mΩ) {L : ℝ} {f : E → ℝ} {g : E → E}
    (hf_conv : ConvexOn ℝ Set.univ f) (hsmooth : TauCeti.HasLipschitzGrad L f g) {w : Ω → E}
    (hw_meas : StronglyMeasurable[m_sub] w) (hw_mem : MemLp w 2 μ) :
    StronglyMeasurable[m_sub] (fun s ↦ f (w s)) ∧ Integrable (fun s ↦ f (w s)) μ := by
  have hf_cont : Continuous f :=
    continuous_iff_continuousAt.mpr fun u ↦ (hsmooth.hasFDerivAt u).continuousAt
  have hf_meas : StronglyMeasurable[m_sub] (fun s ↦ f (w s)) :=
    hf_cont.comp_stronglyMeasurable hw_meas
  have hdom : Integrable (fun s ↦ ‖g 0‖ * ‖w s‖ + (L / 2) * ‖w s‖ ^ 2) μ :=
    ((hw_mem.integrable one_le_two).norm.const_mul ‖g 0‖).add
      ((hw_mem.integrable_norm_pow two_ne_zero).const_mul (L / 2))
  have hsub_int : Integrable (fun s ↦ f (w s) - f 0) μ := by
    refine hdom.mono' ((hf_meas.sub stronglyMeasurable_const).mono hle).aestronglyMeasurable
      (Eventually.of_forall fun s ↦ ?_)
    have hlow := hf_conv.add_inner_le_of_hasFDerivAt (hsmooth.hasFDerivAt 0) (w s)
    have hupp := hsmooth.apply_le_add_inner_add_div_norm_sq 0 (w s)
    simp only [sub_zero] at hlow hupp
    have hcs1 : -⟪g 0, w s⟫_ℝ ≤ ‖g 0‖ * ‖w s‖ := by
      rw [← inner_neg_left]; exact (real_inner_le_norm _ _).trans (by rw [norm_neg])
    have hcs2 : ⟪g 0, w s⟫_ℝ ≤ ‖g 0‖ * ‖w s‖ := real_inner_le_norm _ _
    have hnn : 0 ≤ (L / 2) * ‖w s‖ ^ 2 :=
      mul_nonneg (div_nonneg hsmooth.nonneg zero_le_two) (sq_nonneg _)
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith, by linarith⟩
  have heq : (fun s ↦ f (w s)) = fun s ↦ (f (w s) - f 0) + f 0 := by ext s; ring
  exact ⟨hf_meas, heq ▸ hsub_int.add (integrable_const (f 0))⟩

/-- Integrability of the pointwise inner product `s ↦ ⟪u s, v s⟫_ℝ` for `u, v ∈ L²(μ)`. -/
theorem integrable_inner_memLp_two {μ : Measure Ω} {u v : Ω → E} (hu : MemLp u 2 μ)
    (hv : MemLp v 2 μ) : Integrable (fun s ↦ ⟪u s, v s⟫_ℝ) μ :=
  (L2.integrable_inner (𝕜 := ℝ) (hu.toLp u) (hv.toLp v)).congr
    (by filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with s hus hvs using by rw [hus, hvs])

omit mΩ [InnerProductSpace ℝ E] in
private lemma stronglyMeasurable_norm_sq {m_sub : MeasurableSpace Ω} {w : Ω → E}
    (hw : StronglyMeasurable[m_sub] w) : StronglyMeasurable[m_sub] (fun s ↦ ‖w s‖ ^ 2) :=
  (continuous_pow 2).comp_stronglyMeasurable hw.norm

/-- `𝒢 k`-strong measurability and `μ`-integrability of `adaStochGap ... k` from adapted `L²`
bounds on `x 1, ..., x k`, `y k`, and `adaDualPoint ... k` (shared by both ADA and iADA). -/
theorem stronglyMeasurable_and_integrable_adaStochGap {μ : Measure Ω} [IsFiniteMeasure μ]
    {𝒢 : Filtration ℕ mΩ} {m L m0 : ℝ} {f : E → ℝ} {g : E → E} {x_star x0 : E}
    {a : ℕ → ℝ} {x y : ℕ → Ω → E} {ε : ℕ → E → Ω → E} {k : ℕ} (hm : 0 ≤ m)
    (hf : StrongConvexOn Set.univ m f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    (hnoise : IsFilteredZeroMeanNoise μ 𝒢 (fun j ↦ x (j + 1)) (fun j ↦ ε (j + 1)))
    (hMk_pos : 0 < adaModulus m m0 a k)
    (hx : ∀ i ∈ Finset.Icc 1 k, StronglyMeasurable[𝒢 (i - 1)] (x i) ∧ MemLp (x i) 2 μ)
    (hyk_meas : StronglyMeasurable[𝒢 k] (y k)) (hyk_mem : MemLp (y k) 2 μ)
    (hzk_meas : StronglyMeasurable[𝒢 k]
      (fun s ↦ adaDualPoint a g (fun i ↦ x i s) (fun i ↦ ε i (x i s) s) k))
    (hzk_mem : MemLp (fun s ↦ adaDualPoint a g (fun i ↦ x i s) (fun i ↦ ε i (x i s) s) k) 2 μ) :
    StronglyMeasurable[𝒢 k] (adaStochGap m m0 f g a x_star x0 x y ε k) ∧
      Integrable (adaStochGap m m0 f g a x_star x0 x y ε k) μ := by
  have hf_conv : ConvexOn ℝ Set.univ f := strongConvexOn_convexOn hf hm
  have hnoise_at : ∀ j ≥ 1, StronglyMeasurable[𝒢 j] (fun s ↦ ε j (x j s) s) ∧
      MemLp (fun s ↦ ε j (x j s) s) 2 μ := fun j hj ↦ by
    have h := (isFilteredZeroMeanNoise_iff.mp hnoise) (j - 1)
    have hj_eq : j - 1 + 1 = j := by omega
    rw [hj_eq] at h
    exact ⟨h.2.1, h.2.2.1⟩
  obtain ⟨hUk_meas, hUk_int⟩ := integrable_obj_of_memLp (𝒢.le k) hf_conv hsmooth hyk_meas hyk_mem
  let xBar : Ω → E := fun s ↦ adaBarycenter m m0 a x0 (fun i ↦ x i s) k
  have hxBar_meas : StronglyMeasurable[𝒢 k] xBar := by
    simp only [xBar, adaBarycenter_def]
    refine ((Finset.stronglyMeasurable_fun_sum _ fun i hi ↦ ?_).add
      stronglyMeasurable_const).const_smul _
    have hi2 := (Finset.mem_Icc.mp hi).2
    exact ((hx i hi).1.mono (𝒢.mono (by omega))).const_smul _
  have hxBar_mem : MemLp xBar 2 μ := by
    simp only [xBar, adaBarycenter_def]
    exact ((memLp_finsetSum _ fun i hi ↦ (hx i hi).2.const_smul _).add
      (memLp_const _)).const_smul _
  have hconj_eq : (fun s ↦ convexConj (adaReg m m0 a x0 (fun i ↦ x i s) k)
      (adaDualPoint a g (fun i ↦ x i s) (fun i ↦ ε i (x i s) s) k)) = fun s ↦
      ⟪adaDualPoint a g (fun i ↦ x i s) (fun i ↦ ε i (x i s) s) k, xBar s⟫_ℝ +
        (2 * adaModulus m m0 a k)⁻¹ *
          ‖adaDualPoint a g (fun i ↦ x i s) (fun i ↦ ε i (x i s) s) k‖ ^ 2 -
        (∑ i ∈ Finset.Icc 1 k, (a i * m / 2) * ‖xBar s - x i s‖ ^ 2 +
          (m0 / 2) * ‖xBar s - x0‖ ^ 2) := by
    ext s
    rw [convexConj_adaReg x0 (fun i ↦ x i s) hMk_pos, adaQuadConj_apply, adaReg_apply,
      div_eq_inv_mul]
    simp only [adaQuadReg_apply, xBar]
  have hconj_meas : StronglyMeasurable[𝒢 k]
      (fun s ↦ convexConj (adaReg m m0 a x0 (fun i ↦ x i s) k)
        (adaDualPoint a g (fun i ↦ x i s) (fun i ↦ ε i (x i s) s) k)) := by
    rw [hconj_eq]
    refine ((hzk_meas.inner hxBar_meas).add
      ((stronglyMeasurable_norm_sq hzk_meas).const_mul _)).sub ?_
    refine (Finset.stronglyMeasurable_fun_sum _ fun i hi ↦ ?_).add
      ((stronglyMeasurable_norm_sq (hxBar_meas.sub stronglyMeasurable_const)).const_mul _)
    have hi2 := (Finset.mem_Icc.mp hi).2
    exact (stronglyMeasurable_norm_sq
      (hxBar_meas.sub ((hx i hi).1.mono (𝒢.mono (by omega))))).const_mul _
  have hconj_int : Integrable
      (fun s ↦ convexConj (adaReg m m0 a x0 (fun i ↦ x i s) k)
        (adaDualPoint a g (fun i ↦ x i s) (fun i ↦ ε i (x i s) s) k)) μ := by
    rw [hconj_eq]
    refine ((integrable_inner_memLp_two hzk_mem hxBar_mem).add
      ((hzk_mem.integrable_norm_pow two_ne_zero).const_mul _)).sub ?_
    refine (integrable_finsetSum _ fun i hi ↦ ?_).add
      (((hxBar_mem.sub (memLp_const x0)).integrable_norm_pow two_ne_zero).const_mul _)
    exact (((hxBar_mem.sub (hx i hi).2).integrable_norm_pow two_ne_zero).const_mul _)
  have hsum_meas : StronglyMeasurable[𝒢 k] (fun s ↦ ∑ i ∈ Finset.Icc 1 k, a i *
      (f (x i s) - ⟪ε i (x i s) s, x_star⟫_ℝ - ⟪g (x i s), x i s⟫_ℝ)) := by
    refine Finset.stronglyMeasurable_fun_sum _ fun i hi ↦ ?_
    have hi_le : i ≤ k := (Finset.mem_Icc.mp hi).2
    obtain ⟨hxi_meas, hxi_mem⟩ := hx i hi
    obtain ⟨hεi_meas, -⟩ := hnoise_at i (Finset.mem_Icc.mp hi).1
    obtain ⟨hfi_meas, -⟩ := integrable_obj_of_memLp (𝒢.le (i - 1)) hf_conv hsmooth hxi_meas hxi_mem
    obtain ⟨hgi_meas, -⟩ := memLp_grad_of_memLp (𝒢.le (i - 1)) hsmooth hxi_meas hxi_mem
    exact (((hfi_meas.mono (𝒢.mono (by omega))).sub
      ((hεi_meas.mono (𝒢.mono hi_le)).inner stronglyMeasurable_const)).sub
      ((hgi_meas.inner hxi_meas).mono (𝒢.mono (by omega)))).const_mul _
  have hsum_int : Integrable (fun s ↦ ∑ i ∈ Finset.Icc 1 k, a i *
      (f (x i s) - ⟪ε i (x i s) s, x_star⟫_ℝ - ⟪g (x i s), x i s⟫_ℝ)) μ := by
    refine integrable_finsetSum _ fun i hi ↦ ?_
    obtain ⟨hxi_meas, hxi_mem⟩ := hx i hi
    obtain ⟨-, hεi_mem⟩ := hnoise_at i (Finset.mem_Icc.mp hi).1
    obtain ⟨-, hfi_int⟩ := integrable_obj_of_memLp (𝒢.le (i - 1)) hf_conv hsmooth hxi_meas hxi_mem
    obtain ⟨-, hgi_mem⟩ := memLp_grad_of_memLp (𝒢.le (i - 1)) hsmooth hxi_meas hxi_mem
    exact (((hfi_int.sub (integrable_inner_memLp_two hεi_mem (memLp_const x_star))).sub
      (integrable_inner_memLp_two hgi_mem hxi_mem)).const_mul _)
  have hgap_eq : adaStochGap m m0 f g a x_star x0 x y ε k = fun s ↦ f (y k s) -
      (adaWeightSum a k)⁻¹ *
        ((∑ i ∈ Finset.Icc 1 k, a i *
          (f (x i s) - ⟪ε i (x i s) s, x_star⟫_ℝ - ⟪g (x i s), x i s⟫_ℝ)) -
          (m0 / 2) * ‖x_star - x0‖ ^ 2 -
          convexConj (adaReg m m0 a x0 (fun i ↦ x i s) k)
            (adaDualPoint a g (fun i ↦ x i s) (fun i ↦ ε i (x i s) s) k)) := by
    ext s; simp only [adaStochGap_apply, adaGap_apply, adaUpperBound_apply, adaLowerBound_apply]
  rw [hgap_eq]
  exact ⟨hUk_meas.sub (((hsum_meas.sub stronglyMeasurable_const).sub hconj_meas).const_mul _),
    hUk_int.sub (((hsum_int.sub (integrable_const _)).sub hconj_int).const_mul _)⟩

/-- Inductive `L²` iterate propagation and `adaStochGap` measurability/integrability for ADA up to
step `k` (requiring step equations only on `Finset.Icc 2 k` and `Finset.Icc 1 k`). -/
theorem ada_memLp_and_gap_integrable {μ : Measure Ω} [IsFiniteMeasure μ]
    {𝒢 : Filtration ℕ mΩ} {m L m0 : ℝ} {f : E → ℝ} {g : E → E} {x_star x0 : E}
    {a η : ℕ → ℝ} {x y : ℕ → Ω → E} {ε : ℕ → E → Ω → E} {k : ℕ} (hk : 1 ≤ k) (hm : 0 ≤ m)
    (hf : StrongConvexOn Set.univ m f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    (hnoise : IsFilteredZeroMeanNoise μ 𝒢 (fun j ↦ x (j + 1)) (fun j ↦ ε (j + 1)))
    (hx1_mem : MemLp (x 1) 2 μ)
    (hx_step : ∀ j ∈ Finset.Icc 2 k, ∀ s,
      x j s = (adaWeightSum a (j - 1) / adaWeightSum a j) • y (j - 1) s +
        (a j / adaWeightSum a j) • adaConjGrad m m0 a x0 (fun i ↦ x i s) j
          (adaDualPoint a g (fun i ↦ x i s) (fun i ↦ ε i (x i s) s) (j - 1)))
    (hy_step : ∀ j ∈ Finset.Icc 1 k, ∀ s, y j s = x j s - η j • (g (x j s) + ε j (x j s) s))
    (hAk : ∀ j ∈ Finset.Icc 1 k, adaWeightSum a j ≠ 0)
    (hMk : ∀ j ∈ Finset.Icc 1 k, 0 < adaModulus m m0 a j)
    (hD : ∀ j ∈ Finset.Icc 2 k, adaWeightSum a j * adaModulus m m0 a j - (a j) ^ 2 * m ≠ 0) :
    (∀ j ∈ Finset.Icc 1 k, StronglyMeasurable[𝒢 (j - 1)] (x j) ∧ MemLp (x j) 2 μ ∧
      StronglyMeasurable[𝒢 j] (y j) ∧ MemLp (y j) 2 μ ∧
      StronglyMeasurable[𝒢 j]
        (fun s ↦ adaDualPoint a g (fun i ↦ x i s) (fun i ↦ ε i (x i s) s) j) ∧
      MemLp (fun s ↦ adaDualPoint a g (fun i ↦ x i s) (fun i ↦ ε i (x i s) s) j) 2 μ) ∧
    StronglyMeasurable[𝒢 k] (adaStochGap m m0 f g a x_star x0 x y ε k) ∧
    Integrable (adaStochGap m m0 f g a x_star x0 x y ε k) μ := by
  have hnoise_at : ∀ j ≥ 1, StronglyMeasurable[𝒢 (j - 1)] (x j) ∧
      StronglyMeasurable[𝒢 j] (fun s ↦ ε j (x j s) s) ∧
      MemLp (fun s ↦ ε j (x j s) s) 2 μ := fun j hj ↦ by
    have h := (isFilteredZeroMeanNoise_iff.mp hnoise) (j - 1)
    have hj_eq : j - 1 + 1 = j := by omega
    rw [hj_eq] at h
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  have hiter : ∀ n ≤ k, ∀ j ∈ Finset.Icc 1 n,
      StronglyMeasurable[𝒢 (j - 1)] (x j) ∧ MemLp (x j) 2 μ ∧
      StronglyMeasurable[𝒢 j] (y j) ∧ MemLp (y j) 2 μ ∧
      StronglyMeasurable[𝒢 j]
        (fun s ↦ adaDualPoint a g (fun i ↦ x i s) (fun i ↦ ε i (x i s) s) j) ∧
      MemLp (fun s ↦ adaDualPoint a g (fun i ↦ x i s) (fun i ↦ ε i (x i s) s) j) 2 μ := by
    intro n hn
    induction n with
    | zero =>
      intro j hj
      have := (Finset.mem_Icc.mp hj).1; have := (Finset.mem_Icc.mp hj).2; omega
    | succ n ih =>
      intro j hj
      rcases lt_or_eq_of_le (Finset.mem_Icc.mp hj).2 with hlt | rfl
      · exact ih (by omega) j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, by omega⟩)
      · obtain ⟨hx_meas, hε_meas, hε_mem⟩ := hnoise_at (n + 1) (by omega)
        have hx_mem : MemLp (x (n + 1)) 2 μ := by
          rcases eq_or_lt_of_le (Nat.le_add_left 1 n) with h1 | h2
          · exact h1 ▸ hx1_mem
          · have hprev := ih (by omega)
            have hj2k : n + 1 ∈ Finset.Icc 2 k := Finset.mem_Icc.mpr ⟨by omega, hn⟩
            have hexp : ∀ s, x (n + 1) s = adaExplicitStep m m0 a x0 (fun i ↦ x i s)
                (fun i ↦ y i s)
                (fun i ↦ adaDualPoint a g (fun l ↦ x l s) (fun l ↦ ε l (x l s) s) i) (n + 1) :=
              fun s ↦ (ada_implicit_step_iff (x0 := x0) (x := fun i ↦ x i s) (y := fun i ↦ y i s)
                (z := fun i ↦ adaDualPoint a g (fun l ↦ x l s) (fun l ↦ ε l (x l s) s) i)
                (by omega) (hAk (n + 1) (Finset.mem_Icc.mpr ⟨by omega, hn⟩))
                (hMk (n + 1) (Finset.mem_Icc.mpr ⟨by omega, hn⟩)).ne'
                (hD (n + 1) hj2k)).mp (hx_step (n + 1) hj2k s)
            have hsum_mem : MemLp (fun s ↦ ∑ i ∈ Finset.Icc 1 n, (a i * m) • x i s) 2 μ :=
              memLp_finsetSum _ fun i hi ↦ (hprev i hi).2.1.const_smul _
            obtain ⟨-, -, -, hy_n_mem, -, hz_n_mem⟩ :=
              hprev n (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
            have hrhs_mem : MemLp (fun s ↦ adaExplicitStep m m0 a x0 (fun i ↦ x i s)
                (fun i ↦ y i s)
                (fun i ↦ adaDualPoint a g (fun l ↦ x l s) (fun l ↦ ε l (x l s) s) i) (n + 1))
                2 μ := by
              simp only [adaExplicitStep_def, show n + 1 - 1 = n by omega]
              exact ((hy_n_mem.const_smul _).add
                (((hz_n_mem.add hsum_mem).add (memLp_const _)).const_smul _)).const_smul _
            exact (funext hexp) ▸ hrhs_mem
        obtain ⟨hg_meas, hg_mem⟩ :=
          memLp_grad_of_memLp (𝒢.le n) hsmooth hx_meas hx_mem
        have hω_meas : StronglyMeasurable[𝒢 (n + 1)]
            (fun s ↦ g (x (n + 1) s) + ε (n + 1) (x (n + 1) s) s) :=
          (hg_meas.mono (𝒢.mono (Nat.le_succ n))).add hε_meas
        have hω_mem : MemLp (fun s ↦ g (x (n + 1) s) + ε (n + 1) (x (n + 1) s) s) 2 μ :=
          hg_mem.add hε_mem
        have hy_eq : y (n + 1) = fun s ↦
            x (n + 1) s - η (n + 1) • (g (x (n + 1) s) + ε (n + 1) (x (n + 1) s) s) :=
          funext (hy_step (n + 1) (Finset.mem_Icc.mpr ⟨by omega, hn⟩))
        have hy_meas : StronglyMeasurable[𝒢 (n + 1)] (y (n + 1)) :=
          hy_eq ▸ (hx_meas.mono (𝒢.mono (Nat.le_succ n))).sub (hω_meas.const_smul _)
        have hy_mem : MemLp (y (n + 1)) 2 μ := hy_eq ▸ hx_mem.sub (hω_mem.const_smul _)
        have hz_eq : (fun s ↦ adaDualPoint a g (fun i ↦ x i s) (fun i ↦ ε i (x i s) s) (n + 1)) =
            fun s ↦ adaDualPoint a g (fun i ↦ x i s) (fun i ↦ ε i (x i s) s) n -
              a (n + 1) • (g (x (n + 1) s) + ε (n + 1) (x (n + 1) s) s) :=
          funext fun s ↦ adaDualPoint_eq_sub_of_one_le a g _ _ (by omega)
        rcases eq_or_lt_of_le (Nat.le_add_left 1 n) with h1 | h2
        · have hn0 : n = 0 := by omega
          subst hn0
          simp only [adaDualPoint_zero, zero_sub] at hz_eq
          exact ⟨hx_meas, hx_mem, hy_meas, hy_mem, hz_eq ▸ (hω_meas.const_smul _).neg,
            hz_eq ▸ (hω_mem.const_smul _).neg⟩
        · obtain ⟨-, -, -, -, hz_n_meas, hz_n_mem⟩ :=
            ih (by omega) n (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
          exact ⟨hx_meas, hx_mem, hy_meas, hy_mem,
            hz_eq ▸ (hz_n_meas.mono (𝒢.mono (Nat.le_succ n))).sub (hω_meas.const_smul _),
            hz_eq ▸ hz_n_mem.sub (hω_mem.const_smul _)⟩
  have hall := hiter k le_rfl
  obtain ⟨-, -, hyk_meas, hyk_mem, hzk_meas, hzk_mem⟩ :=
    hall k (Finset.mem_Icc.mpr ⟨hk, le_rfl⟩)
  exact ⟨hall, stronglyMeasurable_and_integrable_adaStochGap hm hf hsmooth hnoise
    (hMk k (Finset.mem_Icc.mpr ⟨hk, le_rfl⟩)) (fun i hi ↦ ⟨(hall i hi).1, (hall i hi).2.1⟩)
    hyk_meas hyk_mem hzk_meas hzk_mem⟩

end StochasticHelpers
end AdaStochastic

/-! ### Section 4: Proposition 4.1 (Online Equivalence of Past-Conjugate DAM+) -/

section PropAdamOther

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- **Proposition 4.1 (`\label{prop:ADAM-other}`, eqs. (4.5)–(4.6))**:
With `m_k = A_k * m` (`m_0 = A_0 = 0`, `m ≠ 0`, `∀ k ≥ 1, A_k ≠ 0`) and initial conditions
`z 1 = 0`, `z' 1 = 0`, the past-conjugate dual-averaging scheme (4.5)
- `x k = (A_{k-1} / A_k) • y k + (a_k / A_k) • ∇φ_{k-1}^*(z k)`,
- `z (k + 1) = z k - a_k • G k (x k)`,
- `y (k + 1) = x k - η_k • G k (x k)`,

and the online momentum-style scheme (4.6)
- `x' k = (A_{k-1} / A_k) • y' k + (a_k / A_k) • z' k`,
- `z' (k + 1) = ((m * a_k) / m_k) • x' k + (m_{k-1} / m_k) • z' k - (a_k / m_k) • G k (x' k)`,
- `y' (k + 1) = x' k - η_k • G k (x' k)`,

generate identical trajectories: `x j = x' j` for all `j ≥ 1`, and `y j = y' j` and
`adaConjGrad m 0 a 0 x (j - 1) (z j) = z' j` for all `j ≥ 2`. -/
theorem prop_adam_other_equiv {m : ℝ} {a η : ℕ → ℝ} {G : ℕ → E → E}
    {x y z x' y' z' : ℕ → E}
    (hm : m ≠ 0) (hA : ∀ k ≥ 1, adaWeightSum a k ≠ 0)
    (hz1 : z 1 = 0) (hz'1 : z' 1 = 0)
    (hx : ∀ k ≥ 1, x k = (adaWeightSum a (k - 1) / adaWeightSum a k) • y k +
      (a k / adaWeightSum a k) • adaConjGrad m 0 a 0 x (k - 1) (z k))
    (hz : ∀ k ≥ 1, z (k + 1) = z k - a k • G k (x k))
    (hy : ∀ k ≥ 1, y (k + 1) = x k - η k • G k (x k))
    (hx' : ∀ k ≥ 1, x' k = (adaWeightSum a (k - 1) / adaWeightSum a k) • y' k +
      (a k / adaWeightSum a k) • z' k)
    (hz' : ∀ k ≥ 1, z' (k + 1) =
      ((m * a k) / adaModulus m 0 a k) • x' k +
        (adaModulus m 0 a (k - 1) / adaModulus m 0 a k) • z' k -
        (a k / adaModulus m 0 a k) • G k (x' k))
    (hy' : ∀ k ≥ 1, y' (k + 1) = x' k - η k • G k (x' k)) :
    (∀ j ≥ 1, x j = x' j) ∧
      (∀ j ≥ 2, y j = y' j ∧ adaConjGrad m 0 a 0 x (j - 1) (z j) = z' j) := by
  have hM : ∀ k ≥ 1, adaModulus m 0 a k ≠ 0 := fun k hk ↦ by
    rw [adaModulus_apply, add_zero]
    exact mul_ne_zero (hA k hk) hm
  have hz_sum : ∀ k ≥ 1, z (k + 1) = -∑ i ∈ Finset.Icc 1 k, a i • G i (x i) := by
    intro k hk
    induction k with
    | zero => omega
    | succ n ih =>
      rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn
      · rw [hz 1 le_rfl, hz1, zero_sub, Finset.Icc_self, Finset.sum_singleton]
      · rw [hz (n + 1) (by omega), ih (by omega), Finset.sum_Icc_succ_top (by omega)]
        abel
  have hmain : ∀ k ≥ 1,
      (∀ i ∈ Finset.Icc 1 k, x i = x' i) ∧
      y (k + 1) = y' (k + 1) ∧
      adaConjGrad m 0 a 0 x k (z (k + 1)) = z' (k + 1) := by
    intro k hk
    induction k with
    | zero => omega
    | succ n ih =>
      rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn
      · have hx1 : x 1 = x' 1 := by
          simp [hx 1 le_rfl, hx' 1 le_rfl, hz1, hz'1, adaConjGrad_apply]
        have hy2 : y 2 = y' 2 := by rw [hy 1 le_rfl, hy' 1 le_rfl, hx1]
        have hz2 : adaConjGrad m 0 a 0 x 1 (z 2) = z' 2 := by
          rw [hz 1 le_rfl, hz1, zero_sub, hz' 1 le_rfl, Nat.sub_self, adaConjGrad_apply,
            Finset.Icc_self, Finset.sum_singleton, hx1]
          simp only [adaModulus_apply, adaWeightSum_zero, zero_mul, add_zero, zero_smul,
            div_eq_inv_mul, smul_add, smul_smul, smul_neg]
          rw [mul_comm m (a 1)]
          module
        refine ⟨fun i hi ↦ ?_, hy2, hz2⟩
        have hi1 : i = 1 := le_antisymm (Finset.mem_Icc.mp hi).2 (Finset.mem_Icc.mp hi).1
        exact hi1 ▸ hx1
      · obtain ⟨hxi, hyn, hzn⟩ := ih (by omega)
        have hxn1 : x (n + 1) = x' (n + 1) := by
          rw [hx (n + 1) (by omega), hx' (n + 1) (by omega), Nat.add_sub_cancel, hyn, hzn]
        have hxall : ∀ i ∈ Finset.Icc 1 (n + 1), x i = x' i := fun i hi ↦ by
          rcases eq_or_lt_of_le (Finset.mem_Icc.mp hi).2 with rfl | hlt
          · exact hxn1
          · exact hxi i (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1, by omega⟩)
        have hyn2 : y (n + 2) = y' (n + 2) := by
          rw [hy (n + 1) (by omega), hy' (n + 1) (by omega), hxn1]
        have hzn2 : adaConjGrad m 0 a 0 x (n + 1) (z (n + 2)) = z' (n + 2) := by
          rw [hz' (n + 1) (by omega), Nat.add_sub_cancel, ← hzn, ← hxn1]
          have hMn : adaModulus m 0 a n ≠ 0 := hM n (by omega)
          rw [adaConjGrad_apply, adaConjGrad_apply, ← adaModulus_apply, ← adaModulus_apply,
            hz (n + 1) (by omega), Finset.sum_Icc_succ_top (by omega)]
          simp only [zero_smul, add_zero, smul_add, smul_sub, smul_smul, div_eq_inv_mul]
          have hcancel :
              (adaModulus m 0 a (n + 1))⁻¹ * adaModulus m 0 a n * (adaModulus m 0 a n)⁻¹ =
                (adaModulus m 0 a (n + 1))⁻¹ := by
            rw [mul_assoc, mul_inv_cancel₀ hMn, mul_one]
          rw [hcancel, mul_comm m (a (n + 1))]
          module
        exact ⟨hxall, hyn2, hzn2⟩
  refine ⟨fun j hj ↦ (hmain j hj).1 j (Finset.mem_Icc.mpr ⟨hj, le_rfl⟩), fun j hj ↦ ?_⟩
  have hprev := hmain (j - 1) (by omega)
  have hj_eq : j - 1 + 1 = j := by omega
  rw [hj_eq] at hprev
  exact ⟨hprev.2.1, hprev.2.2⟩

end PropAdamOther

end Papers.arxiv_2006_06782

end
