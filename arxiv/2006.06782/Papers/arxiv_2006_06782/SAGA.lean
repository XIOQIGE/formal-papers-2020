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

public import Papers.arxiv_2006_06782.GeneralGrowthCondition

import PaperLib.Optimization.SecondOrder.SecondOrderStationarity
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.ConditionalExpectation

/-!
# Mini-Batch SAGA Variance-Reduced Gradient Estimators

Formalization of Proposition `\label{prop:SAGA}` (`lines 1652–1690`) in Appendix
`\label{appendix:variance-reduction}` of Chen–Na–Kolar: mini-batch SAGA under both independent
with-replacement sampling (`Fin b → Fin n`) and uniform without-replacement subset sampling
(`{S : Finset (Fin n) // S.card = b}`), together with discrete-selection conditional expectation
bridges and a counterexample showing that with-replacement sampling has exact table refresh rate
$r = 1 - (1 - 1 / n)^b$ rather than $b / n$ for $b \ge 2$.

## Main declarations

- **Discrete-selection regularity bridges**:
  `stronglyMeasurable_and_memLp_fintype_select`, `condExp_and_integral_fintype_indep`,
  `comp_grad_sub_memLp`, `saga_errU_reg_of_finset`.
- **Mini-batch SAGA (with & without replacement)**: `sagaGrad`, `sagaTableUpdate`,
  `sagaGrad_avg_eq`, `sagaGrad_variance_le`, `sagaTableUpdate_avg_eq`,
  `saga_withReplacement_rate_bounds`, `saga_exists_counterexample_with_replacement_rate`,
  `saga_satisfiesGGC`, `sagaSetGrad`, `sagaSetTableUpdate`, `sagaSetGrad_avg_eq`,
  `sagaSetGrad_variance_le`, `sagaSetTableUpdate_avg_eq`, `sagaSet_satisfiesGGC`.

## Source correspondence

Read against `main.tex`,
Section `\label{appendix:variance-reduction}`:
- `\label{prop:SAGA}`, `\eqref{eq:SAGA}` (`lines 1652–1690`): `sagaGrad`, `sagaTableUpdate`,
  `sagaGrad_avg_eq`, `sagaGrad_variance_le`, `sagaTableUpdate_avg_eq`,
  `saga_withReplacement_rate_bounds`, `saga_exists_counterexample_with_replacement_rate`,
  `saga_satisfiesGGC`, `sagaSetGrad`, `sagaSetTableUpdate`, `sagaSetGrad_avg_eq`,
  `sagaSetGrad_variance_le`, `sagaSetTableUpdate_avg_eq`, `sagaSet_satisfiesGGC`.

## Formalization notes

1. **`main.tex` lines 1662, 1685–1690 (`\label{prop:SAGA}`)**: defines $S_k$ by independent
   with-replacement draws on line 1655, under which $\mathbb{P}(i \in S_k) = 1 - (1 - 1 / n)^b
   < b / n$ for $b \ge 2, n \ge 2$ (`saga_exists_counterexample_with_replacement_rate`). Repaired
   for with-replacement sampling in `saga_satisfiesGGC` ($r = 1 - (1 - 1 / n)^b$,
   $c_2 = 2 r / b$), and simultaneously proved with the exact printed constants
   $(2 / b, 2 / n, b / n)$ for uniform $b$-subsets without replacement in `sagaSet_satisfiesGGC`.
-/
@[expose] public section
noncomputable section
open ContinuousLinearMap Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace NNReal Topology
namespace Papers.arxiv_2006_06782

/-! ### Section 1: Conditional Expectation & Component Regularity Helpers -/

section IndepFintypeHelpers

/-- Strong measurability and `L^2` integrability of a random finite-type selection
`s ↦ U (ξ s) s`. -/
theorem stronglyMeasurable_and_memLp_fintype_select {Ω α F : Type*}
    {m m' : MeasurableSpace Ω} [m0 : MeasurableSpace Ω] {μ : Measure Ω}
    [mα : MeasurableSpace α] [DiscreteMeasurableSpace α] [Finite α]
    [NormedAddCommGroup F] (hm' : m ≤ m') (hm0 : m' ≤ m0)
    {ξ : Ω → α} (hξ : Measurable[m'] ξ) {U : α → Ω → F}
    (hU_meas : ∀ a, StronglyMeasurable[m] (U a)) (hU_mem : ∀ a, MemLp (U a) 2 μ) :
    StronglyMeasurable[m'] (fun s ↦ U (ξ s) s) ∧ MemLp (fun s ↦ U (ξ s) s) 2 μ := by
  classical
  have : Fintype α := Fintype.ofFinite α
  have hξ0 : Measurable ξ := hξ.mono hm0 le_rfl
  have heq : (fun s ↦ U (ξ s) s) = fun s ↦ ∑ a : α, (ξ ⁻¹' {a}).indicator (U a) s := by
    ext s; simp [Set.indicator_apply]
  rw [heq]
  refine ⟨Finset.stronglyMeasurable_fun_sum Finset.univ fun a _ ↦
      ((hU_meas a).mono hm').indicator (hξ (MeasurableSet.singleton a)),
    memLp_finsetSum Finset.univ fun a _ ↦
      (hU_mem a).indicator (hξ0 (MeasurableSet.singleton a)).nullMeasurableSet⟩

/-- Conditional expectation and Bochner integral of `s ↦ U (ξ s) s` when `ξ` is independent of
`m`. -/
theorem condExp_and_integral_fintype_indep {Ω α F : Type*}
    {m : MeasurableSpace Ω} [m0 : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Fintype α] [mα : MeasurableSpace α] [DiscreteMeasurableSpace α]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (hm : m ≤ m0) {ξ : Ω → α} (hξ : Measurable ξ)
    (hindep : Indep m (MeasurableSpace.comap ξ mα) μ)
    {U : α → Ω → F} (hU_meas : ∀ a, StronglyMeasurable[m] (U a))
    (hU_int : ∀ a, Integrable (U a) μ) :
    Integrable (fun s ↦ U (ξ s) s) μ ∧
      (μ[fun s ↦ U (ξ s) s | m] =ᵐ[μ] fun s ↦ ∑ a : α, μ.real (ξ ⁻¹' {a}) • U a s) ∧
      ∫ s, U (ξ s) s ∂μ = ∑ a : α, μ.real (ξ ⁻¹' {a}) • ∫ s, U a s ∂μ := by
  classical
  let ind : α → Ω → ℝ := fun a ↦ (ξ ⁻¹' {a}).indicator (fun _ ↦ (1 : ℝ))
  have hsmul_eq : ∀ a : α, ind a • U a = (ξ ⁻¹' {a}).indicator (U a) := fun a ↦ by
    ext s; by_cases hs : ξ s = a <;> simp [ind, hs]
  have heq : (fun s ↦ U (ξ s) s) = ∑ a : α, ind a • U a := by
    ext s; simp only [Finset.sum_apply, hsmul_eq]; simp [Set.indicator_apply]
  have hterm_int : ∀ a : α, Integrable (ind a • U a) μ := fun a ↦
    (hsmul_eq a).symm ▸ (hU_int a).indicator (hξ (MeasurableSet.singleton a))
  have hint_all : Integrable (fun s ↦ U (ξ s) s) μ :=
    heq ▸ integrable_finsetSum' Finset.univ fun a _ ↦ hterm_int a
  have hterm_ce : ∀ a : α,
      μ[ind a • U a | m] =ᵐ[μ] fun s ↦ μ.real (ξ ⁻¹' {a}) • U a s := fun a ↦ by
    have hsa_comap : MeasurableSet[MeasurableSpace.comap ξ mα] (ξ ⁻¹' {a}) :=
      ⟨{a}, MeasurableSet.singleton a, rfl⟩
    have hsa0 : MeasurableSet (ξ ⁻¹' {a}) := hξ (MeasurableSet.singleton a)
    have hind_sm : StronglyMeasurable[MeasurableSpace.comap ξ mα] (ind a) :=
      (stronglyMeasurable_const : StronglyMeasurable[MeasurableSpace.comap ξ mα]
        (fun _ ↦ (1 : ℝ))).indicator hsa_comap
    have hind_int : Integrable (ind a) μ := (integrable_const (1 : ℝ)).indicator hsa0
    have hind_ce : μ[ind a | m] =ᵐ[μ] fun _ ↦ μ.real (ξ ⁻¹' {a}) := by
      filter_upwards [condExp_indep_eq hξ.comap_le hm hind_sm hindep.symm] with s hs
      rw [hs]; simp [ind, integral_indicator hsa0, measureReal_def]
    filter_upwards [condExp_smul_of_aestronglyMeasurable_right hind_int (hterm_int a)
      (hU_meas a).aestronglyMeasurable, hind_ce] with s h1 h2
    exact h1.trans (by change μ[ind a | m] s • U a s = _; rw [h2])
  have hce_sum : μ[fun s ↦ U (ξ s) s | m] =ᵐ[μ]
      fun s ↦ ∑ a : α, μ.real (ξ ⁻¹' {a}) • U a s := by
    rw [heq]
    refine (condExp_finsetSum (fun a _ ↦ hterm_int a) m).trans ?_
    have hae : ∀ᵐ s ∂μ, ∀ a ∈ (Finset.univ : Finset α),
        μ[ind a • U a | m] s = μ.real (ξ ⁻¹' {a}) • U a s :=
      ae_ball_iff (Finset.countable_toSet Finset.univ) |>.2 fun a _ ↦ hterm_ce a
    filter_upwards [hae] with s hs
    simp only [Finset.sum_apply]
    exact Finset.sum_congr rfl fun a ha ↦ hs a ha
  have hint_eq : ∫ s, U (ξ s) s ∂μ = ∑ a : α, μ.real (ξ ⁻¹' {a}) • ∫ s, U a s ∂μ := by
    rw [← integral_condExp hm, integral_congr_ae hce_sum,
      integral_finsetSum Finset.univ (f := fun a s ↦ μ.real (ξ ⁻¹' {a}) • U a s)
        fun a _ ↦ (hU_int a).smul (μ.real (ξ ⁻¹' {a}))]
    exact Finset.sum_congr rfl fun a _ ↦ integral_smul (μ.real (ξ ⁻¹' {a})) (U a)
  exact ⟨hint_all, hce_sum, hint_eq⟩

/-- Strong measurability and `L^2` bound for `s ↦ g_comp i (w s) - g_comp i x_star` under
`L_i`-smoothness. -/
theorem comp_grad_sub_memLp {Ω E : Type*} {m : MeasurableSpace Ω} [m0 : MeasurableSpace Ω]
    {μ : Measure Ω} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    (hm0 : m ≤ m0) {L_i : Fin n → ℝ} {f_comp : Fin n → E → ℝ} {g_comp : Fin n → E → E}
    {x_star : E} (hsmooth : ∀ i, TauCeti.HasLipschitzGrad (L_i i) (f_comp i) (g_comp i))
    {w : Ω → E} (hw_m : StronglyMeasurable[m] w) (hw_lp : MemLp (fun s ↦ w s - x_star) 2 μ)
    (i : Fin n) :
    StronglyMeasurable[m] (fun s ↦ g_comp i (w s) - g_comp i x_star) ∧
      MemLp (fun s ↦ g_comp i (w s) - g_comp i x_star) 2 μ := by
  have hgm : StronglyMeasurable[m] (fun s ↦ g_comp i (w s) - g_comp i x_star) :=
    ((hsmooth i).continuous_grad.comp_stronglyMeasurable hw_m).sub stronglyMeasurable_const
  exact ⟨hgm, hw_lp.of_le_mul (c := L_i i) (hgm.mono hm0).aestronglyMeasurable
    (Eventually.of_forall fun s ↦ (hsmooth i).lipschitz (w s) x_star)⟩

/-- Strong measurability and `L^2` regularity for centered mini-batch finite-sum
variance-reduction errors. -/
theorem saga_errU_reg_of_finset {Ω E : Type*} {m : MeasurableSpace Ω} [m0 : MeasurableSpace Ω]
    {μ : Measure Ω} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    (hm0 : m ≤ m0) {L_i : Fin n → ℝ} {f_comp : Fin n → E → ℝ} {g_comp : Fin n → E → E}
    {x_star : E} (hsmooth : ∀ i, TauCeti.HasLipschitzGrad (L_i i) (f_comp i) (g_comp i))
    {ζ : Ω → E} (hζ_meas : StronglyMeasurable[m] ζ) (hζ_mem : MemLp (fun s ↦ ζ s - x_star) 2 μ)
    {ϕ : Ω → Fin n → E}
    (hϕ_reg : ∀ i, StronglyMeasurable[m] (fun s ↦ ϕ s i) ∧ MemLp (fun s ↦ ϕ s i - x_star) 2 μ)
    {ι : Type*} (S : Finset ι) (idx : ι → Fin n) (cB cN : ℝ) :
    StronglyMeasurable[m] (fun s ↦
      cB • (∑ j ∈ S, ((g_comp (idx j) (ζ s) - g_comp (idx j) x_star) -
        (g_comp (idx j) (ϕ s (idx j)) - g_comp (idx j) x_star))) -
      cN • ∑ i : Fin n, ((g_comp i (ζ s) - g_comp i x_star) -
        (g_comp i (ϕ s i) - g_comp i x_star))) ∧
    MemLp (fun s ↦
      cB • (∑ j ∈ S, ((g_comp (idx j) (ζ s) - g_comp (idx j) x_star) -
        (g_comp (idx j) (ϕ s (idx j)) - g_comp (idx j) x_star))) -
      cN • ∑ i : Fin n, ((g_comp i (ζ s) - g_comp i x_star) -
        (g_comp i (ϕ s i) - g_comp i x_star))) 2 μ := by
  have h1m : StronglyMeasurable[m] (fun s ↦ ∑ j ∈ S,
      ((g_comp (idx j) (ζ s) - g_comp (idx j) x_star) -
        (g_comp (idx j) (ϕ s (idx j)) - g_comp (idx j) x_star))) :=
    Finset.stronglyMeasurable_fun_sum S fun j _ ↦
      (comp_grad_sub_memLp hm0 hsmooth hζ_meas hζ_mem (idx j)).1.sub
        (comp_grad_sub_memLp hm0 hsmooth (hϕ_reg (idx j)).1 (hϕ_reg (idx j)).2 (idx j)).1
  have h2m : StronglyMeasurable[m] (fun s ↦ ∑ i : Fin n,
      ((g_comp i (ζ s) - g_comp i x_star) - (g_comp i (ϕ s i) - g_comp i x_star))) :=
    Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦
      (comp_grad_sub_memLp hm0 hsmooth hζ_meas hζ_mem i).1.sub
        (comp_grad_sub_memLp hm0 hsmooth (hϕ_reg i).1 (hϕ_reg i).2 i).1
  have h1lp : MemLp (fun s ↦ ∑ j ∈ S,
      ((g_comp (idx j) (ζ s) - g_comp (idx j) x_star) -
        (g_comp (idx j) (ϕ s (idx j)) - g_comp (idx j) x_star))) 2 μ :=
    memLp_finsetSum S fun j _ ↦
      (comp_grad_sub_memLp hm0 hsmooth hζ_meas hζ_mem (idx j)).2.sub
        (comp_grad_sub_memLp hm0 hsmooth (hϕ_reg (idx j)).1 (hϕ_reg (idx j)).2 (idx j)).2
  have h2lp : MemLp (fun s ↦ ∑ i : Fin n,
      ((g_comp i (ζ s) - g_comp i x_star) - (g_comp i (ϕ s i) - g_comp i x_star))) 2 μ :=
    memLp_finsetSum Finset.univ fun i _ ↦
      (comp_grad_sub_memLp hm0 hsmooth hζ_meas hζ_mem i).2.sub
        (comp_grad_sub_memLp hm0 hsmooth (hϕ_reg i).1 (hϕ_reg i).2 i).2
  exact ⟨(h1m.const_smul _).sub (h2m.const_smul _), (h1lp.const_smul _).sub (h2lp.const_smul _)⟩

end IndepFintypeHelpers

/-! ### Section 2: Mini-Batch SAGA (With and Without Replacement) -/

section SAGA

/-- Mini-batch SAGA stochastic gradient estimator (`\eqref{eq:SAGA}`) for a batch
`batch : Fin b → Fin n` and stored iterate table `table : Fin n → E`. -/
def sagaGrad {E : Type*} [AddCommGroup E] [Module ℝ E] {n b : ℕ}
    (g_comp : Fin n → E → E) (table : Fin n → E) (batch : Fin b → Fin n) (y : E) : E :=
  (1 / (b : ℝ)) • (∑ j : Fin b, (g_comp (batch j) y - g_comp (batch j) (table (batch j)))) +
    (1 / (n : ℝ)) • ∑ i : Fin n, g_comp i (table i)

theorem sagaGrad_def {E : Type*} [AddCommGroup E] [Module ℝ E] {n b : ℕ}
    (g_comp : Fin n → E → E) (table : Fin n → E) (batch : Fin b → Fin n) (y : E) :
    sagaGrad g_comp table batch y =
      (1 / (b : ℝ)) • (∑ j : Fin b, (g_comp (batch j) y - g_comp (batch j) (table (batch j)))) +
        (1 / (n : ℝ)) • ∑ i : Fin n, g_comp i (table i) := rfl

@[simp, grind =] theorem sagaGrad_apply {E : Type*} [AddCommGroup E] [Module ℝ E] {n b : ℕ}
    (g_comp : Fin n → E → E) (table : Fin n → E) (batch : Fin b → Fin n) (y : E) :
    sagaGrad g_comp table batch y =
      (1 / (b : ℝ)) • (∑ j : Fin b, (g_comp (batch j) y - g_comp (batch j) (table (batch j)))) +
        (1 / (n : ℝ)) • ∑ i : Fin n, g_comp i (table i) := rfl

/-- Mini-batch SAGA table update: entry `i` is updated to `y` if `i` appears in `batch`. -/
def sagaTableUpdate {E : Type*} {n b : ℕ} (table : Fin n → E) (batch : Fin b → Fin n)
    (y : E) (i : Fin n) : E :=
  if ∃ j : Fin b, batch j = i then y else table i

theorem sagaTableUpdate_def {E : Type*} {n b : ℕ} (table : Fin n → E) (batch : Fin b → Fin n)
    (y : E) (i : Fin n) :
    sagaTableUpdate table batch y i = if ∃ j : Fin b, batch j = i then y else table i := rfl

@[simp, grind =] theorem sagaTableUpdate_apply {E : Type*} {n b : ℕ}
    (table : Fin n → E) (batch : Fin b → Fin n) (y : E) (i : Fin n) :
    sagaTableUpdate table batch y i = if ∃ j : Fin b, batch j = i then y else table i := rfl

private lemma sum_batch_zero_mean {E : Type*} [AddCommGroup E] {n : ℕ} (v : Fin n → E)
    (hv : ∑ i : Fin n, v i = 0) :
    ∀ b : ℕ, ∑ batch : Fin b → Fin n, ∑ j : Fin b, v (batch j) = 0
  | 0 => by simp
  | b + 1 => by
      let e : (Fin (b + 1) → Fin n) ≃ Fin n × (Fin b → Fin n) :=
        (Fin.consEquiv fun _ ↦ Fin n).symm
      rw [Fintype.sum_equiv e _ (fun p ↦ v p.1 + ∑ j : Fin b, v (p.2 j))
        (fun f ↦ by simp [e, Fin.sum_univ_succ, Fin.tail]), Fintype.sum_prod_type]
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, sum_batch_zero_mean v hv b, add_zero]
      rw [← Finset.smul_sum, hv, smul_zero]

private lemma sum_batch_norm_sq_zero_mean {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} (v : Fin n → E) (hv : ∑ i : Fin n, v i = 0) :
    ∀ b : ℕ, ∑ batch : Fin (b + 1) → Fin n, ‖∑ j : Fin (b + 1), v (batch j)‖ ^ 2 =
      ((b + 1 : ℕ) : ℝ) * (n : ℝ) ^ b * ∑ i : Fin n, ‖v i‖ ^ 2
  | 0 => by
      let e : (Fin 1 → Fin n) ≃ Fin n :=
        { toFun := fun f ↦ f 0, invFun := fun i _ ↦ i,
          left_inv := fun f ↦ funext fun j ↦ by fin_cases j; rfl, right_inv := fun _ ↦ rfl }
      rw [Fintype.sum_equiv e _ (fun i ↦ ‖v i‖ ^ 2) (fun f ↦ by simp [e])]; simp
  | b + 1 => by
      have ih := sum_batch_norm_sq_zero_mean v hv b
      let e : (Fin (b + 2) → Fin n) ≃ Fin n × (Fin (b + 1) → Fin n) :=
        (Fin.consEquiv fun _ ↦ Fin n).symm
      rw [Fintype.sum_equiv e _ (fun p ↦ ‖v p.1 + ∑ j : Fin (b + 1), v (p.2 j)‖ ^ 2)
        (fun f ↦ by simp [e, Fin.sum_univ_succ, Fin.tail]), Fintype.sum_prod_type]
      simp_rw [norm_add_sq_real]
      have h1 : ∑ i : Fin n, ∑ _q : Fin (b + 1) → Fin n, ‖v i‖ ^ 2 =
          (n : ℝ) ^ (b + 1) * ∑ i : Fin n, ‖v i‖ ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_pow, ← Finset.mul_sum]
      have h2 : ∑ i : Fin n, ∑ q : Fin (b + 1) → Fin n,
          2 * ⟪v i, ∑ j : Fin (b + 1), v (q j)⟫_ℝ = 0 := by
        rw [Finset.sum_comm]
        exact Finset.sum_eq_zero fun q _ ↦ by
          rw [← Finset.mul_sum, ← sum_inner, hv, inner_zero_left, mul_zero]
      have h3 : ∑ _i : Fin n, ∑ q : Fin (b + 1) → Fin n, ‖∑ j : Fin (b + 1), v (q j)‖ ^ 2 =
          (n : ℝ) * (((b + 1 : ℕ) : ℝ) * (n : ℝ) ^ b * ∑ i : Fin n, ‖v i‖ ^ 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ih]
      simp only [Finset.sum_add_distrib, h1, h2, h3, add_zero]; push_cast; ring

private lemma norm_sub_sq_le_two_mul_norm_sub_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (a b c : E) :
    ‖a - b‖ ^ 2 ≤ 2 * ‖a - c‖ ^ 2 + 2 * ‖b - c‖ ^ 2 := by
  have h1 := norm_sub_sq_real (a - c) (b - c)
  have h2 := norm_add_sq_real (a - c) (b - c)
  rw [sub_sub_sub_cancel_right] at h1
  linarith [sq_nonneg ‖(a - c) + (b - c)‖]

/-- Unbiasedness of with-replacement mini-batch SAGA (`0 < n`, `0 < b`). -/
theorem sagaGrad_avg_eq {E : Type*} [AddCommGroup E] [Module ℝ E] {n b : ℕ}
    (hn : 0 < n) (hb : 0 < b) (g_comp : Fin n → E → E) (table : Fin n → E) (y : E) :
    (1 / (n : ℝ) ^ b) • ∑ batch : Fin b → Fin n, sagaGrad g_comp table batch y =
      TauCeti.finiteSumGrad g_comp y := by
  have hnR : (n : ℝ) ≠ 0 := (Nat.cast_pos.2 hn).ne'
  have hbR : (b : ℝ) ≠ 0 := (Nat.cast_pos.2 hb).ne'
  let d : Fin n → E := fun i ↦ g_comp i y - g_comp i (table i)
  let v : Fin n → E := fun i ↦ d i - (1 / (n : ℝ)) • ∑ k : Fin n, d k
  have hv : ∑ i : Fin n, v i = 0 := by
    simp only [v, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, one_div, mul_inv_cancel₀ hnR, one_smul, sub_self]
  have hdiff : ∀ batch : Fin b → Fin n,
      sagaGrad g_comp table batch y - TauCeti.finiteSumGrad g_comp y =
        (1 / (b : ℝ)) • ∑ j : Fin b, v (batch j) := fun batch ↦ by
    rw [sagaGrad_def, TauCeti.finiteSumGrad_def]
    simp only [v, d, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_sub, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, one_div,
      show (b : ℝ)⁻¹ * ((b : ℝ) * (n : ℝ)⁻¹) = (n : ℝ)⁻¹ by field_simp [hbR, hnR]]
    abel
  have hsum_diff : ∑ batch : Fin b → Fin n,
      (sagaGrad g_comp table batch y - TauCeti.finiteSumGrad g_comp y) = 0 := by
    simp_rw [hdiff, ← Finset.smul_sum, sum_batch_zero_mean v hv b, smul_zero]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, sub_eq_zero] at hsum_diff
  rw [hsum_diff, ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_pow, smul_smul, one_div,
    show ((n : ℝ) ^ b)⁻¹ * ((n : ℝ) ^ Fintype.card (Fin b)) = 1 by
      simp [Fintype.card_fin, pow_ne_zero b hnR], one_smul]

/-- Variance bound for with-replacement mini-batch SAGA (`0 < n`, `0 < b`). -/
theorem sagaGrad_variance_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n b : ℕ} (hn : 0 < n) (hb : 0 < b) (g_comp : Fin n → E → E) (table : Fin n → E)
    (x_star y : E) :
    (1 / (n : ℝ) ^ b) *
        (∑ batch : Fin b → Fin n,
          ‖sagaGrad g_comp table batch y - TauCeti.finiteSumGrad g_comp y‖ ^ 2) ≤
      (2 / ((b : ℝ) * (n : ℝ))) * (∑ i : Fin n, ‖g_comp i y - g_comp i x_star‖ ^ 2) +
        (2 / ((b : ℝ) * (n : ℝ))) * ∑ i : Fin n, ‖g_comp i (table i) - g_comp i x_star‖ ^ 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  have hnR : (n : ℝ) ≠ 0 := (Nat.cast_pos.2 hn).ne'
  have hbR : ((k + 1 : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.2 (Nat.succ_pos k)).ne'
  let d : Fin n → E := fun i ↦ g_comp i y - g_comp i (table i)
  let v : Fin n → E := fun i ↦ d i - (n : ℝ)⁻¹ • ∑ m : Fin n, d m
  have hv : ∑ i : Fin n, v i = 0 := by
    simp only [v, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hnR, one_smul, sub_self]
  have hdiff : ∀ batch : Fin (k + 1) → Fin n,
      ‖sagaGrad g_comp table batch y - TauCeti.finiteSumGrad g_comp y‖ ^ 2 =
        (1 / ((k + 1 : ℕ) : ℝ)) ^ 2 * ‖∑ j : Fin (k + 1), v (batch j)‖ ^ 2 := fun batch ↦ by
    have heq : sagaGrad g_comp table batch y - TauCeti.finiteSumGrad g_comp y =
        (1 / ((k + 1 : ℕ) : ℝ)) • ∑ j : Fin (k + 1), v (batch j) := by
      rw [sagaGrad_def, TauCeti.finiteSumGrad_def]
      simp only [v, d, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_sub, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, one_div,
        show (((k + 1 : ℕ) : ℝ))⁻¹ * (((k + 1 : ℕ) : ℝ) * (n : ℝ)⁻¹) = (n : ℝ)⁻¹ by
          field_simp [hbR, hnR]]
      abel
    rw [heq, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
  simp_rw [hdiff, ← Finset.mul_sum, sum_batch_norm_sq_zero_mean v hv k]
  have hexact : (1 / (n : ℝ) ^ (k + 1)) * ((1 / ((k + 1 : ℕ) : ℝ)) ^ 2 *
      (((k + 1 : ℕ) : ℝ) * (n : ℝ) ^ k * ∑ i : Fin n, ‖v i‖ ^ 2)) =
      (1 / (((k + 1 : ℕ) : ℝ) * (n : ℝ))) * ∑ i : Fin n, ‖v i‖ ^ 2 := by
    rw [pow_succ']; field_simp [hnR, hbR]
  rw [hexact]
  have hv_le_d : ∑ i : Fin n, ‖v i‖ ^ 2 ≤ ∑ i : Fin n, ‖d i‖ ^ 2 := by
    have havg := PaperLib.Optimization.sum_norm_sub_avg_sq d
    dsimp only [v]
    linarith [mul_nonneg (Nat.cast_nonneg n) (sq_nonneg ‖(n : ℝ)⁻¹ • ∑ j : Fin n, d j‖)]
  have hd_le : ∑ i : Fin n, ‖d i‖ ^ 2 ≤
      2 * (∑ i : Fin n, ‖g_comp i y - g_comp i x_star‖ ^ 2) +
        2 * ∑ i : Fin n, ‖g_comp i (table i) - g_comp i x_star‖ ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦
      norm_sub_sq_le_two_mul_norm_sub_sq (g_comp i y) (g_comp i (table i)) (g_comp i x_star)
  refine (mul_le_mul_of_nonneg_left (hv_le_d.trans hd_le) (by positivity)).trans_eq ?_
  ring

/-- Exact expected table-entry identity under uniform with-replacement mini-batch SAGA (`0 < n`). -/
theorem sagaTableUpdate_avg_eq {E : Type*} {n b : ℕ} (hn : 0 < n) (table : Fin n → E)
    (y : E) (φ : E → ℝ) (i : Fin n) :
    (1 / (n : ℝ) ^ b) * (∑ batch : Fin b → Fin n, φ (sagaTableUpdate table batch y i)) =
      (1 - (1 - 1 / (n : ℝ)) ^ b) * φ y + (1 - 1 / (n : ℝ)) ^ b * φ (table i) := by
  have hnR : (n : ℝ) ≠ 0 := (Nat.cast_pos.2 hn).ne'
  let avoid : Finset (Fin b → Fin n) :=
    Finset.univ.filter fun batch : Fin b → Fin n ↦ ¬ ∃ j : Fin b, batch j = i
  have havoid_eq : avoid = Fintype.piFinset (fun _ : Fin b ↦ Finset.univ.erase i) := by
    ext batch; simp [avoid, Fintype.mem_piFinset]
  have havoid_card : avoid.card = (n - 1) ^ b := by
    rw [havoid_eq, Fintype.card_piFinset]
    simp [Finset.card_erase_of_mem (Finset.mem_univ i)]
  have hsplit : (∑ batch : Fin b → Fin n, φ (sagaTableUpdate table batch y i)) =
      ((n ^ b - avoid.card : ℕ) : ℝ) * φ y + (avoid.card : ℝ) * φ (table i) := by
    have hhit_add := Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
      (p := fun batch : Fin b → Fin n ↦ ∃ j : Fin b, batch j = i)
      (f := fun batch ↦ φ (sagaTableUpdate table batch y i))
    have hhit : (∑ batch ∈ Finset.univ.filter (fun batch : Fin b → Fin n ↦ ∃ j, batch j = i),
        φ (sagaTableUpdate table batch y i)) =
        ((Finset.univ.filter (fun batch : Fin b → Fin n ↦ ∃ j, batch j = i)).card : ℝ) * φ y := by
      calc
        ∑ batch ∈ Finset.univ.filter (fun batch : Fin b → Fin n ↦ ∃ j, batch j = i),
            φ (sagaTableUpdate table batch y i)
          = ∑ _batch ∈ Finset.univ.filter (fun batch : Fin b → Fin n ↦ ∃ j, batch j = i), φ y :=
            Finset.sum_congr rfl fun batch hb ↦ by
              simp only [sagaTableUpdate_def, (Finset.mem_filter.1 hb).2, ↓reduceIte]
        _ = ((Finset.univ.filter (fun batch : Fin b → Fin n ↦ ∃ j, batch j = i)).card : ℝ) *
            φ y := by
            simp [nsmul_eq_mul]
    have hmiss : (∑ batch ∈ avoid, φ (sagaTableUpdate table batch y i)) =
        (avoid.card : ℝ) * φ (table i) := by
      calc
        ∑ batch ∈ avoid, φ (sagaTableUpdate table batch y i)
          = ∑ _batch ∈ avoid, φ (table i) := Finset.sum_congr rfl fun batch hb ↦ by
              simp only [sagaTableUpdate_def, (Finset.mem_filter.1 hb).2, ↓reduceIte]
        _ = (avoid.card : ℝ) * φ (table i) := by simp [nsmul_eq_mul]
    have hcard_tot := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin b → Fin n)))
      (p := fun batch : Fin b → Fin n ↦ ∃ j : Fin b, batch j = i)
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at hcard_tot
    have hhit_card : (Finset.univ.filter (fun batch : Fin b → Fin n ↦ ∃ j, batch j = i)).card =
        n ^ b - avoid.card := by dsimp only [avoid] at hcard_tot ⊢; omega
    dsimp only [avoid] at hmiss
    rw [← hhit_add, hhit, hmiss, hhit_card]
  have hn1_cast : ((n - 1 : ℕ) : ℝ) / (n : ℝ) = 1 - 1 / (n : ℝ) := by
    rw [Nat.cast_sub hn, Nat.cast_one]; field_simp [hnR]
  have hle_pow : avoid.card ≤ n ^ b := by
    rw [havoid_card]; exact Nat.pow_le_pow_left (Nat.sub_le n 1) b
  rw [hsplit, Nat.cast_sub hle_pow, havoid_card, Nat.cast_pow, Nat.cast_pow]
  have h1 : (1 / (n : ℝ) ^ b) * (((n : ℝ) ^ b - ((n - 1 : ℕ) : ℝ) ^ b) * φ y +
      ((n - 1 : ℕ) : ℝ) ^ b * φ (table i)) =
      (1 - ((n - 1 : ℕ) : ℝ) ^ b / (n : ℝ) ^ b) * φ y +
        (((n - 1 : ℕ) : ℝ) ^ b / (n : ℝ) ^ b) * φ (table i) := by
    field_simp [pow_ne_zero b hnR]
  rw [h1, ← div_pow, hn1_cast]

/-- Sharp bounds on the with-replacement SAGA refresh rate `r = 1 - (1 - 1 / n) ^ b` (`0 < n`,
`0 < b`): `0 < r`, `r ≤ 1`, `r ≤ b / n`, `2 * r / b ≤ 2 / n`, and `r = 1 / n` at `b = 1`. -/
theorem saga_withReplacement_rate_bounds {n b : ℕ} (hn : 0 < n) (hb : 0 < b) :
    let r := 1 - (1 - 1 / (n : ℝ)) ^ b
    0 < r ∧ r ≤ 1 ∧ r ≤ (b : ℝ) / (n : ℝ) ∧
      2 * r / (b : ℝ) ≤ 2 / (n : ℝ) ∧
      1 - (1 - 1 / (n : ℝ)) ^ 1 = 1 / (n : ℝ) := by
  dsimp only
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.2 hb
  have h1n_le1 : 1 / (n : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hn) hn_pos.le
  have hbase_nn : 0 ≤ 1 - 1 / (n : ℝ) := by linarith
  have hbase_lt1 : 1 - 1 / (n : ℝ) < 1 := by linarith [show 0 < 1 / (n : ℝ) by positivity]
  have hpow_lt1 : (1 - 1 / (n : ℝ)) ^ b < 1 := pow_lt_one₀ hbase_nn hbase_lt1 hb.ne'
  have hpow_nn : 0 ≤ (1 - 1 / (n : ℝ)) ^ b := pow_nonneg hbase_nn b
  have hbern : 1 - (b : ℝ) / (n : ℝ) ≤ (1 - 1 / (n : ℝ)) ^ b := by
    have hb1 := one_add_mul_le_pow (a := -(1 / (n : ℝ))) (by linarith) b
    rw [show 1 + (b : ℝ) * -(1 / (n : ℝ)) = 1 - (b : ℝ) / (n : ℝ) by ring,
      show 1 + -(1 / (n : ℝ)) = 1 - 1 / (n : ℝ) by ring] at hb1
    exact hb1
  have hr_le_bn : 1 - (1 - 1 / (n : ℝ)) ^ b ≤ (b : ℝ) / (n : ℝ) := by linarith
  have hc2_le : 2 * (1 - (1 - 1 / (n : ℝ)) ^ b) / (b : ℝ) ≤ 2 / (n : ℝ) := by
    rw [div_le_iff₀ hb_pos]
    exact (mul_le_mul_of_nonneg_left hr_le_bn (by norm_num)).trans_eq
      (by field_simp [hb_pos.ne', hn_pos.ne'])
  exact ⟨by linarith, by linarith, hr_le_bn, hc2_le, by ring⟩

/-- Counterexample refuting line 1682 (`r = b / n`) under uniform with-replacement sampling at
`n = 2, b = 2`. -/
theorem saga_exists_counterexample_with_replacement_rate :
    let g_comp : Fin 2 → ℝ → ℝ := fun _ ↦ id
    let t0 : Fin 2 → ℝ := fun _ ↦ 0
    let t1 : Fin 2 → ℝ := fun _ ↦ 1
    (1 / (2 : ℝ) ^ 2) *
        (∑ batch : Fin 2 → Fin 2, ∑ i : Fin 2,
          ‖g_comp i (sagaTableUpdate t0 batch 1 i) - g_comp i 0‖ ^ 2) = 3 / 2 ∧
      ((2 : ℝ) / 2) * (∑ i : Fin 2, ‖g_comp i 1 - g_comp i 0‖ ^ 2) +
          (1 - (2 : ℝ) / 2) * (∑ i : Fin 2, ‖g_comp i (t0 i) - g_comp i 0‖ ^ 2) = 2 ∧
      (3 / 2 : ℝ) ≠ 2 ∧
      (1 / (2 : ℝ) ^ 2) *
        (∑ batch : Fin 2 → Fin 2, ∑ i : Fin 2,
          ‖g_comp i (sagaTableUpdate t1 batch 0 i) - g_comp i 0‖ ^ 2) = 1 / 2 ∧
      ¬ ((1 / (2 : ℝ) ^ 2) *
          (∑ batch : Fin 2 → Fin 2, ∑ i : Fin 2,
            ‖g_comp i (sagaTableUpdate t1 batch 0 i) - g_comp i 0‖ ^ 2) ≤
        ((2 : ℝ) / 2) * (∑ i : Fin 2, ‖g_comp i 0 - g_comp i 0‖ ^ 2) +
          (1 - (2 : ℝ) / 2) * (∑ i : Fin 2, ‖g_comp i (t1 i) - g_comp i 0‖ ^ 2)) := by
  dsimp only
  have h1 : (1 / (2 : ℝ) ^ 2) * (∑ batch : Fin 2 → Fin 2, ∑ i : Fin 2,
      ‖id (sagaTableUpdate (fun _ ↦ (0 : ℝ)) batch 1 i) - id 0‖ ^ 2) = 3 / 2 := by
    rw [Finset.sum_comm, Finset.mul_sum,
      show (1 / (2 : ℝ) ^ 2) = 1 / ((2 : ℕ) : ℝ) ^ 2 by norm_num,
      Finset.sum_congr rfl fun i _ ↦
        sagaTableUpdate_avg_eq (n := 2) (b := 2) (by decide) (fun _ ↦ (0 : ℝ)) 1
          (fun z : ℝ ↦ ‖id z - id 0‖ ^ 2) i]
    norm_num
  have h2 : (1 / (2 : ℝ) ^ 2) * (∑ batch : Fin 2 → Fin 2, ∑ i : Fin 2,
      ‖id (sagaTableUpdate (fun _ ↦ (1 : ℝ)) batch 0 i) - id 0‖ ^ 2) = 1 / 2 := by
    rw [Finset.sum_comm, Finset.mul_sum,
      show (1 / (2 : ℝ) ^ 2) = 1 / ((2 : ℕ) : ℝ) ^ 2 by norm_num,
      Finset.sum_congr rfl fun i _ ↦
        sagaTableUpdate_avg_eq (n := 2) (b := 2) (by decide) (fun _ ↦ (1 : ℝ)) 0
          (fun z : ℝ ↦ ‖id z - id 0‖ ^ 2) i]
    norm_num
  refine ⟨h1, by norm_num, by norm_num, h2, by rw [h2]; norm_num⟩

private lemma saga_table_reg {Ω E α : Type*} [m0 : MeasurableSpace Ω] {μ : Measure Ω}
    {𝒢 : Filtration ℕ m0} [mα : MeasurableSpace α] [DiscreteMeasurableSpace α] [Finite α]
    [NormedAddCommGroup E] {n : ℕ} {x_star : E}
    {ζ : ℕ → Ω → E} (hζ_meas : ∀ k, StronglyMeasurable[𝒢 k] (ζ k))
    (hζ_mem : ∀ k, MemLp (fun s ↦ ζ k s - x_star) 2 μ)
    {ϕ : ℕ → Ω → Fin n → E} (hϕ0_meas : ∀ i, StronglyMeasurable[𝒢 0] (fun s ↦ ϕ 0 s i))
    (hϕ0_mem : ∀ i, MemLp (fun s ↦ ϕ 0 s i - x_star) 2 μ)
    {batch : ℕ → Ω → α} (hbatch_meas : ∀ k, Measurable[𝒢 (k + 1)] (batch k))
    {memB : α → Fin n → Prop} [DecidableRel memB]
    (hϕ_step : ∀ k s i, ϕ (k + 1) s i = if memB (batch k s) i then ζ k s else ϕ k s i) :
    ∀ k i, StronglyMeasurable[𝒢 k] (fun s ↦ ϕ k s i) ∧
      MemLp (fun s ↦ ϕ k s i - x_star) 2 μ := fun k ↦ by
  induction k with
  | zero => exact fun i ↦ ⟨hϕ0_meas i, hϕ0_mem i⟩
  | succ k ih =>
    intro i
    have hsel := stronglyMeasurable_and_memLp_fintype_select (𝒢.mono (Nat.le_succ k))
      (𝒢.le (k + 1)) (hbatch_meas k)
      (U := fun a s ↦ (if memB a i then ζ k s else ϕ k s i) - x_star)
      (fun a ↦ by
        by_cases ha : memB a i <;> simp only [ha, ↓reduceIte] <;>
          [exact (hζ_meas k).sub stronglyMeasurable_const;
            exact (ih i).1.sub stronglyMeasurable_const])
      (fun a ↦ by
        by_cases ha : memB a i <;> simp only [ha, ↓reduceIte] <;> [exact hζ_mem k; exact (ih i).2])
    have hstep_sub : (fun s ↦ ϕ (k + 1) s i - x_star) =
        fun s ↦ (if memB (batch k s) i then ζ k s else ϕ k s i) - x_star := by
      ext s; rw [hϕ_step k s i]
    have hstep_val : (fun s ↦ ϕ (k + 1) s i) =
        fun s ↦ (ϕ (k + 1) s i - x_star) + x_star := by ext s; abel
    exact ⟨hstep_val ▸ (hstep_sub ▸ hsel.1).add stronglyMeasurable_const, hstep_sub ▸ hsel.2⟩

private lemma saga_generic_satisfiesGGC {Ω E α : Type*} [m0 : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {𝒢 : Filtration ℕ m0} [Fintype α] [mα : MeasurableSpace α]
    [DiscreteMeasurableSpace α] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {n b : ℕ} (hn : 0 < n) (hb : 0 < b) {L_i : Fin n → ℝ}
    {f_comp : Fin n → E → ℝ} {g_comp : Fin n → E → E} {x_star : E}
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad (L_i i) (f_comp i) (g_comp i))
    {ζ : ℕ → Ω → E} (hζ_meas : ∀ k, StronglyMeasurable[𝒢 k] (ζ k))
    (hζ_mem : ∀ k, MemLp (fun s ↦ ζ k s - x_star) 2 μ)
    {ϕ : ℕ → Ω → Fin n → E}
    (hϕ_reg : ∀ k i, StronglyMeasurable[𝒢 k] (fun s ↦ ϕ k s i) ∧
      MemLp (fun s ↦ ϕ k s i - x_star) 2 μ)
    {batch : ℕ → Ω → α} (hbatch_meas : ∀ k, Measurable[𝒢 (k + 1)] (batch k))
    (hbatch_indep : ∀ k, Indep (𝒢 k) (MeasurableSpace.comap (batch k) mα) μ)
    (hbatch_unif : ∀ k (a : α), μ.real (batch k ⁻¹' {a}) = (Fintype.card α : ℝ)⁻¹)
    {memB : α → Fin n → Prop} [DecidableRel memB]
    {gradEst : (Fin n → E) → α → E → E}
    (herrU_reg : ∀ k a, StronglyMeasurable[𝒢 k]
      (fun s ↦ gradEst (ϕ k s) a (ζ k s) - TauCeti.finiteSumGrad g_comp (ζ k s)) ∧
      MemLp (fun s ↦ gradEst (ϕ k s) a (ζ k s) - TauCeti.finiteSumGrad g_comp (ζ k s)) 2 μ)
    (hϕ_step : ∀ k s i, ϕ (k + 1) s i = if memB (batch k s) i then ζ k s else ϕ k s i)
    (havg_eq : ∀ table y, (Fintype.card α : ℝ)⁻¹ • ∑ a : α, gradEst table a y =
      TauCeti.finiteSumGrad g_comp y)
    (hvar_pt : ∀ table y, (Fintype.card α : ℝ)⁻¹ *
        (∑ a : α, ‖gradEst table a y - TauCeti.finiteSumGrad g_comp y‖ ^ 2) ≤
      (2 / ((b : ℝ) * (n : ℝ))) * (∑ i : Fin n, ‖g_comp i y - g_comp i x_star‖ ^ 2) +
        (2 / ((b : ℝ) * (n : ℝ))) * ∑ i : Fin n, ‖g_comp i (table i) - g_comp i x_star‖ ^ 2)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (htab_pt : ∀ (table : Fin n → E) (y : E) (φ : E → ℝ) (i : Fin n),
      (Fintype.card α : ℝ)⁻¹ * (∑ a : α, φ (if memB a i then y else table i)) =
        r * φ y + (1 - r) * φ (table i)) :
    SatisfiesGGC μ 𝒢 g_comp x_star ζ (fun k x s ↦ gradEst (ϕ k s) (batch k s) x -
        TauCeti.finiteSumGrad g_comp x)
      (fun k ↦ (2 / ((b : ℝ) * (n : ℝ))) *
        ∑ i : Fin n, ∫ s, ‖g_comp i (ϕ k s i) - g_comp i x_star‖ ^ 2 ∂μ)
      (2 / (b : ℝ)) (2 * r / (b : ℝ)) r := by
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.2 hb
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hcard_pos : (0 : ℝ) < Fintype.card α := by
    refine Nat.cast_pos.2 (Fintype.card_pos_iff.2 ?_)
    have hne : (Set.univ : Set Ω).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hu : μ.real (Set.univ : Set Ω) = 0 := by rw [hempty, measureReal_empty]
      linarith [probReal_univ (μ := μ)]
    exact ⟨batch 0 hne.some⟩
  let errU : ℕ → α → Ω → E := fun k a s ↦
    gradEst (ϕ k s) a (ζ k s) - TauCeti.finiteSumGrad g_comp (ζ k s)
  have hnoise : IsFilteredZeroMeanNoise μ 𝒢 ζ
      (fun k x s ↦ gradEst (ϕ k s) (batch k s) x - TauCeti.finiteSumGrad g_comp x) := by
    rw [isFilteredZeroMeanNoise_iff]
    intro k
    have hsel := stronglyMeasurable_and_memLp_fintype_select (𝒢.mono (Nat.le_succ k))
      (𝒢.le (k + 1)) (hbatch_meas k) (fun a ↦ (herrU_reg k a).1) (fun a ↦ (herrU_reg k a).2)
    obtain ⟨_, hce, _⟩ := condExp_and_integral_fintype_indep (𝒢.le k)
      ((hbatch_meas k).mono (𝒢.le (k + 1)) le_rfl) (hbatch_indep k)
      (fun a ↦ (herrU_reg k a).1) (fun a ↦ (herrU_reg k a).2.integrable one_le_two)
    refine ⟨hζ_meas k, hsel.1, hsel.2, hce.trans (Eventually.of_forall fun s ↦ ?_)⟩
    change (∑ a : α, μ.real (batch k ⁻¹' {a}) • errU k a s) = 0
    simp_rw [hbatch_unif k, ← Finset.smul_sum, errU, Finset.sum_sub_distrib, smul_sub,
      havg_eq (ϕ k s) (ζ k s), Finset.sum_const, Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hcard_pos.ne', one_smul, sub_self]
  refine ⟨hn, by positivity, by positivity, hr0, hr1, hnoise, fun k ↦ ?_⟩
  have hζ_int : ∀ i, Integrable (fun s ↦ ‖g_comp i (ζ k s) - g_comp i x_star‖ ^ 2) μ :=
    fun i ↦ (comp_grad_sub_memLp (𝒢.le k) hsmooth (hζ_meas k) (hζ_mem k) i).2.integrable_norm_pow
      two_ne_zero
  have hϕ_int : ∀ i, Integrable (fun s ↦ ‖g_comp i (ϕ k s i) - g_comp i x_star‖ ^ 2) μ :=
    fun i ↦ (comp_grad_sub_memLp (𝒢.le k) hsmooth (hϕ_reg k i).1
      (hϕ_reg k i).2 i).2.integrable_norm_pow two_ne_zero
  refine ⟨hζ_int, mul_nonneg (by positivity)
    (Finset.sum_nonneg fun i _ ↦ integral_nonneg fun _ ↦ sq_nonneg _), ?_, ?_⟩
  · obtain ⟨_, _, hint_var⟩ := condExp_and_integral_fintype_indep (𝒢.le k)
      ((hbatch_meas k).mono (𝒢.le (k + 1)) le_rfl) (hbatch_indep k)
      (U := fun a s ↦ ‖errU k a s‖ ^ 2)
      (fun a ↦ ((herrU_reg k a).1.norm).pow 2)
      (fun a ↦ (herrU_reg k a).2.integrable_norm_pow two_ne_zero)
    change ∫ s, ‖errU k (batch k s) s‖ ^ 2 ∂μ ≤ _
    rw [hint_var]
    simp_rw [hbatch_unif k, smul_eq_mul]
    rw [← Finset.mul_sum, ← integral_finsetSum Finset.univ fun a _ ↦
        (herrU_reg k a).2.integrable_norm_pow two_ne_zero, ← integral_const_mul]
    have hint_lhs : Integrable
        (fun s ↦ (Fintype.card α : ℝ)⁻¹ * ∑ a : α, ‖errU k a s‖ ^ 2) μ :=
      (integrable_finsetSum Finset.univ fun a _ ↦
        (herrU_reg k a).2.integrable_norm_pow two_ne_zero).const_mul _
    have hint_rhs : Integrable (fun s ↦
        (2 / ((b : ℝ) * (n : ℝ))) * (∑ i : Fin n, ‖g_comp i (ζ k s) - g_comp i x_star‖ ^ 2) +
          (2 / ((b : ℝ) * (n : ℝ))) *
            ∑ i : Fin n, ‖g_comp i (ϕ k s i) - g_comp i x_star‖ ^ 2) μ :=
      ((integrable_finsetSum Finset.univ fun i _ ↦ hζ_int i).const_mul _).add
        ((integrable_finsetSum Finset.univ fun i _ ↦ hϕ_int i).const_mul _)
    refine (integral_mono hint_lhs hint_rhs fun s ↦ hvar_pt (ϕ k s) (ζ k s)).trans_eq ?_
    rw [integral_add ((integrable_finsetSum Finset.univ fun i _ ↦ hζ_int i).const_mul _)
        ((integrable_finsetSum Finset.univ fun i _ ↦ hϕ_int i).const_mul _),
      integral_const_mul, integral_const_mul,
      integral_finsetSum Finset.univ fun i _ ↦ hζ_int i,
      integral_finsetSum Finset.univ fun i _ ↦ hϕ_int i]
    field_simp [hb_pos.ne', hn_pos.ne']
  · have hcomp_eq : ∀ i : Fin n,
        ∫ s, ‖g_comp i (ϕ (k + 1) s i) - g_comp i x_star‖ ^ 2 ∂μ =
          r * ∫ s, ‖g_comp i (ζ k s) - g_comp i x_star‖ ^ 2 ∂μ +
            (1 - r) * ∫ s, ‖g_comp i (ϕ k s i) - g_comp i x_star‖ ^ 2 ∂μ := fun i ↦ by
      have hstep_eq : (fun s ↦ ‖g_comp i (ϕ (k + 1) s i) - g_comp i x_star‖ ^ 2) =
          fun s ↦ ‖g_comp i (if memB (batch k s) i then ζ k s else ϕ k s i) -
            g_comp i x_star‖ ^ 2 := by ext s; rw [hϕ_step k s i]
      rw [hstep_eq]
      have ha_int : ∀ a : α, Integrable
          (fun s ↦ ‖g_comp i (if memB a i then ζ k s else ϕ k s i) - g_comp i x_star‖ ^ 2) μ :=
        fun a ↦ by
          by_cases ha : memB a i <;>
            [simp only [ha, ↓reduceIte]; simp only [ha, ↓reduceIte]] <;>
            first | exact hζ_int i | exact hϕ_int i
      obtain ⟨_, _, hint_i⟩ := condExp_and_integral_fintype_indep (𝒢.le k)
        ((hbatch_meas k).mono (𝒢.le (k + 1)) le_rfl) (hbatch_indep k)
        (U := fun a s ↦ ‖g_comp i (if memB a i then ζ k s else ϕ k s i) - g_comp i x_star‖ ^ 2)
        (fun a ↦ by
          by_cases ha : memB a i
          · simp only [ha, ↓reduceIte]
            exact ((comp_grad_sub_memLp (𝒢.le k) hsmooth (hζ_meas k) (hζ_mem k) i).1.norm).pow 2
          · simp only [ha, ↓reduceIte]
            exact ((comp_grad_sub_memLp (𝒢.le k) hsmooth (hϕ_reg k i).1
              (hϕ_reg k i).2 i).1.norm).pow 2) ha_int
      rw [hint_i]
      simp_rw [hbatch_unif k, smul_eq_mul]
      rw [← Finset.mul_sum, ← integral_finsetSum Finset.univ fun a _ ↦ ha_int a,
        ← integral_const_mul]
      have hpwise_i : (fun s ↦ (Fintype.card α : ℝ)⁻¹ *
          ∑ a : α, ‖g_comp i (if memB a i then ζ k s else ϕ k s i) - g_comp i x_star‖ ^ 2) =
          fun s ↦ r * ‖g_comp i (ζ k s) - g_comp i x_star‖ ^ 2 +
            (1 - r) * ‖g_comp i (ϕ k s i) - g_comp i x_star‖ ^ 2 := by
        ext s; exact htab_pt (ϕ k s) (ζ k s) (fun z ↦ ‖g_comp i z - g_comp i x_star‖ ^ 2) i
      rw [hpwise_i, integral_add ((hζ_int i).const_mul _) ((hϕ_int i).const_mul _),
        integral_const_mul, integral_const_mul]
    refine le_of_eq ?_
    simp_rw [hcomp_eq, Finset.sum_add_distrib, ← Finset.mul_sum]
    field_simp [hb_pos.ne', hn_pos.ne']

/-- Repaired Proposition `\label{prop:SAGA}` for with-replacement mini-batch SAGA. -/
theorem saga_satisfiesGGC {Ω E : Type*} [m0 : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {𝒢 : Filtration ℕ m0}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {n b : ℕ} (hn : 0 < n) (hb : 0 < b) {L_i : Fin n → ℝ}
    {f_comp : Fin n → E → ℝ} {g_comp : Fin n → E → E} {x_star : E}
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad (L_i i) (f_comp i) (g_comp i))
    {ζ : ℕ → Ω → E} (hζ_meas : ∀ k, StronglyMeasurable[𝒢 k] (ζ k))
    (hζ_mem : ∀ k, MemLp (fun s ↦ ζ k s - x_star) 2 μ)
    {ϕ : ℕ → Ω → Fin n → E}
    (hϕ0_meas : ∀ i, StronglyMeasurable[𝒢 0] (fun s ↦ ϕ 0 s i))
    (hϕ0_mem : ∀ i, MemLp (fun s ↦ ϕ 0 s i - x_star) 2 μ)
    {batch : ℕ → Ω → Fin b → Fin n}
    (hbatch_meas : ∀ k, Measurable[𝒢 (k + 1)] (batch k))
    (hbatch_indep : ∀ k, Indep (𝒢 k)
      (MeasurableSpace.comap (batch k) (inferInstance : MeasurableSpace (Fin b → Fin n))) μ)
    (hbatch_unif : ∀ k (J : Fin b → Fin n), μ.real (batch k ⁻¹' {J}) = 1 / (n : ℝ) ^ b)
    (hϕ_step : ∀ k s, ϕ (k + 1) s = sagaTableUpdate (ϕ k s) (batch k s) (ζ k s)) :
    let r := 1 - (1 - 1 / (n : ℝ)) ^ b
    SatisfiesGGC μ 𝒢 g_comp x_star ζ
      (fun k x s ↦ sagaGrad g_comp (ϕ k s) (batch k s) x - TauCeti.finiteSumGrad g_comp x)
      (fun k ↦ (2 / ((b : ℝ) * (n : ℝ))) *
        ∑ i : Fin n, ∫ s, ‖g_comp i (ϕ k s i) - g_comp i x_star‖ ^ 2 ∂μ)
      (2 / (b : ℝ)) (2 * r / (b : ℝ)) r := by
  dsimp only
  obtain ⟨hr0, hr1, _, _, _⟩ := saga_withReplacement_rate_bounds hn hb
  have hcard : (Fintype.card (Fin b → Fin n) : ℝ)⁻¹ = 1 / (n : ℝ) ^ b := by
    simp [Fintype.card_fin, one_div]
  have hϕ_reg := saga_table_reg (memB := fun J i ↦ ∃ j : Fin b, J j = i)
    hζ_meas hζ_mem hϕ0_meas hϕ0_mem hbatch_meas
    (fun k s i ↦ by rw [hϕ_step k s, sagaTableUpdate_def])
  refine saga_generic_satisfiesGGC (memB := fun J i ↦ ∃ j : Fin b, J j = i) hn hb hsmooth
    hζ_meas hζ_mem hϕ_reg hbatch_meas hbatch_indep
    (fun k J ↦ (hbatch_unif k J).trans hcard.symm) ?_
    (fun k s i ↦ by rw [hϕ_step k s, sagaTableUpdate_def])
    (fun table y ↦ by simpa [hcard] using sagaGrad_avg_eq hn hb g_comp table y)
    (fun table y ↦ by simpa [hcard] using sagaGrad_variance_le hn hb g_comp table x_star y)
    hr0 hr1 (fun table y φ i ↦ by
      simpa [hcard, sagaTableUpdate_def] using sagaTableUpdate_avg_eq hn table y φ i)
  intro k J
  have heq : (fun s ↦ sagaGrad g_comp (ϕ k s) J (ζ k s) - TauCeti.finiteSumGrad g_comp (ζ k s)) =
      fun s ↦
        (1 / (b : ℝ)) • (∑ j : Fin b,
          ((g_comp (J j) (ζ k s) - g_comp (J j) x_star) -
            (g_comp (J j) (ϕ k s (J j)) - g_comp (J j) x_star))) -
        (1 / (n : ℝ)) • ∑ i : Fin n,
          ((g_comp i (ζ k s) - g_comp i x_star) -
            (g_comp i (ϕ k s i) - g_comp i x_star)) := by
    ext s; rw [sagaGrad_def, TauCeti.finiteSumGrad_def]
    simp only [sub_sub_sub_cancel_right, Finset.sum_sub_distrib, smul_sub, one_div]; abel
  rw [heq]
  exact saga_errU_reg_of_finset (𝒢.le k) hsmooth (hζ_meas k) (hζ_mem k) (hϕ_reg k) Finset.univ J
    (1 / (b : ℝ)) (1 / (n : ℝ))

/-! #### Without-Replacement Mini-Batch SAGA -/

/-- Without-replacement mini-batch SAGA stochastic gradient estimator for `S : Finset (Fin n)`. -/
def sagaSetGrad {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (g_comp : Fin n → E → E) (table : Fin n → E) (S : Finset (Fin n)) (y : E) : E :=
  (1 / (S.card : ℝ)) • (∑ j ∈ S, (g_comp j y - g_comp j (table j))) +
    (1 / (n : ℝ)) • ∑ i : Fin n, g_comp i (table i)

theorem sagaSetGrad_def {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (g_comp : Fin n → E → E) (table : Fin n → E) (S : Finset (Fin n)) (y : E) :
    sagaSetGrad g_comp table S y =
      (1 / (S.card : ℝ)) • (∑ j ∈ S, (g_comp j y - g_comp j (table j))) +
        (1 / (n : ℝ)) • ∑ i : Fin n, g_comp i (table i) := rfl

@[simp, grind =] theorem sagaSetGrad_apply {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (g_comp : Fin n → E → E) (table : Fin n → E) (S : Finset (Fin n)) (y : E) :
    sagaSetGrad g_comp table S y =
      (1 / (S.card : ℝ)) • (∑ j ∈ S, (g_comp j y - g_comp j (table j))) +
        (1 / (n : ℝ)) • ∑ i : Fin n, g_comp i (table i) := rfl

/-- Without-replacement mini-batch SAGA table update for `S : Finset (Fin n)`. -/
def sagaSetTableUpdate {E : Type*} {n : ℕ} (table : Fin n → E) (S : Finset (Fin n))
    (y : E) (i : Fin n) : E :=
  if i ∈ S then y else table i

theorem sagaSetTableUpdate_def {E : Type*} {n : ℕ} (table : Fin n → E) (S : Finset (Fin n))
    (y : E) (i : Fin n) :
    sagaSetTableUpdate table S y i = if i ∈ S then y else table i := rfl

@[simp, grind =] theorem sagaSetTableUpdate_apply {E : Type*} {n : ℕ}
    (table : Fin n → E) (S : Finset (Fin n)) (y : E) (i : Fin n) :
    sagaSetTableUpdate table S y i = if i ∈ S then y else table i := rfl

private lemma card_powersetCard_mem_fin {n b : ℕ} (hb : 1 ≤ b) (hbn : b ≤ n) (i : Fin n) :
    ((Finset.powersetCard b (Finset.univ : Finset (Fin n))).filter (fun S ↦ i ∈ S)).card =
      (n - 1).choose (b - 1) ∧
    (n : ℝ) * (((n - 1).choose (b - 1) : ℕ) : ℝ) = (b : ℝ) * ((n.choose b : ℕ) : ℝ) := by
  have hbij : ((Finset.powersetCard b (Finset.univ : Finset (Fin n))).filter (fun S ↦ i ∈ S)).card =
      (Finset.powersetCard (b - 1) (Finset.univ.erase i)).card := by
    refine Finset.card_bij (fun S _ ↦ S.erase i) ?_ ?_ ?_
    · intro S hS
      obtain ⟨hSb, hiS⟩ := Finset.mem_filter.1 hS
      rw [Finset.mem_powersetCard] at hSb ⊢
      exact ⟨Finset.erase_subset_erase i hSb.1, by rw [Finset.card_erase_of_mem hiS, hSb.2]⟩
    · intro S₁ hS₁ S₂ hS₂ heq
      rw [← Finset.insert_erase (Finset.mem_filter.1 hS₁).2,
        ← Finset.insert_erase (Finset.mem_filter.1 hS₂).2, heq]
    · intro T hT
      rw [Finset.mem_powersetCard] at hT
      have hiT : i ∉ T := fun hmem ↦ (Finset.mem_erase.1 (hT.1 hmem)).1 rfl
      refine ⟨insert i T, Finset.mem_filter.2 ⟨Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, ?_⟩,
        Finset.mem_insert_self i T⟩, Finset.erase_insert hiT⟩
      rw [Finset.card_insert_of_notMem hiT, hT.2]; omega
  rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, Fintype.card_fin]
  refine ⟨rfl, ?_⟩
  obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
  exact_mod_cast (Nat.add_one_mul_choose_eq n' b').trans (Nat.mul_comm _ _)

private lemma card_powersetCard_pair_fin {n b : ℕ} (hb : 2 ≤ b)
    {i j : Fin n} (hij : i ≠ j) :
    ((Finset.powersetCard b (Finset.univ : Finset (Fin n))).filter
        (fun S ↦ i ∈ S ∧ j ∈ S)).card = (n - 2).choose (b - 2) := by
  have hbij : ((Finset.powersetCard b (Finset.univ : Finset (Fin n))).filter
        (fun S ↦ i ∈ S ∧ j ∈ S)).card =
      (Finset.powersetCard (b - 2) ((Finset.univ.erase i).erase j)).card := by
    refine Finset.card_bij (fun S _ ↦ (S.erase i).erase j) ?_ ?_ ?_
    · intro S hS
      obtain ⟨hSb, hiS, hjS⟩ := Finset.mem_filter.1 hS
      rw [Finset.mem_powersetCard] at hSb ⊢
      have hj_er : j ∈ S.erase i := Finset.mem_erase.2 ⟨hij.symm, hjS⟩
      refine ⟨Finset.erase_subset_erase j (Finset.erase_subset_erase i hSb.1), ?_⟩
      rw [Finset.card_erase_of_mem hj_er, Finset.card_erase_of_mem hiS, hSb.2]; omega
    · intro S₁ hS₁ S₂ hS₂ heq
      obtain ⟨_, hi1, hj1⟩ := Finset.mem_filter.1 hS₁
      obtain ⟨_, hi2, hj2⟩ := Finset.mem_filter.1 hS₂
      have h1 : S₁.erase i = S₂.erase i := by
        rw [← Finset.insert_erase (Finset.mem_erase.2 ⟨hij.symm, hj1⟩),
          ← Finset.insert_erase (Finset.mem_erase.2 ⟨hij.symm, hj2⟩), heq]
      rw [← Finset.insert_erase hi1, ← Finset.insert_erase hi2, h1]
    · intro T hT
      rw [Finset.mem_powersetCard] at hT
      have hjT : j ∉ T := fun hm ↦ (Finset.mem_erase.1 (hT.1 hm)).1 rfl
      have hiT : i ∉ T := fun hm ↦ (Finset.mem_erase.1 (Finset.mem_erase.1 (hT.1 hm)).2).1 rfl
      have hi_ins : i ∉ insert j T := by simp [hij, hiT]
      refine ⟨insert i (insert j T), Finset.mem_filter.2 ⟨Finset.mem_powersetCard.2
        ⟨Finset.subset_univ _, ?_⟩, Finset.mem_insert_self i _,
        Finset.mem_insert_of_mem (Finset.mem_insert_self j T)⟩, ?_⟩
      · rw [Finset.card_insert_of_notMem hi_ins, Finset.card_insert_of_notMem hjT, hT.2]; omega
      · rw [Finset.erase_insert hi_ins, Finset.erase_insert hjT]
  have hj_er : j ∈ (Finset.univ : Finset (Fin n)).erase i :=
    Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩
  rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem hj_er,
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
    Nat.sub_sub]

/-- Unbiasedness of without-replacement mini-batch SAGA over `{S : Finset (Fin n) // S.card = b}`
(`1 ≤ b ≤ n`). -/
theorem sagaSetGrad_avg_eq {E : Type*} [AddCommGroup E] [Module ℝ E] {n b : ℕ}
    (hb : 1 ≤ b) (hbn : b ≤ n) (g_comp : Fin n → E → E) (table : Fin n → E) (y : E) :
    (1 / ((n.choose b : ℕ) : ℝ)) •
        (∑ S : {S : Finset (Fin n) // S.card = b}, sagaSetGrad g_comp table S.1 y) =
      TauCeti.finiteSumGrad g_comp y := by
  have hn : 0 < n := hb.trans hbn
  have hnR : (n : ℝ) ≠ 0 := (Nat.cast_pos.2 hn).ne'
  have hbR : (b : ℝ) ≠ 0 := (Nat.cast_pos.2 hb).ne'
  have hchooseR : ((n.choose b : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.2 (Nat.choose_pos hbn)).ne'
  let P : Finset (Finset (Fin n)) := Finset.powersetCard b Finset.univ
  have hsub_sum : (∑ S : {S : Finset (Fin n) // S.card = b}, sagaSetGrad g_comp table S.1 y) =
      ∑ S ∈ P, sagaSetGrad g_comp table S y :=
    (Finset.sum_subtype P (fun S ↦ by simp [P, Finset.mem_powersetCard])
      (fun S ↦ sagaSetGrad g_comp table S y)).symm
  rw [hsub_sum]
  let d : Fin n → E := fun i ↦ g_comp i y - g_comp i (table i)
  have hsum_d : ∑ S ∈ P, ∑ j ∈ S, d j = ((n - 1).choose (b - 1) : ℕ) • ∑ i : Fin n, d i := by
    have h1 : (∑ S ∈ P, ∑ j ∈ S, d j) = ∑ S ∈ P, ∑ i : Fin n, if i ∈ S then d i else (0 : E) :=
      Finset.sum_congr rfl fun S _ ↦ by
        rw [Finset.sum_ite_mem (s := Finset.univ) (t := S) (f := d), Finset.univ_inter]
    rw [h1, Finset.sum_comm, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [← Finset.sum_filter, Finset.sum_const, (card_powersetCard_mem_fin hb hbn i).1]
  have hcardP : P.card = n.choose b := by simp [P, Finset.card_powersetCard]
  have hS_eq : ∀ S ∈ P, sagaSetGrad g_comp table S y =
      (1 / (b : ℝ)) • (∑ j ∈ S, d j) + (1 / (n : ℝ)) • ∑ i : Fin n, g_comp i (table i) :=
    fun S hS ↦ by rw [sagaSetGrad_def, (Finset.mem_powersetCard.1 hS).2]
  rw [Finset.sum_congr rfl hS_eq, Finset.sum_add_distrib, ← Finset.smul_sum, hsum_d,
    Finset.sum_const, hcardP, ← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_add, smul_smul, smul_smul, smul_smul]
  have hc1 : 1 / ((n.choose b : ℕ) : ℝ) * (1 / (b : ℝ)) * (((n - 1).choose (b - 1) : ℕ) : ℝ) =
      (n : ℝ)⁻¹ := by
    have hrel := (card_powersetCard_mem_fin hb hbn ⟨0, hn⟩).2
    field_simp [hchooseR, hbR, hnR]; linarith
  have hc2 : 1 / ((n.choose b : ℕ) : ℝ) * ((n.choose b : ℕ) : ℝ) = 1 :=
    one_div_mul_cancel hchooseR
  rw [hc1, hc2, one_smul, one_div, TauCeti.finiteSumGrad_def]
  simp only [d, Finset.sum_sub_distrib, smul_sub, sub_add_cancel]

/-- Variance bound for without-replacement mini-batch SAGA (`1 ≤ b ≤ n`). -/
theorem sagaSetGrad_variance_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n b : ℕ} (hb : 1 ≤ b) (hbn : b ≤ n) (g_comp : Fin n → E → E) (table : Fin n → E)
    (x_star y : E) :
    (1 / ((n.choose b : ℕ) : ℝ)) *
        (∑ S : {S : Finset (Fin n) // S.card = b},
          ‖sagaSetGrad g_comp table S.1 y - TauCeti.finiteSumGrad g_comp y‖ ^ 2) ≤
      (2 / ((b : ℝ) * (n : ℝ))) * (∑ i : Fin n, ‖g_comp i y - g_comp i x_star‖ ^ 2) +
        (2 / ((b : ℝ) * (n : ℝ))) * ∑ i : Fin n, ‖g_comp i (table i) - g_comp i x_star‖ ^ 2 := by
  have hn : 0 < n := hb.trans hbn
  have hnR : (n : ℝ) ≠ 0 := (Nat.cast_pos.2 hn).ne'
  have hbR : (b : ℝ) ≠ 0 := (Nat.cast_pos.2 hb).ne'
  have hchooseR : ((n.choose b : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.2 (Nat.choose_pos hbn)).ne'
  let P : Finset (Finset (Fin n)) := Finset.powersetCard b Finset.univ
  have hsub_sum : (∑ S : {S : Finset (Fin n) // S.card = b},
      ‖sagaSetGrad g_comp table S.1 y - TauCeti.finiteSumGrad g_comp y‖ ^ 2) =
      ∑ S ∈ P, ‖sagaSetGrad g_comp table S y - TauCeti.finiteSumGrad g_comp y‖ ^ 2 :=
    (Finset.sum_subtype P (fun S ↦ by simp [P, Finset.mem_powersetCard])
      (fun S ↦ ‖sagaSetGrad g_comp table S y - TauCeti.finiteSumGrad g_comp y‖ ^ 2)).symm
  rw [hsub_sum]
  let d : Fin n → E := fun i ↦ g_comp i y - g_comp i (table i)
  let v : Fin n → E := fun i ↦ d i - (n : ℝ)⁻¹ • ∑ m : Fin n, d m
  have hv : ∑ i : Fin n, v i = 0 := by
    simp only [v, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hnR, one_smul, sub_self]
  have hdiff : ∀ S ∈ P, ‖sagaSetGrad g_comp table S y - TauCeti.finiteSumGrad g_comp y‖ ^ 2 =
      (1 / (b : ℝ)) ^ 2 * ‖∑ j ∈ S, v j‖ ^ 2 := fun S hS ↦ by
    have hcardS : S.card = b := (Finset.mem_powersetCard.1 hS).2
    have heq : sagaSetGrad g_comp table S y - TauCeti.finiteSumGrad g_comp y =
        (1 / (b : ℝ)) • ∑ j ∈ S, v j := by
      rw [sagaSetGrad_def, hcardS, TauCeti.finiteSumGrad_def]
      simp only [v, d, Finset.sum_sub_distrib, Finset.sum_const, hcardS, smul_sub,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, one_div,
        show (b : ℝ)⁻¹ * ((b : ℝ) * (n : ℝ)⁻¹) = (n : ℝ)⁻¹ by field_simp [hbR, hnR]]
      abel
    rw [heq, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
  rw [Finset.sum_congr rfl hdiff, ← Finset.mul_sum]
  have hsum_P_le : ∑ S ∈ P, ‖∑ j ∈ S, v j‖ ^ 2 ≤
      (((n - 1).choose (b - 1) : ℕ) : ℝ) * ∑ i : Fin n, ‖v i‖ ^ 2 := by
    have hexpand : ∀ S ∈ P, ‖∑ j ∈ S, v j‖ ^ 2 =
        (∑ i ∈ S, ‖v i‖ ^ 2) + ∑ i ∈ S, ∑ j ∈ S.erase i, ⟪v i, v j⟫_ℝ := fun S _ ↦ by
      rw [← real_inner_self_eq_norm_sq, sum_inner, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [inner_sum, ← Finset.add_sum_erase S (fun j ↦ ⟪v i, v j⟫_ℝ) hi,
        real_inner_self_eq_norm_sq]
    rw [Finset.sum_congr rfl hexpand, Finset.sum_add_distrib]
    have hdiag : (∑ S ∈ P, ∑ i ∈ S, ‖v i‖ ^ 2) =
        (((n - 1).choose (b - 1) : ℕ) : ℝ) * ∑ i : Fin n, ‖v i‖ ^ 2 := by
      have h1 : (∑ S ∈ P, ∑ i ∈ S, ‖v i‖ ^ 2) =
          ∑ S ∈ P, ∑ i : Fin n, if i ∈ S then ‖v i‖ ^ 2 else 0 :=
        Finset.sum_congr rfl fun S _ ↦ by rw [Finset.sum_ite_mem, Finset.univ_inter]
      rw [h1, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_filter, Finset.sum_const, (card_powersetCard_mem_fin hb hbn i).1,
        nsmul_eq_mul]
    have hoff_nonpos : (∑ S ∈ P, ∑ i ∈ S, ∑ j ∈ S.erase i, ⟪v i, v j⟫_ℝ) ≤ 0 := by
      rcases eq_or_lt_of_le hb with rfl | hb2
      · refine le_of_eq (Finset.sum_eq_zero fun S hS ↦ Finset.sum_eq_zero fun i hi ↦ ?_)
        have hc1 : (S.erase i).card = 0 := by
          rw [Finset.card_erase_of_mem hi, (Finset.mem_powersetCard.1 hS).2]
        rw [Finset.card_eq_zero.1 hc1, Finset.sum_empty]
      · have hb2' : 2 ≤ b := hb2
        have h1 : (∑ S ∈ P, ∑ i ∈ S, ∑ j ∈ S.erase i, ⟪v i, v j⟫_ℝ) =
            ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
              ∑ S ∈ P, if i ∈ S ∧ j ∈ S then ⟪v i, v j⟫_ℝ else 0 := by
          have hS_rewrite : ∀ S ∈ P, (∑ i ∈ S, ∑ j ∈ S.erase i, ⟪v i, v j⟫_ℝ) =
              ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
                if i ∈ S ∧ j ∈ S then ⟪v i, v j⟫_ℝ else 0 := fun S _ ↦ by
            trans (∑ i : Fin n, if i ∈ S then ∑ j ∈ S.erase i, ⟪v i, v j⟫_ℝ else 0)
            · rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
            · refine Finset.sum_congr rfl fun i _ ↦ ?_
              by_cases hi : i ∈ S
              · have hf : S.erase i = (Finset.univ.erase i).filter (fun j ↦ j ∈ S) := by
                  ext j; simp [Finset.mem_erase]
                simp only [hi, ↓reduceIte, true_and]; rw [hf, Finset.sum_filter]
              · simp only [hi, ↓reduceIte, false_and]
                exact (Finset.sum_const_zero).symm
          rw [Finset.sum_congr rfl hS_rewrite, Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
        rw [h1]
        have h2 : (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
            ∑ S ∈ P, if i ∈ S ∧ j ∈ S then ⟪v i, v j⟫_ℝ else 0) =
            (((n - 2).choose (b - 2) : ℕ) : ℝ) *
              ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, ⟪v i, v j⟫_ℝ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hij : i ≠ j := (Finset.mem_erase.1 hj).1.symm
          rw [← Finset.sum_filter, Finset.sum_const, card_powersetCard_pair_fin hb2' hij,
            nsmul_eq_mul]
        have hpair_sum : (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, ⟪v i, v j⟫_ℝ) =
            -(∑ i : Fin n, ‖v i‖ ^ 2) := by
          have htot : (∑ i : Fin n, (‖v i‖ ^ 2 + ∑ j ∈ Finset.univ.erase i, ⟪v i, v j⟫_ℝ)) = 0 := by
            have heq_tot : (∑ i : Fin n, (‖v i‖ ^ 2 + ∑ j ∈ Finset.univ.erase i, ⟪v i, v j⟫_ℝ)) =
                ⟪∑ i : Fin n, v i, ∑ j : Fin n, v j⟫_ℝ := by
              rw [sum_inner]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [inner_sum, ← Finset.add_sum_erase Finset.univ (fun j ↦ ⟪v i, v j⟫_ℝ)
                (Finset.mem_univ i), real_inner_self_eq_norm_sq]
            rw [heq_tot, hv, inner_zero_left]
          rw [Finset.sum_add_distrib] at htot; linarith
        rw [h2, hpair_sum]
        exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
          (neg_nonpos.2 (Finset.sum_nonneg fun i _ ↦ sq_nonneg _))
    linarith
  have hv_le_d : ∑ i : Fin n, ‖v i‖ ^ 2 ≤ ∑ i : Fin n, ‖d i‖ ^ 2 := by
    have havg := PaperLib.Optimization.sum_norm_sub_avg_sq d
    dsimp only [v]
    linarith [mul_nonneg (Nat.cast_nonneg n) (sq_nonneg ‖(n : ℝ)⁻¹ • ∑ j : Fin n, d j‖)]
  have hd_le : ∑ i : Fin n, ‖d i‖ ^ 2 ≤
      2 * (∑ i : Fin n, ‖g_comp i y - g_comp i x_star‖ ^ 2) +
        2 * ∑ i : Fin n, ‖g_comp i (table i) - g_comp i x_star‖ ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦
      norm_sub_sq_le_two_mul_norm_sub_sq (g_comp i y) (g_comp i (table i)) (g_comp i x_star)
  have hcoeff_eq : (1 / ((n.choose b : ℕ) : ℝ)) *
      ((1 / (b : ℝ)) ^ 2 * (((n - 1).choose (b - 1) : ℕ) : ℝ)) = 1 / ((b : ℝ) * (n : ℝ)) := by
    have hrel := (card_powersetCard_mem_fin hb hbn ⟨0, hn⟩).2
    field_simp [hchooseR, hbR, hnR]; linarith
  calc
    (1 / ((n.choose b : ℕ) : ℝ)) * ((1 / (b : ℝ)) ^ 2 * ∑ S ∈ P, ‖∑ j ∈ S, v j‖ ^ 2)
      ≤ (1 / ((n.choose b : ℕ) : ℝ)) *
          ((1 / (b : ℝ)) ^ 2 * ((((n - 1).choose (b - 1) : ℕ) : ℝ) * ∑ i : Fin n, ‖v i‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_P_le (by positivity))
          (by positivity)
    _ = (1 / ((b : ℝ) * (n : ℝ))) * ∑ i : Fin n, ‖v i‖ ^ 2 := by
        rw [← mul_assoc ((1 / (b : ℝ)) ^ 2), ← mul_assoc (1 / ((n.choose b : ℕ) : ℝ)), hcoeff_eq]
    _ ≤ (1 / ((b : ℝ) * (n : ℝ))) *
          (2 * (∑ i : Fin n, ‖g_comp i y - g_comp i x_star‖ ^ 2) +
            2 * ∑ i : Fin n, ‖g_comp i (table i) - g_comp i x_star‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (hv_le_d.trans hd_le) (by positivity)
    _ = (2 / ((b : ℝ) * (n : ℝ))) * (∑ i : Fin n, ‖g_comp i y - g_comp i x_star‖ ^ 2) +
          (2 / ((b : ℝ) * (n : ℝ))) * ∑ i : Fin n, ‖g_comp i (table i) - g_comp i x_star‖ ^ 2 := by
        ring

/-- Exact line 1682 table-contraction identity for without-replacement mini-batch SAGA
(`1 ≤ b ≤ n`). -/
theorem sagaSetTableUpdate_avg_eq {E : Type*} {n b : ℕ} (hb : 1 ≤ b) (hbn : b ≤ n)
    (table : Fin n → E) (y : E) (φ : E → ℝ) (i : Fin n) :
    (1 / ((n.choose b : ℕ) : ℝ)) *
        (∑ S : {S : Finset (Fin n) // S.card = b}, φ (sagaSetTableUpdate table S.1 y i)) =
      ((b : ℝ) / (n : ℝ)) * φ y + (1 - (b : ℝ) / (n : ℝ)) * φ (table i) := by
  have hn : 0 < n := hb.trans hbn
  have hnR : (n : ℝ) ≠ 0 := (Nat.cast_pos.2 hn).ne'
  have hchooseR : ((n.choose b : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.2 (Nat.choose_pos hbn)).ne'
  let P : Finset (Finset (Fin n)) := Finset.powersetCard b Finset.univ
  have hsub_sum : (∑ S : {S : Finset (Fin n) // S.card = b},
      φ (sagaSetTableUpdate table S.1 y i)) =
      ∑ S ∈ P, φ (sagaSetTableUpdate table S y i) :=
    (Finset.sum_subtype P (fun S ↦ by simp [P, Finset.mem_powersetCard])
      (fun S ↦ φ (sagaSetTableUpdate table S y i))).symm
  rw [hsub_sum]
  obtain ⟨hcard_hit, hrel⟩ := card_powersetCard_mem_fin hb hbn i
  have hcardP : P.card = n.choose b := by simp [P, Finset.card_powersetCard]
  have hhit_add := Finset.sum_filter_add_sum_filter_not (s := P) (p := fun S ↦ i ∈ S)
    (f := fun S ↦ φ (sagaSetTableUpdate table S y i))
  have hhit : (∑ S ∈ P.filter (fun S ↦ i ∈ S), φ (sagaSetTableUpdate table S y i)) =
      (((n - 1).choose (b - 1) : ℕ) : ℝ) * φ y :=
    (Finset.sum_congr rfl (g := fun _ ↦ φ y) fun S hS ↦ by
      simp only [sagaSetTableUpdate_def, (Finset.mem_filter.1 hS).2, ↓reduceIte]).trans
      (by rw [Finset.sum_const, hcard_hit, nsmul_eq_mul])
  have hcard_tot := Finset.card_filter_add_card_filter_not (s := P) (p := fun S ↦ i ∈ S)
  rw [hcard_hit, hcardP] at hcard_tot
  have hmiss_card : (P.filter (fun S ↦ i ∉ S)).card = n.choose b - (n - 1).choose (b - 1) := by
    omega
  have hmiss : (∑ S ∈ P.filter (fun S ↦ i ∉ S), φ (sagaSetTableUpdate table S y i)) =
      (((n.choose b : ℕ) : ℝ) - (((n - 1).choose (b - 1) : ℕ) : ℝ)) * φ (table i) :=
    (Finset.sum_congr rfl (g := fun _ ↦ φ (table i)) fun S hS ↦ by
      simp only [sagaSetTableUpdate_def, (Finset.mem_filter.1 hS).2, ↓reduceIte]).trans
      (by rw [Finset.sum_const, hmiss_card, nsmul_eq_mul, Nat.cast_sub (by omega)])
  rw [← hhit_add, hhit, hmiss]
  have hdiv : (((n - 1).choose (b - 1) : ℕ) : ℝ) / ((n.choose b : ℕ) : ℝ) = (b : ℝ) / (n : ℝ) := by
    field_simp [hchooseR, hnR]; linarith
  have h1 : (1 / ((n.choose b : ℕ) : ℝ)) *
      ((((n - 1).choose (b - 1) : ℕ) : ℝ) * φ y +
        (((n.choose b : ℕ) : ℝ) - (((n - 1).choose (b - 1) : ℕ) : ℝ)) * φ (table i)) =
      ((((n - 1).choose (b - 1) : ℕ) : ℝ) / ((n.choose b : ℕ) : ℝ)) * φ y +
        (1 - (((n - 1).choose (b - 1) : ℕ) : ℝ) / ((n.choose b : ℕ) : ℝ)) * φ (table i) := by
    field_simp [hchooseR]
  rw [h1, hdiv]

/-- Without-replacement mini-batch SAGA satisfies `SatisfiesGGC` with the exact printed constants
`c_1 = 2 / b`, `c_2 = 2 / n`, and `r = b / n` for all `1 ≤ b ≤ n`. -/
theorem sagaSet_satisfiesGGC {Ω E : Type*} [m0 : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {𝒢 : Filtration ℕ m0}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {n b : ℕ} (hb : 1 ≤ b) (hbn : b ≤ n) {L_i : Fin n → ℝ}
    {f_comp : Fin n → E → ℝ} {g_comp : Fin n → E → E} {x_star : E}
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad (L_i i) (f_comp i) (g_comp i))
    {ζ : ℕ → Ω → E} (hζ_meas : ∀ k, StronglyMeasurable[𝒢 k] (ζ k))
    (hζ_mem : ∀ k, MemLp (fun s ↦ ζ k s - x_star) 2 μ)
    {ϕ : ℕ → Ω → Fin n → E}
    (hϕ0_meas : ∀ i, StronglyMeasurable[𝒢 0] (fun s ↦ ϕ 0 s i))
    (hϕ0_mem : ∀ i, MemLp (fun s ↦ ϕ 0 s i - x_star) 2 μ)
    {batch : ℕ → Ω → {S : Finset (Fin n) // S.card = b}}
    (hbatch_meas : ∀ k, Measurable[𝒢 (k + 1)] (batch k))
    (hbatch_indep : ∀ k, Indep (𝒢 k)
      (MeasurableSpace.comap (batch k)
        (inferInstance : MeasurableSpace {S : Finset (Fin n) // S.card = b})) μ)
    (hbatch_unif : ∀ k (S : {S : Finset (Fin n) // S.card = b}),
      μ.real (batch k ⁻¹' {S}) = 1 / ((n.choose b : ℕ) : ℝ))
    (hϕ_step : ∀ k s, ϕ (k + 1) s = sagaSetTableUpdate (ϕ k s) (batch k s).1 (ζ k s)) :
    SatisfiesGGC μ 𝒢 g_comp x_star ζ
      (fun k x s ↦ sagaSetGrad g_comp (ϕ k s) (batch k s).1 x - TauCeti.finiteSumGrad g_comp x)
      (fun k ↦ (2 / ((b : ℝ) * (n : ℝ))) *
        ∑ i : Fin n, ∫ s, ‖g_comp i (ϕ k s i) - g_comp i x_star‖ ^ 2 ∂μ)
      (2 / (b : ℝ)) (2 / (n : ℝ)) ((b : ℝ) / (n : ℝ)) := by
  have hn : 0 < n := hb.trans hbn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.2 hb
  have hcard : (Fintype.card {S : Finset (Fin n) // S.card = b} : ℝ)⁻¹ =
      1 / ((n.choose b : ℕ) : ℝ) := by
    rw [Fintype.card_of_subtype (Finset.powersetCard b Finset.univ)
      (fun S ↦ by simp [Finset.mem_powersetCard]), Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, one_div]
  have hc2_eq : 2 * ((b : ℝ) / (n : ℝ)) / (b : ℝ) = 2 / (n : ℝ) := by
    field_simp [hb_pos.ne', hn_pos.ne']
  rw [← hc2_eq]
  have hϕ_reg := saga_table_reg (memB := fun (S : {S : Finset (Fin n) // S.card = b}) i ↦ i ∈ S.1)
    hζ_meas hζ_mem hϕ0_meas hϕ0_mem hbatch_meas
    (fun k s i ↦ by rw [hϕ_step k s, sagaSetTableUpdate_def])
  refine saga_generic_satisfiesGGC (memB := fun S i ↦ i ∈ S.1)
    (gradEst := fun table S y ↦ sagaSetGrad g_comp table S.1 y) hn hb hsmooth
    hζ_meas hζ_mem hϕ_reg hbatch_meas hbatch_indep
    (fun k S ↦ (hbatch_unif k S).trans hcard.symm) ?_
    (fun k s i ↦ by rw [hϕ_step k s, sagaSetTableUpdate_def])
    (fun table y ↦ by rw [hcard]; exact sagaSetGrad_avg_eq hb hbn g_comp table y)
    (fun table y ↦ by rw [hcard]; exact sagaSetGrad_variance_le hb hbn g_comp table x_star y)
    (by positivity) ((div_le_one hn_pos).2 (Nat.cast_le.2 hbn))
    (fun table y φ i ↦ by
      rw [hcard]; exact sagaSetTableUpdate_avg_eq hb hbn table y φ i)
  intro k S
  have heq : (fun s ↦
      sagaSetGrad g_comp (ϕ k s) S.1 (ζ k s) - TauCeti.finiteSumGrad g_comp (ζ k s)) =
      fun s ↦
        (1 / (S.1.card : ℝ)) • (∑ j ∈ S.1,
          ((g_comp j (ζ k s) - g_comp j x_star) -
            (g_comp j (ϕ k s j) - g_comp j x_star))) -
        (1 / (n : ℝ)) • ∑ i : Fin n,
          ((g_comp i (ζ k s) - g_comp i x_star) -
            (g_comp i (ϕ k s i) - g_comp i x_star)) := by
    ext s; rw [sagaSetGrad_def, TauCeti.finiteSumGrad_def]
    simp only [sub_sub_sub_cancel_right, Finset.sum_sub_distrib, smul_sub, one_div]; abel
  rw [heq]
  exact saga_errU_reg_of_finset (𝒢.le k) hsmooth (hζ_meas k) (hζ_mem k) (hϕ_reg k) S.1 id
    (1 / (S.1.card : ℝ)) (1 / (n : ℝ))

end SAGA

end Papers.arxiv_2006_06782
end
