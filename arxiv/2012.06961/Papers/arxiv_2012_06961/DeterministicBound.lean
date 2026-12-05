module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiashuo Jiang, Xiaocheng Li, Jiawei Zhang,
   "Online Stochastic Optimization with Wasserstein Based Non-stationarity", arXiv:2012.06961,
   https://arxiv.org/abs/2012.06961. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_06961.Model

import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Deterministic Upper Bound `(PUB)` and Lemma `upper1`

Formalizes the fluid / deterministic upper bound relaxation `(PUB)` and proves Lemma `upper1`
(`E[R_T^*] ≤ R_T^{\mathrm{UB}}`) via conditional expectation and Jensen's inequality for
`arXiv:2012.06961`.

## Main declarations

* `pubFeasible`, `pubObj`, `pubVal`, `pubObj_le_pubVal`
* `expected_reward_le_pubVal`, `expected_policyReward_le_pubVal`, `expected_offlineOptVal_le_pubVal`

## Source correspondence

Formalizes Section 3.1 (`\eqref{PUB}`, Lemma `\ref{upper1}`) and Appendix proof of Lemma
`\ref{upper1}` of `arXiv:2012.06961`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Set Filter
open scoped Topology

namespace Papers.arxiv_2012_06961

/-- Feasibility for the deterministic upper bound `(PUB)`: measurable maps `x_t : Θ → X` satisfying
the expected capacity constraints `∑ t, ∫ g_i(x_t(θ); θ) dP_t(θ) ≤ c_i`. -/
def pubFeasible {k m T : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    (X : Set (Fin k → ℝ)) (g : (Fin k → ℝ) → Θ → Fin m → ℝ)
    (c : Fin m → ℝ) (P : Fin T → Measure Θ) (x : Fin T → Θ → Fin k → ℝ) : Prop :=
  (∀ t, Measurable (x t)) ∧ (∀ t θ, x t θ ∈ X) ∧
    ∀ i, ∑ t, ∫ θ, g (x t θ) θ i ∂(P t) ≤ c i

@[simp]
lemma pubFeasible_iff {k m T : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    {X : Set (Fin k → ℝ)} {g : (Fin k → ℝ) → Θ → Fin m → ℝ}
    {c : Fin m → ℝ} {P : Fin T → Measure Θ} {x : Fin T → Θ → Fin k → ℝ} :
    pubFeasible X g c P x ↔
      (∀ t, Measurable (x t)) ∧ (∀ t θ, x t θ ∈ X) ∧
        ∀ i, ∑ t, ∫ θ, g (x t θ) θ i ∂(P t) ≤ c i := Iff.rfl

lemma pubFeasible.measurable {k m T : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    {X : Set (Fin k → ℝ)} {g : (Fin k → ℝ) → Θ → Fin m → ℝ}
    {c : Fin m → ℝ} {P : Fin T → Measure Θ} {x : Fin T → Θ → Fin k → ℝ}
    (hx : pubFeasible X g c P x) (t : Fin T) : Measurable (x t) :=
  (pubFeasible_iff.mp hx).1 t

lemma pubFeasible.mem_X {k m T : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    {X : Set (Fin k → ℝ)} {g : (Fin k → ℝ) → Θ → Fin m → ℝ}
    {c : Fin m → ℝ} {P : Fin T → Measure Θ} {x : Fin T → Θ → Fin k → ℝ}
    (hx : pubFeasible X g c P x) (t : Fin T) (θ : Θ) : x t θ ∈ X :=
  (pubFeasible_iff.mp hx).2.1 t θ

lemma pubFeasible.sum_integral_le {k m T : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    {X : Set (Fin k → ℝ)} {g : (Fin k → ℝ) → Θ → Fin m → ℝ}
    {c : Fin m → ℝ} {P : Fin T → Measure Θ} {x : Fin T → Θ → Fin k → ℝ}
    (hx : pubFeasible X g c P x) (i : Fin m) :
    ∑ t, ∫ θ, g (x t θ) θ i ∂(P t) ≤ c i :=
  (pubFeasible_iff.mp hx).2.2 i

/-- Objective value `∑ t, ∫ f(x_t(θ); θ) dP_t(θ)` of a `(PUB)` decision map `x`. -/
noncomputable def pubObj {k T : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    (f : (Fin k → ℝ) → Θ → ℝ) (P : Fin T → Measure Θ)
    (x : Fin T → Θ → Fin k → ℝ) : ℝ :=
  ∑ t, ∫ θ, f (x t θ) θ ∂(P t)

lemma pubObj_def {k T : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    (f : (Fin k → ℝ) → Θ → ℝ) (P : Fin T → Measure Θ)
    (x : Fin T → Θ → Fin k → ℝ) :
    pubObj f P x = ∑ t, ∫ θ, f (x t θ) θ ∂(P t) := by rfl

/-- Deterministic upper bound `R_T^{\mathrm{UB}}` of `(PUB)`. -/
noncomputable def pubVal {k m T : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    (X : Set (Fin k → ℝ)) (f : (Fin k → ℝ) → Θ → ℝ)
    (g : (Fin k → ℝ) → Θ → Fin m → ℝ) (c : Fin m → ℝ) (P : Fin T → Measure Θ) : ℝ :=
  sSup (pubObj f P '' {x | pubFeasible X g c P x})

lemma pubVal_def {k m T : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    (X : Set (Fin k → ℝ)) (f : (Fin k → ℝ) → Θ → ℝ)
    (g : (Fin k → ℝ) → Θ → Fin m → ℝ) (c : Fin m → ℝ) (P : Fin T → Measure Θ) :
    pubVal X f g c P = sSup (pubObj f P '' {x | pubFeasible X g c P x}) := by rfl

section PUBProps

variable {k m T : ℕ} {Θ : Type*} [MetricSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  {X : Set (Fin k → ℝ)} {f : (Fin k → ℝ) → Θ → ℝ}
  {g : (Fin k → ℝ) → Θ → Fin m → ℝ} {q : ℝ} {c : Fin m → ℝ}

private lemma bddAbove_pubObj (h : AssumptionOne X f g q) (P : Fin T → Measure Θ)
    [∀ t, IsProbabilityMeasure (P t)] :
    BddAbove (pubObj f P '' {x | pubFeasible X g c P x}) := by
  have := h.secondCountableTopology
  refine ⟨(T : ℝ), ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [pubObj_def]
  calc ∑ t : Fin T, ∫ θ, f (x t θ) θ ∂(P t)
      ≤ ∑ _t : Fin T, (1 : ℝ) := Finset.sum_le_sum fun t _ ↦ by
        have hm : Measurable (fun θ ↦ f (x t θ) θ) :=
          measurable_comp_continuousOn_closed h.continuousOn_f_prod
            ((hx.measurable t).prodMk measurable_id) fun θ ↦ ⟨hx.mem_X t θ, mem_univ _⟩
        have hint : Integrable (fun θ ↦ f (x t θ) θ) (P t) :=
          Integrable.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun θ ↦ by
            simpa [Real.norm_eq_abs] using h.abs_f_le_one _ (hx.mem_X t θ) θ)
        simpa using integral_mono hint (integrable_const (1 : ℝ))
          fun θ ↦ (le_abs_self _).trans (h.abs_f_le_one _ (hx.mem_X t θ) θ)
    _ = (T : ℝ) := by simp

/-- Every `(PUB)`-feasible decision map has objective value at most `pubVal`. -/
theorem pubObj_le_pubVal (h : AssumptionOne X f g q) (P : Fin T → Measure Θ)
    [∀ t, IsProbabilityMeasure (P t)] {x : Fin T → Θ → Fin k → ℝ}
    (hx : pubFeasible X g c P x) :
    pubObj f P x ≤ pubVal X f g c P :=
  le_csSup (bddAbove_pubObj h P) ⟨x, hx, rfl⟩

/-- Any measurable offline-feasible map `xs : (Fin T → Θ) → Fin T → ℝ^k` has expected reward at
most `pubVal X f g c P` via conditional expectation and Jensen's inequality. -/
theorem expected_reward_le_pubVal (h : AssumptionOne X f g q)
    (P : Fin T → Measure Θ) [∀ t, IsProbabilityMeasure (P t)]
    {xs : (Fin T → Θ) → Fin T → Fin k → ℝ} (hxs_meas : Measurable xs)
    (hxs_feas : ∀ H, offlineFeasible X g c H (xs H)) :
    ∫ H, policyReward f H (xs H) ∂(Measure.pi P) ≤ pubVal X f g c P := by
  classical
  have := h.secondCountableTopology
  obtain ⟨R, hR_nonneg, hR_X⟩ : ∃ R ≥ 0, ∀ x ∈ X, ‖x‖ ≤ R := by
    obtain ⟨R, hR⟩ := h.compact_X.isBounded.subset_closedBall (0 : Fin k → ℝ)
    refine ⟨max R 0, le_max_right _ _, fun x hx ↦ ?_⟩
    have hdx : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hx
    exact hdx.trans (le_max_left _ _)
  let xBar : Fin T → Θ → Fin k → ℝ :=
    fun t θ ↦ ∫ H', xs (Function.update H' t θ) t ∂(Measure.pi P)
  have hupd_meas (t : Fin T) :
      Measurable (fun z : (Fin T → Θ) × Θ ↦ Function.update z.1 t z.2) :=
    Measurable.of_eval fun s ↦ by
      by_cases hst : s = t
      · subst hst; simpa using measurable_snd
      · simp only [Function.update_of_ne hst]
        exact (measurable_pi_apply s).comp measurable_fst
  have hxBar_meas : ∀ t, Measurable (xBar t) := fun t ↦ by
    have hcomp : StronglyMeasurable (fun z : (Fin T → Θ) × Θ ↦ xs (Function.update z.1 t z.2) t) :=
      ((measurable_pi_apply t).comp (hxs_meas.comp (hupd_meas t))).stronglyMeasurable
    exact hcomp.integral_prod_left.measurable
  have hxs_int_t (t : Fin T) (θ : Θ) :
      Integrable (fun H' ↦ xs (Function.update H' t θ) t) (Measure.pi P) := by
    have hm : Measurable (fun H' ↦ xs (Function.update H' t θ) t) :=
      (measurable_pi_apply t).comp (hxs_meas.comp
        ((hupd_meas t).comp (measurable_id.prodMk measurable_const)))
    exact Integrable.of_bound hm.aestronglyMeasurable R
      (Eventually.of_forall fun H' ↦ hR_X _ ((hxs_feas _).mem_X t))
  have hxBar_mem : ∀ t θ, xBar t θ ∈ X := fun t θ ↦
    h.convex_X.integral_mem h.isClosed_X
      (Eventually.of_forall fun H' ↦ (hxs_feas _).mem_X t) (hxs_int_t t θ)
  have hFubini (t : Fin T) (φ : (Fin k → ℝ) → Θ → ℝ)
      (hφ_cont : ContinuousOn (fun p : (Fin k → ℝ) × Θ ↦ φ p.1 p.2) (X ×ˢ Set.univ))
      {B : ℝ} (hφ_bdd : ∀ x ∈ X, ∀ θ, |φ x θ| ≤ B) :
      ∫ H, φ (xs H t) (H t) ∂(Measure.pi P) =
        ∫ θ, (∫ H', φ (xs (Function.update H' t θ) t) θ ∂(Measure.pi P)) ∂(P t) := by
    have hm_pair : Measurable (fun z : (Fin T → Θ) × Θ ↦
        φ (xs (Function.update z.1 t z.2) t) z.2) :=
      measurable_comp_continuousOn_closed hφ_cont
        (((measurable_pi_apply t).comp (hxs_meas.comp (hupd_meas t))).prodMk measurable_snd)
        fun z ↦ ⟨(hxs_feas _).mem_X t, mem_univ _⟩
    have hm_H : Measurable (fun H : Fin T → Θ ↦ φ (xs H t) (H t)) :=
      measurable_comp_continuousOn_closed hφ_cont
        (((measurable_pi_apply t).comp hxs_meas).prodMk (measurable_pi_apply t))
        fun H ↦ ⟨(hxs_feas H).mem_X t, mem_univ _⟩
    have hint_prod : Integrable (fun z : (Fin T → Θ) × Θ ↦
        φ (xs (Function.update z.1 t z.2) t) z.2) ((Measure.pi P).prod (P t)) :=
      Integrable.of_bound hm_pair.aestronglyMeasurable B (Eventually.of_forall fun z ↦ by
        simpa [Real.norm_eq_abs] using hφ_bdd _ ((hxs_feas _).mem_X t) z.2)
    calc ∫ H, φ (xs H t) (H t) ∂(Measure.pi P)
        = ∫ H, φ (xs H t) (H t) ∂(((Measure.pi P).prod (P t)).map
            (fun z : (Fin T → Θ) × Θ ↦ Function.update z.1 t z.2)) := by
          rw [measure_pi_map_update P t]
      _ = ∫ z, φ (xs (Function.update z.1 t z.2) t) z.2 ∂((Measure.pi P).prod (P t)) := by
          rw [integral_map (hupd_meas t).aemeasurable hm_H.aestronglyMeasurable]
          simp only [Function.update_self]
      _ = ∫ θ, (∫ H', φ (xs (Function.update H' t θ) t) θ ∂(Measure.pi P)) ∂(P t) :=
          integral_prod_symm _ hint_prod
  have hcap_feas : ∀ i : Fin m, ∑ t : Fin T, ∫ θ, g (xBar t θ) θ i ∂(P t) ≤ c i := fun i ↦ by
    have hle_t : ∀ t : Fin T,
        ∫ θ, g (xBar t θ) θ i ∂(P t) ≤ ∫ H, g (xs H t) (H t) i ∂(Measure.pi P) := fun t ↦ by
      rw [hFubini t (fun x θ ↦ g x θ i) (h.continuousOn_g_prod i) (B := 1) (fun x hx θ ↦ by
        rw [abs_of_nonneg (h.g_nonneg x hx θ i)]; exact h.g_le_one x hx θ i)]
      have hm_lhs : Measurable (fun θ ↦ g (xBar t θ) θ i) :=
        measurable_comp_continuousOn_closed (h.continuousOn_g_prod i)
          ((hxBar_meas t).prodMk measurable_id) fun θ ↦ ⟨hxBar_mem t θ, mem_univ _⟩
      have hint_lhs : Integrable (fun θ ↦ g (xBar t θ) θ i) (P t) :=
        Integrable.of_bound hm_lhs.aestronglyMeasurable 1 (Eventually.of_forall fun θ ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (h.g_nonneg _ (hxBar_mem t θ) θ i)]
          exact h.g_le_one _ (hxBar_mem t θ) θ i)
      have hm_prod : Measurable (fun z : (Fin T → Θ) × Θ ↦
          g (xs (Function.update z.1 t z.2) t) z.2 i) :=
        measurable_comp_continuousOn_closed (h.continuousOn_g_prod i)
          (((measurable_pi_apply t).comp (hxs_meas.comp (hupd_meas t))).prodMk measurable_snd)
          fun z ↦ ⟨(hxs_feas _).mem_X t, mem_univ _⟩
      have hint_prod : Integrable (fun z : (Fin T → Θ) × Θ ↦
          g (xs (Function.update z.1 t z.2) t) z.2 i) ((Measure.pi P).prod (P t)) :=
        Integrable.of_bound hm_prod.aestronglyMeasurable 1 (Eventually.of_forall fun z ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (h.g_nonneg _ ((hxs_feas _).mem_X t) z.2 i)]
          exact h.g_le_one _ ((hxs_feas _).mem_X t) z.2 i)
      refine integral_mono hint_lhs hint_prod.integral_prod_right fun θ ↦ ?_
      have hm_g : Measurable (fun H' ↦ g (xs (Function.update H' t θ) t) θ i) :=
        measurable_comp_continuousOn_closed (h.continuousOn_g_prod i)
          (((measurable_pi_apply t).comp (hxs_meas.comp
            ((hupd_meas t).comp (measurable_id.prodMk measurable_const)))).prodMk measurable_const)
          fun H' ↦ ⟨(hxs_feas _).mem_X t, mem_univ _⟩
      have hint_g : Integrable (fun H' ↦ g (xs (Function.update H' t θ) t) θ i) (Measure.pi P) :=
        Integrable.of_bound hm_g.aestronglyMeasurable 1 (Eventually.of_forall fun H' ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (h.g_nonneg _ ((hxs_feas _).mem_X t) θ i)]
          exact h.g_le_one _ ((hxs_feas _).mem_X t) θ i)
      exact (h.convex_g θ i).map_integral_le (h.cont_g θ i) h.isClosed_X
        (Eventually.of_forall fun H' ↦ (hxs_feas _).mem_X t) (hxs_int_t t θ) hint_g
    have hint_gH : ∀ t : Fin T, Integrable (fun H ↦ g (xs H t) (H t) i) (Measure.pi P) := fun t ↦
      Integrable.of_bound
        (measurable_comp_continuousOn_closed (h.continuousOn_g_prod i)
          (((measurable_pi_apply t).comp hxs_meas).prodMk (measurable_pi_apply t))
          fun H ↦ ⟨(hxs_feas H).mem_X t, mem_univ _⟩).aestronglyMeasurable 1
        (Eventually.of_forall fun H ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (h.g_nonneg _ ((hxs_feas H).mem_X t) (H t) i)]
          exact h.g_le_one _ ((hxs_feas H).mem_X t) (H t) i)
    calc ∑ t : Fin T, ∫ θ, g (xBar t θ) θ i ∂(P t)
        ≤ ∑ t : Fin T, ∫ H, g (xs H t) (H t) i ∂(Measure.pi P) :=
          Finset.sum_le_sum fun t _ ↦ hle_t t
      _ = ∫ H, (∑ t : Fin T, g (xs H t) (H t) i) ∂(Measure.pi P) :=
          (integral_finsetSum Finset.univ fun t _ ↦ hint_gH t).symm
      _ ≤ ∫ _H, c i ∂(Measure.pi P) :=
          integral_mono (integrable_finsetSum Finset.univ fun t _ ↦ hint_gH t)
            (integrable_const (c i)) fun H ↦ (hxs_feas H).sum_g_le i
      _ = c i := by simp
  have hxBar_feas : pubFeasible X g c P xBar := ⟨hxBar_meas, hxBar_mem, hcap_feas⟩
  have hobj_le : ∫ H, policyReward f H (xs H) ∂(Measure.pi P) ≤ pubObj f P xBar := by
    have hint_fH : ∀ t : Fin T, Integrable (fun H ↦ f (xs H t) (H t)) (Measure.pi P) := fun t ↦
      Integrable.of_bound
        (measurable_comp_continuousOn_closed h.continuousOn_f_prod
          (((measurable_pi_apply t).comp hxs_meas).prodMk (measurable_pi_apply t))
          fun H ↦ ⟨(hxs_feas H).mem_X t, mem_univ _⟩).aestronglyMeasurable 1
        (Eventually.of_forall fun H ↦ by
          simpa [Real.norm_eq_abs] using h.abs_f_le_one _ ((hxs_feas H).mem_X t) (H t))
    have hfun : (fun H ↦ policyReward f H (xs H)) = fun H ↦ ∑ t : Fin T, f (xs H t) (H t) :=
      funext fun H ↦ policyReward_def f H (xs H)
    rw [hfun, integral_finsetSum Finset.univ fun t _ ↦ hint_fH t, pubObj_def]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    rw [hFubini t f h.continuousOn_f_prod (B := 1) h.abs_f_le_one]
    have hm_rhs : Measurable (fun θ ↦ f (xBar t θ) θ) :=
      measurable_comp_continuousOn_closed h.continuousOn_f_prod
        ((hxBar_meas t).prodMk measurable_id) fun θ ↦ ⟨hxBar_mem t θ, mem_univ _⟩
    have hint_rhs : Integrable (fun θ ↦ f (xBar t θ) θ) (P t) :=
      Integrable.of_bound hm_rhs.aestronglyMeasurable 1 (Eventually.of_forall fun θ ↦ by
        simpa [Real.norm_eq_abs] using h.abs_f_le_one _ (hxBar_mem t θ) θ)
    have hm_prod : Measurable (fun z : (Fin T → Θ) × Θ ↦
        f (xs (Function.update z.1 t z.2) t) z.2) :=
      measurable_comp_continuousOn_closed h.continuousOn_f_prod
        (((measurable_pi_apply t).comp (hxs_meas.comp (hupd_meas t))).prodMk measurable_snd)
        fun z ↦ ⟨(hxs_feas _).mem_X t, mem_univ _⟩
    have hint_prod : Integrable (fun z : (Fin T → Θ) × Θ ↦
        f (xs (Function.update z.1 t z.2) t) z.2) ((Measure.pi P).prod (P t)) :=
      Integrable.of_bound hm_prod.aestronglyMeasurable 1 (Eventually.of_forall fun z ↦ by
        simpa [Real.norm_eq_abs] using h.abs_f_le_one _ ((hxs_feas _).mem_X t) z.2)
    refine integral_mono hint_prod.integral_prod_right hint_rhs fun θ ↦ ?_
    have hm_f : Measurable (fun H' ↦ f (xs (Function.update H' t θ) t) θ) :=
      measurable_comp_continuousOn_closed h.continuousOn_f_prod
        (((measurable_pi_apply t).comp (hxs_meas.comp
          ((hupd_meas t).comp (measurable_id.prodMk measurable_const)))).prodMk measurable_const)
        fun H' ↦ ⟨(hxs_feas _).mem_X t, mem_univ _⟩
    have hint_f : Integrable (fun H' ↦ f (xs (Function.update H' t θ) t) θ) (Measure.pi P) :=
      Integrable.of_bound hm_f.aestronglyMeasurable 1 (Eventually.of_forall fun H' ↦ by
        simpa [Real.norm_eq_abs] using h.abs_f_le_one _ ((hxs_feas _).mem_X t) θ)
    exact (h.concave_f θ).le_map_integral (h.cont_f θ) h.isClosed_X
      (Eventually.of_forall fun H' ↦ (hxs_feas _).mem_X t) (hxs_int_t t θ) hint_f
  exact hobj_le.trans (pubObj_le_pubVal h P hxBar_feas)

/-- Expected reward of any causal policy is bounded above by the deterministic upper bound
`pubVal`. -/
theorem expected_policyReward_le_pubVal (h : AssumptionOne X f g q)
    (P : Fin T → Measure Θ) [∀ t, IsProbabilityMeasure (P t)]
    (π : CausalPolicy X g c (T := T)) :
    ∫ H, policyReward f H (π.act H) ∂(Measure.pi P) ≤ pubVal X f g c P :=
  expected_reward_le_pubVal h P (Measurable.of_eval π.measurable_act) π.feasible

/-- **Lemma `upper1`**: the deterministic upper bound `R_T^{\mathrm{UB}}` upper-bounds the expected
offline optimal value `E[R_T^*]`. -/
theorem expected_offlineOptVal_le_pubVal (h : AssumptionOne X f g q) (hc : ∀ i, 0 ≤ c i)
    (P : Fin T → Measure Θ) [∀ t, IsProbabilityMeasure (P t)] :
    ∫ H, offlineOptVal X f g c H ∂(Measure.pi P) ≤ pubVal X f g c P := by
  obtain ⟨xs, hxs_meas, hxs_opt⟩ := exists_measurable_offlineOptimal (T := T) h hc
  have heq : (fun H ↦ offlineOptVal X f g c H) = fun H ↦ policyReward f H (xs H) :=
    funext fun H ↦ (hxs_opt H).2.symm
  rw [heq]
  exact expected_reward_le_pubVal h P hxs_meas (fun H ↦ (hxs_opt H).1)

end PUBProps

end Papers.arxiv_2012_06961
