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

public import Papers.arxiv_2012_06961.RandomRewardBounds

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Random Reward and Consumption Extension (Section 6.4)

Formalizes the stochastic reward and budget-consumption extension of `IGD(γ)` in Section 6.4 and
Appendix D of `arXiv:2012.06961`,
building on `RandomRewardBase` and `RandomRewardBounds`.

## Main declarations

* Expected dual integrability and Fubini identity: `integrable_dualLt_randIgdPrice`.
* Master expected-dual regret bound: `randIgd_expected_sub_dualLt_le`.
* Main regret bounds: `thm_random`, `thm_random_O_sqrt`, `coro_random`, `coro_random_O_max`, and
  `coro_random_ugd`.

## Source correspondence

Formalizes Section 6.4 (, `\eqref{eqn:Lrandom}`, `\eqref{eqn:randomgamma}`,
`\eqref{eqn:randomtildex}`, Theorem `\ref{thm:random}`, `\eqref{eqn:distancerandom}`, Corollary
`\ref{coro:random}`, and the uninformative remark) and Appendix proof
of `arXiv:2012.06961`.

## Formalization Notes

Inherits `ZeroActionNonneg` (`f(0; θ, ξ) ≥ 0` and `f̂(0; θ) ≥ 0`) from `Model` and
`KnownDistribution`, and selects optimal budget allocations via
`exists_dualL_minimizer_and_optimalAllocation` to cover non-differentiable dual minimizers.
-/

public section

open MeasureTheory Set Filter
open scoped Topology

namespace Papers.arxiv_2012_06961

section RandIGDMain

variable {k m T : ℕ} {Θ Ξ : Type*}
  [MetricSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ] [MeasurableSpace Ξ]
  {ν : Measure Ξ} {X : Set (Fin k → ℝ)}
  {fRand : (Fin k → ℝ) → Θ → Ξ → ℝ}
  {gRand : (Fin k → ℝ) → Θ → Ξ → Fin m → ℝ} {q : ℝ}

/-- Integrability of `H ↦ dualLt X f̂ ĝ (γ t) (P t) (randIgdPrice ... t.1 H)`. -/
theorem integrable_dualLt_randIgdPrice [IsProbabilityMeasure ν]
    (h : RandomRewardAssumption ν X fRand gRand q) (c : Fin m → ℝ)
    (P : Fin T → Measure Θ) [∀ t, IsProbabilityMeasure (P t)]
    (γ : Fin T → Fin m → ℝ) {xSel : (Fin m → ℝ) → Θ → Fin k → ℝ}
    (hxSel_meas : Measurable (Function.uncurry xSel))
    (hxSel_mem : ∀ p θ, xSel p θ ∈ X) (t : Fin T) :
    Integrable
      (fun H ↦ dualLt X (expectedF ν fRand) (expectedG ν gRand) (γ t) (P t)
        (randIgdPrice gRand c γ xSel t.1 H))
      (Measure.pi fun s ↦ (P s).prod ν) := by
  have hp_meas : Measurable (randIgdPrice gRand c γ xSel t.1) :=
    measurable_randIgdPrice h c γ hxSel_meas t.1
  have hcont : Continuous (dualLt X (expectedF ν fRand) (expectedG ν gRand) (γ t) (P t)) := by
    have hfun : dualLt X (expectedF ν fRand) (expectedG ν gRand) (γ t) (P t) =
        fun p ↦ (∑ i : Fin m, γ t i * p i) +
          dualLQ X (expectedF ν fRand) (expectedG ν gRand) (P t) p :=
      funext fun p ↦ dualLt_def _ _ _ (γ t) (P t) p
    rw [hfun]
    exact (continuous_finsetSum Finset.univ fun i _ ↦
      continuous_const.mul (continuous_apply i)).add (continuous_dualLQ h.assumptionOne_hat (P t))
  let B : Fin m → ℝ := fun i ↦ ∑ s : Fin T, (1 / Real.sqrt (T : ℝ)) * (1 + |γ s i|)
  have hp_abs : ∀ (H : Fin T → Θ × Ξ) (i : Fin m),
      |randIgdPrice gRand c γ xSel t.1 H i| ≤ B i := fun H i ↦ by
    rw [abs_of_nonneg (randIgdPrice_nonneg t.1 H i)]
    exact randIgdPrice_le_step_sum h c γ hxSel_mem t.1 H i
  refine Integrable.of_bound (hcont.measurable.comp hp_meas).aestronglyMeasurable
    ((∑ i : Fin m, |γ t i| * B i) + (1 + ∑ i : Fin m, B i))
    (Eventually.of_forall fun H ↦ ?_)
  rw [Real.norm_eq_abs, dualLt_def]
  have h1 : |∑ i : Fin m, γ t i * randIgdPrice gRand c γ xSel t.1 H i| ≤
      ∑ i : Fin m, |γ t i| * B i :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hp_abs H i) (abs_nonneg _))
  have h2 : |dualLQ X (expectedF ν fRand) (expectedG ν gRand) (P t)
      (randIgdPrice gRand c γ xSel t.1 H)| ≤ 1 + ∑ i : Fin m, B i := by
    rw [dualLQ_def]
    calc |∫ θ, dualH X (expectedF ν fRand) (expectedG ν gRand)
            (randIgdPrice gRand c γ xSel t.1 H) θ ∂(P t)|
        ≤ ∫ θ, |dualH X (expectedF ν fRand) (expectedG ν gRand)
            (randIgdPrice gRand c γ xSel t.1 H) θ| ∂(P t) := abs_integral_le_integral_abs
      _ ≤ ∫ _θ, (1 + ∑ i : Fin m, B i) ∂(P t) :=
          integral_mono (integrable_dualH h.assumptionOne_hat _ (P t)).abs (integrable_const _)
            fun θ ↦ (abs_dualH_le h.assumptionOne_hat _ θ).trans
              (add_le_add le_rfl (Finset.sum_le_sum fun i _ ↦ hp_abs H i))
      _ = 1 + ∑ i : Fin m, B i := by simp
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

/-- Fubini identity for random-outcome `IGD(γ)`: integrating out `(θ_t, ξ_t)` relates `dualLt` to
the realized virtual reward `fRand` and dual-weighted realized consumption gap `γ_t - gRand`. -/
private lemma integral_dualLt_sub_fRand_eq [IsProbabilityMeasure ν]
    (h : RandomRewardAssumption ν X fRand gRand q) (c : Fin m → ℝ)
    (P : Fin T → Measure Θ) [∀ t, IsProbabilityMeasure (P t)]
    (γ : Fin T → Fin m → ℝ) {xSel : (Fin m → ℝ) → Θ → Fin k → ℝ}
    (hxSel_meas : Measurable (Function.uncurry xSel))
    (hxSel_mem : ∀ p θ, xSel p θ ∈ X)
    (hxSel_opt : ∀ p θ,
      expectedF ν fRand (xSel p θ) θ -
        ∑ j : Fin m, p j * expectedG ν gRand (xSel p θ) θ j =
        dualH X (expectedF ν fRand) (expectedG ν gRand) p θ)
    (t : Fin T) :
    (∫ H, dualLt X (expectedF ν fRand) (expectedG ν gRand) (γ t) (P t)
        (randIgdPrice gRand c γ xSel t.1 H) ∂(Measure.pi fun s ↦ (P s).prod ν)) -
      (∫ H, fRand (randIgdVirtualAction gRand c γ xSel H t) (H t).1 (H t).2
        ∂(Measure.pi fun s ↦ (P s).prod ν)) =
      ∫ H, ∑ i : Fin m, randIgdPrice gRand c γ xSel t.1 H i *
        (γ t i - gRand (randIgdVirtualAction gRand c γ xSel H t) (H t).1 (H t).2 i)
        ∂(Measure.pi fun s ↦ (P s).prod ν) := by
  classical
  let μ : Measure (Fin T → Θ × Ξ) := Measure.pi fun s ↦ (P s).prod ν
  let p_t : (Fin T → Θ × Ξ) → Fin m → ℝ := randIgdPrice gRand c γ xSel t.1
  let B : Fin m → ℝ := fun i ↦ ∑ s : Fin T, (1 / Real.sqrt (T : ℝ)) * (1 + |γ s i|)
  have hp_meas : Measurable p_t := measurable_randIgdPrice h c γ hxSel_meas t.1
  have hp_abs : ∀ (H : Fin T → Θ × Ξ) (i : Fin m), |p_t H i| ≤ B i := fun H i ↦ by
    rw [abs_of_nonneg (randIgdPrice_nonneg t.1 H i)]
    exact randIgdPrice_le_step_sum h c γ hxSel_mem t.1 H i
  let u : (Fin T → Θ × Ξ) × (Θ × Ξ) → Fin T → Θ × Ξ := fun z ↦ Function.update z.1 t z.2
  have hu_meas : Measurable u :=
    Measurable.of_eval fun s ↦ by
      by_cases hst : s = t
      · subst hst; simpa [u] using measurable_snd
      · simp only [u, Function.update_of_ne hst]
        exact (measurable_pi_apply s).comp measurable_fst
  have hxT_m := measurable_randIgdVirtualAction h c γ hxSel_meas t
  have hθ_m : Measurable (fun H : Fin T → Θ × Ξ ↦ (H t).1) :=
    measurable_fst.comp (measurable_pi_apply t)
  have hξ_m : Measurable (fun H : Fin T → Θ × Ξ ↦ (H t).2) :=
    measurable_snd.comp (measurable_pi_apply t)
  let G : (Fin T → Θ × Ξ) → ℝ := fun H ↦
    fRand (randIgdVirtualAction gRand c γ xSel H t) (H t).1 (H t).2 -
      ∑ i : Fin m, p_t H i * gRand (randIgdVirtualAction gRand c γ xSel H t) (H t).1 (H t).2 i
  have hf_m : Measurable (fun H ↦
      fRand (randIgdVirtualAction gRand c γ xSel H t) (H t).1 (H t).2) :=
    h.meas_fRand.comp ((hxT_m.prodMk hθ_m).prodMk hξ_m)
  have hpg_m : ∀ i : Fin m, Measurable (fun H ↦
      p_t H i * gRand (randIgdVirtualAction gRand c γ xSel H t) (H t).1 (H t).2 i) := fun i ↦
    ((measurable_pi_apply i).comp hp_meas).mul
      ((h.meas_gRand i).comp ((hxT_m.prodMk hθ_m).prodMk hξ_m))
  have hG_m : Measurable G := hf_m.sub (Finset.measurable_sum Finset.univ fun i _ ↦ hpg_m i)
  have hf_int : Integrable (fun H ↦
      fRand (randIgdVirtualAction gRand c γ xSel H t) (H t).1 (H t).2) μ :=
    Integrable.of_bound hf_m.aestronglyMeasurable 1 (Eventually.of_forall fun H ↦ by
      simpa [Real.norm_eq_abs] using h.abs_fRand_le_one _
        (randIgdVirtualAction_mem_X hxSel_mem H t) (H t).1 (H t).2)
  have hpg_int : ∀ i : Fin m, Integrable (fun H ↦
      p_t H i * gRand (randIgdVirtualAction gRand c γ xSel H t) (H t).1 (H t).2 i) μ := fun i ↦
    Integrable.of_bound (hpg_m i).aestronglyMeasurable (B i) (Eventually.of_forall fun H ↦ by
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (h.gRand_nonneg _ (randIgdVirtualAction_mem_X hxSel_mem H t) _ _ i)]
      exact (mul_le_of_le_one_right (abs_nonneg _)
        (h.gRand_le_one _ (randIgdVirtualAction_mem_X hxSel_mem H t) _ _ i)).trans (hp_abs H i))
  have hlin_int : Integrable (fun H ↦ ∑ i : Fin m, γ t i * p_t H i) μ :=
    integrable_finsetSum Finset.univ fun i _ ↦
      (Integrable.of_bound ((measurable_pi_apply i).comp hp_meas).aestronglyMeasurable (B i)
        (Eventually.of_forall fun H ↦ by simpa [Real.norm_eq_abs] using hp_abs H i)).const_mul _
  have hLQ_int : Integrable (fun H ↦
      dualLQ X (expectedF ν fRand) (expectedG ν gRand) (P t) (p_t H)) μ := by
    have heq : (fun H ↦ dualLQ X (expectedF ν fRand) (expectedG ν gRand) (P t) (p_t H)) =
        fun H ↦ dualLt X (expectedF ν fRand) (expectedG ν gRand) (γ t) (P t) (p_t H) -
          ∑ i : Fin m, γ t i * p_t H i := funext fun H ↦ by rw [dualLt_def]; ring
    rw [heq]
    exact (integrable_dualLt_randIgdPrice h c P γ hxSel_meas hxSel_mem t).sub hlin_int
  let Ψ : (Fin T → Θ × Ξ) × (Θ × Ξ) → ℝ := fun z ↦
    fRand (xSel (p_t z.1) z.2.1) z.2.1 z.2.2 -
      ∑ i : Fin m, p_t z.1 i * gRand (xSel (p_t z.1) z.2.1) z.2.1 z.2.2 i
  have hΨ_m : Measurable Ψ := by
    have hp1 : Measurable (fun z : (Fin T → Θ × Ξ) × (Θ × Ξ) ↦ p_t z.1) :=
      hp_meas.comp measurable_fst
    have hθ2 : Measurable (fun z : (Fin T → Θ × Ξ) × (Θ × Ξ) ↦ z.2.1) :=
      measurable_fst.comp measurable_snd
    have hξ2 : Measurable (fun z : (Fin T → Θ × Ξ) × (Θ × Ξ) ↦ z.2.2) :=
      measurable_snd.comp measurable_snd
    have hx2 : Measurable (fun z : (Fin T → Θ × Ξ) × (Θ × Ξ) ↦ xSel (p_t z.1) z.2.1) :=
      hxSel_meas.comp (hp1.prodMk hθ2)
    exact (h.meas_fRand.comp ((hx2.prodMk hθ2).prodMk hξ2)).sub
      (Finset.measurable_sum Finset.univ fun i _ ↦
        ((measurable_pi_apply i).comp hp1).mul
          ((h.meas_gRand i).comp ((hx2.prodMk hθ2).prodMk hξ2)))
  have hΨ_bd : ∀ z : (Fin T → Θ × Ξ) × (Θ × Ξ), |Ψ z| ≤ 1 + ∑ i : Fin m, B i := fun z ↦ by
    dsimp only [Ψ]
    calc |fRand (xSel (p_t z.1) z.2.1) z.2.1 z.2.2 -
            ∑ i : Fin m, p_t z.1 i * gRand (xSel (p_t z.1) z.2.1) z.2.1 z.2.2 i|
        ≤ |fRand (xSel (p_t z.1) z.2.1) z.2.1 z.2.2| +
            |∑ i : Fin m, p_t z.1 i * gRand (xSel (p_t z.1) z.2.1) z.2.1 z.2.2 i| := abs_sub _ _
      _ ≤ 1 + ∑ i : Fin m, |p_t z.1 i * gRand (xSel (p_t z.1) z.2.1) z.2.1 z.2.2 i| :=
          add_le_add (h.abs_fRand_le_one _ (hxSel_mem _ _) _ _) (Finset.abs_sum_le_sum_abs _ _)
      _ ≤ 1 + ∑ i : Fin m, B i := add_le_add le_rfl (Finset.sum_le_sum fun i _ ↦ by
          rw [abs_mul, abs_of_nonneg (h.gRand_nonneg _ (hxSel_mem _ _) _ _ i)]
          exact (mul_le_of_le_one_right (abs_nonneg _)
            (h.gRand_le_one _ (hxSel_mem _ _) _ _ i)).trans (hp_abs z.1 i))
  have hΨ_int : Integrable Ψ (μ.prod ((P t).prod ν)) :=
    Integrable.of_bound hΨ_m.aestronglyMeasurable (1 + ∑ i : Fin m, B i)
      (Eventually.of_forall fun z ↦ by simpa [Real.norm_eq_abs] using hΨ_bd z)
  have hLQ_eq : ∫ H, dualLQ X (expectedF ν fRand) (expectedG ν gRand) (P t) (p_t H) ∂μ =
      ∫ H, G H ∂μ := by
    symm
    calc ∫ H, G H ∂μ
        = ∫ H, G H ∂((μ.prod ((P t).prod ν)).map u) := by
          rw [measure_pi_map_update (fun s ↦ (P s).prod ν) t]
      _ = ∫ z, G (u z) ∂(μ.prod ((P t).prod ν)) :=
          integral_map hu_meas.aemeasurable hG_m.aestronglyMeasurable
      _ = ∫ z, Ψ z ∂(μ.prod ((P t).prod ν)) := by
          refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
          simp only [G, Ψ, u, p_t, randIgdVirtualAction_def, randIgdPrice_update_self,
            Function.update_self]
      _ = ∫ H', (∫ w, Ψ (H', w) ∂((P t).prod ν)) ∂μ := integral_prod _ hΨ_int
      _ = ∫ H', dualLQ X (expectedF ν fRand) (expectedG ν gRand) (P t) (p_t H') ∂μ := by
          refine integral_congr_ae (Eventually.of_forall fun H' ↦ ?_)
          have hinner_int : Integrable (fun w : Θ × Ξ ↦ Ψ (H', w)) ((P t).prod ν) :=
            Integrable.of_bound
              (hΨ_m.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
              (1 + ∑ i : Fin m, B i)
              (Eventually.of_forall fun w ↦ by simpa [Real.norm_eq_abs] using hΨ_bd (H', w))
          change ∫ w : Θ × Ξ, Ψ (H', w) ∂((P t).prod ν) =
            dualLQ X (expectedF ν fRand) (expectedG ν gRand) (P t) (p_t H')
          rw [integral_prod _ hinner_int, dualLQ_def]
          refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
          have hf_ξ : Integrable (fun ξ ↦ fRand (xSel (p_t H') θ) θ ξ) ν :=
            Integrable.of_bound
              (h.meas_fRand.comp
                ((measurable_const (a := (xSel (p_t H') θ, θ))).prodMk
                  measurable_id)).aestronglyMeasurable 1
              (Eventually.of_forall fun ξ ↦ by
                simpa [Real.norm_eq_abs] using h.abs_fRand_le_one _ (hxSel_mem _ _) θ ξ)
          have hg_ξ : ∀ i : Fin m,
              Integrable (fun ξ ↦ p_t H' i * gRand (xSel (p_t H') θ) θ ξ i) ν := fun i ↦ by
            have hm_g : Measurable (fun ξ ↦ gRand (xSel (p_t H') θ) θ ξ i) :=
              (h.meas_gRand i).comp
                ((measurable_const (a := (xSel (p_t H') θ, θ))).prodMk measurable_id)
            exact (Integrable.of_bound hm_g.aestronglyMeasurable 1
              (Eventually.of_forall fun ξ ↦ by
                rw [Real.norm_eq_abs, abs_of_nonneg (h.gRand_nonneg _ (hxSel_mem _ _) θ ξ i)]
                exact h.gRand_le_one _ (hxSel_mem _ _) θ ξ i)).const_mul (p_t H' i)
          dsimp only [Ψ]
          rw [integral_sub hf_ξ (integrable_finsetSum Finset.univ fun i _ ↦ hg_ξ i),
            integral_finsetSum Finset.univ fun i _ ↦ hg_ξ i]
          simp only [integral_const_mul, ← expectedF_apply, ← expectedG_apply]
          exact hxSel_opt (p_t H') θ
  have hdt_eq : ∫ H, dualLt X (expectedF ν fRand) (expectedG ν gRand) (γ t) (P t) (p_t H) ∂μ =
      (∫ H, ∑ i : Fin m, γ t i * p_t H i ∂μ) +
        ((∫ H, fRand (randIgdVirtualAction gRand c γ xSel H t) (H t).1 (H t).2 ∂μ) -
          ∫ H, ∑ i : Fin m, p_t H i *
            gRand (randIgdVirtualAction gRand c γ xSel H t) (H t).1 (H t).2 i ∂μ) := by
    simp only [dualLt_def]
    rw [integral_add hlin_int hLQ_int, hLQ_eq]
    congr 1
    exact integral_sub hf_int (integrable_finsetSum Finset.univ fun i _ ↦ hpg_int i)
  rw [hdt_eq]
  have hrhs : (∫ H, ∑ i : Fin m, γ t i * p_t H i ∂μ) -
      ∫ H, ∑ i : Fin m, p_t H i *
        gRand (randIgdVirtualAction gRand c γ xSel H t) (H t).1 (H t).2 i ∂μ =
      ∫ H, ∑ i : Fin m, p_t H i *
        (γ t i - gRand (randIgdVirtualAction gRand c γ xSel H t) (H t).1 (H t).2 i) ∂μ := by
    rw [← integral_sub hlin_int (integrable_finsetSum Finset.univ fun i _ ↦ hpg_int i)]
    refine integral_congr_ae (Eventually.of_forall fun H ↦ ?_)
    dsimp only
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  linarith

/-- **Master random-outcome expected-dual regret bound**: for any product distribution `P` and any
allocation `γ ≥ 0` with `∑ t, γ t ≤ c` and `(∀ t, γ t i ≤ 1) ∨ (∀ t, 1 ≤ γ t i)` for every `i`,
`∑ t, E[L_t(p_t)] - E[R_T(randIgd)] ≤ (m / 2 + m q (q + 1)) √T + q m`. -/
theorem randIgd_expected_sub_dualLt_le [IsProbabilityMeasure ν]
    (h : RandomRewardAssumption ν X fRand gRand q)
    {c : Fin m → ℝ} (hc : ∀ i, 0 ≤ c i) (hT : 1 ≤ T)
    (P : Fin T → Measure Θ) [∀ t, IsProbabilityMeasure (P t)]
    {γ : Fin T → Fin m → ℝ}
    (hγ_nonneg : ∀ t i, 0 ≤ γ t i) (hγ_cap : ∀ i, ∑ t : Fin T, γ t i ≤ c i)
    (hγ_bound : ∀ i : Fin m, (∀ t : Fin T, γ t i ≤ 1) ∨ (∀ t : Fin T, 1 ≤ γ t i))
    {xSel : (Fin m → ℝ) → Θ → Fin k → ℝ}
    (hxSel_meas : Measurable (Function.uncurry xSel))
    (hxSel_mem : ∀ p θ, xSel p θ ∈ X)
    (hxSel_opt : ∀ p θ,
      expectedF ν fRand (xSel p θ) θ -
        ∑ j : Fin m, p j * expectedG ν gRand (xSel p θ) θ j =
        dualH X (expectedF ν fRand) (expectedG ν gRand) p θ) :
    (∑ t : Fin T, ∫ H, dualLt X (expectedF ν fRand) (expectedG ν gRand) (γ t) (P t)
        (randIgdPrice gRand c γ xSel t.1 H) ∂(Measure.pi fun s ↦ (P s).prod ν)) -
      (∫ H, randPolicyReward fRand H (randIgdAction gRand c γ xSel H)
        ∂(Measure.pi fun s ↦ (P s).prod ν)) ≤
      ((m : ℝ) / 2 + (m : ℝ) * q * (q + 1)) * Real.sqrt (T : ℝ) + q * (m : ℝ) := by
  let μ : Measure (Fin T → Θ × Ξ) := Measure.pi fun s ↦ (P s).prod ν
  let B : Fin m → ℝ := fun i ↦ ∑ s : Fin T, (1 / Real.sqrt (T : ℝ)) * (1 + |γ s i|)
  have hp_abs : ∀ (t : Fin T) (H : Fin T → Θ × Ξ) (i : Fin m),
      |randIgdPrice gRand c γ xSel t.1 H i| ≤ B i := fun t H i ↦ by
    rw [abs_of_nonneg (randIgdPrice_nonneg t.1 H i)]
    exact randIgdPrice_le_step_sum h c γ hxSel_mem t.1 H i
  have hint_fv : ∀ t : Fin T, Integrable (fun H ↦
      fRand (randIgdVirtualAction gRand c γ xSel H t) (H t).1 (H t).2) μ := fun t ↦ by
    have hm : Measurable (fun H ↦
        fRand (randIgdVirtualAction gRand c γ xSel H t) (H t).1 (H t).2) :=
      h.meas_fRand.comp (((measurable_randIgdVirtualAction h c γ hxSel_meas t).prodMk
        (measurable_fst.comp (measurable_pi_apply t))).prodMk
        (measurable_snd.comp (measurable_pi_apply t)))
    exact Integrable.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun H ↦ by
      simpa [Real.norm_eq_abs] using h.abs_fRand_le_one _
        (randIgdVirtualAction_mem_X (gRand := gRand) (c := c) (γ := γ) hxSel_mem H t)
        (H t).1 (H t).2)
  have hint_fa : ∀ t : Fin T, Integrable (fun H ↦
      fRand (randIgdAction gRand c γ xSel H t) (H t).1 (H t).2) μ := fun t ↦ by
    have hm : Measurable (fun H ↦ fRand (randIgdAction gRand c γ xSel H t) (H t).1 (H t).2) :=
      h.meas_fRand.comp (((measurable_randIgdAction h c γ hxSel_meas t).prodMk
        (measurable_fst.comp (measurable_pi_apply t))).prodMk
        (measurable_snd.comp (measurable_pi_apply t)))
    exact Integrable.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun H ↦ by
      simpa [Real.norm_eq_abs] using h.abs_fRand_le_one _
        (randIgdAction_mem_X h.assumptionOne_hat.zero_mem_X hxSel_mem H t) (H t).1 (H t).2)
  have hint_tel : ∀ t : Fin T, Integrable (fun H ↦
      ∑ i : Fin m, randIgdPrice gRand c γ xSel t.1 H i *
        (γ t i - gRand (randIgdVirtualAction gRand c γ xSel H t) (H t).1 (H t).2 i)) μ :=
    fun t ↦ integrable_finsetSum Finset.univ fun i _ ↦ by
      have hm : Measurable (fun H ↦ randIgdPrice gRand c γ xSel t.1 H i *
          (γ t i - gRand (randIgdVirtualAction gRand c γ xSel H t) (H t).1 (H t).2 i)) :=
        ((measurable_pi_apply i).comp (measurable_randIgdPrice h c γ hxSel_meas t.1)).mul
          (measurable_const.sub ((h.meas_gRand i).comp
            (((measurable_randIgdVirtualAction h c γ hxSel_meas t).prodMk
              (measurable_fst.comp (measurable_pi_apply t))).prodMk
              (measurable_snd.comp (measurable_pi_apply t)))))
      exact Integrable.of_bound hm.aestronglyMeasurable (B i * (|γ t i| + 1))
        (Eventually.of_forall fun H ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          have hg1 := h.gRand_le_one _
            (randIgdVirtualAction_mem_X (gRand := gRand) (c := c) (γ := γ) hxSel_mem H t)
            (H t).1 (H t).2 i
          have hg0 := h.gRand_nonneg _
            (randIgdVirtualAction_mem_X (gRand := gRand) (c := c) (γ := γ) hxSel_mem H t)
            (H t).1 (H t).2 i
          have hsub : |γ t i - gRand (randIgdVirtualAction gRand c γ xSel H t)
              (H t).1 (H t).2 i| ≤ |γ t i| + 1 :=
            (abs_sub _ _).trans (add_le_add le_rfl (by rwa [abs_of_nonneg hg0]))
          exact mul_le_mul (hp_abs t H i) hsub (abs_nonneg _)
            (le_trans (abs_nonneg _) (hp_abs t H i)))
  have hI : (∑ t : Fin T, ∫ H, dualLt X (expectedF ν fRand) (expectedG ν gRand) (γ t) (P t)
        (randIgdPrice gRand c γ xSel t.1 H) ∂μ) -
      (∑ t : Fin T, ∫ H, fRand (randIgdVirtualAction gRand c γ xSel H t) (H t).1 (H t).2 ∂μ) ≤
      (m : ℝ) * Real.sqrt (T : ℝ) / 2 := by
    rw [← Finset.sum_sub_distrib]
    rw [Finset.sum_congr rfl fun t _ ↦
      integral_dualLt_sub_fRand_eq h c P γ hxSel_meas hxSel_mem hxSel_opt t]
    rw [← integral_finsetSum Finset.univ fun t _ ↦ hint_tel t]
    have hle := integral_mono (integrable_finsetSum Finset.univ fun t _ ↦ hint_tel t)
      (integrable_const ((m : ℝ) * Real.sqrt (T : ℝ) / 2))
      (fun H ↦ randIgd_telescoping_sum_le h c hT (fun i ↦
        (hγ_bound i).imp (fun hle t ↦ ⟨hγ_nonneg t i, hle t⟩) id) hxSel_mem H)
    simpa using hle
  have hII : (∑ t : Fin T,
        ∫ H, fRand (randIgdVirtualAction gRand c γ xSel H t) (H t).1 (H t).2 ∂μ) -
      (∫ H, randPolicyReward fRand H (randIgdAction gRand c γ xSel H) ∂μ) ≤
      (m : ℝ) * q * (q + 1) * Real.sqrt (T : ℝ) + q * (m : ℝ) := by
    have hrew_eq : ∫ H, randPolicyReward fRand H (randIgdAction gRand c γ xSel H) ∂μ =
        ∑ t : Fin T, ∫ H, fRand (randIgdAction gRand c γ xSel H t) (H t).1 (H t).2 ∂μ := by
      simp only [randPolicyReward_def]
      exact integral_finsetSum Finset.univ fun t _ ↦ hint_fa t
    rw [hrew_eq, ← integral_finsetSum Finset.univ fun t _ ↦ hint_fv t,
      ← integral_finsetSum Finset.univ fun t _ ↦ hint_fa t,
      ← integral_sub (integrable_finsetSum Finset.univ fun t _ ↦ hint_fv t)
        (integrable_finsetSum Finset.univ fun t _ ↦ hint_fa t)]
    have hae_bd : ∀ᵐ H ∂μ,
        (∑ t : Fin T, fRand (randIgdVirtualAction gRand c γ xSel H t) (H t).1 (H t).2) -
          (∑ t : Fin T, fRand (randIgdAction gRand c γ xSel H t) (H t).1 (H t).2) ≤
        (m : ℝ) * q * (q + 1) * Real.sqrt (T : ℝ) + q * (m : ℝ) := by
      filter_upwards [randIgd_price_bound_ae h c P hγ_nonneg hT hxSel_meas hxSel_mem hxSel_opt T]
        with H hpT
      rw [← Finset.sum_sub_distrib]
      refine (randIgd_virtual_sub_actual_reward_le h hc hxSel_mem H).trans ?_
      have hcoord : ∀ i : Fin m,
          max ((∑ t : Fin T, gRand (randIgdVirtualAction gRand c γ xSel H t)
            (H t).1 (H t).2 i) - (c i - 1)) 0 ≤ (q + 1) * Real.sqrt (T : ℝ) + 1 := fun i ↦ by
        have hcum := randIgd_cum_consumption_sub_cap_le hT gRand hγ_cap xSel H i
        have hmul : Real.sqrt (T : ℝ) * randIgdPrice gRand c γ xSel T H i ≤
            Real.sqrt (T : ℝ) * (q + 1) :=
          mul_le_mul_of_nonneg_left (hpT i) (Real.sqrt_nonneg _)
        refine max_le ?_ (by positivity [h.assumptionOne_hat.q_pos.le])
        linarith
      calc q * ∑ i : Fin m,
              max ((∑ t : Fin T, gRand (randIgdVirtualAction gRand c γ xSel H t)
                (H t).1 (H t).2 i) - (c i - 1)) 0
          ≤ q * ∑ _i : Fin m, ((q + 1) * Real.sqrt (T : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hcoord i)
              h.assumptionOne_hat.q_pos.le
        _ = (m : ℝ) * q * (q + 1) * Real.sqrt (T : ℝ) + q * (m : ℝ) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hle := integral_mono_ae
      ((integrable_finsetSum Finset.univ fun t _ ↦ hint_fv t).sub
        (integrable_finsetSum Finset.univ fun t _ ↦ hint_fa t))
      (integrable_const ((m : ℝ) * q * (q + 1) * Real.sqrt (T : ℝ) + q * (m : ℝ)))
      hae_bd
    simpa using hle
  linarith

/-! ### Theorem `thm:random`, Corollary `coro:random`, and Uninformative Remark -/

omit [BorelSpace Θ] in
private lemma pubVal_eq_zero_of_T_eq_zero {f : (Fin k → ℝ) → Θ → ℝ}
    {g : (Fin k → ℝ) → Θ → Fin m → ℝ}
    (h : AssumptionOne X f g q) (c : Fin m → ℝ) (hc : ∀ i, 0 ≤ c i) (P : Fin 0 → Measure Θ) :
    pubVal X f g c P = 0 := by
  rw [pubVal_def]
  have hne : ({x | pubFeasible X g c P x}).Nonempty :=
    ⟨fun _ _ ↦ 0, pubFeasible_iff.mpr ⟨fun _ ↦ measurable_const, fun _ _ ↦ h.zero_mem_X,
      fun i ↦ by simpa [h.g_zero] using hc i⟩⟩
  have himg : pubObj f P '' {x | pubFeasible X g c P x} = {0} := by
    ext r
    simp only [Set.mem_image, Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, _, rfl⟩; simp [pubObj_def]
    · rintro rfl; obtain ⟨x, hx⟩ := hne; exact ⟨x, hx, by simp [pubObj_def]⟩
  rw [himg, csSup_singleton]

/-- **Theorem `thm:random`** (Section 6.4, Appendix ): under known
non-stationary distributions `P = (P_1, ..., P_T)` with random reward and consumption, there exist
`p* ∈ [0, q]^m` and an optimal allocation `γ` for `(f̂, ĝ)` such that `IGD(γ)` achieves regret
against the expected-function benchmark `pubVal X f̂ ĝ c P` at most
`(m / 2 + m q (q + 1)) √T + q m`. -/
theorem thm_random [IsProbabilityMeasure ν]
    (h : RandomRewardAssumption ν X fRand gRand q) (c : Fin m → ℝ) (hc : ∀ i, 0 ≤ c i)
    (P : Fin T → Measure Θ) [∀ t, IsProbabilityMeasure (P t)] :
    ∃ (pStar : Fin m → ℝ) (γ : Fin T → Fin m → ℝ),
      (∀ i, pStar i ∈ Icc 0 q) ∧
      IsMinOn (dualL X (expectedF ν fRand) (expectedG ν gRand) c P) {p | ∀ i, 0 ≤ p i} pStar ∧
      IsOptimalAllocation X (expectedF ν fRand) (expectedG ν gRand) c P pStar γ ∧
      pubVal X (expectedF ν fRand) (expectedG ν gRand) c P -
        (∫ H, randPolicyReward fRand H
          (randIgdAction gRand c γ (canonicalArgmaxSel h.assumptionOne_hat) H)
          ∂(Measure.pi fun t ↦ (P t).prod ν)) ≤
        ((m : ℝ) / 2 + (m : ℝ) * q * (q + 1)) * Real.sqrt (T : ℝ) + q * (m : ℝ) := by
  obtain ⟨pStar, γ, hpStar_box, hmin, hγ⟩ :=
    exists_dualL_minimizer_and_optimalAllocation h.assumptionOne_hat h.zeroActionNonneg_hat hc P
  refine ⟨pStar, γ, hpStar_box, hmin, hγ, ?_⟩
  rcases Nat.eq_zero_or_pos T with rfl | hT_pos
  · rw [pubVal_eq_zero_of_T_eq_zero h.assumptionOne_hat c hc P]
    have hr0 : ∀ H : Fin 0 → Θ × Ξ,
        randPolicyReward fRand H
          (randIgdAction gRand c γ (canonicalArgmaxSel h.assumptionOne_hat) H) = 0 := by
      intro H; simp [randPolicyReward_def]
    simp only [hr0, integral_zero, sub_zero]
    have hq_nn : 0 ≤ q := h.assumptionOne_hat.q_pos.le
    positivity
  · have hopt_le : pubVal X (expectedF ν fRand) (expectedG ν gRand) c P ≤
        ∑ t : Fin T, dualLt X (expectedF ν fRand) (expectedG ν gRand) (γ t) (P t) pStar := by
      calc pubVal X (expectedF ν fRand) (expectedG ν gRand) c P
          ≤ dualL X (expectedF ν fRand) (expectedG ν gRand) c P pStar :=
            pubVal_le_dualL h.assumptionOne_hat hc P (fun i ↦ (hpStar_box i).1)
        _ = ∑ t : Fin T, dualLt X (expectedF ν fRand) (expectedG ν gRand) (γ t) (P t) pStar :=
            hγ.dualL_eq_sum_dualLt
    have hmin_le : ∀ t : Fin T,
        dualLt X (expectedF ν fRand) (expectedG ν gRand) (γ t) (P t) pStar ≤
          ∫ H, dualLt X (expectedF ν fRand) (expectedG ν gRand) (γ t) (P t)
            (randIgdPrice gRand c γ (canonicalArgmaxSel h.assumptionOne_hat) t.1 H)
            ∂(Measure.pi fun s ↦ (P s).prod ν) := fun t ↦ by
      have hint := integral_mono
        (integrable_const (μ := Measure.pi fun s ↦ (P s).prod ν)
          (dualLt X (expectedF ν fRand) (expectedG ν gRand) (γ t) (P t) pStar))
        (integrable_dualLt_randIgdPrice h c P γ
          (measurable_canonicalArgmaxSel h.assumptionOne_hat)
          (canonicalArgmaxSel_mem_X h.assumptionOne_hat) t)
        fun H ↦ hγ.isMinOn_dualLt t (randIgdPrice_nonneg (gRand := gRand) (c := c) (γ := γ)
          (xSel := canonicalArgmaxSel h.assumptionOne_hat) t.1 H)
      simpa using hint
    have hsum_le := hopt_le.trans (Finset.sum_le_sum fun t _ ↦ hmin_le t)
    have hmaster := randIgd_expected_sub_dualLt_le h hc hT_pos P hγ.gamma_nonneg hγ.sum_gamma_le
      (fun i ↦ Or.inl fun t ↦ hγ.gamma_le_one t i)
      (measurable_canonicalArgmaxSel h.assumptionOne_hat)
      (canonicalArgmaxSel_mem_X h.assumptionOne_hat)
      (canonicalArgmaxSel_opt h.assumptionOne_hat)
    linarith

/-- Asymptotic `O(√T)` form of **Theorem `thm:random`**: there exists `C > 0` depending only on
`(m, q)` such that for all `T ≥ 1`, `c ≥ 0`, and `P`, random-outcome `IGD(γ)` achieves regret at
most `C √T`. -/
theorem thm_random_O_sqrt [IsProbabilityMeasure ν]
    (h : RandomRewardAssumption ν X fRand gRand q) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (T : ℕ), 1 ≤ T →
        ∀ c : Fin m → ℝ, (∀ i, 0 ≤ c i) →
          ∀ (P : Fin T → Measure Θ) [∀ t, IsProbabilityMeasure (P t)],
            ∃ (pStar : Fin m → ℝ) (γ : Fin T → Fin m → ℝ),
              IsOptimalAllocation X (expectedF ν fRand) (expectedG ν gRand) c P pStar γ ∧
              pubVal X (expectedF ν fRand) (expectedG ν gRand) c P -
                (∫ H, randPolicyReward fRand H
                  (randIgdAction gRand c γ (canonicalArgmaxSel h.assumptionOne_hat) H)
                  ∂(Measure.pi fun t ↦ (P t).prod ν)) ≤ C * Real.sqrt (T : ℝ) := by
  let C : ℝ := (m : ℝ) / 2 + (m : ℝ) * q * (q + 1) + q * (m : ℝ) + 1
  have hq_nn : 0 ≤ q := h.assumptionOne_hat.q_pos.le
  refine ⟨C, by positivity, fun T hT c hc P _ ↦ ?_⟩
  obtain ⟨pStar, γ, _, _, hγ, hreg⟩ := thm_random h c hc P
  have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt (T : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hT)
  have hqm : q * (m : ℝ) ≤ q * (m : ℝ) * Real.sqrt (T : ℝ) := by
    have hnn : 0 ≤ q * (m : ℝ) := mul_nonneg hq_nn (Nat.cast_nonneg m)
    nlinarith
  refine ⟨pStar, γ, hγ, hreg.trans ?_⟩
  dsimp only [C]; nlinarith

/-- **Corollary `coro:random`** (Section 6.4): given a prior estimate `Phat`, let `γHat` be an
optimal budget allocation for `(f̂, ĝ)` under `Phat`. For every `W_T ≥ 0` and every distribution
profile `P ∈ ambiguitySetPrior Phat W_T` (under the expected-function metric of
`\eqref{eqn:distancerandom}`), `IGD(γHat)` achieves regret against `pubVal X f̂ ĝ c P` at most
`(m / 2 + m q (q + 1)) √T + q m + 2 (q + 1) (m + 1) W_T`. -/
theorem coro_random [IsProbabilityMeasure ν]
    (h : RandomRewardAssumption ν X fRand gRand q) (c : Fin m → ℝ) (hc : ∀ i, 0 ≤ c i)
    (Phat : Fin T → Measure Θ) [∀ t, IsProbabilityMeasure (Phat t)] :
    ∃ (pHatStar : Fin m → ℝ) (γHat : Fin T → Fin m → ℝ),
      (∀ i, pHatStar i ∈ Icc 0 q) ∧
      IsOptimalAllocation X (expectedF ν fRand) (expectedG ν gRand) c Phat pHatStar γHat ∧
      ∀ {WT : ℝ}, 0 ≤ WT →
        ∀ P ∈ ambiguitySetPrior Phat WT,
          pubVal X (expectedF ν fRand) (expectedG ν gRand) c P -
            (∫ H, randPolicyReward fRand H
              (randIgdAction gRand c γHat (canonicalArgmaxSel h.assumptionOne_hat) H)
              ∂(Measure.pi fun t ↦ (P t).prod ν)) ≤
            ((m : ℝ) / 2 + (m : ℝ) * q * (q + 1)) * Real.sqrt (T : ℝ) + q * (m : ℝ) +
              2 * (q + 1) * ((m : ℝ) + 1) * WT := by
  obtain ⟨pHatStar, γHat, hpHat_box, _, hγHat⟩ :=
    exists_dualL_minimizer_and_optimalAllocation h.assumptionOne_hat h.zeroActionNonneg_hat hc Phat
  refine ⟨pHatStar, γHat, hpHat_box, hγHat, fun {WT} hWT P hP ↦ ?_⟩
  rcases mem_ambiguitySetPrior_iff.mp hP with ⟨hP_prob, hP_wbdb⟩
  have hq_nn : 0 ≤ q := h.assumptionOne_hat.q_pos.le
  rcases Nat.eq_zero_or_pos T with rfl | hT_pos
  · rw [pubVal_eq_zero_of_T_eq_zero h.assumptionOne_hat c hc P]
    have hr0 : ∀ H : Fin 0 → Θ × Ξ,
        randPolicyReward fRand H
          (randIgdAction gRand c γHat (canonicalArgmaxSel h.assumptionOne_hat) H) = 0 := by
      intro H; simp [randPolicyReward_def]
    simp only [hr0, integral_zero, sub_zero]
    positivity
  · have hmax_q : max 1 q ≤ q + 1 := max_le (by linarith) (by linarith)
    have hmax_q1 : max 1 (q + 1) = q + 1 := max_eq_right (by linarith)
    have hopt_le : pubVal X (expectedF ν fRand) (expectedG ν gRand) c P ≤
        dualL X (expectedF ν fRand) (expectedG ν gRand) c Phat pHatStar +
          (q + 1) * ((m : ℝ) + 1) * wbdb P Phat := by
      have hweak := pubVal_le_dualL h.assumptionOne_hat hc P (fun i ↦ (hpHat_box i).1)
      have hdiff : dualL X (expectedF ν fRand) (expectedG ν gRand) c P pHatStar -
          dualL X (expectedF ν fRand) (expectedG ν gRand) c Phat pHatStar ≤
          (q + 1) * ((m : ℝ) + 1) * wbdb P Phat := by
        rw [dualL_def, dualL_def, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
        calc ∑ t : Fin T, (dualLQ X (expectedF ν fRand) (expectedG ν gRand) (P t) pHatStar -
                dualLQ X (expectedF ν fRand) (expectedG ν gRand) (Phat t) pHatStar)
            ≤ ∑ t : Fin T, max 1 q * ((m : ℝ) + 1) * wDist (P t) (Phat t) :=
              Finset.sum_le_sum fun t _ ↦ (le_abs_self _).trans
                (abs_dualLQ_sub_le_wDist h.assumptionOne_hat (P t) (Phat t) hpHat_box)
          _ ≤ ∑ t : Fin T, (q + 1) * ((m : ℝ) + 1) * wDist (P t) (Phat t) :=
              Finset.sum_le_sum fun t _ ↦ by gcongr; exact wDist_nonneg (P t) (Phat t)
          _ = (q + 1) * ((m : ℝ) + 1) * wbdb P Phat := by rw [← Finset.mul_sum, wbdb_def]
      linarith
    let μ : Measure (Fin T → Θ × Ξ) := Measure.pi fun s ↦ (P s).prod ν
    have hper_t : ∀ t : Fin T,
        dualLt X (expectedF ν fRand) (expectedG ν gRand) (γHat t) (Phat t) pHatStar ≤
          (∫ H, dualLt X (expectedF ν fRand) (expectedG ν gRand) (γHat t) (P t)
            (randIgdPrice gRand c γHat (canonicalArgmaxSel h.assumptionOne_hat) t.1 H) ∂μ) +
            (q + 1) * ((m : ℝ) + 1) * wDist (P t) (Phat t) := fun t ↦ by
      have hae : ∀ᵐ H ∂μ,
          dualLt X (expectedF ν fRand) (expectedG ν gRand) (γHat t) (Phat t) pHatStar ≤
            dualLt X (expectedF ν fRand) (expectedG ν gRand) (γHat t) (P t)
              (randIgdPrice gRand c γHat (canonicalArgmaxSel h.assumptionOne_hat) t.1 H) +
              (q + 1) * ((m : ℝ) + 1) * wDist (P t) (Phat t) := by
        filter_upwards [randIgd_price_bound_ae h c P hγHat.gamma_nonneg hT_pos
            (measurable_canonicalArgmaxSel h.assumptionOne_hat)
            (canonicalArgmaxSel_mem_X h.assumptionOne_hat)
            (canonicalArgmaxSel_opt h.assumptionOne_hat) t.1] with H hp_le
        let p := randIgdPrice gRand c γHat (canonicalArgmaxSel h.assumptionOne_hat) t.1 H
        have hp_box : ∀ i : Fin m, p i ∈ Icc 0 (q + 1) :=
          fun i ↦ ⟨randIgdPrice_nonneg t.1 H i, hp_le i⟩
        have h1 : dualLt X (expectedF ν fRand) (expectedG ν gRand) (γHat t) (Phat t) pHatStar ≤
            dualLt X (expectedF ν fRand) (expectedG ν gRand) (γHat t) (Phat t) p :=
          hγHat.isMinOn_dualLt t
            (randIgdPrice_nonneg (gRand := gRand) (c := c) (γ := γHat)
              (xSel := canonicalArgmaxSel h.assumptionOne_hat) t.1 H)
        have h2 := abs_dualLQ_sub_le_wDist h.assumptionOne_hat (Phat t) (P t) hp_box
        rw [hmax_q1, wDist_comm h.assumptionOne_hat (Phat t) (P t)] at h2
        have hsub : dualLt X (expectedF ν fRand) (expectedG ν gRand) (γHat t) (Phat t) p -
              dualLt X (expectedF ν fRand) (expectedG ν gRand) (γHat t) (P t) p =
            dualLQ X (expectedF ν fRand) (expectedG ν gRand) (Phat t) p -
              dualLQ X (expectedF ν fRand) (expectedG ν gRand) (P t) p := by
          rw [dualLt_def, dualLt_def]; ring
        have h2' : dualLt X (expectedF ν fRand) (expectedG ν gRand) (γHat t) (Phat t) p -
              dualLt X (expectedF ν fRand) (expectedG ν gRand) (γHat t) (P t) p ≤
            (q + 1) * ((m : ℝ) + 1) * wDist (P t) (Phat t) := by
          rw [hsub]; exact (le_abs_self _).trans h2
        change dualLt X (expectedF ν fRand) (expectedG ν gRand) (γHat t) (Phat t) pHatStar ≤
          dualLt X (expectedF ν fRand) (expectedG ν gRand) (γHat t) (P t) p +
            (q + 1) * ((m : ℝ) + 1) * wDist (P t) (Phat t)
        linarith
      have hint := integral_mono_ae (integrable_const _)
        ((integrable_dualLt_randIgdPrice h c P γHat
          (measurable_canonicalArgmaxSel h.assumptionOne_hat)
          (canonicalArgmaxSel_mem_X h.assumptionOne_hat) t).add
          (integrable_const ((q + 1) * ((m : ℝ) + 1) * wDist (P t) (Phat t))))
        hae
      dsimp only [Pi.add_apply] at hint
      rw [integral_add
        (integrable_dualLt_randIgdPrice h c P γHat
          (measurable_canonicalArgmaxSel h.assumptionOne_hat)
          (canonicalArgmaxSel_mem_X h.assumptionOne_hat) t)
        (integrable_const _)] at hint
      simpa using hint
    have hsum_t : dualL X (expectedF ν fRand) (expectedG ν gRand) c Phat pHatStar ≤
        (∑ t : Fin T, ∫ H, dualLt X (expectedF ν fRand) (expectedG ν gRand) (γHat t) (P t)
          (randIgdPrice gRand c γHat (canonicalArgmaxSel h.assumptionOne_hat) t.1 H) ∂μ) +
          (q + 1) * ((m : ℝ) + 1) * wbdb P Phat := by
      rw [hγHat.dualL_eq_sum_dualLt]
      calc ∑ t : Fin T, dualLt X (expectedF ν fRand) (expectedG ν gRand) (γHat t) (Phat t) pHatStar
          ≤ ∑ t : Fin T,
              ((∫ H, dualLt X (expectedF ν fRand) (expectedG ν gRand) (γHat t) (P t)
                (randIgdPrice gRand c γHat (canonicalArgmaxSel h.assumptionOne_hat) t.1 H) ∂μ) +
                (q + 1) * ((m : ℝ) + 1) * wDist (P t) (Phat t)) :=
            Finset.sum_le_sum fun t _ ↦ hper_t t
        _ = (∑ t : Fin T, ∫ H, dualLt X (expectedF ν fRand) (expectedG ν gRand) (γHat t) (P t)
              (randIgdPrice gRand c γHat (canonicalArgmaxSel h.assumptionOne_hat) t.1 H) ∂μ) +
              (q + 1) * ((m : ℝ) + 1) * wbdb P Phat := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, wbdb_def]
    have hmaster := randIgd_expected_sub_dualLt_le h hc hT_pos P hγHat.gamma_nonneg
      hγHat.sum_gamma_le (fun i ↦ Or.inl fun t ↦ hγHat.gamma_le_one t i)
      (measurable_canonicalArgmaxSel h.assumptionOne_hat)
      (canonicalArgmaxSel_mem_X h.assumptionOne_hat)
      (canonicalArgmaxSel_opt h.assumptionOne_hat)
    have hcoef : 0 ≤ 2 * (q + 1) * ((m : ℝ) + 1) := by positivity
    have hwb : 2 * (q + 1) * ((m : ℝ) + 1) * wbdb P Phat ≤ 2 * (q + 1) * ((m : ℝ) + 1) * WT :=
      mul_le_mul_of_nonneg_left hP_wbdb hcoef
    linarith

/-- Asymptotic `O(max(√T, W_T))` form of **Corollary `coro:random`**. -/
theorem coro_random_O_max [IsProbabilityMeasure ν]
    (h : RandomRewardAssumption ν X fRand gRand q) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (T : ℕ), 1 ≤ T →
        ∀ (c : Fin m → ℝ), (∀ i, 0 ≤ c i) →
          (Phat : Fin T → Measure Θ) → [∀ t, IsProbabilityMeasure (Phat t)] →
          ∃ (pHatStar : Fin m → ℝ) (γHat : Fin T → Fin m → ℝ),
            IsOptimalAllocation X (expectedF ν fRand) (expectedG ν gRand) c Phat pHatStar γHat ∧
            ∀ {WT : ℝ}, 0 ≤ WT →
              ∀ P ∈ ambiguitySetPrior Phat WT,
                pubVal X (expectedF ν fRand) (expectedG ν gRand) c P -
                  (∫ H, randPolicyReward fRand H
                    (randIgdAction gRand c γHat (canonicalArgmaxSel h.assumptionOne_hat) H)
                    ∂(Measure.pi fun t ↦ (P t).prod ν)) ≤
                  C * max (Real.sqrt (T : ℝ)) WT := by
  let C₁ : ℝ := (m : ℝ) / 2 + (m : ℝ) * q * (q + 1) + q * (m : ℝ)
  let C₂ : ℝ := 2 * (q + 1) * ((m : ℝ) + 1)
  have hq_nn : 0 ≤ q := h.assumptionOne_hat.q_pos.le
  have hC₁_nn : 0 ≤ C₁ := by positivity
  have hC₂_pos : 0 < C₂ := by have := h.assumptionOne_hat.q_pos; positivity
  refine ⟨C₁ + C₂, by linarith, fun T hT c hc Phat _ ↦ ?_⟩
  obtain ⟨pHatStar, γHat, _, hγHat, hbound⟩ := coro_random h c hc Phat
  refine ⟨pHatStar, γHat, hγHat, fun {WT} hWT P hP ↦ ?_⟩
  have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt (T : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hT)
  have hqm : q * (m : ℝ) ≤ q * (m : ℝ) * Real.sqrt (T : ℝ) := by
    have hnn : 0 ≤ q * (m : ℝ) := mul_nonneg hq_nn (Nat.cast_nonneg m)
    nlinarith
  have h1 := mul_le_mul_of_nonneg_left (le_max_left (Real.sqrt (T : ℝ)) WT) hC₁_nn
  have h2 := mul_le_mul_of_nonneg_left (le_max_right (Real.sqrt (T : ℝ)) WT) hC₂_pos.le
  exact (hbound hWT P hP).trans (by dsimp only [C₁, C₂] at h1 h2 ⊢; linarith)

/-- **Uninformative random-outcome remark** (Section 6.4): running `UGD` (`γ_t = c / T`) with
random reward and consumption achieves regret against `pubVal X f̂ ĝ c P` at most
`(m / 2 + m q (q + 1)) √T + q m + (q + 1) (m + 1) wbnb P`. -/
theorem coro_random_ugd [IsProbabilityMeasure ν]
    (h : RandomRewardAssumption ν X fRand gRand q) (c : Fin m → ℝ) (hc : ∀ i, 0 ≤ c i)
    (P : Fin T → Measure Θ) [∀ t, IsProbabilityMeasure (P t)] :
    pubVal X (expectedF ν fRand) (expectedG ν gRand) c P -
      (∫ H, randPolicyReward fRand H
        (randIgdAction gRand c (fun _ i ↦ c i / (T : ℝ))
          (canonicalArgmaxSel h.assumptionOne_hat) H)
        ∂(Measure.pi fun t ↦ (P t).prod ν)) ≤
      ((m : ℝ) / 2 + (m : ℝ) * q * (q + 1)) * Real.sqrt (T : ℝ) + q * (m : ℝ) +
        (q + 1) * ((m : ℝ) + 1) * wbnb P := by
  have hq_nn : 0 ≤ q := h.assumptionOne_hat.q_pos.le
  have hwb_nn : 0 ≤ wbnb P := by
    rw [wbnb_def]; exact Finset.sum_nonneg fun t _ ↦ wDist_nonneg (P t) (uniformMixture P)
  rcases Nat.eq_zero_or_pos T with rfl | hT_pos
  · rw [pubVal_eq_zero_of_T_eq_zero h.assumptionOne_hat c hc P]
    have hr0 : ∀ H : Fin 0 → Θ × Ξ,
        randPolicyReward fRand H
          (randIgdAction gRand c (fun _ i ↦ c i / (0 : ℕ))
            (canonicalArgmaxSel h.assumptionOne_hat) H) = 0 := by
      intro H; simp [randPolicyReward_def]
    simp only [hr0, integral_zero, sub_zero]
    positivity
  · let γU : Fin T → Fin m → ℝ := fun _ i ↦ c i / (T : ℝ)
    let Pbar : Measure Θ := uniformMixture P
    have hPbar : IsProbabilityMeasure Pbar := isProbabilityMeasure_uniformMixture hT_pos P
    obtain ⟨pBarStar, hpBar_box, hpBar_min⟩ :=
      exists_dualL_minimizer_in_box h.assumptionOne_hat h.zeroActionNonneg_hat hc
        (fun _ : Fin T ↦ Pbar)
    have hT_pos_real : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT_pos
    have hT_ne : (T : ℝ) ≠ 0 := hT_pos_real.ne'
    have hdual_const : ∀ p : Fin m → ℝ,
        dualL X (expectedF ν fRand) (expectedG ν gRand) c (fun _ : Fin T ↦ Pbar) p =
          ∑ t : Fin T, dualLt X (expectedF ν fRand) (expectedG ν gRand) (γU t) Pbar p := fun p ↦ by
      simp only [dualL_def, dualLt_def, γU, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hT_ne]
    have hopt_le : pubVal X (expectedF ν fRand) (expectedG ν gRand) c P ≤
        ∑ t : Fin T, dualLt X (expectedF ν fRand) (expectedG ν gRand) (γU t) Pbar pBarStar := by
      have hmix : dualL X (expectedF ν fRand) (expectedG ν gRand) c P pBarStar =
          dualL X (expectedF ν fRand) (expectedG ν gRand) c (fun _ : Fin T ↦ Pbar) pBarStar := by
        simp only [dualL_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Pbar, dualLQ_uniformMixture h.assumptionOne_hat P pBarStar]
        rw [← mul_assoc, mul_inv_cancel₀ hT_ne, one_mul]
      calc pubVal X (expectedF ν fRand) (expectedG ν gRand) c P
          ≤ dualL X (expectedF ν fRand) (expectedG ν gRand) c P pBarStar :=
            pubVal_le_dualL h.assumptionOne_hat hc P (fun i ↦ (hpBar_box i).1)
        _ = dualL X (expectedF ν fRand) (expectedG ν gRand) c (fun _ : Fin T ↦ Pbar) pBarStar :=
            hmix
        _ = ∑ t : Fin T, dualLt X (expectedF ν fRand) (expectedG ν gRand) (γU t) Pbar pBarStar :=
            hdual_const pBarStar
    have hmin_lt : ∀ (t : Fin T) {p : Fin m → ℝ}, (∀ i, 0 ≤ p i) →
        dualLt X (expectedF ν fRand) (expectedG ν gRand) (γU t) Pbar pBarStar ≤
          dualLt X (expectedF ν fRand) (expectedG ν gRand) (γU t) Pbar p := fun t p hp ↦ by
      have hmul : (T : ℝ) * dualLt X (expectedF ν fRand) (expectedG ν gRand) (γU t) Pbar pBarStar ≤
          (T : ℝ) * dualLt X (expectedF ν fRand) (expectedG ν gRand) (γU t) Pbar p := by
        calc (T : ℝ) * dualLt X (expectedF ν fRand) (expectedG ν gRand) (γU t) Pbar pBarStar
            = ∑ s : Fin T, dualLt X (expectedF ν fRand) (expectedG ν gRand) (γU s) Pbar pBarStar :=
              by simp only [γU, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ = dualL X (expectedF ν fRand) (expectedG ν gRand) c (fun _ : Fin T ↦ Pbar) pBarStar :=
              (hdual_const pBarStar).symm
          _ ≤ dualL X (expectedF ν fRand) (expectedG ν gRand) c (fun _ : Fin T ↦ Pbar) p :=
              hpBar_min p hp
          _ = ∑ s : Fin T, dualLt X (expectedF ν fRand) (expectedG ν gRand) (γU s) Pbar p :=
              hdual_const p
          _ = (T : ℝ) * dualLt X (expectedF ν fRand) (expectedG ν gRand) (γU t) Pbar p := by
              simp only [γU, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact le_of_mul_le_mul_left hmul hT_pos_real
    have hmax_q1 : max 1 (q + 1) = q + 1 := max_eq_right (by linarith [h.assumptionOne_hat.q_pos])
    let μ : Measure (Fin T → Θ × Ξ) := Measure.pi fun s ↦ (P s).prod ν
    have hγU_nn : ∀ t i, 0 ≤ γU t i := fun _ i ↦ div_nonneg (hc i) (Nat.cast_nonneg T)
    have hper_t : ∀ t : Fin T,
        dualLt X (expectedF ν fRand) (expectedG ν gRand) (γU t) Pbar pBarStar ≤
          (∫ H, dualLt X (expectedF ν fRand) (expectedG ν gRand) (γU t) (P t)
            (randIgdPrice gRand c γU (canonicalArgmaxSel h.assumptionOne_hat) t.1 H) ∂μ) +
            (q + 1) * ((m : ℝ) + 1) * wDist (P t) Pbar := fun t ↦ by
      have hae : ∀ᵐ H ∂μ,
          dualLt X (expectedF ν fRand) (expectedG ν gRand) (γU t) Pbar pBarStar ≤
            dualLt X (expectedF ν fRand) (expectedG ν gRand) (γU t) (P t)
              (randIgdPrice gRand c γU (canonicalArgmaxSel h.assumptionOne_hat) t.1 H) +
              (q + 1) * ((m : ℝ) + 1) * wDist (P t) Pbar := by
        filter_upwards [randIgd_price_bound_ae h c P hγU_nn hT_pos
            (measurable_canonicalArgmaxSel h.assumptionOne_hat)
            (canonicalArgmaxSel_mem_X h.assumptionOne_hat)
            (canonicalArgmaxSel_opt h.assumptionOne_hat) t.1] with H hp_le
        let p := randIgdPrice gRand c γU (canonicalArgmaxSel h.assumptionOne_hat) t.1 H
        have hp_box : ∀ i : Fin m, p i ∈ Icc 0 (q + 1) :=
          fun i ↦ ⟨randIgdPrice_nonneg t.1 H i, hp_le i⟩
        have h1 : dualLt X (expectedF ν fRand) (expectedG ν gRand) (γU t) Pbar pBarStar ≤
            dualLt X (expectedF ν fRand) (expectedG ν gRand) (γU t) Pbar p :=
          hmin_lt t
            (randIgdPrice_nonneg (gRand := gRand) (c := c) (γ := γU)
              (xSel := canonicalArgmaxSel h.assumptionOne_hat) t.1 H)
        have h2 := abs_dualLQ_sub_le_wDist h.assumptionOne_hat Pbar (P t) hp_box
        rw [hmax_q1, wDist_comm h.assumptionOne_hat Pbar (P t)] at h2
        have hsub : dualLt X (expectedF ν fRand) (expectedG ν gRand) (γU t) Pbar p -
              dualLt X (expectedF ν fRand) (expectedG ν gRand) (γU t) (P t) p =
            dualLQ X (expectedF ν fRand) (expectedG ν gRand) Pbar p -
              dualLQ X (expectedF ν fRand) (expectedG ν gRand) (P t) p := by
          rw [dualLt_def, dualLt_def]; ring
        have h2' : dualLt X (expectedF ν fRand) (expectedG ν gRand) (γU t) Pbar p -
              dualLt X (expectedF ν fRand) (expectedG ν gRand) (γU t) (P t) p ≤
            (q + 1) * ((m : ℝ) + 1) * wDist (P t) Pbar := by
          rw [hsub]; exact (le_abs_self _).trans h2
        change dualLt X (expectedF ν fRand) (expectedG ν gRand) (γU t) Pbar pBarStar ≤
          dualLt X (expectedF ν fRand) (expectedG ν gRand) (γU t) (P t) p +
            (q + 1) * ((m : ℝ) + 1) * wDist (P t) Pbar
        linarith
      have hint := integral_mono_ae (integrable_const _)
        ((integrable_dualLt_randIgdPrice h c P γU
          (measurable_canonicalArgmaxSel h.assumptionOne_hat)
          (canonicalArgmaxSel_mem_X h.assumptionOne_hat) t).add
          (integrable_const ((q + 1) * ((m : ℝ) + 1) * wDist (P t) Pbar)))
        hae
      dsimp only [Pi.add_apply] at hint
      rw [integral_add
        (integrable_dualLt_randIgdPrice h c P γU
          (measurable_canonicalArgmaxSel h.assumptionOne_hat)
          (canonicalArgmaxSel_mem_X h.assumptionOne_hat) t)
        (integrable_const _)] at hint
      simpa using hint
    have hsum_t : ∑ t : Fin T,
          dualLt X (expectedF ν fRand) (expectedG ν gRand) (γU t) Pbar pBarStar ≤
        (∑ t : Fin T, ∫ H, dualLt X (expectedF ν fRand) (expectedG ν gRand) (γU t) (P t)
          (randIgdPrice gRand c γU (canonicalArgmaxSel h.assumptionOne_hat) t.1 H) ∂μ) +
          (q + 1) * ((m : ℝ) + 1) * wbnb P := by
      calc ∑ t : Fin T, dualLt X (expectedF ν fRand) (expectedG ν gRand) (γU t) Pbar pBarStar
          ≤ ∑ t : Fin T,
              ((∫ H, dualLt X (expectedF ν fRand) (expectedG ν gRand) (γU t) (P t)
                (randIgdPrice gRand c γU (canonicalArgmaxSel h.assumptionOne_hat) t.1 H) ∂μ) +
                (q + 1) * ((m : ℝ) + 1) * wDist (P t) Pbar) :=
            Finset.sum_le_sum fun t _ ↦ hper_t t
        _ = (∑ t : Fin T, ∫ H, dualLt X (expectedF ν fRand) (expectedG ν gRand) (γU t) (P t)
              (randIgdPrice gRand c γU (canonicalArgmaxSel h.assumptionOne_hat) t.1 H) ∂μ) +
              (q + 1) * ((m : ℝ) + 1) * wbnb P := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, wbnb_def]
    have hγU_cap : ∀ i : Fin m, ∑ t : Fin T, γU t i ≤ c i := fun i ↦ by
      simp only [γU, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [mul_div_cancel₀ _ hT_ne]
    have hγU_bd : ∀ i : Fin m, (∀ t : Fin T, γU t i ≤ 1) ∨ (∀ t : Fin T, 1 ≤ γU t i) := fun i ↦ by
      rcases le_total (c i / (T : ℝ)) 1 with hle | hge
      · exact Or.inl fun _ ↦ hle
      · exact Or.inr fun _ ↦ hge
    have hmaster := randIgd_expected_sub_dualLt_le h hc hT_pos P hγU_nn hγU_cap hγU_bd
      (measurable_canonicalArgmaxSel h.assumptionOne_hat)
      (canonicalArgmaxSel_mem_X h.assumptionOne_hat)
      (canonicalArgmaxSel_opt h.assumptionOne_hat)
    linarith

end RandIGDMain

end Papers.arxiv_2012_06961
