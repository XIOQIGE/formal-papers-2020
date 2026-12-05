module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xingyu Zhou, Ness Shroff, Adam Wierman,
   "Asymptotically Optimal Load Balancing in Large-scale Heterogeneous Systems with Multiple
   Dispatchers", arXiv:2002.08908 (v1), https://arxiv.org/abs/2002.08908v1. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2002_08908.Model

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Probability.Kernel.Composition.Comp

/-!
# Perpendicular Drift Bounds, Claim 1, Lemma 4, and Lemma 5

Multi-step perpendicular moment/MGF bounds and drift estimates for light-tailed multi-dispatcher
LED policies (`arXiv:2002.08908v1`), proved under standard Lean axioms:

* `clm_bound`: one-step expectation bounds for `queueMin` and `queueMax` (Claim 1,
  `appendix.tex:51-81`).
* `integral_exp_abs_perp_sub_pow_le`: `T`-step exponential MGF bound for perpendicular queue-norm
  increments (`proof.tex:197-207`).
* `two_step_estSpread_le` and `lem_neg_drift`: two-step and `T`-step `δ`-tilted local-estimate
  negative drift (Lemma 4, `proof.tex:248-255`, `appendix.tex:26-120`, with corrected constant
  `4 * μ_Σ ^ 2`; see `NegDriftErratum.lean`).
* `lem_Qservice_perp` and `lem_Qservice`: `ε`-independent service-slack perpendicular drift bounds
  (Lemma 5, `proof.tex:273-283`, `appendix.tex:121-141`).
-/

public section

open Finset Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace Papers.arxiv_2002_08908

/-! ### 1. Private integral helpers, Claim 1, and perpendicular MGF bounds -/

section HelpersAndClaimOne

private noncomputable abbrev slotM {M N : ℕ} (sys : LoadBalancingSystem M N)
    (pol : LEDPolicy M N) (z : LEDState M N) := (slotSamplePMF sys pol z).toMeasure

private lemma dASM {α : Type*} [MeasurableSpace α] [DiscreteMeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} : AEStronglyMeasurable f μ := Measurable.of_discrete.aestronglyMeasurable

private lemma dAM {α β : Type*} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {f : α → β} : AEMeasurable f μ :=
  Measurable.of_discrete.aemeasurable

private lemma int_nn {Ω : Type*} [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] {μ : Measure Ω}
    {f u : Ω → ℝ} (hu : Integrable u μ) (h0 : ∀ ω, 0 ≤ f ω) (hle : ∀ ω, f ω ≤ u ω) :
    Integrable f μ :=
  hu.mono' dASM (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (h0 ω)]; exact hle ω)

private lemma led_int {M N : ℕ} (sys : LoadBalancingSystem M N) (pol : LEDPolicy M N)
    (z : LEDState M N) {f : LEDState M N → ℝ}
    (hf : Integrable (fun ω ↦ f (slotNextState z ω)) (slotM sys pol z)) :
    Integrable f (ledKernel sys pol z) :=
  ledKernel_apply sys pol z ▸ (integrable_map_measure dASM dAM).mpr hf

private lemma led_eq_slot {M N : ℕ} (sys : LoadBalancingSystem M N) (pol : LEDPolicy M N)
    (z : LEDState M N) (f : LEDState M N → ℝ) :
    (∫ z', f z' ∂(ledKernel sys pol z)) = ∫ ω, f (slotNextState z ω) ∂(slotM sys pol z) :=
  ledKernel_apply sys pol z ▸ integral_map dAM dASM

private lemma iAdd {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) : Integrable (fun x ↦ f x + g x) μ := hf.add hg

private lemma iSub {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) : Integrable (fun x ↦ f x - g x) μ := hf.sub hg

private lemma int_add_c {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → ℝ} (hf : Integrable f μ) (c : ℝ) : (∫ x, f x + c ∂μ) = (∫ x, f x ∂μ) + c := by
  rw [integral_add hf (integrable_const c), integral_const, probReal_univ, smul_eq_mul, one_mul]

private lemma int_c_add {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → ℝ} (hf : Integrable f μ) (c : ℝ) : (∫ x, c + f x ∂μ) = c + ∫ x, f x ∂μ := by
  simpa only [add_comm] using int_add_c hf c

private lemma int_c_sub {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → ℝ} (hf : Integrable f μ) (c : ℝ) : (∫ x, c - f x ∂μ) = c - ∫ x, f x ∂μ := by
  rw [integral_sub (integrable_const c) hf, integral_const, probReal_univ, smul_eq_mul, one_mul]

private lemma int_arr_slot {M N : ℕ} (sys : LoadBalancingSystem M N) (pol : LEDPolicy M N)
    (z : LEDState M N) : Integrable (fun ω : SlotSample M N ↦ (totalArrival ω.1 : ℝ))
      (slotM sys pol z) ∧ (∫ ω : SlotSample M N, (totalArrival ω.1 : ℝ) ∂(slotM sys pol z)) =
      sys.totalArrivalMean :=
  let h := measurePreserving_arr_slotSample sys pol z
  ⟨h.integrable_comp_of_integrable sys.integrable_totalArrival,
    by rw [sys.totalArrivalMean_def, ← h.map_eq, integral_map h.measurable.aemeasurable dASM]⟩

private lemma routed_le_tot {M N : ℕ} (arr : Fin M → ℕ) (dest : Fin M → Fin N) (n : Fin N) :
    routedArrivals arr dest n ≤ totalArrival arr :=
  sum_routedArrivals arr dest ▸ single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ n)

private lemma servMean_le_tot {M N : ℕ} (sys : LoadBalancingSystem M N) (n : Fin N) :
    sys.serviceMean n ≤ sys.totalServiceMean :=
  sys.totalServiceMean_def ▸ single_le_sum (fun j _ ↦ (sys.serviceMean_pos j).le) (mem_univ n)

private lemma int_pow_mul_le {S : Type*} [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (κ : Kernel S S) [IsMarkovKernel κ] {f : S → ℝ} {α : ℝ} (hf0 : ∀ w, 0 ≤ f w) (hα : 0 ≤ α)
    (h1 : ∀ w, Integrable f (κ w) ∧ (∫ z', f z' ∂(κ w)) ≤ α * f w) :
    ∀ (t : ℕ) (z : S), Integrable f ((κ ^ t) z) ∧ (∫ z', f z' ∂((κ ^ t) z)) ≤ α ^ t * f z
  | 0, z => ⟨pow_zero κ ▸ integrable_dirac' Measurable.of_discrete.stronglyMeasurable (by simp),
      by simp [pow_zero, Kernel.one_def, Kernel.id_apply, integral_dirac]⟩
  | t + 1, z => by
      have ih := int_pow_mul_le κ hf0 hα h1 t z
      have hp : κ ^ (t + 1) = κ ∘ₖ (κ ^ t) := by rw [pow_succ']; rfl
      have ho : Integrable (fun w ↦ ∫ z', ‖f z'‖ ∂(κ w)) ((κ ^ t) z) := (ih.1.const_mul α).mono'
        dASM (ae_of_all _ fun w ↦ by
          rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _),
            integral_congr_ae (ae_of_all _ fun z' ↦ Real.norm_of_nonneg (hf0 z'))]; exact (h1 w).2)
      have hi : Integrable f ((κ ^ (t + 1)) z) :=
        hp ▸ (integrable_comp_iff dASM).mpr ⟨ae_of_all _ fun w ↦ (h1 w).1, ho⟩
      refine ⟨hi, ?_⟩; rw [hp, Kernel.integral_comp (hp ▸ hi)]
      exact ((integral_mono (hp ▸ hi).integral_comp (ih.1.const_mul α) fun w ↦ (h1 w).2).trans_eq
        (integral_const_mul α _)).trans ((mul_le_mul_of_nonneg_left ih.2 hα).trans_eq (by ring))

/-- Multi-step affine recurrence bound for Bochner integrals under Markov kernel iterates. -/
theorem integral_pow_affine_le {S : Type*} [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (κ : Kernel S S) [IsMarkovKernel κ] {g : S → ℝ} {a c : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hc0 : 0 ≤ c) (hg : ∀ t s, Integrable g ((κ ^ t) s))
    (h1 : ∀ s, (∫ s', g s' ∂(κ s)) ≤ a * g s + c) (s₀ : S) :
    ∀ t : ℕ, (∫ s', g s' ∂((κ ^ t) s₀)) ≤ a ^ t * g s₀ + (t : ℝ) * c
  | 0 => by simp [pow_zero, Kernel.one_def, Kernel.id_apply, integral_dirac]
  | t + 1 => by
      have ih := integral_pow_affine_le κ ha0 ha1 hc0 hg h1 s₀ t
      have hp : κ ^ (t + 1) = κ ∘ₖ (κ ^ t) := by rw [pow_succ']; rfl
      have hi : Integrable g ((κ ∘ₖ (κ ^ t)) s₀) := hp ▸ hg (t + 1) s₀
      have hm := integral_mono hi.integral_comp
        (iAdd ((hg t s₀).const_mul a) (integrable_const c)) h1
      rw [int_add_c ((hg t s₀).const_mul a) c, integral_const_mul,
        ← Kernel.integral_comp hi, ← hp] at hm
      have := mul_le_of_le_one_left (mul_nonneg (Nat.cast_nonneg t) hc0) ha1
      have := hm.trans (add_le_add (mul_le_mul_of_nonneg_left ih ha0) le_rfl)
      push_cast; linarith [show a ^ (t + 1) * g s₀ = a * (a ^ t * g s₀) by ring]

/-- Perpendicular norm vanishes on single-server queues (`N = 1`). -/
theorem norm_queuePerp_one (q : Fin 1 → ℕ) : ‖queuePerp q‖ = 0 := by
  have h : queuePerp q = 0 := by
    ext n; fin_cases n; simp [queuePerp_apply, queueAvg_def, queueL1_def]
  simp [h]

/-- Cauchy–Schwarz bound on `|∑ n, queuePerp q n * c n|` when `|c n| ≤ B`. -/
theorem abs_sum_queuePerp_mul_le {N : ℕ} (q : Fin N → ℕ) (c : Fin N → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hc : ∀ n : Fin N, |c n| ≤ B) :
    |∑ n : Fin N, queuePerp q n * c n| ≤ B * Real.sqrt (N : ℝ) * ‖queuePerp q‖ :=
  calc |∑ n : Fin N, queuePerp q n * c n| ≤ ∑ n : Fin N, |queuePerp q n * c n| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ n : Fin N, |queuePerp q n| * B :=
        sum_le_sum fun n _ ↦ by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hc n) (abs_nonneg _)
    _ = B * ∑ n : Fin N, |queuePerp q n| := by rw [← sum_mul, mul_comm]
    _ ≤ B * (Real.sqrt (N : ℝ) * ‖queuePerp q‖) :=
        mul_le_mul_of_nonneg_left (sum_abs_le_sqrt_mul_norm _) hB
    _ = B * Real.sqrt (N : ℝ) * ‖queuePerp q‖ := by ring

/-- **Claim 1 (`appendix.tex:51-81`):** under `[NeZero N]` and `0 ≤ sys.slack`, one-step expected
`queueMin` increases by at most `μ_Σ` and expected `queueMax` decreases by at most `μ_Σ`. -/
theorem clm_bound {M N : ℕ} [NeZero N] (sys : LoadBalancingSystem M N) (pol : LEDPolicy M N)
    (hslack : 0 ≤ sys.slack) (z : LEDState M N) :
    (∫ z', (queueMin z'.1 : ℝ) ∂(ledKernel sys pol z)) ≤
        (queueMin z.1 : ℝ) + sys.totalServiceMean ∧
      (queueMax z.1 : ℝ) - sys.totalServiceMean ≤
        ∫ z', (queueMax z'.1 : ℝ) ∂(ledKernel sys pol z) := by
  obtain ⟨ha_i, ha_e⟩ := int_arr_slot sys pol z
  have hmax : Integrable (fun ω ↦ (queueMax (slotNextState z ω).1 : ℝ)) (slotM sys pol z) :=
    int_nn (iAdd (integrable_const (queueMax z.1 : ℝ)) ha_i) (fun _ ↦ Nat.cast_nonneg _)
      fun ω ↦ by
        have : queueMax (slotNextState z ω).1 ≤ queueMax z.1 + totalArrival ω.1 := by
          rw [queueMax_def]; exact sup'_le univ_nonempty _ fun n _ ↦ by
            have := le_queueMax z.1 n; have := routed_le_tot ω.1 ω.2.1 n
            simp only [slotNextState_def, nextQueue_apply]; omega
        exact_mod_cast this
  have hmin : Integrable (fun ω ↦ (queueMin (slotNextState z ω).1 : ℝ)) (slotM sys pol z) :=
    int_nn hmax (fun _ ↦ Nat.cast_nonneg _) fun ω ↦ Nat.cast_le.mpr (queueMin_le_queueMax _)
  have hsl : sys.totalArrivalMean ≤ sys.totalServiceMean := by
    rw [sys.slack_def] at hslack; linarith
  constructor
  · obtain ⟨i, _⟩ := exists_eq_queueMin z.1
    have hle := integral_mono hmin (iAdd (integrable_const (queueMin z.1 : ℝ)) ha_i) fun ω ↦ by
      have h1 := queueMin_le (slotNextState z ω).1 i; have := routed_le_tot ω.1 ω.2.1 i
      exact_mod_cast (by simp only [slotNextState_def, nextQueue_apply] at h1 ⊢; omega :
        queueMin (slotNextState z ω).1 ≤ queueMin z.1 + totalArrival ω.1)
    rw [int_c_add ha_i, ha_e] at hle; rw [led_eq_slot]; linarith
  · obtain ⟨i, _⟩ := exists_eq_queueMax z.1
    obtain ⟨hs_i, hs_e⟩ := integral_serv_slotSample sys pol z i
    have hle := integral_mono (iSub (integrable_const (queueMax z.1 : ℝ)) hs_i) hmax fun ω ↦ by
      have h1 := le_queueMax (slotNextState z ω).1 i
      have : (queueMax z.1 : ℝ) ≤ (queueMax (slotNextState z ω).1 : ℝ) + (ω.2.2.1 i : ℝ) := by
        exact_mod_cast (by simp only [slotNextState_def, nextQueue_apply] at h1 ⊢; omega :
          queueMax z.1 ≤ queueMax (slotNextState z ω).1 + ω.2.2.1 i)
      linarith
    rw [int_c_sub hs_i, hs_e] at hle; rw [led_eq_slot]; linarith [servMean_le_tot sys i]

/-- Multi-step exponential MGF bound for `|‖queuePerp z'.1‖ - ‖queuePerp z.1‖|` under
`((ledKernel sys pol) ^ T) z`. -/
theorem integral_exp_abs_perp_sub_pow_le {M N : ℕ} (sys : LoadBalancingSystem M N)
    (pol : LEDPolicy M N) (T : ℕ) {θ : ℝ} (hθ : 0 < θ) (hθ₁ : 2 * θ ≤ sys.θ₁)
    (hθ₂ : 4 * θ ≤ sys.θ₂) (z : LEDState M N) :
    Integrable (fun z' ↦ Real.exp (θ * |‖queuePerp z'.1‖ - ‖queuePerp z.1‖|))
        (((ledKernel sys pol) ^ T) z) ∧
      (∫ z', Real.exp (θ * |‖queuePerp z'.1‖ - ‖queuePerp z.1‖|)
        ∂(((ledKernel sys pol) ^ T) z)) ≤ (sys.D₁ * sys.D₂ ^ N) ^ T := by
  have h1 (w : LEDState M N) : Integrable (fun z' ↦ Real.exp (θ * |‖queuePerp z'.1‖ -
      ‖queuePerp w.1‖|)) (ledKernel sys pol w) ∧ (∫ z', Real.exp (θ * |‖queuePerp z'.1‖ -
      ‖queuePerp w.1‖|) ∂(ledKernel sys pol w)) ≤ sys.D₁ * sys.D₂ ^ N := by
    obtain ⟨hdom, hbd⟩ := integral_exp_step_norm_le sys pol w zero_lt_two hθ hθ₁ (by linarith)
    have hpt (ω : SlotSample M N) : Real.exp (θ * |‖queuePerp (slotNextState w ω).1‖ -
        ‖queuePerp w.1‖|) ≤ Real.exp (θ * (2 * (‖queueVec (routedArrivals ω.1 ω.2.1)‖ +
        2 * ‖queueVec ω.2.2.1‖))) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (slotNextState_def w ω ▸
        abs_norm_queuePerp_nextQueue_sub_le w.1 (routedArrivals ω.1 ω.2.1) ω.2.2.1) hθ.le)
    have hs : Integrable (fun ω ↦ Real.exp (θ * |‖queuePerp (slotNextState w ω).1‖ -
        ‖queuePerp w.1‖|)) (slotM sys pol w) := int_nn hdom (fun _ ↦ (Real.exp_pos _).le) hpt
    exact ⟨led_int sys pol w hs, by rw [led_eq_slot]; exact (integral_mono hs hdom hpt).trans hbd⟩
  have hD_nn : 0 ≤ sys.D₁ * sys.D₂ ^ N := by
    have hD1 := zero_le_one.trans sys.one_le_D₁; rcases eq_or_ne N 0 with rfl | hN0
    · simpa using hD1
    · have : NeZero N := ⟨hN0⟩
      exact mul_nonneg hD1 (pow_nonneg (zero_le_one.trans sys.one_le_D₂) N)
  let f : LEDState M N → ℝ := fun z' ↦ Real.exp (θ * |‖queuePerp z'.1‖ - ‖queuePerp z.1‖|)
  have hstep (w : LEDState M N) : Integrable f (ledKernel sys pol w) ∧
      (∫ z', f z' ∂(ledKernel sys pol w)) ≤ (sys.D₁ * sys.D₂ ^ N) * f w := by
    have htri (z' : LEDState M N) :
        f z' ≤ f w * Real.exp (θ * |‖queuePerp z'.1‖ - ‖queuePerp w.1‖|) := by
      dsimp [f]; rw [← Real.exp_add, Real.exp_le_exp, ← mul_add]; exact mul_le_mul_of_nonneg_left
        (by linarith [abs_sub_le ‖queuePerp z'.1‖ ‖queuePerp w.1‖ ‖queuePerp z.1‖]) hθ.le
    have hint : Integrable f (ledKernel sys pol w) :=
      int_nn ((h1 w).1.const_mul (f w)) (fun _ ↦ (Real.exp_pos _).le) htri
    refine ⟨hint, ((integral_mono hint ((h1 w).1.const_mul (f w)) htri).trans_eq
      (integral_const_mul _ _)).trans ?_⟩
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right (h1 w).2 (Real.exp_pos _).le
  simpa [f] using int_pow_mul_le (ledKernel sys pol) (fun _ ↦ (Real.exp_pos _).le) hD_nn hstep T z

/-- First and second moments of `‖queuePerp z'.1‖` are integrable under `((ledKernel)^T) z`. -/
theorem integrable_norm_queuePerp_pow {M N : ℕ} (sys : LoadBalancingSystem M N)
    (pol : LEDPolicy M N) (T : ℕ) (z : LEDState M N) :
    Integrable (fun z' ↦ ‖queuePerp z'.1‖) (((ledKernel sys pol) ^ T) z) ∧
      Integrable (fun z' ↦ ‖queuePerp z'.1‖ ^ 2) (((ledKernel sys pol) ^ T) z) := by
  let θ := min (sys.θ₁ / 2) (sys.θ₂ / 4)
  have hθ : 0 < θ := lt_min (half_pos sys.hθ₁) (div_pos sys.hθ₂ (by norm_num))
  have hexp := (integral_exp_abs_perp_sub_pow_le sys pol T hθ
    (by linarith [min_le_left (sys.θ₁ / 2) (sys.θ₂ / 4)])
    (by linarith [min_le_right (sys.θ₁ / 2) (sys.θ₂ / 4)]) z).1
  refine ⟨int_nn (iAdd (integrable_const ‖queuePerp z.1‖) (hexp.const_mul (1 / θ)))
      (fun _ ↦ norm_nonneg _) (fun z' ↦ ?_),
    int_nn (iAdd (integrable_const (2 * ‖queuePerp z.1‖ ^ 2)) (hexp.const_mul (4 / θ ^ 2)))
      (fun _ ↦ sq_nonneg _) (fun z' ↦ ?_)⟩
  · have := Real.add_one_le_exp (θ * |‖queuePerp z'.1‖ - ‖queuePerp z.1‖|)
    have : |‖queuePerp z'.1‖ - ‖queuePerp z.1‖| ≤
        (1 / θ) * Real.exp (θ * |‖queuePerp z'.1‖ - ‖queuePerp z.1‖|) := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hθ]; linarith
    linarith [le_abs_self (‖queuePerp z'.1‖ - ‖queuePerp z.1‖)]
  · have hq := Real.quadratic_le_exp_of_nonneg
      (x := θ * |‖queuePerp z'.1‖ - ‖queuePerp z.1‖|) (by positivity)
    have h2 : 2 * |‖queuePerp z'.1‖ - ‖queuePerp z.1‖| ^ 2 ≤
        (4 / θ ^ 2) * Real.exp (θ * |‖queuePerp z'.1‖ - ‖queuePerp z.1‖|) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hθ)]
      linarith [mul_nonneg hθ.le (abs_nonneg (‖queuePerp z'.1‖ - ‖queuePerp z.1‖)),
        show (θ * |‖queuePerp z'.1‖ - ‖queuePerp z.1‖|) ^ 2 =
          θ ^ 2 * |‖queuePerp z'.1‖ - ‖queuePerp z.1‖| ^ 2 by ring]
    rw [sq_abs] at h2; nlinarith [sq_nonneg (‖queuePerp z'.1‖ - 2 * ‖queuePerp z.1‖)]

/-- Integrability of bounded linear functionals of `queuePerp` under `((ledKernel)^T) z`. -/
theorem integrable_sum_queuePerp_mul {M N : ℕ} (sys : LoadBalancingSystem M N)
    (pol : LEDPolicy M N) (T : ℕ) (z : LEDState M N) (c : LEDState M N → Fin N → ℝ) {B : ℝ}
    (hB : 0 ≤ B) (hc : ∀ w n, |c w n| ≤ B) :
    Integrable (fun w ↦ ∑ n : Fin N, queuePerp w.1 n * c w n) (((ledKernel sys pol) ^ T) z) :=
  ((integrable_norm_queuePerp_pow sys pol T z).1.const_mul (B * Real.sqrt (N : ℝ))).mono' dASM
    (ae_of_all _ fun w ↦ by
      rw [Real.norm_eq_abs]; exact abs_sum_queuePerp_mul_le w.1 _ hB (hc w))

end HelpersAndClaimOne

/-! ### 2. `ledStateL1` integrability, two-step spread contraction, and Lemma 4 (`lem_neg_drift`) -/

section NegDrift

/-- Total `ℓ¹` state norm `1 + ‖Q‖₁ + ∑ m, ‖Q̃^m‖₁` dominating linear functionals on `LEDState`. -/
def ledStateL1 {M N : ℕ} (z : LEDState M N) : ℝ :=
  1 + queueL1 z.1 + ∑ m : Fin M, queueL1 (z.2 m)

lemma ledStateL1_def {M N : ℕ} (z : LEDState M N) :
    ledStateL1 z = 1 + queueL1 z.1 + ∑ m : Fin M, queueL1 (z.2 m) := by rfl

theorem ledStateL1_nonneg {M N : ℕ} (z : LEDState M N) : 0 ≤ ledStateL1 z := by
  have := queueL1_nonneg z.1
  have : 0 ≤ ∑ m, queueL1 (z.2 m) := sum_nonneg fun _ _ ↦ queueL1_nonneg _
  rw [ledStateL1_def]; linarith

/-- `‖queuePerp w.1‖` is bounded by `ledStateL1 w`. -/
theorem norm_queuePerp_le_ledStateL1 {M N : ℕ} (w : LEDState M N) :
    |‖queuePerp w.1‖| ≤ 1 * ledStateL1 w := by
  have := (norm_queuePerp_le_norm_queueVec w.1).trans (norm_queueVec_le_queueL1 w.1)
  have : 0 ≤ ∑ m, queueL1 (w.2 m) := sum_nonneg fun _ _ ↦ queueL1_nonneg _
  rw [abs_of_nonneg (norm_nonneg _), one_mul, ledStateL1_def]; linarith

/-- Each estimation error `estError w m n` is bounded by `ledStateL1 w`. -/
theorem estError_le_ledStateL1 {M N : ℕ} (w : LEDState M N) (m : Fin M) (n : Fin N) :
    |estError w m n| ≤ 1 * ledStateL1 w := by
  rw [abs_of_nonneg (estError_nonneg _ _ _), one_mul, estError_def]
  have := queueL1_def w.1 ▸ single_le_sum (fun k _ ↦ Nat.cast_nonneg (w.1 k)) (mem_univ n)
  have := (queueL1_def (w.2 m) ▸ single_le_sum (fun k _ ↦ Nat.cast_nonneg (w.2 m k))
    (mem_univ n)).trans (single_le_sum (fun m' _ ↦ queueL1_nonneg (w.2 m')) (mem_univ m))
  rw [ledStateL1_def, abs_le]; constructor <;>
    linarith [(Nat.cast_nonneg (w.1 n) : (0 : ℝ) ≤ _), (Nat.cast_nonneg (w.2 m n) : (0 : ℝ) ≤ _)]

/-- Estimation spread `|queueMin (w.2 m) - queueMax (w.2 m)|` is bounded by `ledStateL1 w`. -/
theorem abs_estSpread_le_ledStateL1 {M N : ℕ} [NeZero N] (m : Fin M) (w : LEDState M N) :
    |(queueMin (w.2 m) : ℝ) - (queueMax (w.2 m) : ℝ)| ≤ 1 * ledStateL1 w := by
  obtain ⟨i, hi⟩ := exists_eq_queueMax (w.2 m)
  have :=
    hi ▸ queueL1_def (w.2 m) ▸ single_le_sum (fun k _ ↦ Nat.cast_nonneg (w.2 m k)) (mem_univ i)
  have := single_le_sum (fun m' _ ↦ queueL1_nonneg (w.2 m')) (mem_univ m)
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (queueMin_le_queueMax _))),
    ledStateL1_def]
  linarith [queueL1_nonneg w.1, (Nat.cast_nonneg (queueMin (w.2 m)) : (0 : ℝ) ≤ _)]

/-- Integrability of `ledStateL1` under every `t`-step law `((ledKernel sys pol) ^ t) z`. -/
theorem integrable_ledStateL1_pow {M N : ℕ} (sys : LoadBalancingSystem M N) (pol : LEDPolicy M N)
    (t : ℕ) (z : LEDState M N) : Integrable ledStateL1 (((ledKernel sys pol) ^ t) z) := by
  let α := (1 + (M : ℝ)) * (1 + sys.totalArrivalMean)
  have hM : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  refine (int_pow_mul_le (ledKernel sys pol) ledStateL1_nonneg (α := α)
    (mul_nonneg (by linarith) (by linarith [sys.totalArrivalMean_nonneg])) (fun w ↦ ?_) t z).1
  obtain ⟨ha_i, ha_e⟩ := int_arr_slot sys pol w
  have hpt (ω : SlotSample M N) : ledStateL1 (slotNextState w ω) ≤
      (1 + (M : ℝ)) * ledStateL1 w + (1 + (M : ℝ)) * (totalArrival ω.1 : ℝ) := by
    have hq : queueL1 (slotNextState w ω).1 ≤ queueL1 w.1 + (totalArrival ω.1 : ℝ) := by
      rw [queueL1_def, queueL1_def, ← sum_routedArrivals ω.1 ω.2.1, Nat.cast_sum, ← sum_add_distrib]
      exact sum_le_sum fun n _ ↦ by
        simp only [slotNextState_def, nextQueue_apply]
        exact_mod_cast Nat.sub_le (w.1 n + routedArrivals ω.1 ω.2.1 n) (ω.2.2.1 n)
    have hm (m : Fin M) :
        queueL1 ((slotNextState w ω).2 m) ≤ queueL1 (slotNextState w ω).1 + queueL1 (w.2 m) := by
      simp only [queueL1_def, ← sum_add_distrib]; refine sum_le_sum fun n _ ↦ ?_
      rw [slotNextState_def]; dsimp only
      split_ifs <;> [exact le_add_of_nonneg_right (Nat.cast_nonneg _);
        exact le_add_of_nonneg_left (Nat.cast_nonneg _)]
    have he : (∑ m : Fin M, queueL1 ((slotNextState w ω).2 m)) ≤
        (M : ℝ) * queueL1 (slotNextState w ω).1 + ∑ m : Fin M, queueL1 (w.2 m) :=
      (sum_le_sum fun m _ ↦ hm m).trans_eq (by simp [sum_add_distrib])
    have : 0 ≤ ∑ m : Fin M, queueL1 (w.2 m) := sum_nonneg fun _ _ ↦ queueL1_nonneg _
    simp only [ledStateL1_def] at *; nlinarith
  have hdom := iAdd (integrable_const ((1 + (M : ℝ)) * ledStateL1 w))
    (ha_i.const_mul (1 + (M : ℝ)))
  have hs : Integrable (fun ω ↦ ledStateL1 (slotNextState w ω)) (slotM sys pol w) :=
    int_nn hdom (fun _ ↦ ledStateL1_nonneg _) hpt
  refine ⟨led_int sys pol w hs, ?_⟩; rw [led_eq_slot]
  have hm := (integral_mono hs hdom hpt).trans_eq <| by
    rw [int_c_add (ha_i.const_mul _), integral_const_mul, ha_e]
  have hw1 : 1 ≤ ledStateL1 w := by
    have := queueL1_nonneg w.1
    have : 0 ≤ ∑ m, queueL1 (w.2 m) := sum_nonneg fun _ _ ↦ queueL1_nonneg _
    rw [ledStateL1_def]; linarith
  have hlin := le_mul_of_one_le_right (mul_nonneg (by linarith [hM] : (0 : ℝ) ≤ 1 + M)
    sys.totalArrivalMean_nonneg) hw1
  dsimp only [α]
  linarith [hm, hlin, show (1 + (M : ℝ)) * (1 + sys.totalArrivalMean) * ledStateL1 w =
    (1 + (M : ℝ)) * ledStateL1 w + (1 + (M : ℝ)) * sys.totalArrivalMean * ledStateL1 w by ring]

/-- Any observable bounded by `C * ledStateL1 w` is integrable under `((ledKernel)^t) z`. -/
theorem integrable_of_abs_le_ledStateL1 {M N : ℕ} (sys : LoadBalancingSystem M N)
    (pol : LEDPolicy M N) {f : LEDState M N → ℝ} {C : ℝ} (hf : ∀ w, |f w| ≤ C * ledStateL1 w)
    (t : ℕ) (z : LEDState M N) : Integrable f (((ledKernel sys pol) ^ t) z) :=
  ((integrable_ledStateL1_pow sys pol t z).const_mul C).mono' dASM
    (ae_of_all _ fun w ↦ by rw [Real.norm_eq_abs]; exact hf w)

private lemma int_slot_ind_le {M N : ℕ} (sys : LoadBalancingSystem M N) (pol : LEDPolicy M N)
    (w : LEDState M N) (m : Fin M) (i i_max : Fin N) {p c : ℝ}
    (hp : p ≤ updateProb sys pol w m i) (hc : c ≤ 0) (c₀ : ℝ) {f : SlotSample M N → ℝ}
    (hf : Integrable f (slotM sys pol w))
    (hpt : ∀ ω, f ω ≤ (if ω.2.2.2 m i = true then c else 0) +
      (c₀ + ((totalArrival ω.1 : ℝ) + (ω.2.2.1 i_max : ℝ)))) :
    (∫ ω, f ω ∂(slotM sys pol w)) ≤ p * c + c₀ + sys.totalArrivalMean + sys.serviceMean i_max := by
  have ha := int_arr_slot sys pol w; have hs := integral_serv_slotSample sys pol w i_max
  let S : Set (SlotSample M N) := {ω | ω.2.2.2 m i = true}
  have hind : Integrable (S.indicator fun _ ↦ c) (slotM sys pol w) :=
    (integrable_const _).indicator MeasurableSet.of_discrete
  have has := iAdd ha.1 hs.1
  have hle := integral_mono hf (iAdd hind (iAdd (integrable_const c₀) has)) fun ω ↦ by
    simpa [S, Set.indicator_apply] using hpt ω
  rw [integral_add hind (iAdd (integrable_const c₀) has),
    integral_indicator_const _ MeasurableSet.of_discrete, smul_eq_mul,
    show (slotM sys pol w).real S = updateProb sys pol w m i from
      (updateProb_def sys pol w m i).symm,
    int_c_add has, integral_add ha.1 hs.1, ha.2, hs.2] at hle
  linarith [mul_le_mul_of_nonpos_right hp hc]

/-- Two-step local-estimate spread contraction (`appendix.tex:36-111`):
`E[Q̃_min^(m)(t+2) - Q̃_max^(m)(t+2) | Z(t) = z] ≤ -(p^2 / √N) ‖Q_⊥(t)‖ + 4 μ_Σ`. -/
theorem two_step_estSpread_le {M N : ℕ} [NeZero N] (sys : LoadBalancingSystem M N)
    (pol : LEDPolicy M N) (hslack : 0 ≤ sys.slack) {p : ℝ}
    (hp : HasUniformUpdateProb sys pol p) (m : Fin M) (z : LEDState M N) :
    (∫ z₂, ((queueMin (z₂.2 m) : ℝ) - (queueMax (z₂.2 m) : ℝ)) ∂(((ledKernel sys pol) ^ 2) z)) ≤
      -(p ^ 2 / Real.sqrt (N : ℝ)) * ‖queuePerp z.1‖ + 4 * sys.totalServiceMean := by
  let κ := ledKernel sys pol
  let g : LEDState M N → ℝ := fun w ↦ (queueMin (w.2 m) : ℝ) - (queueMax (w.2 m) : ℝ)
  have hpow : κ ^ 2 = κ ∘ₖ κ := by rw [pow_two]; rfl
  have hint2 := integrable_of_abs_le_ledStateL1 sys pol (abs_estSpread_le_ledStateL1 m) 2 z
  rw [hpow, Kernel.integral_comp (hpow ▸ hint2), led_eq_slot]
  obtain ⟨hp0, hp_upd⟩ := hasUniformUpdateProb_iff.mp hp
  obtain ⟨i_max, hmax⟩ := exists_eq_queueMax z.1; obtain ⟨i_min, hmin⟩ := exists_eq_queueMin z.1
  have hdn : (queueMin z.1 : ℝ) - (queueMax z.1 : ℝ) ≤ 0 :=
    sub_nonpos.mpr (Nat.cast_le.mpr (queueMin_le_queueMax z.1))
  have h1_int (w : LEDState M N) : Integrable (fun ω ↦ g (slotNextState w ω)) (slotM sys pol w) :=
    (integrable_map_measure dASM dAM).mp (ledKernel_apply sys pol w ▸
      pow_one κ ▸ integrable_of_abs_le_ledStateL1 sys pol (abs_estSpread_le_ledStateL1 m) 1 w)
  have hinner (ω₀ : SlotSample M N) : (∫ z₂, g z₂ ∂(κ (slotNextState z ω₀))) ≤
      (if ω₀.2.2.2 m i_max = true then p * ((queueMin z.1 : ℝ) - (queueMax z.1 : ℝ)) else 0) +
        ((totalArrival ω₀.1 : ℝ) + sys.totalArrivalMean + (ω₀.2.2.1 i_max : ℝ) +
          sys.serviceMean i_max) := by
    let z₁ := slotNextState z ω₀; rw [led_eq_slot]
    have hbd := int_slot_ind_le sys pol z₁ m i_min i_max (hp_upd z₁ m i_min)
      (c := if ω₀.2.2.2 m i_max = true then (queueMin z.1 : ℝ) - (queueMax z.1 : ℝ) else 0)
      (by split_ifs <;> [exact hdn; exact le_rfl]) ((totalArrival ω₀.1 : ℝ) + (ω₀.2.2.1 i_max : ℝ))
      (h1_int z₁) fun ω₁ ↦ by
        let z₂ := slotNextState z₁ ω₁
        by_cases hG : ω₀.2.2.2 m i_max = true ∧ ω₁.2.2.2 m i_min = true
        · have hmn : queueMin (z₂.2 m) ≤ queueMin z.1 + totalArrival ω₀.1 + totalArrival ω₁.1 := by
            have := queueMin_le (z₂.2 m) i_min
            have : z₂.2 m i_min = z₂.1 i_min := by simp [z₂, slotNextState_def, hG.2]
            have := routed_le_tot ω₁.1 ω₁.2.1 i_min; have := routed_le_tot ω₀.1 ω₀.2.1 i_min
            simp only [z₂, z₁, slotNextState_def, nextQueue_apply] at *; omega
          have hmx : queueMax z.1 ≤ queueMax (z₂.2 m) + ω₀.2.2.1 i_max + ω₁.2.2.1 i_max := by
            have : z₁.2 m i_max = z₁.1 i_max := by simp [z₁, slotNextState_def, hG.1]
            have := le_queueMax (z₂.2 m) i_max
            by_cases h2u : ω₁.2.2.2 m i_max = true <;> simp only [z₂, z₁, slotNextState_def,
              nextQueue_apply, h2u, ↓reduceIte, Bool.false_eq_true] at * <;> omega
          have :
              (queueMin (z₂.2 m) : ℝ) ≤ queueMin z.1 + totalArrival ω₀.1 + totalArrival ω₁.1 := by
            exact_mod_cast hmn
          have : (queueMax z.1 : ℝ) ≤ queueMax (z₂.2 m) + ω₀.2.2.1 i_max + ω₁.2.2.1 i_max := by
            exact_mod_cast hmx
          simp only [g, hG.1, hG.2, ↓reduceIte]; linarith
        · have : (queueMin (z₂.2 m) : ℝ) ≤ queueMax (z₂.2 m) :=
            Nat.cast_le.mpr (queueMin_le_queueMax _)
          by_cases h0 : ω₀.2.2.2 m i_max = true <;> by_cases h1 : ω₁.2.2.2 m i_min = true
          · exact absurd ⟨h0, h1⟩ hG
          · simp only [g, h1, ↓reduceIte, Bool.false_eq_true]
            linarith [(Nat.cast_nonneg (totalArrival ω₀.1) : (0 : ℝ) ≤ _),
              (Nat.cast_nonneg (totalArrival ω₁.1) : (0 : ℝ) ≤ _),
              (Nat.cast_nonneg (ω₀.2.2.1 i_max) : (0 : ℝ) ≤ _),
              (Nat.cast_nonneg (ω₁.2.2.1 i_max) : (0 : ℝ) ≤ _)]
          · simp only [g, h0, h1, ↓reduceIte, Bool.false_eq_true]
            linarith [(Nat.cast_nonneg (totalArrival ω₀.1) : (0 : ℝ) ≤ _),
              (Nat.cast_nonneg (totalArrival ω₁.1) : (0 : ℝ) ≤ _),
              (Nat.cast_nonneg (ω₀.2.2.1 i_max) : (0 : ℝ) ≤ _),
              (Nat.cast_nonneg (ω₁.2.2.1 i_max) : (0 : ℝ) ≤ _)]
          · simp only [g, h1, ↓reduceIte, Bool.false_eq_true]
            linarith [(Nat.cast_nonneg (totalArrival ω₀.1) : (0 : ℝ) ≤ _),
              (Nat.cast_nonneg (totalArrival ω₁.1) : (0 : ℝ) ≤ _),
              (Nat.cast_nonneg (ω₀.2.2.1 i_max) : (0 : ℝ) ≤ _),
              (Nat.cast_nonneg (ω₁.2.2.1 i_max) : (0 : ℝ) ≤ _)]
    by_cases h0 : ω₀.2.2.2 m i_max = true <;> simp [h0] at hbd ⊢ <;> linarith
  have hiL : Integrable (fun ω₀ ↦ ∫ z₂, g z₂ ∂(κ (slotNextState z ω₀))) (slotM sys pol z) :=
    (integrable_map_measure dASM dAM).mp (ledKernel_apply sys pol z ▸ (hpow ▸ hint2).integral_comp)
  have hbd0 := int_slot_ind_le sys pol z m i_max i_max (hp_upd z m i_max)
    (mul_nonpos_of_nonneg_of_nonpos hp0.le hdn) (sys.totalArrivalMean + sys.serviceMean i_max) hiL
    fun ω₀ ↦ (hinner ω₀).trans_eq (by ring)
  have hsl : sys.totalArrivalMean ≤ sys.totalServiceMean := by
    rw [sys.slack_def] at hslack; linarith
  have hmu := servMean_le_tot sys i_max
  have hNpos : (0 : ℝ) < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N))
  have hsp : (queueMin z.1 : ℝ) - (queueMax z.1 : ℝ) ≤
      -(1 / Real.sqrt (N : ℝ)) * ‖queuePerp z.1‖ := by
    rw [neg_mul, one_div, le_neg, inv_mul_le_iff₀ hNpos]
    linarith [norm_queuePerp_le_sqrt_mul_max_sub_min z.1]
  have := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsp hp0.le) hp0.le).trans_eq
    (by ring : p * (p * (-(1 / Real.sqrt (N : ℝ)) * ‖queuePerp z.1‖)) =
      -(p ^ 2 / Real.sqrt (N : ℝ)) * ‖queuePerp z.1‖)
  linarith

/-- **Lemma 4 (`proof.tex:248-255`, `appendix.tex:26-120`):** multi-step `δ`-tilted
local-estimate negative drift for `T ≥ 3` with sharp constant `4 * sys.totalServiceMean ^ 2`. -/
theorem lem_neg_drift {M N : ℕ} [NeZero N] (sys : LoadBalancingSystem M N) (pol : LEDPolicy M N)
    (hslack : 0 ≤ sys.slack) {δ p : ℝ} (hδ : pol.dispatch.IsDeltaTilted sys.serviceMean δ)
    (hp : HasUniformUpdateProb sys pol p) (T : ℕ) (hT : 3 ≤ T) (z : LEDState M N) :
    ∑ t ∈ Finset.range T, (∫ z_t, (∑ n : Fin N, ∑ m : Fin M, ((z_t.2 m n : ℝ) -
        queueAvg (z_t.2 m)) * dispatchBeta sys.serviceMean pol.dispatch m (z_t.2 m) n *
        sys.arrivalMean m) ∂(((ledKernel sys pol) ^ t) z)) ≤
      -(sys.totalArrivalMean * δ * p ^ 2 / Real.sqrt (N : ℝ)) * ‖queuePerp z.1‖ +
        4 * sys.totalServiceMean ^ 2 := by
  have hμ_ne : ∑ j : Fin N, sys.serviceMean j ≠ 0 :=
    sys.totalServiceMean_def ▸ sys.totalServiceMean_pos.ne'
  rw [DispatchStrategy.isDeltaTilted_iff] at hδ
  let f : LEDState M N → ℝ := fun z_t ↦ ∑ n : Fin N, ∑ m : Fin M, ((z_t.2 m n : ℝ) -
    queueAvg (z_t.2 m)) * dispatchBeta sys.serviceMean pol.dispatch m (z_t.2 m) n *
    sys.arrivalMean m
  have hpt_tilt (z_t : LEDState M N) : f z_t ≤ ∑ m : Fin M,
      sys.arrivalMean m * δ * ((queueMin (z_t.2 m) : ℝ) - (queueMax (z_t.2 m) : ℝ)) := by
    dsimp [f]; rw [sum_comm]; refine sum_le_sum fun m _ ↦ ?_
    have hm : (∑ n : Fin N, ((z_t.2 m n : ℝ) - queueAvg (z_t.2 m)) * dispatchBeta sys.serviceMean
        pol.dispatch m (z_t.2 m) n * sys.arrivalMean m) = sys.arrivalMean m * ∑ n : Fin N,
        ((z_t.2 m n : ℝ) - queueAvg (z_t.2 m)) *
          dispatchBeta sys.serviceMean pol.dispatch m (z_t.2 m) n := by
      rw [mul_sum]; exact sum_congr rfl fun n _ ↦ by ring
    rw [hm, mul_assoc]; exact mul_le_mul_of_nonneg_left
      (sum_est_sub_avg_mul_dispatchBeta_le hμ_ne (hδ m) (z_t.2 m)) (sys.arrivalMean_nonneg m)
  have hterm_np (t : ℕ) : (∫ z_t, f z_t ∂(((ledKernel sys pol) ^ t) z)) ≤ 0 :=
    integral_nonpos_of_ae (ae_of_all _ fun z_t ↦ (hpt_tilt z_t).trans (sum_nonpos fun m _ ↦
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (sys.arrivalMean_nonneg m)
        ((DispatchStrategy.isDeltaTiltedAt_iff).mp (hδ m)).1.le)
        (sub_nonpos.mpr (Nat.cast_le.mpr (queueMin_le_queueMax _)))))
  rcases eq_or_ne M 0 with rfl | hM0
  · simp only [sys.totalArrivalMean_eq_sum, univ_eq_empty, sum_empty, sum_const_zero,
      integral_zero, zero_mul, zero_div, neg_zero, zero_add]; positivity
  have : NeZero M := ⟨hM0⟩
  rcases eq_or_ne N 1 with rfl | hN1
  · rw [norm_queuePerp_one z.1]
    exact (sum_nonpos fun t _ ↦ hterm_np t).trans (by norm_num; positivity)
  have hN2 : 2 ≤ N := by have := NeZero.pos N; omega
  have hδ1 := (hδ ⟨0, NeZero.pos M⟩).delta_le_one hN2 sys.serviceMean_pos
  have hδ0 : 0 < δ := ((DispatchStrategy.isDeltaTiltedAt_iff).mp (hδ ⟨0, NeZero.pos M⟩)).1
  have hsub : (∑ t ∈ Finset.range T, ∫ z_t, f z_t ∂(((ledKernel sys pol) ^ t) z)) ≤
      ∫ z_t, f z_t ∂(((ledKernel sys pol) ^ 2) z) := by
    rw [← add_sum_erase _ _ (mem_range.mpr (by omega : 2 < T))]
    exact add_le_of_nonpos_right (sum_nonpos fun t _ ↦ hterm_np t)
  have hL := integrable_of_abs_le_ledStateL1 sys pol (C := (N : ℝ) * ∑ m : Fin M, sys.arrivalMean m)
    (fun z_t ↦ by
      have hc (m : Fin M) (n : Fin N) :
          |(z_t.2 m n : ℝ) - queueAvg (z_t.2 m)| ≤ ledStateL1 z_t := by
        have hqm : queueL1 (z_t.2 m) ≤ ledStateL1 z_t :=
          (single_le_sum (fun m' _ ↦ queueL1_nonneg (z_t.2 m')) (mem_univ m)).trans
            (by rw [ledStateL1_def]; linarith [queueL1_nonneg z_t.1])
        have : queueAvg (z_t.2 m) ≤ queueL1 (z_t.2 m) :=
          queueAvg_def _ ▸ div_le_self (queueL1_nonneg _) (by exact_mod_cast NeZero.pos N)
        have : 0 ≤ queueAvg (z_t.2 m) :=
          queueAvg_def _ ▸ div_nonneg (queueL1_nonneg _) (Nat.cast_nonneg N)
        have : (z_t.2 m n : ℝ) ≤ queueL1 (z_t.2 m) :=
          queueL1_def _ ▸ single_le_sum (fun _ _ ↦ Nat.cast_nonneg _) (mem_univ n)
        rw [abs_le]; constructor <;> linarith [(Nat.cast_nonneg (z_t.2 m n) : (0 : ℝ) ≤ _)]
      calc |f z_t| ≤ ∑ n : Fin N, ∑ m : Fin M, ledStateL1 z_t * sys.arrivalMean m :=
            (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n _ ↦ (abs_sum_le_sum_abs _ _).trans
              (sum_le_sum fun m _ ↦ by
                rw [abs_mul, abs_mul, abs_of_nonneg (sys.arrivalMean_nonneg m)]
                exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (abs_nonneg _)
                  (abs_dispatchBeta_le_one sys.serviceMean_pos pol.dispatch m (z_t.2 m) n)).trans
                    (hc m n)) (sys.arrivalMean_nonneg m)))
        _ = ((N : ℝ) * ∑ m : Fin M, sys.arrivalMean m) * ledStateL1 z_t := by
            simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]; ring) 2 z
  have hRm (m : Fin M) : Integrable (fun z' ↦ sys.arrivalMean m * δ *
      ((queueMin (z'.2 m) : ℝ) - (queueMax (z'.2 m) : ℝ))) (((ledKernel sys pol) ^ 2) z) :=
    (integrable_of_abs_le_ledStateL1 sys pol (abs_estSpread_le_ledStateL1 m) 2 z).const_mul _
  have htot : (∑ t ∈ Finset.range T, ∫ z_t, f z_t ∂(((ledKernel sys pol) ^ t) z)) ≤
      ∑ m : Fin M, (sys.arrivalMean m * δ) *
        (-(p ^ 2 / Real.sqrt (N : ℝ)) * ‖queuePerp z.1‖ + 4 * sys.totalServiceMean) :=
    ((hsub.trans (integral_mono hL (integrable_finsetSum Finset.univ fun m _ ↦ hRm m)
      hpt_tilt)).trans_eq (integral_finsetSum Finset.univ fun m _ ↦ hRm m)).trans
      (sum_le_sum fun m _ ↦ by
        rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left
          (two_step_estSpread_le sys pol hslack hp m z)
          (mul_nonneg (sys.arrivalMean_nonneg m) hδ0.le))
  rw [← sum_mul] at htot; simp_rw [← sum_mul] at htot; rw [← sys.totalArrivalMean_eq_sum] at htot
  have hsl : sys.totalArrivalMean ≤ sys.totalServiceMean := by
    rw [sys.slack_def] at hslack; linarith
  have hprod := (mul_le_of_le_one_right sys.totalArrivalMean_nonneg hδ1).trans hsl
  have h4mu : 0 ≤ 4 * sys.totalServiceMean := by linarith [sys.totalServiceMean_pos]
  linarith [mul_le_mul_of_nonneg_right hprod h4mu,
    show (sys.totalArrivalMean * δ) * (-(p ^ 2 / Real.sqrt (N : ℝ)) * ‖queuePerp z.1‖ +
      4 * sys.totalServiceMean) = -(sys.totalArrivalMean * δ * p ^ 2 / Real.sqrt (N : ℝ)) *
      ‖queuePerp z.1‖ + (sys.totalArrivalMean * δ) * (4 * sys.totalServiceMean) by ring]

end NegDrift

/-! ### 3. Lemma 5 (`lem_Qservice_perp` and `lem_Qservice`) -/

section QServiceBound

/-- `ε`-independent one-step `‖queuePerp‖` increment constant `C₂` (`appendix.tex:129`). -/
noncomputable def perpStepConst (N : ℕ) (θ₁ D₁ θ₂ D₂ : ℝ) : ℝ :=
  2 * (D₁ / θ₁ + 2 * (N : ℝ) * (D₂ / θ₂))

lemma perpStepConst_def (N : ℕ) (θ₁ D₁ θ₂ D₂ : ℝ) :
    perpStepConst N θ₁ D₁ θ₂ D₂ = 2 * (D₁ / θ₁ + 2 * (N : ℝ) * (D₂ / θ₂)) := by rfl

/-- Nonnegativity of `perpStepConst` on any valid `LoadBalancingSystem`. -/
theorem perpStepConst_nonneg {M N : ℕ} [NeZero N] (sys : LoadBalancingSystem M N) :
    0 ≤ perpStepConst N sys.θ₁ sys.D₁ sys.θ₂ sys.D₂ := by
  have := zero_le_one.trans sys.one_le_D₁; have := zero_le_one.trans sys.one_le_D₂
  have := sys.hθ₁.le; have := sys.hθ₂.le; rw [perpStepConst_def]; positivity

/-- `ε`-independent additive bound `K₃` for Lemma 5 (`proof.tex:277`, `appendix.tex:138`). -/
noncomputable def qServiceConst (N T : ℕ) (θ₁ D₁ θ₂ D₂ : ℝ) : ℝ :=
  ((N : ℝ) * (D₂ / θ₂)) * Real.sqrt (N : ℝ) * (T : ℝ) ^ 2 * perpStepConst N θ₁ D₁ θ₂ D₂

lemma qServiceConst_def (N T : ℕ) (θ₁ D₁ θ₂ D₂ : ℝ) :
    qServiceConst N T θ₁ D₁ θ₂ D₂ = ((N : ℝ) * (D₂ / θ₂)) * Real.sqrt (N : ℝ) * (T : ℝ) ^ 2 *
      perpStepConst N θ₁ D₁ θ₂ D₂ := by rfl

private lemma totServ_le_bd {M N : ℕ} (sys : LoadBalancingSystem M N) :
    sys.totalServiceMean ≤ (N : ℝ) * (sys.D₂ / sys.θ₂) :=
  sys.totalServiceMean_def ▸ (sum_le_sum fun n _ ↦ by
    simpa [Nat.factorial, one_div, inv_mul_eq_div, sys.serviceMean_def] using
      (sys.integrable_pow_serv n 1).2).trans_eq (by simp)

/-- Single-slot integrability and expectation bound for `2 * (A_Σ + 2 * ∑ S_n)`. -/
theorem integrable_slot_perp_step {M N : ℕ} (sys : LoadBalancingSystem M N)
    (pol : LEDPolicy M N) (w : LEDState M N) :
    Integrable (fun ω : SlotSample M N ↦
        2 * ((totalArrival ω.1 : ℝ) + 2 * ∑ n : Fin N, (ω.2.2.1 n : ℝ)))
        (slotSamplePMF sys pol w).toMeasure ∧
      (∫ ω : SlotSample M N,
        2 * ((totalArrival ω.1 : ℝ) + 2 * ∑ n : Fin N, (ω.2.2.1 n : ℝ))
          ∂(slotSamplePMF sys pol w).toMeasure) ≤
          perpStepConst N sys.θ₁ sys.D₁ sys.θ₂ sys.D₂ := by
  have ha := int_arr_slot sys pol w; have hs (n : Fin N) := integral_serv_slotSample sys pol w n
  have hsum_s : Integrable (fun ω : SlotSample M N ↦ ∑ n : Fin N, (ω.2.2.1 n : ℝ))
      (slotM sys pol w) := integrable_finsetSum Finset.univ fun n _ ↦ (hs n).1
  refine ⟨(iAdd ha.1 (hsum_s.const_mul 2)).const_mul 2, ?_⟩
  rw [integral_const_mul, integral_add ha.1 (hsum_s.const_mul 2), ha.2, integral_const_mul,
    integral_finsetSum Finset.univ fun n _ ↦ (hs n).1]
  simp_rw [fun n ↦ (hs n).2]; rw [← sys.totalServiceMean_def]
  have harr_bd : sys.totalArrivalMean ≤ sys.D₁ / sys.θ₁ := by
    simpa [Nat.factorial, one_div, inv_mul_eq_div, sys.totalArrivalMean_def] using
      (sys.integrable_pow_totalArrival 1).2
  have := totServ_le_bd sys; rw [perpStepConst_def]; linarith

/-- One-step perpendicular norm increment bound in terms of exogenous arrivals and services. -/
theorem abs_norm_queuePerp_slotNextState_le {M N : ℕ} (w : LEDState M N) (ω : SlotSample M N) :
    |‖queuePerp (slotNextState w ω).1‖ - ‖queuePerp w.1‖| ≤
      2 * ((totalArrival ω.1 : ℝ) + 2 * ∑ n : Fin N, (ω.2.2.1 n : ℝ)) := by
  have hq : (slotNextState w ω).1 = nextQueue w.1 (routedArrivals ω.1 ω.2.1) ω.2.2.1 := by
    simp [slotNextState_def]
  have := hq ▸ abs_norm_queuePerp_nextQueue_sub_le w.1 (routedArrivals ω.1 ω.2.1) ω.2.2.1
  have := norm_routedArrivals_le_totalArrival ω.1 ω.2.1
  have : ‖queueVec ω.2.2.1‖ ≤ ∑ n : Fin N, (ω.2.2.1 n : ℝ) :=
    (norm_queueVec_le_queueL1 ω.2.2.1).trans_eq (queueL1_def ω.2.2.1)
  linarith

/-- Two-sided `t`-step drift bounds for `‖queuePerp z'.1‖` (`appendix.tex:123-130`). -/
theorem integral_norm_queuePerp_pow_bounds {M N : ℕ} [NeZero N] (sys : LoadBalancingSystem M N)
    (pol : LEDPolicy M N) (z : LEDState M N) (t : ℕ) :
    ‖queuePerp z.1‖ - (t : ℝ) * perpStepConst N sys.θ₁ sys.D₁ sys.θ₂ sys.D₂ ≤
        (∫ z', ‖queuePerp z'.1‖ ∂(((ledKernel sys pol) ^ t) z)) ∧
      (∫ z', ‖queuePerp z'.1‖ ∂(((ledKernel sys pol) ^ t) z)) ≤
        ‖queuePerp z.1‖ + (t : ℝ) * perpStepConst N sys.θ₁ sys.D₁ sys.θ₂ sys.D₂ := by
  let κ := ledKernel sys pol
  let pSC := perpStepConst N sys.θ₁ sys.D₁ sys.θ₂ sys.D₂
  have hstep (w : LEDState M N) : ‖queuePerp w.1‖ - pSC ≤ (∫ z', ‖queuePerp z'.1‖ ∂(κ w)) ∧
        (∫ z', ‖queuePerp z'.1‖ ∂(κ w)) ≤ ‖queuePerp w.1‖ + pSC := by
    rw [led_eq_slot]; obtain ⟨hd_i, hd_b⟩ := integrable_slot_perp_step sys pol w
    have hhi := iAdd (integrable_const ‖queuePerp w.1‖) hd_i
    have hlo := iSub (integrable_const ‖queuePerp w.1‖) hd_i
    have hlhs : Integrable (fun ω ↦ ‖queuePerp (slotNextState w ω).1‖) (slotM sys pol w) :=
      int_nn hhi (fun _ ↦ norm_nonneg _) fun ω ↦ by
        linarith [(abs_le.mp (abs_norm_queuePerp_slotNextState_le w ω)).2]
    have h1 := integral_mono hlo hlhs fun ω ↦ by
      linarith [(abs_le.mp (abs_norm_queuePerp_slotNextState_le w ω)).1]
    have h2 := integral_mono hlhs hhi fun ω ↦ by
      linarith [(abs_le.mp (abs_norm_queuePerp_slotNextState_le w ω)).2]
    rw [int_c_sub hd_i] at h1; rw [int_c_add hd_i] at h2; exact ⟨by linarith, by linarith⟩
  have h_hi := integral_pow_affine_le κ zero_le_one le_rfl (perpStepConst_nonneg sys)
    (fun r s ↦ (integrable_norm_queuePerp_pow sys pol r s).1)
    (fun w ↦ by simpa using (hstep w).2) z t
  have h_lo := integral_pow_affine_le κ zero_le_one le_rfl (perpStepConst_nonneg sys)
    (fun r s ↦ (integrable_norm_queuePerp_pow sys pol r s).1.neg) (fun w ↦ by
      change (∫ s', -(‖queuePerp s'.1‖) ∂(κ w)) ≤ 1 * (-‖queuePerp w.1‖) + pSC
      rw [integral_neg]; linarith [(hstep w).1]) z t
  simp only [integral_neg, one_pow, one_mul, Pi.neg_apply] at h_lo
  rw [one_pow, one_mul] at h_hi; exact ⟨by linarith, h_hi⟩

/-- **Lemma 5 (perpendicular form, `proof.tex:273-283`, `appendix.tex:121-141`):**
`ε`-independent bound on the service-slack perpendicular drift. -/
theorem lem_Qservice_perp {M N : ℕ} [NeZero N] (sys : LoadBalancingSystem M N)
    (pol : LEDPolicy M N) (hslack : 0 ≤ sys.slack) (T : ℕ) (z : LEDState M N) :
    ∑ t ∈ Finset.range T, (∫ z_t, (∑ n : Fin N,
        queuePerp z_t.1 n * (-sys.slack * sys.serviceMean n / sys.totalServiceMean))
        ∂(((ledKernel sys pol) ^ t) z)) ≤
      sys.slack * Real.sqrt (N : ℝ) * (T : ℝ) * ‖queuePerp z.1‖ +
        qServiceConst N T sys.θ₁ sys.D₁ sys.θ₂ sys.D₂ := by
  have hμ := sys.totalServiceMean_pos
  have hc_bd (n : Fin N) : |-sys.slack * sys.serviceMean n / sys.totalServiceMean| ≤ sys.slack := by
    rw [show -sys.slack * sys.serviceMean n / sys.totalServiceMean =
        -(sys.slack * (sys.serviceMean n / sys.totalServiceMean)) by ring, abs_neg,
      abs_of_nonneg (mul_nonneg hslack (div_nonneg (sys.serviceMean_pos n).le hμ.le))]
    exact mul_le_of_le_one_right hslack ((div_le_one hμ).mpr (servMean_le_tot sys n))
  have hterm (t : ℕ) : (∫ z_t, (∑ n : Fin N, queuePerp z_t.1 n * (-sys.slack * sys.serviceMean n /
        sys.totalServiceMean)) ∂(((ledKernel sys pol) ^ t) z)) ≤ sys.slack * Real.sqrt (N : ℝ) *
        (‖queuePerp z.1‖ + (t : ℝ) * perpStepConst N sys.θ₁ sys.D₁ sys.θ₂ sys.D₂) :=
    ((integral_mono (integrable_sum_queuePerp_mul sys pol t z _ hslack fun _ n ↦ hc_bd n)
      ((integrable_norm_queuePerp_pow sys pol t z).1.const_mul (sys.slack * Real.sqrt (N : ℝ)))
      fun z_t ↦ (le_abs_self _).trans (abs_sum_queuePerp_mul_le z_t.1 _ hslack hc_bd)).trans_eq
        (integral_const_mul _ _)).trans (mul_le_mul_of_nonneg_left
          (integral_norm_queuePerp_pow_bounds sys pol z t).2
            (mul_nonneg hslack (Real.sqrt_nonneg _)))
  have hsum_t : (∑ t ∈ Finset.range T, (t : ℝ)) ≤ (T : ℝ) ^ 2 :=
    (sum_le_sum (g := fun _ ↦ (T : ℝ)) fun t ht ↦ by
      exact_mod_cast (mem_range.mp ht).le).trans_eq (by simp [sq])
  have hsl_bd : sys.slack ≤ (N : ℝ) * (sys.D₂ / sys.θ₂) :=
    (show sys.slack ≤ sys.totalServiceMean by
      rw [sys.slack_def]; linarith [sys.totalArrivalMean_nonneg]).trans (totServ_le_bd sys)
  have hsum_le : ∑ t ∈ Finset.range T, (∫ z_t, (∑ n : Fin N, queuePerp z_t.1 n *
        (-sys.slack * sys.serviceMean n / sys.totalServiceMean)) ∂(((ledKernel sys pol) ^ t) z)) ≤
      sys.slack * Real.sqrt (N : ℝ) * (T : ℝ) * ‖queuePerp z.1‖ +
        (sys.slack * Real.sqrt (N : ℝ) * ∑ t ∈ Finset.range T, (t : ℝ)) *
          perpStepConst N sys.θ₁ sys.D₁ sys.θ₂ sys.D₂ := by
    refine (sum_le_sum fun t _ ↦ hterm t).trans_eq ?_
    simp_rw [mul_add, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum, ← sum_mul]
    ring
  have h1 : sys.slack * Real.sqrt (N : ℝ) * ∑ t ∈ Finset.range T, (t : ℝ) ≤
      ((N : ℝ) * (sys.D₂ / sys.θ₂)) * Real.sqrt (N : ℝ) * (T : ℝ) ^ 2 :=
    (mul_le_mul (mul_le_mul_of_nonneg_right hsl_bd (Real.sqrt_nonneg (N : ℝ))) hsum_t
      (sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (mul_nonneg (mul_nonneg (Nat.cast_nonneg N)
        (div_nonneg (zero_le_one.trans sys.one_le_D₂) sys.hθ₂.le)) (Real.sqrt_nonneg _))).trans_eq
      (by ring)
  have := mul_le_mul_of_nonneg_right h1 (perpStepConst_nonneg sys)
  rw [qServiceConst_def]; linarith

/-- **Lemma 5 (displayed queue-norm form, `proof.tex:277`):** immediate corollary of
`lem_Qservice_perp` via `‖queuePerp z.1‖ ≤ ‖queueVec z.1‖`. -/
theorem lem_Qservice {M N : ℕ} [NeZero N] (sys : LoadBalancingSystem M N)
    (pol : LEDPolicy M N) (hslack : 0 ≤ sys.slack) (T : ℕ) (z : LEDState M N) :
    ∑ t ∈ Finset.range T, (∫ z_t, (∑ n : Fin N,
        queuePerp z_t.1 n * (-sys.slack * sys.serviceMean n / sys.totalServiceMean))
        ∂(((ledKernel sys pol) ^ t) z)) ≤
      sys.slack * Real.sqrt (N : ℝ) * (T : ℝ) * ‖queueVec z.1‖ +
        qServiceConst N T sys.θ₁ sys.D₁ sys.θ₂ sys.D₂ := by
  have := mul_le_mul_of_nonneg_left (norm_queuePerp_le_norm_queueVec z.1)
    (mul_nonneg (mul_nonneg hslack (Real.sqrt_nonneg (N : ℝ))) (Nat.cast_nonneg T))
  linarith [lem_Qservice_perp sys pol hslack T z]

end QServiceBound

end Papers.arxiv_2002_08908
