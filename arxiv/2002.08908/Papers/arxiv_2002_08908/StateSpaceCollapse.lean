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

public import Papers.arxiv_2002_08908.CollapseCoupling
public import PaperLib.Probability.MarkovChain.HajekDrift

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Kernel.Composition.Comp

/-!
# State-Space Collapse for Light-Tailed Multi-Dispatcher LED Policies

Formalization of Proposition 1 (`prop_state_space_collapse`, ) from
`arXiv:2002.08908v1` (Section 5.2, `proof.tex:187-293`) under standard Lean axioms, establishing
uniform `ε`-independent steady-state perpendicular queue-length moment bounds via multi-step
quadratic Lyapunov drift and Hajek's exponential MGF theorem
(`PaperLib.Probability.MarkovChain`).
-/

public section

open Finset Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace Papers.arxiv_2002_08908

section StateSpaceCollapse

private noncomputable abbrev dB {M N : ℕ} (sys : LoadBalancingSystem M N) (pol : LEDPolicy M N)
    (m : Fin M) (w : LEDState M N) (n : Fin N) :=
  dispatchBeta sys.serviceMean pol.dispatch m (w.2 m) n

private lemma dASM {α : Type*} [MeasurableSpace α] [DiscreteMeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} : AEStronglyMeasurable f μ := Measurable.of_discrete.aestronglyMeasurable

private lemma dAM {α β : Type*} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {f : α → β} : AEMeasurable f μ :=
  Measurable.of_discrete.aemeasurable

private lemma int_nn {Ω : Type*} [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] {μ : Measure Ω}
    {f u : Ω → ℝ} (hu : Integrable u μ) (h0 : ∀ ω, 0 ≤ f ω) (hle : ∀ ω, f ω ≤ u ω) :
    Integrable f μ :=
  hu.mono' dASM (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (h0 ω)]; exact hle ω)

private lemma iAdd {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) : Integrable (fun x ↦ f x + g x) μ := hf.add hg

private lemma iSub {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) : Integrable (fun x ↦ f x - g x) μ := hf.sub hg

private lemma led_eq_slot {M N : ℕ} (sys : LoadBalancingSystem M N) (pol : LEDPolicy M N)
    (z : LEDState M N) (f : LEDState M N → ℝ) :
    (∫ z', f z' ∂(ledKernel sys pol z)) =
      ∫ ω, f (slotNextState z ω) ∂(slotSamplePMF sys pol z).toMeasure :=
  ledKernel_apply sys pol z ▸ integral_map dAM dASM

private lemma int_sub_c {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → ℝ} (hf : Integrable f μ) (c : ℝ) : (∫ x, f x - c ∂μ) = (∫ x, f x ∂μ) - c := by
  rw [integral_sub hf (integrable_const c), integral_const, probReal_univ, smul_eq_mul, one_mul]

private lemma servMean_le_tot {M N : ℕ} (sys : LoadBalancingSystem M N) (n : Fin N) :
    sys.serviceMean n ≤ sys.totalServiceMean :=
  sys.totalServiceMean_def ▸ single_le_sum (fun j _ ↦ (sys.serviceMean_pos j).le) (mem_univ n)

private lemma psi_pt_le {M N : ℕ} [NeZero N] (sys : LoadBalancingSystem M N) (pol : LEDPolicy M N)
    {δ : ℝ} {m : Fin M} (hδm : pol.dispatch.IsDeltaTiltedAt sys.serviceMean m δ)
    (w : LEDState M N) :
    (∑ n : Fin N, queuePerp w.1 n * dB sys pol m w n) ≤
      (∑ n : Fin N, estError w m n) + δ * ((queueMin (w.2 m) : ℝ) - (queueMax (w.2 m) : ℝ)) := by
  have hμ_ne : ∑ j : Fin N, sys.serviceMean j ≠ 0 :=
    sys.totalServiceMean_def ▸ sys.totalServiceMean_pos.ne'
  have havg : (∑ n : Fin N, (queueAvg (w.2 m) - queueAvg w.1) * dB sys pol m w n) = 0 := by
    rw [← mul_sum]; simp [dB, sum_dispatchBeta hμ_ne]
  have hdec : (∑ n : Fin N, queuePerp w.1 n * dB sys pol m w n) =
      (∑ n : Fin N, ((w.1 n : ℝ) - (w.2 m n : ℝ)) * dB sys pol m w n) +
      (∑ n : Fin N, ((w.2 m n : ℝ) - queueAvg (w.2 m)) * dB sys pol m w n) +
      (∑ n : Fin N, (queueAvg (w.2 m) - queueAvg w.1) * dB sys pol m w n) := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun n _ ↦ by rw [queuePerp_apply]; ring
  have h1 : (∑ n : Fin N, ((w.1 n : ℝ) - (w.2 m n : ℝ)) * dB sys pol m w n) ≤
      ∑ n : Fin N, estError w m n :=
    sum_le_sum fun n _ ↦ (le_abs_self _).trans <| by
      rw [abs_mul, ← estError_def]; exact mul_le_of_le_one_right (estError_nonneg _ _ _)
        (abs_dispatchBeta_le_one sys.serviceMean_pos pol.dispatch m (w.2 m) n)
  linarith [sum_est_sub_avg_mul_dispatchBeta_le hμ_ne hδm (w.2 m)]

private lemma int_add3_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g₁ g₂ g₃ : Ω → ℝ}
    (c : ℝ) (hf : Integrable f μ) (h1 : Integrable g₁ μ) (h2 : Integrable g₂ μ)
    (h3 : Integrable g₃ μ) (hle : ∀ ω, f ω ≤ g₁ ω + c * g₂ ω + g₃ ω) :
    (∫ ω, f ω ∂μ) ≤ (∫ ω, g₁ ω ∂μ) + c * (∫ ω, g₂ ω ∂μ) + (∫ ω, g₃ ω ∂μ) := by
  have hm := (integral_mono hf ((h1.add (h2.const_mul c)).add h3) fun ω ↦ by
    dsimp only [Pi.add_apply]; exact hle ω).trans_eq (integral_add (h1.add (h2.const_mul c)) h3)
  dsimp only [Pi.add_apply] at hm; rwa [integral_add h1 (h2.const_mul c), integral_const_mul] at hm

private noncomputable def psiDriftC (N T : ℕ) (p μSum θ₁ D₁ θ₂ D₂ : ℝ) : ℝ :=
  let C₂ := perpStepConst N θ₁ D₁ θ₂ D₂
  (T : ℝ) * (Real.sqrt (N : ℝ) * (T : ℝ) * C₂ + (2 * (N : ℝ) * (T : ℝ) * μSum + 4 * μSum +
    ((p ^ 2 / Real.sqrt (N : ℝ) * (1 + (N : ℝ)) + Real.sqrt (N : ℝ) * (N : ℝ)) * (T : ℝ)) * C₂))

private noncomputable def perpSqDriftC (N T : ℕ) (p μSum θ₁ D₁ θ₂ D₂ : ℝ) : ℝ :=
  2 * μSum * psiDriftC N T p μSum θ₁ D₁ θ₂ D₂ +
    2 * qServiceConst N T θ₁ D₁ θ₂ D₂ + (T : ℝ) * slotSecondMomentBound N θ₁ D₁ θ₂ D₂

private lemma psi_drift_step_bound {M N : ℕ} [NeZero N] (sys : LoadBalancingSystem M N)
    (pol : LEDPolicy M N) (hslack : 0 ≤ sys.slack) {δ p : ℝ}
    (hδ : pol.dispatch.IsDeltaTilted sys.serviceMean δ) (hp : HasUniformUpdateProb sys pol p)
    (m : Fin M) (k₀ B : ℕ) (hk₀_1 : (N : ℝ) * (1 - p) ^ k₀ ≤ 1 / 2)
    (hk₀_2 : Real.sqrt (N : ℝ) * (N : ℝ) * (1 - p) ^ k₀ ≤ δ * p ^ 2 / (4 * Real.sqrt (N : ℝ)))
    (hB_ge : ((k₀ + 2 : ℕ) : ℝ) * Real.sqrt (N : ℝ) + 1 ≤
      (B : ℝ) * (δ * p ^ 2 / (4 * Real.sqrt (N : ℝ)))) (z : LEDState M N) :
    let T := k₀ + 2 + B
    ∑ t ∈ Finset.range T, (∫ w, (∑ n : Fin N, queuePerp w.1 n * dB sys pol m w n)
        ∂(((ledKernel sys pol) ^ t) z)) ≤
      -1 * ‖queuePerp z.1‖ + psiDriftC N T p sys.totalServiceMean sys.θ₁ sys.D₁ sys.θ₂ sys.D₂ := by
  intro T; rw [DispatchStrategy.isDeltaTilted_iff] at hδ; have hδm := hδ m
  obtain ⟨_, hp_upd⟩ := hasUniformUpdateProb_iff.mp hp
  have hp1 : p ≤ 1 := (hp_upd z m ⟨0, NeZero.pos N⟩).trans (updateProb_le_one sys pol z m _)
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  let pSC := perpStepConst N sys.θ₁ sys.D₁ sys.θ₂ sys.D₂
  rcases eq_or_ne N 1 with rfl | hN1
  · rw [norm_queuePerp_one z.1, mul_zero, zero_add]
    have hs0 : (∑ t ∈ Finset.range T, ∫ w, (∑ n : Fin 1, queuePerp w.1 n * dB sys pol m w n)
        ∂(((ledKernel sys pol) ^ t) z)) = 0 := sum_eq_zero fun t _ ↦ by
      rw [show (fun w : LEDState M 1 ↦ ∑ n : Fin 1, queuePerp w.1 n * dB sys pol m w n) = 0 from
        funext fun w ↦ by simp [queuePerp_apply, queueAvg_def, queueL1_def]]; simp
    rw [hs0]; have := perpStepConst_nonneg sys; have := sys.totalServiceMean_pos.le
    dsimp [psiDriftC]; positivity
  have hN2 : 2 ≤ N := by have := NeZero.pos N; omega
  have hδ1 := hδm.delta_le_one hN2 sys.serviceMean_pos
  have hδ0 : 0 < δ := ((DispatchStrategy.isDeltaTiltedAt_iff).mp hδm).1
  let κ := ledKernel sys pol; let κ_a := augKernel sys pol m
  let Ψ : LEDState M N → ℝ := fun w ↦ ∑ n : Fin N, queuePerp w.1 n * dB sys pol m w n
  have hΨ_abs (w : LEDState M N) : |Ψ w| ≤ Real.sqrt (N : ℝ) * ‖queuePerp w.1‖ := by
    simpa only [one_mul] using abs_sum_queuePerp_mul_le w.1 _ zero_le_one fun n ↦
      abs_dispatchBeta_le_one sys.serviceMean_pos pol.dispatch m (w.2 m) n
  have hsplit : (∑ t ∈ Finset.range T, ∫ w, Ψ w ∂((κ ^ t) z)) =
      (∑ t ∈ Finset.range (k₀ + 2), ∫ w, Ψ w ∂((κ ^ t) z)) +
        ∑ j ∈ Finset.range B, ∫ w, Ψ w ∂((κ ^ (k₀ + j + 2)) z) :=
    (sum_range_add _ (k₀ + 2) B).trans (congrArg _ (sum_congr rfl fun j _ ↦ by
      rw [show k₀ + 2 + j = k₀ + j + 2 by omega]))
  let C_i := Real.sqrt (N : ℝ) * (T : ℝ) * pSC
  have hinit_bd : (∑ t ∈ Finset.range (k₀ + 2), ∫ w, Ψ w ∂((κ ^ t) z)) ≤
      ((k₀ + 2 : ℕ) : ℝ) * Real.sqrt (N : ℝ) * ‖queuePerp z.1‖ + ((k₀ + 2 : ℕ) : ℝ) * C_i := by
    refine (sum_le_sum (g := fun _ ↦ Real.sqrt (N : ℝ) * ‖queuePerp z.1‖ + C_i)
      fun t ht ↦ ?_).trans_eq (by rw [sum_const, card_range, nsmul_eq_mul]; ring)
    have hintL := integrable_sum_queuePerp_mul sys pol t z (fun w n ↦ dB sys pol m w n)
      zero_le_one fun w n ↦ abs_dispatchBeta_le_one sys.serviceMean_pos pol.dispatch m (w.2 m) n
    have h1 : (∫ w, Ψ w ∂((κ ^ t) z)) ≤ Real.sqrt (N : ℝ) * ‖queuePerp z.1‖ +
        Real.sqrt (N : ℝ) * (t : ℝ) * pSC :=
      (((integral_mono hintL ((integrable_norm_queuePerp_pow sys pol t z).1.const_mul
          (Real.sqrt (N : ℝ))) fun w ↦ (le_abs_self _).trans (hΨ_abs w)).trans_eq
          (integral_const_mul _ _)).trans
        (mul_le_mul_of_nonneg_left (integral_norm_queuePerp_pow_bounds sys pol z t).2
          (Real.sqrt_nonneg _))).trans_eq (by ring)
    have htT : (t : ℝ) ≤ (T : ℝ) := by exact_mod_cast (mem_range.mp ht).le.trans (by omega)
    have := perpStepConst_nonneg sys
    have : Real.sqrt (N : ℝ) * (t : ℝ) * pSC ≤ C_i := by dsimp [C_i]; gcongr
    linarith
  let K_b := 2 * (N : ℝ) * (T : ℝ) * sys.totalServiceMean + 4 * sys.totalServiceMean +
    ((p ^ 2 / Real.sqrt (N : ℝ) * (1 + (N : ℝ)) + Real.sqrt (N : ℝ) * (N : ℝ)) * (T : ℝ)) * pSC
  have hblk_bd (j : ℕ) (hj : j ∈ Finset.range B) : (∫ w, Ψ w ∂((κ ^ (k₀ + j + 2)) z)) ≤
      -(δ * p ^ 2 / (4 * Real.sqrt (N : ℝ))) * ‖queuePerp z.1‖ + K_b := by
    let r := k₀ + j; let t := r + 2; let μ_t := (κ_a ^ t) (fun _ ↦ false, z)
    let g₁ : (Fin N → Bool) × LEDState M N → ℝ :=
      fun s' ↦ ∑ n : Fin N, if s'.1 n = true then estError s'.2 m n else 0
    let g₂ : (Fin N → Bool) × LEDState M N → ℝ :=
      fun s' ↦ if s'.1 = ⊤ then (queueMin (s'.2.2 m) : ℝ) - (queueMax (s'.2.2 m) : ℝ) else 0
    let g₃ : (Fin N → Bool) × LEDState M N → ℝ :=
      fun s' ↦ if s'.1 ≠ ⊤ then Real.sqrt (N : ℝ) * ‖queuePerp s'.2.1‖ else 0
    have hg_ψ : Integrable (fun s' ↦ Ψ s'.2) μ_t := (integrable_augKernel_ite sys pol m
      (fun _ ↦ True) Ψ (Real.sqrt_nonneg _) (fun w ↦ (hΨ_abs w).trans (by
        have := norm_queuePerp_le_ledStateL1 w
        rw [abs_of_nonneg (norm_nonneg _), one_mul] at this
        exact mul_le_mul_of_nonneg_left this (Real.sqrt_nonneg _))) t (fun _ ↦ false, z)).congr
      (ae_of_all _ fun _ ↦ by simp)
    have hg1_n (n : Fin N) := integrable_augKernel_ite sys pol m (fun b ↦ b n = true)
      (fun w ↦ estError w m n) zero_le_one (fun w ↦ estError_le_ledStateL1 w m n)
      t (fun _ ↦ false, z)
    have hg2_i := integrable_augKernel_ite sys pol m (fun b ↦ b = ⊤) (fun w ↦
      (queueMin (w.2 m) : ℝ) - (queueMax (w.2 m) : ℝ))
      zero_le_one (abs_estSpread_le_ledStateL1 m) t (fun _ ↦ false, z)
    have hg3_i : Integrable g₃ μ_t := (integrable_augKernel_ite sys pol m (fun b ↦ b ≠ ⊤)
      (fun w ↦ ‖queuePerp w.1‖) zero_le_one norm_queuePerp_le_ledStateL1 t (fun _ ↦ false, z)
      |>.const_mul (Real.sqrt (N : ℝ))).congr (ae_of_all _ fun s' ↦ by
        dsimp [g₃]; split_ifs <;> ring)
    have hmono := int_add3_le δ hg_ψ (integrable_finsetSum Finset.univ fun n _ ↦ hg1_n n)
      hg2_i hg3_i fun s' ↦ by
        by_cases htop : s'.1 = ⊤
        · have he : g₁ s' = ∑ n : Fin N, estError s'.2 m n := by
            simp [g₁, show ∀ n, s'.1 n = true from fun n ↦ congrFun htop n]
          change Ψ s'.2 ≤ g₁ s' + δ * g₂ s' + g₃ s'
          simp only [g₂, g₃, htop, ne_eq, not_true_eq_false, ↓reduceIte, add_zero]; rw [he]
          exact psi_pt_le sys pol hδm s'.2
        · have : 0 ≤ g₁ s' :=
            sum_nonneg fun _ _ ↦ by split_ifs <;> [exact estError_nonneg _ _ _; rfl]
          change Ψ s'.2 ≤ g₁ s' + δ * g₂ s' + g₃ s'
          simp only [g₂, g₃, htop, ne_eq, not_false_eq_true, ↓reduceIte, mul_zero]
          linarith [(le_abs_self _).trans (hΨ_abs s'.2)]
    have h1_est : (∫ s', g₁ s' ∂μ_t) ≤ 2 * (N : ℝ) * (t : ℝ) * sys.totalServiceMean := by
      dsimp [g₁]; rw [integral_finsetSum Finset.univ fun n _ ↦ hg1_n n]
      exact (sum_le_sum fun n _ ↦ integral_augKernel_estError_le sys pol hslack m n z t).trans_eq
        (by simp; ring)
    have h2_sp := integral_augKernel_estSpread_le sys pol hslack hp m z r
      ((mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one h1p (by linarith) (Nat.le_add_right k₀ j))
        (Nat.cast_nonneg N)).trans hk₀_1)
    have h3_off : (∫ s', g₃ s' ∂μ_t) ≤ (δ * p ^ 2 / (4 * Real.sqrt (N : ℝ))) * ‖queuePerp z.1‖ +
        Real.sqrt (N : ℝ) * (N : ℝ) * (t : ℝ) * pSC := by
      have hrw : (∫ s', g₃ s' ∂μ_t) = Real.sqrt (N : ℝ) *
          ∫ s', (if s'.1 ≠ ⊤ then ‖queuePerp s'.2.1‖ else 0) ∂μ_t := by
        rw [← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun s' ↦ by dsimp [g₃]; split_ifs <;> ring)
      have hbd := mul_le_mul_of_nonneg_left (integral_augKernel_notUniv_norm_le sys pol hp m z t)
        (Real.sqrt_nonneg (N : ℝ))
      have hcoef := (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one h1p (by linarith)
        (by omega : k₀ ≤ t)) (mul_nonneg (Real.sqrt_nonneg (N : ℝ)) (Nat.cast_nonneg N))).trans
          hk₀_2
      have := mul_le_mul_of_nonneg_right hcoef (norm_nonneg (queuePerp z.1))
      rw [hrw]; nlinarith [Real.sqrt_nonneg (N : ℝ), (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
    have htT : (t : ℝ) ≤ (T : ℝ) := by
      exact_mod_cast (show t ≤ T by dsimp [t, r]; have := mem_range.mp hj; omega)
    have hrT : (r : ℝ) ≤ (T : ℝ) := by
      exact_mod_cast (show r ≤ T by dsimp [r]; have := mem_range.mp hj; omega)
    have hmu_nn := sys.totalServiceMean_pos.le; have hC2 := perpStepConst_nonneg sys
    have h1 : δ * (p ^ 2 / Real.sqrt (N : ℝ) * (1 + (N : ℝ)) * (r : ℝ) * pSC) ≤
        p ^ 2 / Real.sqrt (N : ℝ) * (1 + (N : ℝ)) * (T : ℝ) * pSC :=
      (mul_le_of_le_one_left (by positivity) hδ1).trans (by gcongr)
    have h2 : δ * (4 * sys.totalServiceMean) ≤ 4 * sys.totalServiceMean :=
      mul_le_of_le_one_left (by positivity) hδ1
    have := (by gcongr : 2 * (N : ℝ) * (t : ℝ) * sys.totalServiceMean ≤
      2 * (N : ℝ) * (T : ℝ) * sys.totalServiceMean)
    have := (by gcongr : Real.sqrt (N : ℝ) * (N : ℝ) * (t : ℝ) * pSC ≤
      Real.sqrt (N : ℝ) * (N : ℝ) * (T : ℝ) * pSC)
    have hmul_d : δ * ∫ s', g₂ s' ∂μ_t ≤ -(δ * p ^ 2 / (2 * Real.sqrt (N : ℝ))) * ‖queuePerp z.1‖ +
        δ * (p ^ 2 / Real.sqrt (N : ℝ) * (1 + (N : ℝ)) * (r : ℝ) * pSC) +
        δ * (4 * sys.totalServiceMean) :=
      (mul_le_mul_of_nonneg_left h2_sp hδ0.le).trans_eq (by ring)
    have heq := integral_augKernel_snd sys pol m (k₀ + j + 2) (fun _ ↦ false, z) Ψ
    dsimp only at heq; rw [← heq]; dsimp only [K_b]
    linarith [show -(δ * p ^ 2 / (2 * Real.sqrt (N : ℝ))) * ‖queuePerp z.1‖ +
      (δ * p ^ 2 / (4 * Real.sqrt (N : ℝ))) * ‖queuePerp z.1‖ =
      -(δ * p ^ 2 / (4 * Real.sqrt (N : ℝ))) * ‖queuePerp z.1‖ by ring]
  have hsum_blk := (sum_le_sum hblk_bd).trans_eq (by rw [sum_const, card_range, nsmul_eq_mul])
  have hnorm_c := mul_le_mul_of_nonneg_right (show ((k₀ + 2 : ℕ) : ℝ) * Real.sqrt (N : ℝ) -
        (B : ℝ) * (δ * p ^ 2 / (4 * Real.sqrt (N : ℝ))) ≤ -1 by linarith)
    (norm_nonneg (queuePerp z.1))
  have hmu_nn := sys.totalServiceMean_pos.le; have hC2 := perpStepConst_nonneg sys
  have hc1 := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_right (k₀ + 2) B :
    ((k₀ + 2 : ℕ) : ℝ) ≤ T) (by dsimp [C_i]; positivity : 0 ≤ C_i)
  have hc2 := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_left B (k₀ + 2) :
    (B : ℝ) ≤ T) (by dsimp [K_b]; positivity : 0 ≤ K_b)
  have hring : (B : ℝ) * (-(δ * p ^ 2 / (4 * Real.sqrt (N : ℝ))) * ‖queuePerp z.1‖ + K_b) =
      (B : ℝ) * (-(δ * p ^ 2 / (4 * Real.sqrt (N : ℝ))) * ‖queuePerp z.1‖) + (B : ℝ) * K_b := by
    ring
  have hpsi_eq : (T : ℝ) * C_i + (T : ℝ) * K_b =
      psiDriftC N T p sys.totalServiceMean sys.θ₁ sys.D₁ sys.θ₂ sys.D₂ := by
    dsimp [psiDriftC, C_i, K_b, pSC]; rw [perpStepConst_def]; ring
  linarith

private lemma one_step_perp_sq_le {M N : ℕ} [NeZero N] (sys : LoadBalancingSystem M N)
    (pol : LEDPolicy M N) (w : LEDState M N) :
    (∫ z', (‖queuePerp z'.1‖ ^ 2 - ‖queuePerp w.1‖ ^ 2) ∂(ledKernel sys pol w)) ≤
      2 * (∑ m : Fin M, sys.arrivalMean m * ∑ n : Fin N, queuePerp w.1 n * dB sys pol m w n) +
      2 * (∑ n : Fin N, queuePerp w.1 n * (-sys.slack * sys.serviceMean n / sys.totalServiceMean)) +
      slotSecondMomentBound N sys.θ₁ sys.D₁ sys.θ₂ sys.D₂ := by
  let μ := (slotSamplePMF sys pol w).toMeasure
  let u₁ : SlotSample M N → ℝ := fun ω ↦ 2 * ∑ n : Fin N, queuePerp w.1 n *
    ((routedArrivals ω.1 ω.2.1 n : ℝ) - (ω.2.2.1 n : ℝ)) +
    ‖queueVec (routedArrivals ω.1 ω.2.1) - queueVec ω.2.2.1‖ ^ 2
  have hi_lin (n : Fin N) : Integrable (fun ω : SlotSample M N ↦
      queuePerp w.1 n * ((routedArrivals ω.1 ω.2.1 n : ℝ) - (ω.2.2.1 n : ℝ))) μ :=
    ((integral_routedArrivals_slotSample sys pol w n).1.sub
      (integral_serv_slotSample sys pol w n).1).const_mul _
  have hi_u : Integrable u₁ μ :=
    iAdd ((integrable_finsetSum Finset.univ fun n _ ↦ hi_lin n).const_mul 2)
      (integral_norm_arr_sub_serv_sq_le sys pol w).1
  have hu_bd (ω : SlotSample M N) : ‖queuePerp (slotNextState w ω).1‖ ^ 2 - ‖queuePerp w.1‖ ^ 2 ≤
      u₁ ω := by
    have hin : inner ℝ (queuePerp w.1) (queueVec (routedArrivals ω.1 ω.2.1) - queueVec ω.2.2.1) =
        ∑ n : Fin N, queuePerp w.1 n * ((routedArrivals ω.1 ω.2.1 n : ℝ) - (ω.2.2.1 n : ℝ)) := by
      rw [inner_eq_sum]; simp_rw [PiLp.sub_apply, queueVec_apply]
    simpa only [u₁, slotNextState_def, hin] using
      norm_queuePerp_nextQueue_sq_sub_le w.1 (routedArrivals ω.1 ω.2.1) ω.2.2.1
  have hi_lhs :
      Integrable (fun ω ↦ ‖queuePerp (slotNextState w ω).1‖ ^ 2 - ‖queuePerp w.1‖ ^ 2) μ :=
    (iAdd (integrable_const (‖queuePerp w.1‖ ^ 2)) hi_u.abs).mono' dASM
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_le]; constructor
        · linarith [sq_nonneg ‖queuePerp (slotNextState w ω).1‖, abs_nonneg (u₁ ω)]
        · linarith [hu_bd ω, le_abs_self (u₁ ω), sq_nonneg ‖queuePerp w.1‖])
  rw [led_eq_slot]; have hmono := integral_mono hi_lhs hi_u hu_bd
  have hu_eq : ∫ ω, u₁ ω ∂μ = 2 * (∑ n : Fin N, queuePerp w.1 n *
        ((∑ m : Fin M, pol.dispatch.routeProb m (w.2 m) n * sys.arrivalMean m) -
          sys.serviceMean n)) +
      ∫ ω, ‖queueVec (routedArrivals ω.1 ω.2.1) - queueVec ω.2.2.1‖ ^ 2 ∂μ := by
    dsimp only [u₁]
    rw [integral_add ((integrable_finsetSum Finset.univ fun n _ ↦ hi_lin n).const_mul 2)
      (integral_norm_arr_sub_serv_sq_le sys pol w).1, integral_const_mul,
      integral_finsetSum Finset.univ fun n _ ↦ hi_lin n]
    congr 2; refine sum_congr rfl fun n _ ↦ ?_
    rw [integral_const_mul, integral_sub (integral_routedArrivals_slotSample sys pol w n).1
      (integral_serv_slotSample sys pol w n).1,
      (integral_routedArrivals_slotSample sys pol w n).2, (integral_serv_slotSample sys pol w n).2]
  have hbeta (n : Fin N) :
      (∑ m : Fin M, pol.dispatch.routeProb m (w.2 m) n * sys.arrivalMean m) - sys.serviceMean n =
        (∑ m : Fin M, dB sys pol m w n * sys.arrivalMean m) -
          sys.slack * sys.serviceMean n / sys.totalServiceMean := by
    have hr (m : Fin M) : pol.dispatch.routeProb m (w.2 m) n =
        dB sys pol m w n + sys.serviceMean n / sys.totalServiceMean := by
      rw [dB, dispatchBeta_def, sys.totalServiceMean_def]; ring
    simp_rw [hr, add_mul, sum_add_distrib, ← mul_sum, ← sys.totalArrivalMean_eq_sum, sys.slack_def]
    have := sys.totalServiceMean_pos.ne'; field_simp; ring
  have hsplit : (∑ n : Fin N, queuePerp w.1 n * ((∑ m : Fin M,
        pol.dispatch.routeProb m (w.2 m) n * sys.arrivalMean m) - sys.serviceMean n)) =
      (∑ m : Fin M, sys.arrivalMean m * ∑ n : Fin N, queuePerp w.1 n * dB sys pol m w n) +
      ∑ n : Fin N, queuePerp w.1 n * (-sys.slack * sys.serviceMean n / sys.totalServiceMean) := by
    simp_rw [hbeta, mul_sub, sum_sub_distrib, mul_sum, sub_eq_add_neg]; congr 1
    · rw [sum_comm]; exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
    · rw [← sum_neg_distrib]; exact sum_congr rfl fun _ _ ↦ by ring
  rw [hsplit] at hu_eq; linarith [(integral_norm_arr_sub_serv_sq_le sys pol w).2]

private lemma perp_sq_drift_pow_le {M N : ℕ} [NeZero N]
    (sys : LoadBalancingSystem M N) (pol : LEDPolicy M N) (hslack : 0 ≤ sys.slack)
    (hslack_hi : sys.slack ≤ sys.totalServiceMean / 2) {δ p : ℝ}
    (hδ : pol.dispatch.IsDeltaTilted sys.serviceMean δ) (hp : HasUniformUpdateProb sys pol p)
    (k₀ B : ℕ) (hk₀_1 : (N : ℝ) * (1 - p) ^ k₀ ≤ 1 / 2)
    (hk₀_2 : Real.sqrt (N : ℝ) * (N : ℝ) * (1 - p) ^ k₀ ≤ δ * p ^ 2 / (4 * Real.sqrt (N : ℝ)))
    (hB_ge : ((k₀ + 2 : ℕ) : ℝ) * Real.sqrt (N : ℝ) + 1 ≤
      (B : ℝ) * (δ * p ^ 2 / (4 * Real.sqrt (N : ℝ))))
    (hslack_T : 2 * sys.slack * Real.sqrt (N : ℝ) * ((k₀ + 2 + B : ℕ) : ℝ) ≤
      sys.totalServiceMean / 2) (z : LEDState M N) :
    let T := k₀ + 2 + B
    (∫ z', (‖queuePerp z'.1‖ ^ 2 - ‖queuePerp z.1‖ ^ 2) ∂(((ledKernel sys pol) ^ T) z)) ≤
      -(sys.totalServiceMean / 2) * ‖queuePerp z.1‖ +
        perpSqDriftC N T p sys.totalServiceMean sys.θ₁ sys.D₁ sys.θ₂ sys.D₂ := by
  intro T; let κ := ledKernel sys pol
  let u : ℕ → ℝ := fun t ↦ ∫ z', ‖queuePerp z'.1‖ ^ 2 ∂((κ ^ t) z)
  have hsub_rw (w : LEDState M N) : (∫ z', (‖queuePerp z'.1‖ ^ 2 - ‖queuePerp w.1‖ ^ 2) ∂(κ w)) =
      (∫ z', ‖queuePerp z'.1‖ ^ 2 ∂(κ w)) - ‖queuePerp w.1‖ ^ 2 :=
    int_sub_c (by simpa using (integrable_norm_queuePerp_pow sys pol 1 w).2) _
  have hu0 : u 0 = ‖queuePerp z.1‖ ^ 2 := by
    dsimp only [u]; simp [pow_zero, Kernel.one_def, Kernel.id_apply]
  have htele : (∫ z', (‖queuePerp z'.1‖ ^ 2 - ‖queuePerp z.1‖ ^ 2) ∂((κ ^ T) z)) =
      ∑ t ∈ Finset.range T, ∫ w, (∫ z', (‖queuePerp z'.1‖ ^ 2 - ‖queuePerp w.1‖ ^ 2) ∂(κ w))
        ∂((κ ^ t) z) := by
    rw [int_sub_c (integrable_norm_queuePerp_pow sys pol T z).2 _, ← hu0, ← sum_range_sub u T]
    refine sum_congr rfl fun t _ ↦ ?_
    have hpow : κ ^ (t + 1) = κ ∘ₖ (κ ^ t) := by rw [pow_succ']; rfl
    have hc := hpow ▸ (integrable_norm_queuePerp_pow sys pol (t + 1) z).2
    have hu_s : u (t + 1) = ∫ w, (∫ z', ‖queuePerp z'.1‖ ^ 2 ∂(κ w)) ∂((κ ^ t) z) := by
      dsimp only [u]; rw [hpow, Kernel.integral_comp hc]
    rw [hu_s, ← integral_sub hc.integral_comp (integrable_norm_queuePerp_pow sys pol t z).2]
    exact integral_congr_ae (ae_of_all _ fun w ↦ (hsub_rw w).symm)
  have hΨ_i (t : ℕ) (m : Fin M) := integrable_sum_queuePerp_mul sys pol t z
    (fun w n ↦ dB sys pol m w n) zero_le_one
    fun w n ↦ abs_dispatchBeta_le_one sys.serviceMean_pos pol.dispatch m (w.2 m) n
  have hS_i (t : ℕ) := integrable_sum_queuePerp_mul sys pol t z
    (fun _ n ↦ -sys.slack * sys.serviceMean n / sys.totalServiceMean) hslack fun _ n ↦ by
      have hnn := mul_nonneg hslack
        (div_nonneg (sys.serviceMean_pos n).le sys.totalServiceMean_pos.le)
      rw [show -sys.slack * sys.serviceMean n / sys.totalServiceMean =
          -(sys.slack * (sys.serviceMean n / sys.totalServiceMean)) by ring, abs_neg,
        abs_of_nonneg hnn]
      exact mul_le_of_le_one_right hslack
        ((div_le_one sys.totalServiceMean_pos).mpr (servMean_le_tot sys n))
  have hstep_i (t : ℕ) : (∫ w, (∫ z', (‖queuePerp z'.1‖ ^ 2 - ‖queuePerp w.1‖ ^ 2) ∂(κ w))
        ∂((κ ^ t) z)) ≤ 2 * (∑ m : Fin M, sys.arrivalMean m * ∫ w, (∑ n : Fin N,
        queuePerp w.1 n * dB sys pol m w n) ∂((κ ^ t) z)) + 2 * (∫ w, (∑ n : Fin N,
        queuePerp w.1 n * (-sys.slack * sys.serviceMean n / sys.totalServiceMean)) ∂((κ ^ t) z)) +
      slotSecondMomentBound N sys.θ₁ sys.D₁ sys.θ₂ sys.D₂ := by
    have hpow : κ ^ (t + 1) = κ ∘ₖ (κ ^ t) := by rw [pow_succ']; rfl
    have hfl : Integrable (fun w ↦ ∫ z', (‖queuePerp z'.1‖ ^ 2 - ‖queuePerp w.1‖ ^ 2) ∂(κ w))
        ((κ ^ t) z) :=
      ((hpow ▸ (integrable_norm_queuePerp_pow sys pol (t + 1) z).2).integral_comp.sub
        (integrable_norm_queuePerp_pow sys pol t z).2).congr (ae_of_all _ fun w ↦ (hsub_rw w).symm)
    have hpsi : Integrable (fun w ↦ 2 * ∑ m : Fin M, sys.arrivalMean m * ∑ n : Fin N,
        queuePerp w.1 n * dB sys pol m w n) ((κ ^ t) z) :=
      (integrable_finsetSum Finset.univ fun m _ ↦ (hΨ_i t m).const_mul _).const_mul 2
    have hm := int_add3_le 2 hfl hpsi (hS_i t) (integrable_const _) (one_step_perp_sq_le sys pol)
    rw [integral_const_mul, integral_finsetSum Finset.univ fun m _ ↦ (hΨ_i t m).const_mul _,
      integral_const, probReal_univ, smul_eq_mul, one_mul] at hm
    simpa only [integral_const_mul] using hm
  have hsum_all : (∑ t ∈ Finset.range T, ∫ w, (∫ z', (‖queuePerp z'.1‖ ^ 2 - ‖queuePerp w.1‖ ^ 2)
        ∂(κ w)) ∂((κ ^ t) z)) ≤ 2 * (∑ m : Fin M, sys.arrivalMean m * ∑ t ∈ Finset.range T,
        ∫ w, (∑ n : Fin N, queuePerp w.1 n * dB sys pol m w n) ∂((κ ^ t) z)) +
      2 * (∑ t ∈ Finset.range T, ∫ w, (∑ n : Fin N, queuePerp w.1 n * (-sys.slack *
        sys.serviceMean n / sys.totalServiceMean)) ∂((κ ^ t) z)) +
      (T : ℝ) * slotSecondMomentBound N sys.θ₁ sys.D₁ sys.θ₂ sys.D₂ := by
    refine (sum_le_sum fun t _ ↦ hstep_i t).trans_eq ?_
    simp_rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
    congr 2; congr 1; rw [sum_comm]; exact sum_congr rfl fun _ _ ↦ (mul_sum _ _ _).symm
  let K_m := psiDriftC N T p sys.totalServiceMean sys.θ₁ sys.D₁ sys.θ₂ sys.D₂
  have hK_m_nn : 0 ≤ K_m := by
    have := perpStepConst_nonneg sys; have := sys.totalServiceMean_pos.le
    dsimp [K_m, psiDriftC]; positivity
  have hpsi_tot : 2 * (∑ m : Fin M, sys.arrivalMean m * ∑ t ∈ Finset.range T, ∫ w,
        (∑ n : Fin N, queuePerp w.1 n * dB sys pol m w n) ∂((κ ^ t) z)) ≤
      -sys.totalServiceMean * ‖queuePerp z.1‖ + 2 * sys.totalServiceMean * K_m := by
    have hm1 := sum_le_sum fun m (_ : m ∈ Finset.univ) ↦ mul_le_mul_of_nonneg_left
      (psi_drift_step_bound sys pol hslack hδ hp m k₀ B hk₀_1 hk₀_2 hB_ge z)
      (sys.arrivalMean_nonneg m)
    rw [← sum_mul, ← sys.totalArrivalMean_eq_sum] at hm1
    have : sys.totalServiceMean / 2 ≤ sys.totalArrivalMean := by
      rw [sys.slack_def] at hslack_hi; linarith
    have : sys.totalArrivalMean ≤ sys.totalServiceMean := by rw [sys.slack_def] at hslack; linarith
    nlinarith [norm_nonneg (queuePerp z.1)]
  have hqserv := lem_Qservice_perp sys pol hslack T z
  have hq2 := mul_le_mul_of_nonneg_right hslack_T (norm_nonneg (queuePerp z.1))
  rw [← htele] at hsum_all; dsimp only [perpSqDriftC]; linarith

private lemma prop_collapse_zero_perp {M N : ℕ} (fam : HeavyTrafficFamily M N)
    (pol : ℝ → LEDPolicy M N) (h0 : ∀ ε ∈ Set.Ioo 0 fam.ε₀,
      ∀ z : ReachableState (fam.sys ε) (pol ε), ‖queuePerp z.1.1‖ = 0) :
    ∃ ε₁ ∈ Set.Ioo 0 fam.ε₀, ∃ L : ℕ → ℝ, (∀ r, 0 ≤ L r) ∧
      ∀ ε ∈ Set.Ioo 0 ε₁, ∀ (π : Measure (ReachableState (fam.sys ε) (pol ε))),
        IsProbabilityMeasure π → (restrictedKernel (fam.sys ε) (pol ε)).Invariant π →
          ∀ r : ℕ, Integrable (fun z : ReachableState (fam.sys ε) (pol ε) ↦
              ‖queuePerp z.1.1‖ ^ r) π ∧
            (∫ z : ReachableState (fam.sys ε) (pol ε), ‖queuePerp z.1.1‖ ^ r ∂π) ≤ L r := by
  have hε_half : fam.ε₀ / 2 ∈ Set.Ioo 0 fam.ε₀ := ⟨half_pos fam.hε₀, half_lt_self fam.hε₀⟩
  refine ⟨fam.ε₀ / 2, hε_half, fun _ ↦ 1, fun _ ↦ zero_le_one, fun ε hε π _ _ r ↦ ?_⟩
  have hae : (fun z : ReachableState (fam.sys ε) (pol ε) ↦ ‖queuePerp z.1.1‖ ^ r) =
      fun _ ↦ (0 : ℝ) ^ r := by ext z; rw [h0 ε ⟨hε.1, hε.2.trans hε_half.2⟩ z]
  rw [hae]; refine ⟨integrable_const _, ?_⟩
  rw [integral_const, smul_eq_mul, probReal_univ, one_mul]; cases r <;> norm_num

/-- **Proposition 1 (`proof.tex:187-293`, ):** uniform `ε`-independent
steady-state perpendicular queue moments `∫ ‖Q_⊥‖^r d(π ε) ≤ L r` on `(0, ε₁)` for `ε₁ ≤ fam.ε₀`.
-/
theorem prop_state_space_collapse {M N : ℕ} [NeZero N] (fam : HeavyTrafficFamily M N)
    (pol : ℝ → LEDPolicy M N) {δ p : ℝ}
    (hδ : ∀ ε ∈ Set.Ioo 0 fam.ε₀, (pol ε).dispatch.IsDeltaTilted (fam.sys ε).serviceMean δ)
    (hp : ∀ ε ∈ Set.Ioo 0 fam.ε₀, HasUniformUpdateProb (fam.sys ε) (pol ε) p) :
    ∃ ε₁ ∈ Set.Ioo 0 fam.ε₀, ∃ L : ℕ → ℝ, (∀ r, 0 ≤ L r) ∧
      ∀ ε ∈ Set.Ioo 0 ε₁, ∀ (π : Measure (ReachableState (fam.sys ε) (pol ε))),
        IsProbabilityMeasure π → (restrictedKernel (fam.sys ε) (pol ε)).Invariant π →
          ∀ r : ℕ, Integrable (fun z : ReachableState (fam.sys ε) (pol ε) ↦
              ‖queuePerp z.1.1‖ ^ r) π ∧
            (∫ z : ReachableState (fam.sys ε) (pol ε), ‖queuePerp z.1.1‖ ^ r ∂π) ≤ L r := by
  by_cases hM0 : M = 0
  · subst hM0; exact prop_collapse_zero_perp fam pol fun ε _ z ↦ by
      rw [reach_zero_queue_of_M0 (fam.sys ε) (pol ε) z.2]; simp
  have : NeZero M := ⟨hM0⟩
  by_cases hN1 : N = 1
  · subst hN1; exact prop_collapse_zero_perp fam pol fun ε _ z ↦ norm_queuePerp_one z.1.1
  have hN2 : 2 ≤ N := by have := NeZero.pos N; omega
  have hε_half : fam.ε₀ / 2 ∈ Set.Ioo 0 fam.ε₀ := ⟨half_pos fam.hε₀, half_lt_self fam.hε₀⟩
  let sys₀ := fam.sys (fam.ε₀ / 2)
  have hp_spec := hp (fam.ε₀ / 2) hε_half; have hδ_spec := hδ (fam.ε₀ / 2) hε_half
  have hp0 : 0 < p := (hasUniformUpdateProb_iff.mp hp_spec).1; have hp1 : p ≤ 1 := hp_spec.le_one
  have hδ0 : 0 < δ := ((DispatchStrategy.isDeltaTiltedAt_iff).mp
    ((DispatchStrategy.isDeltaTilted_iff).mp hδ_spec ⟨0, NeZero.pos M⟩)).1
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hsqN : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
  let τ : ℝ := min (1 / (2 * (N : ℝ))) (δ * p ^ 2 / (4 * (N : ℝ) ^ 2))
  have hτ : 0 < τ :=
    lt_min (div_pos one_pos (by positivity)) (div_pos (by positivity) (by positivity))
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (sub_nonneg.mpr hp1) (by linarith)).eventually (Iio_mem_nhds hτ))
  have hk₀_le : (1 - p) ^ k₀ ≤ τ := (hk₀ k₀ le_rfl).le
  have hk₀_1 : (N : ℝ) * (1 - p) ^ k₀ ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left (hk₀_le.trans (min_le_left _ _)) hNpos.le).trans_eq
      (by field_simp [hNpos.ne'])
  have hk₀_2 :
      Real.sqrt (N : ℝ) * (N : ℝ) * (1 - p) ^ k₀ ≤ δ * p ^ 2 / (4 * Real.sqrt (N : ℝ)) :=
    (mul_le_mul_of_nonneg_left (hk₀_le.trans (min_le_right _ _)) (by positivity)).trans_eq (by
      have := hsqN.ne'; have := hNpos.ne'; field_simp; rw [Real.sq_sqrt hNpos.le])
  let rate : ℝ := δ * p ^ 2 / (4 * Real.sqrt (N : ℝ)); have hrate : 0 < rate := by positivity
  let B : ℕ := ⌈(((k₀ + 2 : ℕ) : ℝ) * Real.sqrt (N : ℝ) + 1) / rate⌉₊
  have hB_ge : ((k₀ + 2 : ℕ) : ℝ) * Real.sqrt (N : ℝ) + 1 ≤ (B : ℝ) * rate :=
    (div_le_iff₀ hrate).mp (Nat.le_ceil _)
  let T : ℕ := k₀ + 2 + B
  let muSum : ℝ := sys₀.totalServiceMean; have hmuSum : 0 < muSum := sys₀.totalServiceMean_pos
  have hθ₁ : 0 < fam.θ₁ := (fam.hUniformLight (fam.ε₀ / 2) hε_half).1 ▸ sys₀.hθ₁
  have hθ₂ : 0 < fam.θ₂ := (fam.hUniformLight (fam.ε₀ / 2) hε_half).2.1 ▸ sys₀.hθ₂
  let K_tot := perpSqDriftC N T p muSum fam.θ₁ fam.D₁ fam.θ₂ fam.D₂
  let η := muSum / 8; have hη : 0 < η := by positivity
  let κ₀ := max 1 (K_tot / (2 * η)); let θ := min (fam.θ₁ / 2) (fam.θ₂ / 4)
  have hθ : 0 < θ := lt_min (half_pos hθ₁) (div_pos hθ₂ (by norm_num))
  let D := (fam.D₁ * fam.D₂ ^ N) ^ T
  let ε₁ := min (fam.ε₀ / 2) (min (muSum / 2) (muSum / (4 * Real.sqrt (N : ℝ) * (T : ℝ) + 1)))
  have hε₁_pos : 0 < ε₁ :=
    lt_min (half_pos fam.hε₀) (lt_min (half_pos hmuSum) (div_pos hmuSum (by positivity)))
  have hε₁_lt : ε₁ < fam.ε₀ := (min_le_left _ _).trans_lt (half_lt_self fam.hε₀)
  refine ⟨ε₁, ⟨hε₁_pos, hε₁_lt⟩, fun r ↦ Kernel.hajekMomentBound η κ₀ θ D r,
    fun r ↦ Kernel.hajekMomentBound_nonneg hη hθ κ₀ D r, fun ε hε π hprob hinv r ↦ ?_⟩
  have hε_fam : ε ∈ Set.Ioo 0 fam.ε₀ := ⟨hε.1, hε.2.trans hε₁_lt⟩
  have hserv_eq : (fam.sys ε).totalServiceMean = muSum := by
    simp only [muSum, sys₀, LoadBalancingSystem.totalServiceMean_def,
      LoadBalancingSystem.serviceMean_def, fam.hServ ε hε_fam, fam.hServ (fam.ε₀ / 2) hε_half]
  have hlight := fam.hUniformLight ε hε_fam
  have hsl_eq : (fam.sys ε).slack = ε := fam.hSlack ε hε_fam
  have hsl_hi : (fam.sys ε).slack ≤ (fam.sys ε).totalServiceMean / 2 := by
    rw [hsl_eq, hserv_eq]; exact hε.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hsl_T :
      2 * (fam.sys ε).slack * Real.sqrt (N : ℝ) * (T : ℝ) ≤ (fam.sys ε).totalServiceMean / 2 := by
    rw [hsl_eq, hserv_eq]
    have h1 : ε * (4 * Real.sqrt (N : ℝ) * (T : ℝ) + 1) ≤ muSum :=
      (le_div_iff₀ (by positivity)).mp (hε.2.le.trans ((min_le_right _ _).trans (min_le_right _ _)))
    nlinarith [hε.1]
  have hquad := perp_sq_drift_pow_le (fam.sys ε) (pol ε) (hsl_eq.symm ▸ hε.1.le) hsl_hi
    (hδ ε hε_fam) (hp ε hε_fam) k₀ B hk₀_1 hk₀_2 hB_ge hsl_T
  have hdrift (z : ReachableState (fam.sys ε) (pol ε)) (hz : κ₀ ≤ ‖queuePerp z.1.1‖) :
      (∫ z', (‖queuePerp z'.1.1‖ - ‖queuePerp z.1.1‖)
        ∂(((restrictedKernel (fam.sys ε) (pol ε)) ^ T) z)) ≤ -η := by
    have hVp : 0 < ‖queuePerp z.1.1‖ := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hz)
    have hK_le : K_tot / (2 * ‖queuePerp z.1.1‖) ≤ η := by
      have hκ_le : K_tot / (2 * η) ≤ ‖queuePerp z.1.1‖ := (le_max_right _ _).trans hz
      rw [div_le_iff₀ (by positivity)] at hκ_le ⊢; linarith
    rw [integral_restrictedKernel_pow (fam.sys ε) (pol ε) T z
      (fun w ↦ ‖queuePerp w.1‖ - ‖queuePerp z.1.1‖)]
    have h1 : Integrable (fun w ↦ ‖queuePerp w.1‖ - ‖queuePerp z.1.1‖)
        ((ledKernel (fam.sys ε) (pol ε) ^ T) z.1) :=
      iSub (integrable_norm_queuePerp_pow (fam.sys ε) (pol ε) T z.1).1 (integrable_const _)
    have h2 : Integrable (fun w ↦ (‖queuePerp w.1‖ ^ 2 - ‖queuePerp z.1.1‖ ^ 2) /
        (2 * ‖queuePerp z.1.1‖)) ((ledKernel (fam.sys ε) (pol ε) ^ T) z.1) :=
      (iSub (integrable_norm_queuePerp_pow (fam.sys ε) (pol ε) T z.1).2
        (integrable_const _)).div_const _
    have hmono : (∫ w, (‖queuePerp w.1‖ - ‖queuePerp z.1.1‖) ∂((ledKernel (fam.sys ε) (pol ε) ^ T)
        z.1)) ≤ (∫ w, (‖queuePerp w.1‖ ^ 2 - ‖queuePerp z.1.1‖ ^ 2)
        ∂((ledKernel (fam.sys ε) (pol ε) ^ T) z.1)) / (2 * ‖queuePerp z.1.1‖) :=
      (integral_mono h1 h2 fun w ↦ by
        simpa only [Real.sqrt_sq (norm_nonneg _)] using
          sqrt_sub_sqrt_le_div_two_sqrt (sq_pos_of_pos hVp) (sq_nonneg ‖queuePerp w.1‖)).trans_eq
        (integral_div _ _)
    have hq := div_le_div_of_nonneg_right (hquad z.1) (by positivity : 0 ≤ 2 * ‖queuePerp z.1.1‖)
    simp only [hserv_eq, hlight.1, hlight.2.1, hlight.2.2.1, hlight.2.2.2] at hq
    change _ ≤ (-(muSum / 2) * ‖queuePerp z.1.1‖ + K_tot) / (2 * ‖queuePerp z.1.1‖) at hq
    have hlin : (-(muSum / 2) * ‖queuePerp z.1.1‖ + K_tot) / (2 * ‖queuePerp z.1.1‖) =
        -2 * η + K_tot / (2 * ‖queuePerp z.1.1‖) := by
      have := hVp.ne'; dsimp only [η]; field_simp; ring
    linarith
  have hexp (z : ReachableState (fam.sys ε) (pol ε)) :
      Integrable (fun z' : ReachableState (fam.sys ε) (pol ε) ↦
        Real.exp (θ * |‖queuePerp z'.1.1‖ - ‖queuePerp z.1.1‖|))
        (((restrictedKernel (fam.sys ε) (pol ε)) ^ T) z) ∧
      (∫ z' : ReachableState (fam.sys ε) (pol ε),
        Real.exp (θ * |‖queuePerp z'.1.1‖ - ‖queuePerp z.1.1‖|)
        ∂(((restrictedKernel (fam.sys ε) (pol ε)) ^ T) z)) ≤ D := by
    have h := integral_exp_abs_perp_sub_pow_le (fam.sys ε) (pol ε) T hθ
      (by rw [hlight.1]; linarith [min_le_left (fam.θ₁ / 2) (fam.θ₂ / 4)])
      (by rw [hlight.2.1]; linarith [min_le_right (fam.θ₁ / 2) (fam.θ₂ / 4)]) z.1
    refine ⟨?_, ?_⟩
    · have hm := h.1; rw [← map_restrictedKernel_pow (fam.sys ε) (pol ε) T z] at hm
      exact (integrable_map_measure dASM measurable_subtype_coe.aemeasurable).mp hm
    · rw [integral_restrictedKernel_pow (fam.sys ε) (pol ε) T z
        (fun w ↦ Real.exp (θ * |‖queuePerp w.1‖ - ‖queuePerp z.1.1‖|))]
      simpa only [D, hlight.2.2.1, hlight.2.2.2] using h.2
  exact Kernel.integral_pow_le_of_hajek_invariant (restrictedKernel (fam.sys ε) (pol ε)) hinv T
    Measurable.of_discrete (fun _ ↦ norm_nonneg _) hη hθ hdrift hexp r

end StateSpaceCollapse

end Papers.arxiv_2002_08908
