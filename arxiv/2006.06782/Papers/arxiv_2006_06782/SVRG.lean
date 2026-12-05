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

public import Papers.arxiv_2006_06782.SAGA

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.ConditionalExpectation

/-!
# Loopless Mini-Batch SVRG and Accelerated GGC Rate Conditions

Formalization of Proposition `\label{prop:SVRG}` (`lines 1693–1756`) and the accelerated
stepsize rate-condition inequalities (`lines 1758–1776`) in Appendix
`\label{appendix:variance-reduction}` of Chen–Na–Kolar: loopless mini-batch SVRG under
`SatisfiesGGC`, rate-condition implications from $(1 + r / 2)^{-1} \le \rho$, SAGA constant
identities, and repaired combined ADA + GGC rate bounds with a counterexample refuting the printed
algebraic inequalities on lines 1770–1775.

## Main declarations

- **Loopless mini-batch SVRG**: `svrgGrad`, `svrgSnapshotUpdate`, `svrgGrad_avg_eq`,
  `svrgGrad_variance_le`, `svrgSnapshotUpdate_avg_eq`, `svrg_satisfiesGGC`.
- **Accelerated GGC rate conditions**: `ggc_rate_cond_of_inv_le`, `saga_sum_constants_eq`,
  `ggc_exists_counterexample_printed_rate_algebra`, `ggc_combined_ada_rate_lb`.

## Source correspondence

Read against `main.tex`,
Section `\label{appendix:variance-reduction}`:
- `\label{prop:SVRG}`, `\eqref{eq:SVRG}`, `\eqref{eq:var-rud-cond}` (`lines 1693–1776`):
  `svrgGrad`, `svrgSnapshotUpdate`, `svrgGrad_avg_eq`, `svrgGrad_variance_le`,
  `svrgSnapshotUpdate_avg_eq`, `svrg_satisfiesGGC`, `ggc_rate_cond_of_inv_le`,
  `saga_sum_constants_eq`, `ggc_exists_counterexample_printed_rate_algebra`,
  `ggc_combined_ada_rate_lb`.

## Formalization notes

1. **`main.tex` lines 1766–1775 (rate-condition algebra)**: line 1766 writes $x_2$ for $c_2$; line
   1770 reverses $(1 + x)^{-1} \ge 1 - x$ as $(1 + x)^{-1} \le 1 - x$; and line 1774 embeds
   $1 + \sqrt{m / L} \cdot b / (b + \kappa)$ inside $1 + \min\{\dots\}$. Refuted by
   `ggc_exists_counterexample_printed_rate_algebra` and repaired in `saga_sum_constants_eq` and
   `ggc_combined_ada_rate_lb`.
-/

@[expose] public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2006_06782

section SVRG

/-- Loopless mini-batch SVRG stochastic gradient estimator (`\eqref{eq:SVRG}`). -/
def svrgGrad {E : Type*} [AddCommGroup E] [Module ℝ E] {n b : ℕ}
    (g_comp : Fin n → E → E) (snapshot : E) (batch : Fin b → Fin n) (coin : Bool) (y : E) : E :=
  if coin then TauCeti.finiteSumGrad g_comp y
  else (1 / (b : ℝ)) • (∑ j : Fin b, (g_comp (batch j) y - g_comp (batch j) snapshot)) +
    TauCeti.finiteSumGrad g_comp snapshot

theorem svrgGrad_def {E : Type*} [AddCommGroup E] [Module ℝ E] {n b : ℕ}
    (g_comp : Fin n → E → E) (snapshot : E) (batch : Fin b → Fin n) (coin : Bool) (y : E) :
    svrgGrad g_comp snapshot batch coin y =
      if coin then TauCeti.finiteSumGrad g_comp y
      else (1 / (b : ℝ)) • (∑ j : Fin b, (g_comp (batch j) y - g_comp (batch j) snapshot)) +
        TauCeti.finiteSumGrad g_comp snapshot := rfl

@[simp, grind =] theorem svrgGrad_apply {E : Type*} [AddCommGroup E] [Module ℝ E] {n b : ℕ}
    (g_comp : Fin n → E → E) (snapshot : E) (batch : Fin b → Fin n) (coin : Bool) (y : E) :
    svrgGrad g_comp snapshot batch coin y =
      if coin then TauCeti.finiteSumGrad g_comp y
      else (1 / (b : ℝ)) • (∑ j : Fin b, (g_comp (batch j) y - g_comp (batch j) snapshot)) +
        TauCeti.finiteSumGrad g_comp snapshot := rfl

/-- Loopless SVRG snapshot update: refreshes the snapshot to `y` if `coin = true`, else retains
`snapshot`. -/
def svrgSnapshotUpdate {E : Type*} (snapshot : E) (coin : Bool) (y : E) : E :=
  if coin then y else snapshot

theorem svrgSnapshotUpdate_def {E : Type*} (snapshot : E) (coin : Bool) (y : E) :
    svrgSnapshotUpdate snapshot coin y = if coin then y else snapshot := rfl

@[simp, grind =] theorem svrgSnapshotUpdate_apply {E : Type*}
    (snapshot : E) (coin : Bool) (y : E) :
    svrgSnapshotUpdate snapshot coin y = if coin then y else snapshot := rfl

/-- Unbiasedness of loopless mini-batch SVRG (`0 < n`, `0 < b`) for any snapshot-refresh
probability `1 / p`. -/
theorem svrgGrad_avg_eq {E : Type*} [AddCommGroup E] [Module ℝ E] {n b : ℕ}
    (hn : 0 < n) (hb : 0 < b) (g_comp : Fin n → E → E) (snapshot y : E) (p : ℝ) :
    (1 / p) • TauCeti.finiteSumGrad g_comp y +
        (1 - 1 / p) • ((1 / (n : ℝ) ^ b) •
          ∑ batch : Fin b → Fin n, svrgGrad g_comp snapshot batch false y) =
      TauCeti.finiteSumGrad g_comp y := by
  have hconst : ∀ batch : Fin b → Fin n, svrgGrad g_comp snapshot batch false y =
      sagaGrad g_comp (fun _ ↦ snapshot) batch y := fun batch ↦ by
    simp only [svrgGrad_def, Bool.false_eq_true, ↓reduceIte, sagaGrad_def,
      TauCeti.finiteSumGrad_def, one_div]
  simp_rw [hconst, sagaGrad_avg_eq hn hb g_comp (fun _ ↦ snapshot) y]
  rw [← add_smul, add_sub_cancel, one_smul]

/-- Variance bound for loopless mini-batch SVRG (`0 < n`, `0 < b`, `1 ≤ p`). -/
theorem svrgGrad_variance_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n b : ℕ} (hn : 0 < n) (hb : 0 < b) {p : ℝ} (hp : 1 ≤ p)
    (g_comp : Fin n → E → E) (snapshot x_star y : E) :
    (1 / p) * ‖svrgGrad g_comp snapshot (fun _ : Fin b ↦ ⟨0, hn⟩) true y -
          TauCeti.finiteSumGrad g_comp y‖ ^ 2 +
        (1 - 1 / p) * ((1 / (n : ℝ) ^ b) * ∑ batch : Fin b → Fin n,
          ‖svrgGrad g_comp snapshot batch false y - TauCeti.finiteSumGrad g_comp y‖ ^ 2) ≤
      (2 * (1 - 1 / p) / ((b : ℝ) * (n : ℝ))) *
          (∑ i : Fin n, ‖g_comp i y - g_comp i x_star‖ ^ 2) +
        (2 * (1 - 1 / p) / ((b : ℝ) * (n : ℝ))) *
          ∑ i : Fin n, ‖g_comp i snapshot - g_comp i x_star‖ ^ 2 := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have h1p_nn : 0 ≤ 1 - 1 / p := sub_nonneg.2 ((div_le_one hp_pos).2 hp)
  have htrue : ‖svrgGrad g_comp snapshot (fun _ : Fin b ↦ ⟨0, hn⟩) true y -
      TauCeti.finiteSumGrad g_comp y‖ ^ 2 = 0 := by simp
  have hfalse : ∀ batch : Fin b → Fin n,
      svrgGrad g_comp snapshot batch false y = sagaGrad g_comp (fun _ ↦ snapshot) batch y :=
    fun batch ↦ by
      simp only [svrgGrad_def, Bool.false_eq_true, ↓reduceIte, sagaGrad_def,
        TauCeti.finiteSumGrad_def, one_div]
  rw [htrue, mul_zero, zero_add]; simp_rw [hfalse]
  exact (mul_le_mul_of_nonneg_left
    (sagaGrad_variance_le hn hb g_comp (fun _ ↦ snapshot) x_star y) h1p_nn).trans_eq (by ring)

/-- Exact expected snapshot identity for loopless SVRG. -/
theorem svrgSnapshotUpdate_avg_eq {E : Type*} (snapshot y : E) (φ : E → ℝ) (p : ℝ) :
    (1 / p) * φ (svrgSnapshotUpdate snapshot true y) +
        (1 - 1 / p) * φ (svrgSnapshotUpdate snapshot false y) =
      (1 / p) * φ y + (1 - 1 / p) * φ snapshot := by simp

/-- Proposition `\label{prop:SVRG}`: loopless mini-batch SVRG satisfies `SatisfiesGGC` with
`c_1 = 2 * (1 - 1 / p) / b`, `c_2 = (2 / (b * p)) * (1 - 1 / p)`, `r = 1 / p`, and
`𝒱 k = (2 * (1 - 1 / p) / (b * n)) * ∑ i, ∫ s, ‖g_comp i (yBar k s) - g_comp i x_star‖ ^ 2 ∂μ`
for all `0 < n`, `0 < b`, and `1 ≤ p`. -/
theorem svrg_satisfiesGGC {Ω E : Type*} [m0 : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {𝒢 : Filtration ℕ m0}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {n b : ℕ} (hn : 0 < n) (hb : 0 < b) {p : ℝ} (hp : 1 ≤ p) {L_i : Fin n → ℝ}
    {f_comp : Fin n → E → ℝ} {g_comp : Fin n → E → E} {x_star : E}
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad (L_i i) (f_comp i) (g_comp i))
    {ζ : ℕ → Ω → E} (hζ_meas : ∀ k, StronglyMeasurable[𝒢 k] (ζ k))
    (hζ_mem : ∀ k, MemLp (fun s ↦ ζ k s - x_star) 2 μ)
    {yBar : ℕ → Ω → E} (hy0_meas : StronglyMeasurable[𝒢 0] (yBar 0))
    (hy0_mem : MemLp (fun s ↦ yBar 0 s - x_star) 2 μ)
    {sample : ℕ → Ω → Bool × (Fin b → Fin n)}
    (hsample_meas : ∀ k, Measurable[𝒢 (k + 1)] (sample k))
    (hsample_indep : ∀ k, Indep (𝒢 k)
      (MeasurableSpace.comap (sample k)
        (inferInstance : MeasurableSpace (Bool × (Fin b → Fin n)))) μ)
    (hsample_dist : ∀ k (c : Bool) (J : Fin b → Fin n),
      μ.real (sample k ⁻¹' {(c, J)}) =
        (if c then 1 / p else 1 - 1 / p) * (1 / (n : ℝ) ^ b))
    (hy_step : ∀ k s, yBar (k + 1) s = svrgSnapshotUpdate (yBar k s) (sample k s).1 (ζ k s)) :
    SatisfiesGGC μ 𝒢 g_comp x_star ζ
      (fun k x s ↦ svrgGrad g_comp (yBar k s) (sample k s).2 (sample k s).1 x -
        TauCeti.finiteSumGrad g_comp x)
      (fun k ↦ (2 * (1 - 1 / p) / ((b : ℝ) * (n : ℝ))) *
        ∑ i : Fin n, ∫ s, ‖g_comp i (yBar k s) - g_comp i x_star‖ ^ 2 ∂μ)
      (2 * (1 - 1 / p) / (b : ℝ)) ((2 / ((b : ℝ) * p)) * (1 - 1 / p)) (1 / p) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.2 hb
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have h1p_nn : 0 ≤ 1 - 1 / p := sub_nonneg.2 ((div_le_one hp_pos).2 hp)
  have hy_reg : ∀ k, StronglyMeasurable[𝒢 k] (yBar k) ∧
      MemLp (fun s ↦ yBar k s - x_star) 2 μ := fun k ↦ by
    induction k with
    | zero => exact ⟨hy0_meas, hy0_mem⟩
    | succ k ih =>
      have hsel := stronglyMeasurable_and_memLp_fintype_select (𝒢.mono (Nat.le_succ k))
        (𝒢.le (k + 1)) (hsample_meas k)
        (U := fun (a : Bool × (Fin b → Fin n)) s ↦
          svrgSnapshotUpdate (yBar k s) a.1 (ζ k s) - x_star)
        (fun a ↦ by
          cases a.1 <;> simp only [svrgSnapshotUpdate_def] <;>
            [exact ih.1.sub stronglyMeasurable_const;
              exact (hζ_meas k).sub stronglyMeasurable_const])
        (fun a ↦ by
          cases a.1 <;> simp only [svrgSnapshotUpdate_def] <;> [exact ih.2; exact hζ_mem k])
      have hsub : (fun s ↦ yBar (k + 1) s - x_star) =
          fun s ↦ svrgSnapshotUpdate (yBar k s) (sample k s).1 (ζ k s) - x_star := by
        ext s; rw [hy_step k s]
      have hmeas : StronglyMeasurable[𝒢 (k + 1)] (yBar (k + 1)) := by
        have hadd : yBar (k + 1) = (fun s ↦ yBar (k + 1) s - x_star) + fun _ ↦ x_star := by
          ext s; simp
        rw [hadd]; exact (hsub ▸ hsel.1).add stronglyMeasurable_const
      exact ⟨hmeas, hsub ▸ hsel.2⟩
  let errU : ℕ → (Bool × (Fin b → Fin n)) → Ω → E := fun k a s ↦
    svrgGrad g_comp (yBar k s) a.2 a.1 (ζ k s) - TauCeti.finiteSumGrad g_comp (ζ k s)
  have herrU_reg : ∀ k a, StronglyMeasurable[𝒢 k] (errU k a) ∧ MemLp (errU k a) 2 μ := by
    intro k ⟨c, J⟩
    cases c
    · have heq : errU k (false, J) = fun s ↦
          (1 / (b : ℝ)) • (∑ j : Fin b,
            ((g_comp (J j) (ζ k s) - g_comp (J j) x_star) -
              (g_comp (J j) (yBar k s) - g_comp (J j) x_star))) -
          (1 / (n : ℝ)) • ∑ i : Fin n,
            ((g_comp i (ζ k s) - g_comp i x_star) -
              (g_comp i (yBar k s) - g_comp i x_star)) := by
        ext s; dsimp only [errU]; simp only [svrgGrad_def, Bool.false_eq_true, ↓reduceIte,
          TauCeti.finiteSumGrad_def, sub_sub_sub_cancel_right, Finset.sum_sub_distrib, smul_sub,
          one_div]
        abel
      rw [heq]
      exact saga_errU_reg_of_finset (𝒢.le k) hsmooth (hζ_meas k) (hζ_mem k)
        (fun _ ↦ hy_reg k) Finset.univ J (1 / (b : ℝ)) (1 / (n : ℝ))
    · have heq0 : errU k (true, J) = 0 := by ext s; simp [errU]
      rw [heq0]; exact ⟨stronglyMeasurable_zero, MemLp.zero⟩
  have hnoise : IsFilteredZeroMeanNoise μ 𝒢 ζ
      (fun k x s ↦ svrgGrad g_comp (yBar k s) (sample k s).2 (sample k s).1 x -
        TauCeti.finiteSumGrad g_comp x) := by
    rw [isFilteredZeroMeanNoise_iff]
    intro k
    have hsel := stronglyMeasurable_and_memLp_fintype_select (𝒢.mono (Nat.le_succ k))
      (𝒢.le (k + 1)) (hsample_meas k) (fun a ↦ (herrU_reg k a).1) (fun a ↦ (herrU_reg k a).2)
    obtain ⟨_, hce, _⟩ := condExp_and_integral_fintype_indep (𝒢.le k)
      ((hsample_meas k).mono (𝒢.le (k + 1)) le_rfl) (hsample_indep k)
      (fun a ↦ (herrU_reg k a).1) (fun a ↦ (herrU_reg k a).2.integrable one_le_two)
    refine ⟨hζ_meas k, hsel.1, hsel.2, hce.trans (Eventually.of_forall fun s ↦ ?_)⟩
    change (∑ a : Bool × (Fin b → Fin n), μ.real (sample k ⁻¹' {a}) • errU k a s) = 0
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    have htrue_sum : ∑ J : Fin b → Fin n,
        μ.real (sample k ⁻¹' {(true, J)}) • errU k (true, J) s = 0 :=
      Finset.sum_eq_zero fun J _ ↦ by simp [errU]
    have hfalse_sum : ∑ J : Fin b → Fin n,
        μ.real (sample k ⁻¹' {(false, J)}) • errU k (false, J) s = 0 := by
      have hdist_f : ∀ J : Fin b → Fin n,
          μ.real (sample k ⁻¹' {(false, J)}) = (1 - 1 / p) * (1 / (n : ℝ) ^ b) := fun J ↦ by
        simp [hsample_dist k false J]
      simp_rw [hdist_f, ← smul_smul, ← Finset.smul_sum]
      have hinner : (1 / (n : ℝ) ^ b) • ∑ J : Fin b → Fin n, errU k (false, J) s = 0 := by
        simp only [errU, Finset.sum_sub_distrib, smul_sub, Finset.sum_const, Finset.card_univ,
          Fintype.card_fun, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_pow]
        have hconst : ∀ J : Fin b → Fin n,
            svrgGrad g_comp (yBar k s) J false (ζ k s) =
              sagaGrad g_comp (fun _ ↦ yBar k s) J (ζ k s) := fun J ↦ by
          simp only [svrgGrad_def, Bool.false_eq_true, ↓reduceIte, sagaGrad_def,
            TauCeti.finiteSumGrad_def, one_div]
        simp_rw [hconst, sagaGrad_avg_eq hn hb g_comp (fun _ ↦ yBar k s) (ζ k s), smul_smul,
          one_div, inv_mul_cancel₀ (pow_ne_zero b hn_pos.ne'), one_smul, sub_self]
      rw [hinner, smul_zero]
    change (∑ J, μ.real (sample k ⁻¹' {(true, J)}) • errU k (true, J) s) +
        (∑ J, μ.real (sample k ⁻¹' {(false, J)}) • errU k (false, J) s) = 0
    rw [htrue_sum, hfalse_sum, zero_add]
  refine ⟨hn, by positivity, by positivity, by positivity,
    (div_le_one hp_pos).2 hp, hnoise, fun k ↦ ?_⟩
  have hζ_int : ∀ i, Integrable (fun s ↦ ‖g_comp i (ζ k s) - g_comp i x_star‖ ^ 2) μ :=
    fun i ↦ (comp_grad_sub_memLp (𝒢.le k) hsmooth (hζ_meas k) (hζ_mem k) i).2.integrable_norm_pow
      two_ne_zero
  have hy_int : ∀ i, Integrable (fun s ↦ ‖g_comp i (yBar k s) - g_comp i x_star‖ ^ 2) μ :=
    fun i ↦ (comp_grad_sub_memLp (𝒢.le k) hsmooth (hy_reg k).1
      (hy_reg k).2 i).2.integrable_norm_pow two_ne_zero
  refine ⟨hζ_int, mul_nonneg (by positivity)
    (Finset.sum_nonneg fun i _ ↦ integral_nonneg fun _ ↦ sq_nonneg _), ?_, ?_⟩
  · obtain ⟨_, _, hint_var⟩ := condExp_and_integral_fintype_indep (𝒢.le k)
      ((hsample_meas k).mono (𝒢.le (k + 1)) le_rfl) (hsample_indep k)
      (U := fun a s ↦ ‖errU k a s‖ ^ 2)
      (fun a ↦ ((herrU_reg k a).1.norm).pow 2)
      (fun a ↦ (herrU_reg k a).2.integrable_norm_pow two_ne_zero)
    change ∫ s, ‖errU k (sample k s) s‖ ^ 2 ∂μ ≤ _
    rw [hint_var, Fintype.sum_prod_type, Fintype.sum_bool]
    have htrue_zero : ∑ J : Fin b → Fin n,
        μ.real (sample k ⁻¹' {(true, J)}) • ∫ s, ‖errU k (true, J) s‖ ^ 2 ∂μ = 0 :=
      Finset.sum_eq_zero fun J _ ↦ by simp [errU]
    change (∑ J, μ.real (sample k ⁻¹' {(true, J)}) • ∫ s, ‖errU k (true, J) s‖ ^ 2 ∂μ) +
        (∑ J, μ.real (sample k ⁻¹' {(false, J)}) • ∫ s, ‖errU k (false, J) s‖ ^ 2 ∂μ) ≤ _
    rw [htrue_zero, zero_add]
    have hfalse_term : ∀ J : Fin b → Fin n,
        μ.real (sample k ⁻¹' {(false, J)}) • ∫ s, ‖errU k (false, J) s‖ ^ 2 ∂μ =
          ((1 - 1 / p) * (1 / (n : ℝ) ^ b)) * ∫ s, ‖errU k (false, J) s‖ ^ 2 ∂μ := fun J ↦ by
      simp [hsample_dist k false J]
    simp_rw [hfalse_term, ← Finset.mul_sum,
      ← integral_finsetSum Finset.univ fun J _ ↦
        (herrU_reg k (false, J)).2.integrable_norm_pow two_ne_zero]
    rw [← integral_const_mul]
    have hpwise : ∀ s : Ω,
        (1 - 1 / p) * (1 / (n : ℝ) ^ b) * ∑ J : Fin b → Fin n, ‖errU k (false, J) s‖ ^ 2 ≤
          (2 * (1 - 1 / p) / ((b : ℝ) * (n : ℝ))) *
              (∑ i : Fin n, ‖g_comp i (ζ k s) - g_comp i x_star‖ ^ 2) +
            (2 * (1 - 1 / p) / ((b : ℝ) * (n : ℝ))) *
              ∑ i : Fin n, ‖g_comp i (yBar k s) - g_comp i x_star‖ ^ 2 := fun s ↦ by
      have h0 := svrgGrad_variance_le hn hb hp g_comp (yBar k s) x_star (ζ k s)
      have hht : ‖svrgGrad g_comp (yBar k s) (fun _ : Fin b ↦ ⟨0, hn⟩) true (ζ k s) -
          TauCeti.finiteSumGrad g_comp (ζ k s)‖ ^ 2 = 0 := by simp
      rw [hht, mul_zero, zero_add, ← mul_assoc] at h0; exact h0
    have hint_lhs : Integrable (fun s ↦ (1 - 1 / p) * (1 / (n : ℝ) ^ b) *
        ∑ J : Fin b → Fin n, ‖errU k (false, J) s‖ ^ 2) μ :=
      (integrable_finsetSum Finset.univ fun J _ ↦
        (herrU_reg k (false, J)).2.integrable_norm_pow two_ne_zero).const_mul _
    have hint_rhs : Integrable (fun s ↦
        (2 * (1 - 1 / p) / ((b : ℝ) * (n : ℝ))) *
            (∑ i : Fin n, ‖g_comp i (ζ k s) - g_comp i x_star‖ ^ 2) +
          (2 * (1 - 1 / p) / ((b : ℝ) * (n : ℝ))) *
            ∑ i : Fin n, ‖g_comp i (yBar k s) - g_comp i x_star‖ ^ 2) μ :=
      ((integrable_finsetSum Finset.univ fun i _ ↦ hζ_int i).const_mul _).add
        ((integrable_finsetSum Finset.univ fun i _ ↦ hy_int i).const_mul _)
    refine (integral_mono hint_lhs hint_rhs hpwise).trans_eq ?_
    rw [integral_add ((integrable_finsetSum Finset.univ fun i _ ↦ hζ_int i).const_mul _)
        ((integrable_finsetSum Finset.univ fun i _ ↦ hy_int i).const_mul _),
      integral_const_mul, integral_const_mul,
      integral_finsetSum Finset.univ fun i _ ↦ hζ_int i,
      integral_finsetSum Finset.univ fun i _ ↦ hy_int i]
    field_simp [hb_pos.ne', hn_pos.ne']
  · have hcomp_eq : ∀ i : Fin n,
        ∫ s, ‖g_comp i (yBar (k + 1) s) - g_comp i x_star‖ ^ 2 ∂μ =
          (1 / p) * ∫ s, ‖g_comp i (ζ k s) - g_comp i x_star‖ ^ 2 ∂μ +
            (1 - 1 / p) * ∫ s, ‖g_comp i (yBar k s) - g_comp i x_star‖ ^ 2 ∂μ := fun i ↦ by
      have hstep_eq : (fun s ↦ ‖g_comp i (yBar (k + 1) s) - g_comp i x_star‖ ^ 2) =
          fun s ↦ ‖g_comp i (svrgSnapshotUpdate (yBar k s) (sample k s).1 (ζ k s)) -
            g_comp i x_star‖ ^ 2 := by ext s; rw [hy_step k s]
      rw [hstep_eq]
      have ha_int : ∀ a : Bool × (Fin b → Fin n), Integrable
          (fun s ↦ ‖g_comp i (svrgSnapshotUpdate (yBar k s) a.1 (ζ k s)) -
            g_comp i x_star‖ ^ 2) μ := fun ⟨c, J⟩ ↦ by
        cases c
        · simpa [svrgSnapshotUpdate_def] using hy_int i
        · simpa [svrgSnapshotUpdate_def] using hζ_int i
      obtain ⟨_, _, hint_i⟩ := condExp_and_integral_fintype_indep (𝒢.le k)
        ((hsample_meas k).mono (𝒢.le (k + 1)) le_rfl) (hsample_indep k)
        (U := fun a s ↦ ‖g_comp i (svrgSnapshotUpdate (yBar k s) a.1 (ζ k s)) -
          g_comp i x_star‖ ^ 2)
        (fun ⟨c, _J⟩ ↦ by
          cases c
          · simp only [svrgSnapshotUpdate_def, Bool.false_eq_true, ↓reduceIte]
            exact ((comp_grad_sub_memLp (𝒢.le k) hsmooth (hy_reg k).1 (hy_reg k).2 i).1.norm).pow 2
          · simp only [svrgSnapshotUpdate_def, ↓reduceIte]
            exact ((comp_grad_sub_memLp (𝒢.le k) hsmooth (hζ_meas k) (hζ_mem k) i).1.norm).pow 2)
        ha_int
      rw [hint_i, Fintype.sum_prod_type, Fintype.sum_bool]
      have htrue_i : ∑ J : Fin b → Fin n, μ.real (sample k ⁻¹' {(true, J)}) •
          ∫ s, ‖g_comp i (svrgSnapshotUpdate (yBar k s) true (ζ k s)) - g_comp i x_star‖ ^ 2 ∂μ =
          (1 / p) * ∫ s, ‖g_comp i (ζ k s) - g_comp i x_star‖ ^ 2 ∂μ := by
        have ht : ∀ J : Fin b → Fin n, μ.real (sample k ⁻¹' {(true, J)}) •
            ∫ s, ‖g_comp i (svrgSnapshotUpdate (yBar k s) true (ζ k s)) - g_comp i x_star‖ ^ 2 ∂μ =
            ((1 / p) * (1 / (n : ℝ) ^ b)) * ∫ s, ‖g_comp i (ζ k s) - g_comp i x_star‖ ^ 2 ∂μ :=
          fun J ↦ by simp [hsample_dist k true J, smul_eq_mul]
        simp_rw [ht, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_pow]
        field_simp [pow_ne_zero b hn_pos.ne']
      have hfalse_i : ∑ J : Fin b → Fin n, μ.real (sample k ⁻¹' {(false, J)}) •
          ∫ s, ‖g_comp i (svrgSnapshotUpdate (yBar k s) false (ζ k s)) -
            g_comp i x_star‖ ^ 2 ∂μ =
          (1 - 1 / p) * ∫ s, ‖g_comp i (yBar k s) - g_comp i x_star‖ ^ 2 ∂μ := by
        have hf : ∀ J : Fin b → Fin n, μ.real (sample k ⁻¹' {(false, J)}) •
            ∫ s, ‖g_comp i (svrgSnapshotUpdate (yBar k s) false (ζ k s)) -
              g_comp i x_star‖ ^ 2 ∂μ =
            ((1 - 1 / p) * (1 / (n : ℝ) ^ b)) *
              ∫ s, ‖g_comp i (yBar k s) - g_comp i x_star‖ ^ 2 ∂μ :=
          fun J ↦ by simp [hsample_dist k false J, smul_eq_mul]
        simp_rw [hf, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_pow]
        field_simp [pow_ne_zero b hn_pos.ne']
      change (∑ J, μ.real (sample k ⁻¹' {(true, J)}) •
          ∫ s, ‖g_comp i (svrgSnapshotUpdate (yBar k s) true (ζ k s)) -
            g_comp i x_star‖ ^ 2 ∂μ) +
          (∑ J, μ.real (sample k ⁻¹' {(false, J)}) •
            ∫ s, ‖g_comp i (svrgSnapshotUpdate (yBar k s) false (ζ k s)) -
              g_comp i x_star‖ ^ 2 ∂μ) = _
      rw [htrue_i, hfalse_i]
    refine le_of_eq ?_
    simp_rw [hcomp_eq, Finset.sum_add_distrib, ← Finset.mul_sum]
    field_simp [hb_pos.ne', hn_pos.ne', hp_pos.ne']

end SVRG

section RateConditions

/-- Line 1758–1762 rate-condition implication (`\eqref{eq:var-rud-cond}`):
for `-2 < r` and `r ≤ 2` (in particular for `0 < r ≤ 1`), if `(1 + r / 2)⁻¹ ≤ ρ` then both
`1 - r / 2 ≤ ρ` and `1 - r ≤ ρ * (1 - r / 2)`. -/
theorem ggc_rate_cond_of_inv_le {r ρ : ℝ} (hr0 : -2 < r) (hr2 : r ≤ 2)
    (hρ : (1 + r / 2)⁻¹ ≤ ρ) :
    1 - r / 2 ≤ ρ ∧ 1 - r ≤ ρ * (1 - r / 2) := by
  have h1r2_pos : 0 < 1 + r / 2 := by linarith
  have h1_le : 1 - r / 2 ≤ (1 + r / 2)⁻¹ := by
    rw [← one_div, le_div_iff₀ h1r2_pos]; nlinarith [sq_nonneg r]
  have h2_le : 1 - r ≤ (1 + r / 2)⁻¹ * (1 - r / 2) := by
    rw [inv_mul_eq_div, le_div_iff₀ h1r2_pos]; nlinarith [sq_nonneg r]
  exact ⟨h1_le.trans hρ, h2_le.trans (mul_le_mul_of_nonneg_right hρ (by linarith))⟩

/-- Exact SAGA constant combinations (`line 1766` with typo `x_2` repaired to `c_2`):
for both without-replacement (`c_1 = 2 / b, c_2 = 2 / n, r = b / n`) and with-replacement
(`c_1 = 2 / b, c_2 = 2 * r / b`), `c_1 + c_2 / r = 4 / b` and `c_1 + 2 * c_2 / r = 6 / b`. -/
theorem saga_sum_constants_eq {n b : ℕ} (hn : 0 < n) (hb : 0 < b) {r : ℝ} (hr : r ≠ 0) :
    ((2 / (b : ℝ)) + (2 / (n : ℝ)) / ((b : ℝ) / (n : ℝ)) = 4 / (b : ℝ) ∧
      (2 / (b : ℝ)) + 2 * (2 / (n : ℝ)) / ((b : ℝ) / (n : ℝ)) = 6 / (b : ℝ)) ∧
    ((2 / (b : ℝ)) + (2 * r / (b : ℝ)) / r = 4 / (b : ℝ) ∧
      (2 / (b : ℝ)) + 2 * (2 * r / (b : ℝ)) / r = 6 / (b : ℝ)) := by
  have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.2 hn).ne'
  have hb0 : (b : ℝ) ≠ 0 := (Nat.cast_pos.2 hb).ne'
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> field_simp [hn0, hb0, hr] <;> ring

/-- Counterexample refuting both printed inequalities in `main.tex` lines 1770–1775:
at `m = 1, L = 4, κ = 4, b = 1, n = 1` (`x = √(m / L) * (b / (b + κ)) = 1 / 10`) and `ρ = 2 / 3`,
(1) `¬ ((1 + x)⁻¹ ≤ 1 - x)` (`10 / 11 ≤ 9 / 10` is false, refuting line 1770), and
(2) line 1774's bound `(1 + min (1 + x) (b / (2 * n)))⁻¹ ≤ ρ` holds (`2 / 3 ≤ 2 / 3`), yet ADA's
required `1 - x ≤ ρ` fails (`9 / 10 ≤ 2 / 3` is false). -/
theorem ggc_exists_counterexample_printed_rate_algebra :
    let x : ℝ := Real.sqrt (1 / 4) * (1 / (1 + 4))
    let ρ : ℝ := 2 / 3
    x = 1 / 10 ∧ ¬ ((1 + x)⁻¹ ≤ 1 - x) ∧
      (1 + min (1 + x) ((1 : ℝ) / (2 * 1)))⁻¹ ≤ ρ ∧ ¬ (1 - x ≤ ρ) := by
  dsimp only
  have hsqrt : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsqrt]; norm_num

/-- Sharp combined ADA + GGC rate lower bounds (`lines 1770–1775` repaired):
`max (1 - x) (1 + r / 2)⁻¹ ≤ ρ ↔ 1 - x ≤ ρ ∧ (1 + r / 2)⁻¹ ≤ ρ`, and for `-1 < x` and
`-2 < r ≤ 2`, `(1 + min x (r / 2))⁻¹ ≤ ρ` is equivalent to `(1 + x)⁻¹ ≤ ρ ∧ (1 + r / 2)⁻¹ ≤ ρ`
and implies `1 - x ≤ ρ`, `1 - r / 2 ≤ ρ`, and `1 - r ≤ ρ * (1 - r / 2)`. -/
theorem ggc_combined_ada_rate_lb {x r ρ : ℝ} (hx : -1 < x) (hr0 : -2 < r) (hr2 : r ≤ 2) :
    (max (1 - x) (1 + r / 2)⁻¹ ≤ ρ ↔ 1 - x ≤ ρ ∧ (1 + r / 2)⁻¹ ≤ ρ) ∧
      ((1 + min x (r / 2))⁻¹ ≤ ρ ↔ (1 + x)⁻¹ ≤ ρ ∧ (1 + r / 2)⁻¹ ≤ ρ) ∧
      ((1 + min x (r / 2))⁻¹ ≤ ρ →
        1 - x ≤ ρ ∧ 1 - r / 2 ≤ ρ ∧ 1 - r ≤ ρ * (1 - r / 2)) := by
  have hx_pos : 0 < 1 + x := by linarith
  have hr_pos : 0 < 1 + r / 2 := by linarith
  have hmin_eq : (1 + min x (r / 2))⁻¹ = max (1 + x)⁻¹ (1 + r / 2)⁻¹ := by
    rcases le_total x (r / 2) with hxr | hrx
    · rw [min_eq_left hxr, max_eq_left (inv_anti₀ hx_pos (by linarith))]
    · rw [min_eq_right hrx, max_eq_right (inv_anti₀ hr_pos (by linarith))]
  have h1x_le : 1 - x ≤ (1 + x)⁻¹ := by
    rw [← one_div, le_div_iff₀ hx_pos]; nlinarith [sq_nonneg x]
  refine ⟨max_le_iff, by rw [hmin_eq, max_le_iff], fun hcomb ↦ ?_⟩
  obtain ⟨h1, h2⟩ := max_le_iff.1 (hmin_eq ▸ hcomb)
  obtain ⟨hr_half, hr_step⟩ := ggc_rate_cond_of_inv_le hr0 hr2 h2
  exact ⟨h1x_le.trans h1, hr_half, hr_step⟩

end RateConditions

end Papers.arxiv_2006_06782
end
