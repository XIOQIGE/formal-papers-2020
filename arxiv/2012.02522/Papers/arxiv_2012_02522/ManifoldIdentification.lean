module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ching-pei Lee, "Accelerating Inexact
   Successive Quadratic Approximation for Regularized Optimization Through Manifold
   Identification", arXiv:2012.02522 (v5), https://arxiv.org/abs/2012.02522v5, DOI:
   https://doi.org/10.1007/s10107-022-01916-2. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.SemismoothNewton
public import Papers.arxiv_2012_02522.IdentificationCriteria

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Local Active-Manifold Identification for Inexact SQA

Metric operator inverses (`metricOpInv`), multiplicative subproblem proximity estimates, and local
active-manifold identification theorems (`thm_identify1`, `thm_identify2`) for inexact successive
quadratic approximation (`ISQA`) under `VariationalAnalysis.IsEmbeddedPartlySmoothAt`, proved under
standard Lean axioms.

## Main declarations

- `metricOpInv`, `apply_metricOpInv`, `metricOpInv_apply`, `metricOpInv_smul_id`.
- `norm_sub_quadApproxMinimizer_le_of_inexact`.
- `thm_identify1`, `thm_identify2`.

## Source correspondence

Anchored to `vmmanifold-arxiv.tex` (`arXiv:2012.02522v5`):

-  (`vmmanifold-arxiv.tex:788–800`): `thm_identify1`.
-  (`vmmanifold-arxiv.tex:913–939`): `thm_identify2`.

## Source notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2012_02522

open Filter Set Topology
open scoped InnerProductSpace NNReal

/-! ### 1. Metric Operator Inverse and Inexact Proximity Estimate -/

section MetricInverseAndProximity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Inexact quadratic-subproblem solution proximity bound in terms of `-Q_H*(x)^(1/2)`:
`‖p - p*‖ ≤ √(2 η / m) (-Q_H*(x))^(1/2)`. -/
theorem norm_sub_quadApproxMinimizer_le_of_inexact [CompleteSpace E]
    {grad : E → E} {ψ : E → EReal} {H : E →L[ℝ] E}
    {m M_H η : ℝ} {x p : E} (hψ : IsGammaZero ψ)
    (hH : MonotoneOperator.IsMetricOperator H m M_H) (hη0 : 0 ≤ η)
    (hinex : SatisfiesMultiplicativeInexact grad ψ H x p η) :
    ‖p - quadApproxMinimizer grad ψ H x‖ ≤
      Real.sqrt (2 * η / m) * (-quadApproxMinVal grad ψ H x) ^ (1 / 2 : ℝ) := by
  rcases satisfiesMultiplicativeInexact_iff.mp hinex with ⟨_, hxp, hsub⟩
  have hm : 0 < m := hH.pos_lower
  have hsub' : quadApproxReal grad ψ H x p - quadApproxMinVal grad ψ H x ≤
      η * (-quadApproxMinVal grad ψ H x) := by
    simpa [neg_mul] using hsub
  calc ‖p - quadApproxMinimizer grad ψ H x‖
      ≤ Real.sqrt (2 / m) *
          Real.sqrt (quadApproxReal grad ψ H x p - quadApproxMinVal grad ψ H x) :=
        norm_sub_quadApproxMinimizer_le (grad := grad) hψ hH hxp
    _ ≤ Real.sqrt (2 / m) * Real.sqrt (η * (-quadApproxMinVal grad ψ H x)) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsub') (Real.sqrt_nonneg _)
    _ = Real.sqrt (2 / m) * (Real.sqrt η * Real.sqrt (-quadApproxMinVal grad ψ H x)) := by
        rw [Real.sqrt_mul hη0]
    _ = Real.sqrt (2 * η / m) * (-quadApproxMinVal grad ψ H x) ^ (1 / 2 : ℝ) := by
        rw [← mul_assoc, ← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 / m),
          div_mul_eq_mul_div, Real.sqrt_eq_rpow (-quadApproxMinVal grad ψ H x)]

/-- Continuous linear inverse `Λ⁻¹` of a positive definite metric operator `Λ` in finite
dimensions. -/
def metricOpInv [FiniteDimensional ℝ E] {Λ : E →L[ℝ] E} {lMin lMax : ℝ}
    (hΛ : MonotoneOperator.IsMetricOperator Λ lMin lMax) : E →L[ℝ] E :=
  ((Optimization.posDefEquiv Λ hΛ.pos_lower
    (fun v ↦ by rw [real_inner_comm]; exact hΛ.lower_le v)).symm : E →L[ℝ] E)

/-- Defining formula for `metricOpInv`. -/
theorem metricOpInv_def [FiniteDimensional ℝ E] {Λ : E →L[ℝ] E} {lMin lMax : ℝ}
    (hΛ : MonotoneOperator.IsMetricOperator Λ lMin lMax) :
    metricOpInv hΛ =
      ((Optimization.posDefEquiv Λ hΛ.pos_lower
        (fun v ↦ by rw [real_inner_comm]; exact hΛ.lower_le v)).symm : E →L[ℝ] E) :=
  (rfl)

/-- Right inverse identity `Λ (Λ⁻¹ v) = v` for a metric operator `Λ`. -/
@[simp]
theorem apply_metricOpInv [FiniteDimensional ℝ E] {Λ : E →L[ℝ] E} {lMin lMax : ℝ}
    (hΛ : MonotoneOperator.IsMetricOperator Λ lMin lMax) (v : E) :
    Λ (metricOpInv hΛ v) = v := by
  rw [metricOpInv_def]
  exact (Optimization.posDefEquiv Λ hΛ.pos_lower
    (fun w ↦ by rw [real_inner_comm]; exact hΛ.lower_le w)).apply_symm_apply v

/-- Left inverse identity `Λ⁻¹ (Λ v) = v` for a metric operator `Λ`. -/
@[simp]
theorem metricOpInv_apply [FiniteDimensional ℝ E] {Λ : E →L[ℝ] E} {lMin lMax : ℝ}
    (hΛ : MonotoneOperator.IsMetricOperator Λ lMin lMax) (v : E) :
    metricOpInv hΛ (Λ v) = v := by
  rw [metricOpInv_def]
  exact (Optimization.posDefEquiv Λ hΛ.pos_lower
    (fun w ↦ by rw [real_inner_comm]; exact hΛ.lower_le w)).symm_apply_apply v

/-- Explicit formula `(c • I)⁻¹ v = c⁻¹ • v` for a positive scalar multiple of the identity. -/
theorem metricOpInv_smul_id [FiniteDimensional ℝ E] {c : ℝ} (hc : 0 < c) (v : E) :
    metricOpInv (isMetricOperator_smul_id (E := E) hc) v = c⁻¹ • v := by
  have h : (c • ContinuousLinearMap.id ℝ E) (c⁻¹ • v) = v := by
    rw [smul_apply, ContinuousLinearMap.id_apply, smul_smul,
      mul_inv_cancel₀ hc.ne', one_smul]
  calc metricOpInv (isMetricOperator_smul_id (E := E) hc) v
      = metricOpInv (isMetricOperator_smul_id (E := E) hc)
          ((c • ContinuousLinearMap.id ℝ E) (c⁻¹ • v)) := by rw [h]
    _ = c⁻¹ • v := metricOpInv_apply (isMetricOperator_smul_id (E := E) hc) (c⁻¹ • v)

end MetricInverseAndProximity

/-! ### 2. Manifold Identification for Inexact SQA -/

section LocalIdentification

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Local manifold identification under vanishing subproblem subgradient residuals: near a
nondegenerate partly smooth point `xStar` of a `Γ₀` regularizer with locally `L`-smooth `f`, any
unit step `x + p` with uniformly bounded positive definite metric `H`, small `‖x - xStar‖`, and
small subgradient residual `r ∈ ∂Q_H(p; x)` lies in the active manifold `M`. -/
theorem thm_identify1 {f : E → ℝ} {grad : E → E} {ψ : E → EReal} {M : Set E}
    {L m M_H : ℝ} {xStar : E}
    (hψ : IsGammaZero ψ)
    (hps : VariationalAnalysis.IsEmbeddedPartlySmoothAt ψ M xStar)
    (hnod : SatisfiesNondegeneracy grad ψ xStar)
    (hsmooth : IsLocallyLSmoothAt L f grad xStar)
    (hm : 0 < m) (hmM : m ≤ M_H) :
    ∃ ε > 0, ∃ δ > 0, ∀ (x p r : E) (H : E →L[ℝ] E),
      MonotoneOperator.IsMetricOperator H m M_H →
      ‖x - xStar‖ ≤ δ → r ∈ quadApproxSubdiff grad ψ H x p → ‖r‖ ≤ ε →
      x + p ∈ M := by
  by_contra hnot
  push Not at hnot
  have hfail : ∀ k : ℕ, ∃ (x p r : E) (H : E →L[ℝ] E),
      MonotoneOperator.IsMetricOperator H m M_H ∧
      ‖x - xStar‖ ≤ 1 / ((k : ℝ) + 1) ∧
      r ∈ quadApproxSubdiff grad ψ H x p ∧
      ‖r‖ ≤ 1 / ((k : ℝ) + 1) ∧
      x + p ∉ M := fun k ↦
    hnot (1 / ((k : ℝ) + 1)) (by positivity) (1 / ((k : ℝ) + 1)) (by positivity)
  choose xs ps rs Hs hHs hx_bd hr_mem hr_bd hnotM using hfail
  have hinv_lim : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hxs_lim : Tendsto xs atTop (𝓝 xStar) :=
    tendsto_iff_norm_sub_tendsto_zero.2 <|
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv_lim
        (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall hx_bd)
  have hrs_norm_lim : Tendsto (fun k ↦ ‖rs k‖) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv_lim
      (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall hr_bd)
  have hpStar_ev := (hxs_lim.eventually
    (norm_quadApproxMinimizer_le_of_isLocallyLSmoothAt (m := m) (M := M_H) hψ hsmooth
      hnod.zero_mem_compositeSubdiff)).mono fun k hk ↦ hk (Hs k) (hHs k)
  have hps_bound : ∀ᶠ k in atTop,
      ‖ps k‖ ≤ m⁻¹ * ‖rs k‖ + max 1 ((2 * L + M_H) / m) * ‖xs k - xStar‖ :=
    hpStar_ev.mono fun k hk ↦
      (norm_le_inv_mul_norm_add_minimizer hψ (hHs k) (hr_mem k)).trans (by linarith)
  have hps_rhs_lim :
      Tendsto (fun k ↦ m⁻¹ * ‖rs k‖ + max 1 ((2 * L + M_H) / m) * ‖xs k - xStar‖)
        atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using ((tendsto_const_nhds (x := m⁻¹)).mul hrs_norm_lim).add
      ((tendsto_const_nhds (x := max 1 ((2 * L + M_H) / m))).mul
        (tendsto_iff_norm_sub_tendsto_zero.1 hxs_lim))
  have hps_norm_lim : Tendsto (fun k ↦ ‖ps k‖) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hps_rhs_lim
      (Eventually.of_forall fun _ ↦ norm_nonneg _) hps_bound
  have hps_lim : Tendsto ps atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.2 hps_norm_lim
  have hxps_lim : Tendsto (fun k ↦ xs k + ps k) atTop (𝓝 xStar) := by
    simpa using hxs_lim.add hps_lim
  let gs : ℕ → E := fun k ↦ grad (xs k + ps k) + (rs k - grad (xs k) - Hs k (ps k))
  have hgs_mem : ∀ k, gs k ∈ compositeSubdiff grad ψ (xs k + ps k) := fun k ↦ by
    rw [mem_compositeSubdiff_iff]
    simpa [gs] using (mem_quadApproxSubdiff_iff hψ (hHs k)).mp (hr_mem k)
  rcases isLocallyLSmoothAt_iff.mp hsmooth with ⟨_, U, hU, hderiv, hlip⟩
  have hM_nonneg : 0 ≤ M_H := (hm.trans_le hmM).le
  have hgs_bound : ∀ᶠ k in atTop, ‖gs k‖ ≤ (L + M_H) * ‖ps k‖ + ‖rs k‖ := by
    filter_upwards [hxs_lim.eventually hU, hxps_lim.eventually hU] with k hxk hxpk
    have hsplit : gs k = (grad (xs k + ps k) - grad (xs k)) + rs k - Hs k (ps k) := by
      simp only [gs]; abel
    have htri1 : ‖gs k‖ ≤ ‖(grad (xs k + ps k) - grad (xs k)) + rs k‖ + ‖Hs k (ps k)‖ := by
      rw [hsplit]; exact norm_sub_le _ _
    have htri2 : ‖(grad (xs k + ps k) - grad (xs k)) + rs k‖ ≤
        ‖grad (xs k + ps k) - grad (xs k)‖ + ‖rs k‖ := norm_add_le _ _
    have hgl : ‖grad (xs k + ps k) - grad (xs k)‖ ≤ L * ‖ps k‖ := by
      simpa [add_sub_cancel_left] using hlip (xs k + ps k) hxpk (xs k) hxk
    have hHbd : ‖Hs k (ps k)‖ ≤ M_H * ‖ps k‖ :=
      ((Hs k).le_opNorm (ps k)).trans
        (mul_le_mul_of_nonneg_right (norm_le_of_isMetricOperator (hHs k) hM_nonneg)
          (norm_nonneg (ps k)))
    linarith
  have hgs_rhs_lim : Tendsto (fun k ↦ (L + M_H) * ‖ps k‖ + ‖rs k‖) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      ((tendsto_const_nhds (x := L + M_H)).mul hps_norm_lim).add hrs_norm_lim
  have hgs_lim : Tendsto gs atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.2 <|
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hgs_rhs_lim
        (Eventually.of_forall fun _ ↦ norm_nonneg _) hgs_bound
  have hmem_ev := eventually_mem_of_exists_tendsto_mem_compositeSubdiff
    (Filter.eventually_of_mem hU hderiv) hsmooth.continuousAt_grad hψ hps hnod hxps_lim
    ⟨gs, Eventually.of_forall hgs_mem, hgs_lim⟩
  obtain ⟨k, hk⟩ := hmem_ev.exists
  exact hnotM k hk

/-- Local manifold identification for inexact SQA under multiplicative subproblem accuracy and a
preconditioned proximal update representation `x + p = prox^Λ_Ψ(y - Λ⁻¹(∇f(x) + H(y - x) + s))`
with vanishing perturbation `s` and power-law proximity of `y - x` to `p*`. -/
theorem thm_identify2 {f : E → ℝ} {grad : E → E} {ψ : E → EReal} {M : Set E}
    {L m M_H η M₁ η₁ ν : ℝ} {xStar : E} {R : ℝ → ℝ}
    (hψ : IsGammaZero ψ)
    (hps : VariationalAnalysis.IsEmbeddedPartlySmoothAt ψ M xStar)
    (hnod : SatisfiesNondegeneracy grad ψ xStar)
    (hsmooth : IsLocallyLSmoothAt L f grad xStar)
    (hm : 0 < m) (hmM : m ≤ M_H) (hη0 : 0 ≤ η) (hη1 : η < 1)
    (hM₁ : 0 < M₁) (hη₁ : 0 ≤ η₁) (hν : 0 < ν)
    (hR_cont : ContinuousWithinAt R (Set.Ici 0) 0) (hR0 : R 0 = 0) :
    ∃ ε > 0, ∃ δ > 0, ∀ (x p y s : E) (H Λ : E →L[ℝ] E) (lMinΛ : ℝ)
      (hΛ : MonotoneOperator.IsMetricOperator Λ lMinΛ M₁),
      MonotoneOperator.IsMetricOperator H m M_H →
      ‖x - xStar‖ ≤ ε →
      |quadApproxMinVal grad ψ H x| ≤ δ →
      SatisfiesMultiplicativeInexact grad ψ H x p η →
      x + p = weightedProx ψ Λ 1 (y - metricOpInv hΛ (grad x + H (y - x) + s)) →
      ‖s‖ ≤ R ‖y - (x + quadApproxMinimizer grad ψ H x)‖ →
      ‖(y - x) - quadApproxMinimizer grad ψ H x‖ ≤ η₁ * (-quadApproxMinVal grad ψ H x) ^ ν →
      x + p ∈ M := by
  by_contra hnot
  push Not at hnot
  have hfail : ∀ k : ℕ, ∃ (x p y s : E) (H Λ : E →L[ℝ] E) (lMinΛ : ℝ)
      (hH : MonotoneOperator.IsMetricOperator H m M_H)
      (hΛ : MonotoneOperator.IsMetricOperator Λ lMinΛ M₁),
      ‖x - xStar‖ ≤ 1 / ((k : ℝ) + 1) ∧
      |quadApproxMinVal grad ψ H x| ≤ 1 / ((k : ℝ) + 1) ∧
      SatisfiesMultiplicativeInexact grad ψ H x p η ∧
      x + p = weightedProx ψ Λ 1 (y - metricOpInv hΛ (grad x + H (y - x) + s)) ∧
      ‖s‖ ≤ R ‖y - (x + quadApproxMinimizer grad ψ H x)‖ ∧
      ‖(y - x) - quadApproxMinimizer grad ψ H x‖ ≤ η₁ * (-quadApproxMinVal grad ψ H x) ^ ν ∧
      x + p ∉ M := fun k ↦ by
    obtain ⟨x, p, y, s, H, Λ, lMinΛ, hΛ, hH, hx, hQ, hinex, hprox, hs, hy, hnotM⟩ :=
      hnot (1 / ((k : ℝ) + 1)) (by positivity) (1 / ((k : ℝ) + 1)) (by positivity)
    exact ⟨x, p, y, s, H, Λ, lMinΛ, hH, hΛ, hx, hQ, hinex, hprox, hs, hy, hnotM⟩
  choose xs ps ys ss Hs Λs lMins hHs hΛs hx_bd hQ_bd hinex hprox hs_bd hy_bd hnotM using hfail
  have hinex' := fun k ↦ satisfiesMultiplicativeInexact_iff.mp (hinex k)
  have hinv_lim : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hxs_lim : Tendsto xs atTop (𝓝 xStar) :=
    tendsto_iff_norm_sub_tendsto_zero.2 <|
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv_lim
        (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall hx_bd)
  let qNeg : ℕ → ℝ := fun k ↦ -quadApproxMinVal grad ψ (Hs k) (xs k)
  have hqNeg_nonneg : ∀ k, 0 ≤ qNeg k := fun k ↦
    neg_nonneg.2 (quadApproxMinVal_nonpos hψ (hHs k) (hinex' k).1)
  have hqNeg_le_inv : ∀ k, qNeg k ≤ 1 / ((k : ℝ) + 1) := fun k ↦ by
    have hEq : qNeg k = |quadApproxMinVal grad ψ (Hs k) (xs k)| :=
      (abs_of_nonpos (quadApproxMinVal_nonpos hψ (hHs k) (hinex' k).1)).symm
    rw [hEq]
    exact hQ_bd k
  have hqNeg_lim : Tendsto qNeg atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv_lim
      (Eventually.of_forall hqNeg_nonneg) (Eventually.of_forall hqNeg_le_inv)
  have hsqrt_qNeg_lim : Tendsto (fun k ↦ Real.sqrt (qNeg k)) atTop (𝓝 0) := by
    simpa [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hqNeg_lim
  have hinv_rpow_lim : Tendsto (fun k : ℕ ↦ ((1 : ℝ) / ((k : ℝ) + 1)) ^ ν) atTop (𝓝 0) :=
    hinv_lim.rpow_const_nhds_zero hν
  let pStars : ℕ → E := fun k ↦ quadApproxMinimizer grad ψ (Hs k) (xs k)
  have hpStars_bd : ∀ k, ‖pStars k‖ ≤ Real.sqrt (2 / m) * Real.sqrt (qNeg k) := fun k ↦
    norm_quadApproxMinimizer_le_sqrt hψ (hHs k) (hinex' k).1
  have hsqrt_η : Real.sqrt η ≤ 1 := by simpa using Real.sqrt_le_sqrt hη1.le
  have hps_bd : ∀ k, ‖ps k‖ ≤ 2 * Real.sqrt (2 / m) * Real.sqrt (qNeg k) := by
    intro k
    have hdiff := norm_sub_quadApproxMinimizer_le_of_inexact hψ (hHs k) hη0 (hinex k)
    rw [← Real.sqrt_eq_rpow] at hdiff
    have hmul_div : 2 * η / m = (2 / m) * η := by ring
    rw [hmul_div, Real.sqrt_mul (by positivity)] at hdiff
    have hdiff' : ‖ps k - pStars k‖ ≤ Real.sqrt (2 / m) * Real.sqrt (qNeg k) := by
      have h1 : Real.sqrt (2 / m) * Real.sqrt η * Real.sqrt (qNeg k) ≤
          Real.sqrt (2 / m) * 1 * Real.sqrt (qNeg k) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt_η (Real.sqrt_nonneg _))
          (Real.sqrt_nonneg _)
      simpa [mul_one, mul_assoc] using hdiff.trans h1
    have htri : ‖ps k‖ ≤ ‖ps k - pStars k‖ + ‖pStars k‖ := by
      simpa [sub_add_cancel] using norm_add_le (ps k - pStars k) (pStars k)
    linarith [hpStars_bd k]
  have hps_rhs_lim :
      Tendsto (fun k ↦ 2 * Real.sqrt (2 / m) * Real.sqrt (qNeg k)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := 2 * Real.sqrt (2 / m))).mul hsqrt_qNeg_lim
  have hps_norm_lim : Tendsto (fun k ↦ ‖ps k‖) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hps_rhs_lim
      (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall hps_bd)
  have hps_lim : Tendsto ps atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.2 hps_norm_lim
  have hxps_lim : Tendsto (fun k ↦ xs k + ps k) atTop (𝓝 xStar) := by
    simpa using hxs_lim.add hps_lim
  have hy_err_bd : ∀ k, ‖ys k - (xs k + pStars k)‖ ≤ η₁ * ((1 : ℝ) / ((k : ℝ) + 1)) ^ ν := by
    intro k
    have hpow := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (hqNeg_nonneg k) (hqNeg_le_inv k) hν.le) hη₁
    rw [show ys k - (xs k + pStars k) = (ys k - xs k) - pStars k by abel]
    exact (hy_bd k).trans hpow
  have hys_sub_bd : ∀ k,
      ‖ys k - xs k‖ ≤ η₁ * ((1 : ℝ) / ((k : ℝ) + 1)) ^ ν +
        Real.sqrt (2 / m) * Real.sqrt (qNeg k) := fun k ↦ by
    have htri : ‖ys k - xs k‖ ≤ ‖(ys k - xs k) - pStars k‖ + ‖pStars k‖ := by
      simpa [sub_add_cancel] using norm_add_le ((ys k - xs k) - pStars k) (pStars k)
    have h1 := hy_err_bd k
    rw [show ys k - (xs k + pStars k) = (ys k - xs k) - pStars k by abel] at h1
    linarith [hpStars_bd k]
  have hys_rhs_lim :
      Tendsto (fun k : ℕ ↦ η₁ * ((1 : ℝ) / ((k : ℝ) + 1)) ^ ν +
        Real.sqrt (2 / m) * Real.sqrt (qNeg k)) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      ((tendsto_const_nhds (x := η₁)).mul hinv_rpow_lim).add
        ((tendsto_const_nhds (x := Real.sqrt (2 / m))).mul hsqrt_qNeg_lim)
  have hys_sub_lim : Tendsto (fun k ↦ ‖ys k - xs k‖) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hys_rhs_lim
      (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall hys_sub_bd)
  have hy_err_rhs_lim :
      Tendsto (fun k : ℕ ↦ η₁ * ((1 : ℝ) / ((k : ℝ) + 1)) ^ ν) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := η₁)).mul hinv_rpow_lim
  have hy_err_lim : Tendsto (fun k ↦ ‖ys k - (xs k + pStars k)‖) atTop (𝓝[Set.Ici 0] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Eventually.of_forall fun k ↦ norm_nonneg _)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hy_err_rhs_lim
      (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall hy_err_bd)
  have hR_lim : Tendsto (fun k ↦ R ‖ys k - (xs k + pStars k)‖) atTop (𝓝 0) := by
    simpa [Function.comp_def, hR0] using hR_cont.tendsto.comp hy_err_lim
  have hss_norm_lim : Tendsto (fun k ↦ ‖ss k‖) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hR_lim
      (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall hs_bd)
  let gs : ℕ → E := fun k ↦
    grad (xs k + ps k) +
      (Λs k (ys k - (xs k + ps k)) - (grad (xs k) + Hs k (ys k - xs k) + ss k))
  have hgs_mem : ∀ k, gs k ∈ compositeSubdiff grad ψ (xs k + ps k) := fun k ↦ by
    rw [mem_compositeSubdiff_iff]
    have hopt := (eq_weightedProx_iff hψ (hΛs k) zero_lt_one).mp (hprox k)
    have harg : (1 / 1 : ℝ) • Λs k ((ys k - metricOpInv (hΛs k)
          (grad (xs k) + Hs k (ys k - xs k) + ss k)) - (xs k + ps k)) =
        Λs k (ys k - (xs k + ps k)) - (grad (xs k) + Hs k (ys k - xs k) + ss k) := by
      rw [div_one, one_smul,
        show (ys k - metricOpInv (hΛs k) (grad (xs k) + Hs k (ys k - xs k) + ss k)) -
            (xs k + ps k) =
          (ys k - (xs k + ps k)) -
            metricOpInv (hΛs k) (grad (xs k) + Hs k (ys k - xs k) + ss k) by abel,
        map_sub, apply_metricOpInv]
    rw [harg] at hopt
    simpa [gs] using hopt
  rcases isLocallyLSmoothAt_iff.mp hsmooth with ⟨_, U, hU, hderiv, hlip⟩
  have hM_nonneg : 0 ≤ M_H := (hm.trans_le hmM).le
  have hgs_bound : ∀ᶠ k in atTop,
      ‖gs k‖ ≤ (L + M₁) * ‖ps k‖ + (M_H + M₁) * ‖ys k - xs k‖ + ‖ss k‖ := by
    filter_upwards [hxs_lim.eventually hU, hxps_lim.eventually hU] with k hxk hxpk
    have hsplit : gs k =
        (grad (xs k + ps k) - grad (xs k)) +
          Λs k ((ys k - xs k) - ps k) - Hs k (ys k - xs k) - ss k := by
      have harg : ys k - (xs k + ps k) = (ys k - xs k) - ps k := by abel
      simp only [gs, harg]; abel
    have htri1 : ‖gs k‖ ≤
        ‖(grad (xs k + ps k) - grad (xs k)) + Λs k ((ys k - xs k) - ps k) -
          Hs k (ys k - xs k)‖ + ‖ss k‖ := by
      rw [hsplit]; exact norm_sub_le _ _
    have htri2 : ‖(grad (xs k + ps k) - grad (xs k)) + Λs k ((ys k - xs k) - ps k) -
          Hs k (ys k - xs k)‖ ≤
        ‖(grad (xs k + ps k) - grad (xs k)) + Λs k ((ys k - xs k) - ps k)‖ +
          ‖Hs k (ys k - xs k)‖ := norm_sub_le _ _
    have htri3 : ‖(grad (xs k + ps k) - grad (xs k)) + Λs k ((ys k - xs k) - ps k)‖ ≤
        ‖grad (xs k + ps k) - grad (xs k)‖ + ‖Λs k ((ys k - xs k) - ps k)‖ := norm_add_le _ _
    have hgl : ‖grad (xs k + ps k) - grad (xs k)‖ ≤ L * ‖ps k‖ := by
      simpa [add_sub_cancel_left] using hlip (xs k + ps k) hxpk (xs k) hxk
    have hΛbd : ‖Λs k ((ys k - xs k) - ps k)‖ ≤ M₁ * (‖ys k - xs k‖ + ‖ps k‖) :=
      ((Λs k).le_opNorm _).trans <|
        (mul_le_mul_of_nonneg_right (norm_le_of_isMetricOperator (hΛs k) hM₁.le)
          (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hM₁.le)
    have hHbd : ‖Hs k (ys k - xs k)‖ ≤ M_H * ‖ys k - xs k‖ :=
      ((Hs k).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (norm_le_of_isMetricOperator (hHs k) hM_nonneg)
          (norm_nonneg _))
    linarith
  have hgs_rhs_lim :
      Tendsto (fun k ↦ (L + M₁) * ‖ps k‖ + (M_H + M₁) * ‖ys k - xs k‖ + ‖ss k‖)
        atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      (((tendsto_const_nhds (x := L + M₁)).mul hps_norm_lim).add
        ((tendsto_const_nhds (x := M_H + M₁)).mul hys_sub_lim)).add hss_norm_lim
  have hgs_lim : Tendsto gs atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.2 <|
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hgs_rhs_lim
        (Eventually.of_forall fun _ ↦ norm_nonneg _) hgs_bound
  have hmem_ev := eventually_mem_of_exists_tendsto_mem_compositeSubdiff
    (Filter.eventually_of_mem hU hderiv) hsmooth.continuousAt_grad hψ hps hnod hxps_lim
    ⟨gs, Eventually.of_forall hgs_mem, hgs_lim⟩
  obtain ⟨k, hk⟩ := hmem_ev.exists
  exact hnotM k hk

end LocalIdentification

end Papers.arxiv_2012_02522
