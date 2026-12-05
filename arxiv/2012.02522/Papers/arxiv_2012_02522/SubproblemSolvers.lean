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

public import Papers.arxiv_2012_02522.ManifoldIdentification

/-!
# Armijo Summability, Inner Subproblem Solvers, and PG Identification

Armijo summability of `-Q_H*(x)`, subproblem-solver verifications (proximal-gradient step `p̄_τ`,
inner PG, inner APG) matching the hypotheses of `thm_identify2`, and local active-manifold
identification of the proximal-gradient step (`proxGradStep_identifies_manifold`), all proved under
standard Lean axioms.

## Main declarations

- `tendsto_quadApproxMinVal_zero_of_armijo`: Armijo summability and vanishing of `-Q_{H_t}^*(x^t)`.
- `proxGradPoint_satisfies_identify2_hyp`: verification for the proximal-gradient point `p̄_τ`.
- `pg_inner_satisfies_identify2_hyp`: verification for an inner PG step.
- `apg_inner_satisfies_identify2_hyp`: verification for an inner APG step.
- `proxGradStep_identifies_manifold`: active-manifold identification for the proximal-gradient
  step `prox^{\hat L I}_Ψ(x - \hat L⁻¹ ∇f(x))`.

## Source correspondence

Anchored to `vmmanifold-arxiv.tex` (`arXiv:2012.02522v5`):

- Section 3 Armijo summability and subproblem-solver verifications:
  `tendsto_quadApproxMinVal_zero_of_armijo`,
  `proxGradPoint_satisfies_identify2_hyp`, `pg_inner_satisfies_identify2_hyp`,
  `apg_inner_satisfies_identify2_hyp`.
- Section 4.2 PG identification: `proxGradStep_identifies_manifold`.

## Source notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2012_02522

open Filter Set Topology
open scoped InnerProductSpace NNReal

section SupportingResults

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Under Armijo backtracking line search with uniformly bounded positive definite metrics and
multiplicative subproblem accuracy on a lower-bounded composite objective, `-Q_{H_t}^*(x^t)` is
summable and `|Q_{H_t}^*(x^t)| → 0`. -/
theorem tendsto_quadApproxMinVal_zero_of_armijo [CompleteSpace E]
    {f : E → ℝ} {grad : E → E} {ψ : E → EReal}
    {H : ℕ → E →L[ℝ] E} {x p : ℕ → E} {α : ℕ → ℝ} {L m M_H γ β η : ℝ}
    (hΩ : (solutionSet f ψ).Nonempty)
    (hf : TauCeti.HasLipschitzGrad L f grad) (hL : 0 < L)
    (hψ : IsGammaZero ψ)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hβ0 : 0 < β) (hβ1 : β < 1) (hη1 : η < 1)
    (hH : ∀ t, MonotoneOperator.IsMetricOperator (H t) m M_H)
    (hinex : ∀ t, SatisfiesMultiplicativeInexact grad ψ (H t) (x t) (p t) η)
    (hbt : ∀ t, IsBacktrackingStep f ψ grad (H t) γ β (x t) (p t) (α t))
    (hstep : ∀ t, x (t + 1) = x t + α t • p t) :
    Summable (fun t ↦ -quadApproxMinVal grad ψ (H t) (x t)) ∧
      Tendsto (fun t ↦ |quadApproxMinVal grad ψ (H t) (x t)|) atTop (𝓝 0) := by
  have hinex' := fun t ↦ satisfiesMultiplicativeInexact_iff.mp (hinex t)
  let αBar : ℝ := min 1 (β * m / L)
  have hαBar : 0 < αBar := lt_min zero_lt_one (div_pos (mul_pos hβ0 (hH 0).pos_lower) hL)
  let c : ℝ := γ * (1 - η) * αBar
  have hc : 0 < c := mul_pos (mul_pos hγ0 (sub_pos.mpr hη1)) hαBar
  have hQ_nonpos : ∀ t, quadApproxMinVal grad ψ (H t) (x t) ≤ 0 := fun t ↦
    quadApproxMinVal_nonpos hψ (hH t) (hinex' t).1
  have hdesc : ∀ t, c * (-quadApproxMinVal grad ψ (H t) (x t)) ≤
      objGap f ψ (x t) - objGap f ψ (x (t + 1)) := fun t ↦ by
    have hQt_le := (hinex t).quadApproxReal_le
    have hQt_nonpos : quadApproxReal grad ψ (H t) (x t) (p t) ≤ 0 :=
      hQt_le.trans (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hη1.le) (hQ_nonpos t))
    have hα_ge : αBar ≤ α t :=
      isBacktrackingStep_ge hf hL hψ (hH t) hγ1 hβ0 hβ1 (hinex' t).1 (hinex' t).2.1
        hQt_nonpos (hbt t)
    have harm := (hbt t).satisfiesArmijo.compositeObj_le hψ
    rw [← hstep t] at harm
    have h1 : (1 - η) * (-quadApproxMinVal grad ψ (H t) (x t)) ≤
        -quadApproxReal grad ψ (H t) (x t) (p t) := by linarith
    have h2 : γ * αBar * ((1 - η) * (-quadApproxMinVal grad ψ (H t) (x t))) ≤
        γ * α t * (-quadApproxReal grad ψ (H t) (x t) (p t)) :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hα_ge hγ0.le)
        (mul_nonneg (sub_nonneg.mpr hη1.le) (neg_nonneg.mpr (hQ_nonpos t)))).trans
        (mul_le_mul_of_nonneg_left h1 (mul_nonneg hγ0.le (hαBar.le.trans hα_ge)))
    rw [objGap_apply, objGap_apply]
    dsimp only [c]
    linarith
  have hsumm : Summable (fun t ↦ -quadApproxMinVal grad ψ (H t) (x t)) := by
    refine summable_of_sum_range_le (c := objGap f ψ (x 0) / c)
      (fun t ↦ neg_nonneg.mpr (hQ_nonpos t)) fun n ↦ ?_
    rw [le_div_iff₀' hc, Finset.mul_sum]
    calc ∑ t ∈ Finset.range n, c * (-quadApproxMinVal grad ψ (H t) (x t))
        ≤ ∑ t ∈ Finset.range n, (objGap f ψ (x t) - objGap f ψ (x (t + 1))) :=
          Finset.sum_le_sum fun t _ ↦ hdesc t
      _ = objGap f ψ (x 0) - objGap f ψ (x n) :=
          Finset.sum_range_sub' (fun t ↦ objGap f ψ (x t)) n
      _ ≤ objGap f ψ (x 0) := by
          linarith [objGap_nonneg hψ hΩ (hinex' n).1]
  refine ⟨hsumm, ?_⟩
  exact hsumm.tendsto_atTop_zero.congr fun t ↦ (abs_of_nonpos (hQ_nonpos t)).symm

/-- Verification of the preconditioned proximal representation, power-law proximity (`ν = 1/2`),
and multiplicative subproblem accuracy for the proximal-gradient step `p̄_τ` when the subproblem
gradient-mapping norm satisfies `G^τ_H(p; x)² ≤ c₀ (-Q_H*(x))`. -/
theorem proxGradPoint_satisfies_identify2_hyp [FiniteDimensional ℝ E]
    {grad : E → E} {ψ : E → EReal} {H : E →L[ℝ] E} {m M_H c₀ : ℝ} {τ : ℝ≥0} {x p : E}
    (hψ : IsGammaZero ψ) (hH : MonotoneOperator.IsMetricOperator H m M_H)
    (hτ0 : 0 < (τ : ℝ)) (hτM : (τ : ℝ) ≤ 1 / M_H) (hc₀ : 0 ≤ c₀) (hx : ψ x ≠ ⊤)
    (hgm : gradMappingNorm grad ψ H τ x p ^ 2 ≤ c₀ * (-quadApproxMinVal grad ψ H x)) :
    let Λ : E →L[ℝ] E := (1 / (τ : ℝ)) • ContinuousLinearMap.id ℝ E
    let hΛ : MonotoneOperator.IsMetricOperator Λ (1 / (τ : ℝ)) (1 / (τ : ℝ)) :=
      isMetricOperator_smul_id (one_div_pos.mpr hτ0)
    let C : ℝ := (2 * m⁻¹ + (τ : ℝ)) * (1 + M_H * (τ : ℝ)) / (τ : ℝ)
    x + proxGradPoint grad ψ H τ x p =
        weightedProx ψ Λ 1 ((x + p) - metricOpInv hΛ (grad x + H ((x + p) - x) + 0)) ∧
      ‖((x + p) - x) - quadApproxMinimizer grad ψ H x‖ ≤
        (C * Real.sqrt c₀) * (-quadApproxMinVal grad ψ H x) ^ (1 / 2 : ℝ) ∧
      SatisfiesMultiplicativeInexact grad ψ H x (proxGradPoint grad ψ H τ x p)
        (((C - 1 / 2) / (τ : ℝ)) * c₀) := by
  intro Λ hΛ C
  have hMpos : 0 < M_H := by
    by_contra h
    push Not at h
    linarith [one_div_nonpos.mpr h]
  have hm : 0 < m := hH.pos_lower
  refine ⟨?_, ?_, ?_⟩
  · rw [proxGradPoint_def, add_sub_cancel, add_sub_cancel_left, add_zero,
      metricOpInv_smul_id (one_div_pos.mpr hτ0), one_div, inv_inv,
      weightedProx_smul_id_eq_proximalMap hψ (NNReal.coe_pos.mp hτ0)]
  · rw [add_sub_cancel_left]
    have heb := norm_sub_quadApproxMinimizer_le_gradMappingNorm (grad := grad) hψ hH hτ0 hτM x p
    have hG_le : gradMappingNorm grad ψ H τ x p ≤
        Real.sqrt c₀ * (-quadApproxMinVal grad ψ H x) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul hc₀,
        ← Real.sqrt_sq (gradMappingNorm_nonneg grad ψ H τ x p)]
      exact Real.sqrt_le_sqrt hgm
    have hC_nn : 0 ≤ C := by dsimp only [C]; positivity
    calc ‖p - quadApproxMinimizer grad ψ H x‖
        ≤ C * gradMappingNorm grad ψ H τ x p := heb
      _ ≤ C * (Real.sqrt c₀ * (-quadApproxMinVal grad ψ H x) ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hG_le hC_nn
      _ = (C * Real.sqrt c₀) * (-quadApproxMinVal grad ψ H x) ^ (1 / 2 : ℝ) := by ring
  · rw [satisfiesMultiplicativeInexact_iff]
    refine ⟨hx, proxGradPoint_ne_top hψ hτ0 x p, ?_⟩
    have hC_half : 0 ≤ (C - 1 / 2) / (τ : ℝ) := by
      have hgt : (τ : ℝ) < (2 * m⁻¹ + (τ : ℝ)) * (1 + M_H * (τ : ℝ)) := by
        linarith [show 0 < 2 * m⁻¹ * (1 + M_H * (τ : ℝ)) by positivity,
          show 0 < (τ : ℝ) * (M_H * (τ : ℝ)) by positivity]
      have h1 : 1 < C := (one_lt_div hτ0).mpr hgt
      exact div_nonneg (by linarith) hτ0.le
    calc quadApproxReal grad ψ H x (proxGradPoint grad ψ H τ x p) - quadApproxMinVal grad ψ H x
        ≤ ((C - 1 / 2) / (τ : ℝ)) * gradMappingNorm grad ψ H τ x p ^ 2 :=
          quadApproxReal_proxGradPoint_sub_minVal_le hψ hH hτ0 hτM x p
      _ ≤ ((C - 1 / 2) / (τ : ℝ)) * (c₀ * (-quadApproxMinVal grad ψ H x)) :=
          mul_le_mul_of_nonneg_left hgm hC_half
      _ = -(((C - 1 / 2) / (τ : ℝ)) * c₀) * quadApproxMinVal grad ψ H x := by ring

/-- Verification of the preconditioned proximal representation and power-law proximity (`ν = 1/2`,
`η₁ = √(2 η / m)`) for a proximal-gradient inner subproblem step. -/
theorem pg_inner_satisfies_identify2_hyp [FiniteDimensional ℝ E]
    {grad : E → E} {ψ : E → EReal} {H : E →L[ℝ] E} {m M_H lam η : ℝ} {x y p : E}
    (hψ : IsGammaZero ψ) (hH : MonotoneOperator.IsMetricOperator H m M_H)
    (hlam : 0 < lam) (hη0 : 0 ≤ η)
    (hinex_prev : SatisfiesMultiplicativeInexact grad ψ H x (y - x) η)
    (hx_next : x + p = weightedProx ψ (lam • ContinuousLinearMap.id ℝ E) 1
      (y - lam⁻¹ • (grad x + H (y - x)))) :
    let Λ : E →L[ℝ] E := lam • ContinuousLinearMap.id ℝ E
    let hΛ : MonotoneOperator.IsMetricOperator Λ lam lam := isMetricOperator_smul_id hlam
    x + p = weightedProx ψ Λ 1 (y - metricOpInv hΛ (grad x + H (y - x) + 0)) ∧
      ‖(y - x) - quadApproxMinimizer grad ψ H x‖ ≤
        Real.sqrt (2 * η / m) * (-quadApproxMinVal grad ψ H x) ^ (1 / 2 : ℝ) := by
  intro Λ hΛ
  exact ⟨by simpa only [add_zero, metricOpInv_smul_id hlam] using hx_next,
    norm_sub_quadApproxMinimizer_le_of_inexact hψ hH hη0 hinex_prev⟩

/-- Verification of the power-law proximity bound (`ν = 1/2`, `η₁ = 3 √(2 η / m)`) for an
accelerated proximal-gradient (`APG`) extrapolated point
`y = xPrev1 + ((√κ - 1) / (√κ + 1)) • (xPrev1 - xPrev2)`. -/
theorem apg_inner_satisfies_identify2_hyp [CompleteSpace E]
    {grad : E → E} {ψ : E → EReal} {H : E →L[ℝ] E} {m M_H κ η : ℝ}
    {x xPrev1 xPrev2 y : E}
    (hψ : IsGammaZero ψ) (hH : MonotoneOperator.IsMetricOperator H m M_H)
    (hκ : 1 ≤ κ) (hη0 : 0 ≤ η)
    (hprev1 : SatisfiesMultiplicativeInexact grad ψ H x (xPrev1 - x) η)
    (hprev2 : SatisfiesMultiplicativeInexact grad ψ H x (xPrev2 - x) η)
    (hy : y = xPrev1 + ((Real.sqrt κ - 1) / (Real.sqrt κ + 1)) • (xPrev1 - xPrev2)) :
    ‖(y - x) - quadApproxMinimizer grad ψ H x‖ ≤
      3 * Real.sqrt (2 * η / m) * (-quadApproxMinVal grad ψ H x) ^ (1 / 2 : ℝ) := by
  set pStar := quadApproxMinimizer grad ψ H x
  set β : ℝ := (Real.sqrt κ - 1) / (Real.sqrt κ + 1)
  have hsqrt_ge : 1 ≤ Real.sqrt κ := by simpa using Real.sqrt_le_sqrt hκ
  have hden_pos : 0 < Real.sqrt κ + 1 := by linarith
  have hβ0 : 0 ≤ β := div_nonneg (by linarith) hden_pos.le
  have hβ1 : β ≤ 1 := (div_le_one hden_pos).mpr (by linarith)
  have hb1 := norm_sub_quadApproxMinimizer_le_of_inexact hψ hH hη0 hprev1
  have hb2 := norm_sub_quadApproxMinimizer_le_of_inexact hψ hH hη0 hprev2
  have hsplit : (y - x) - pStar =
      β • (((xPrev1 - x) - pStar) - ((xPrev2 - x) - pStar)) + ((xPrev1 - x) - pStar) := by
    rw [hy]
    have hdiff_eq : xPrev1 - xPrev2 = ((xPrev1 - x) - pStar) - ((xPrev2 - x) - pStar) := by abel
    rw [hdiff_eq]
    abel
  have htri1 : ‖(y - x) - pStar‖ ≤
      β * ‖((xPrev1 - x) - pStar) - ((xPrev2 - x) - pStar)‖ + ‖(xPrev1 - x) - pStar‖ := by
    rw [hsplit]
    simpa only [norm_smul, Real.norm_of_nonneg hβ0] using
      norm_add_le (β • (((xPrev1 - x) - pStar) - ((xPrev2 - x) - pStar))) ((xPrev1 - x) - pStar)
  have htri2 : ‖((xPrev1 - x) - pStar) - ((xPrev2 - x) - pStar)‖ ≤
      ‖(xPrev1 - x) - pStar‖ + ‖(xPrev2 - x) - pStar‖ := norm_sub_le _ _
  have hmul : β * ‖((xPrev1 - x) - pStar) - ((xPrev2 - x) - pStar)‖ ≤
      ‖(xPrev1 - x) - pStar‖ + ‖(xPrev2 - x) - pStar‖ :=
    (mul_le_mul_of_nonneg_right hβ1 (norm_nonneg _)).trans (by simpa using htri2)
  linarith

/-- Local active-manifold identification of the proximal-gradient step
`prox^{\hat L I}_Ψ(x - \hat L⁻¹ ∇f(x))` near a nondegenerate partly smooth point `xStar`. -/
theorem proxGradStep_identifies_manifold [FiniteDimensional ℝ E]
    {f : E → ℝ} {grad : E → E} {ψ : E → EReal} {M : Set E} {L LHat : ℝ} {xStar : E}
    (hψ : IsGammaZero ψ)
    (hps : VariationalAnalysis.IsEmbeddedPartlySmoothAt ψ M xStar)
    (hnod : SatisfiesNondegeneracy grad ψ xStar)
    (hsmooth : IsLocallyLSmoothAt L f grad xStar)
    (hLHat : 0 < LHat) :
    ∃ ε > 0, ∀ x : E, ‖x - xStar‖ ≤ ε →
      weightedProx ψ (LHat • ContinuousLinearMap.id ℝ E) 1 (x - LHat⁻¹ • grad x) ∈ M := by
  obtain ⟨ε₀, hε₀, δ, hδ, hident⟩ := thm_identify1 hψ hps hnod hsmooth hLHat le_rfl
  refine ⟨δ, hδ, fun x hx ↦ ?_⟩
  let H : E →L[ℝ] E := LHat • ContinuousLinearMap.id ℝ E
  have hH : MonotoneOperator.IsMetricOperator H LHat LHat := isMetricOperator_smul_id hLHat
  let pStar : E := quadApproxMinimizer grad ψ H x
  have hpg_eq : x + pStar = weightedProx ψ H 1 (x - LHat⁻¹ • grad x) := by
    rw [eq_weightedProx_iff hψ hH zero_lt_one]
    have hvec : (1 / 1 : ℝ) • H ((x - LHat⁻¹ • grad x) - (x + pStar)) = -(grad x + H pStar) := by
      simp only [H, div_one, one_smul, smul_apply, ContinuousLinearMap.id_apply]
      rw [show (x - LHat⁻¹ • grad x) - (x + pStar) = -(LHat⁻¹ • grad x + pStar) by abel,
        smul_neg, smul_add, smul_inv_smul₀ hLHat.ne']
    rw [hvec]
    exact quadApproxMinimizer_spec (grad := grad) hψ hH x
  have hr : (0 : E) ∈ quadApproxSubdiff grad ψ H x pStar := by
    rw [mem_quadApproxSubdiff_iff hψ hH,
      show (0 : E) - grad x - H pStar = -(grad x + H pStar) by abel]
    exact quadApproxMinimizer_spec (grad := grad) hψ hH x
  rw [← hpg_eq]
  exact hident x pStar 0 H hH hx hr (by simpa using hε₀.le)

end SupportingResults

end Papers.arxiv_2012_02522
