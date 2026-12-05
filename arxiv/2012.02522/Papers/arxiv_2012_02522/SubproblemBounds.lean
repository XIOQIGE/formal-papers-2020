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

public import Papers.arxiv_2012_02522.SubproblemMinimization

import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Quadratic Subproblem Bounds and Error Estimates

Quantitative estimates for quadratic subproblems `Q_H(p; x)`: symmetric operator spectral bounds,
weighted proximal bridges, strong convexity quadratic growth, the subdifferential PL inequality,
and proximal-gradient error bounds, proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2012_02522

open Filter Set Topology
open scoped InnerProductSpace NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {f : E → ℝ} {grad : E → E} {ψ : E → EReal} {H : E →L[ℝ] E} {L m M : ℝ}

/-- Quadratic expansion of `p ↦ ⟪g, p⟫ + (1/2) ⟪p, H p⟫` around `p`. -/
private lemma quadSmooth_sub (hH : MonotoneOperator.IsMetricOperator H m M) (g p d : E) :
    (⟪g, p + d⟫_ℝ + (1 / 2 : ℝ) * ⟪p + d, H (p + d)⟫_ℝ) -
      (⟪g, p⟫_ℝ + (1 / 2 : ℝ) * ⟪p, H p⟫_ℝ) =
    ⟪g + H p, d⟫_ℝ + (1 / 2 : ℝ) * ⟪d, H d⟫_ℝ := by
  rw [inner_add_right, map_add, inner_add_left, inner_add_right, inner_add_right,
    inner_add_left, hH.inner_symm p d, hH.inner_comm d p]; ring

/-- `x ≠ 0` forces `m ≤ M` and `0 < M` for `m I ⪯ H ⪯ M I`. -/
private lemma bounds_of_ne_zero (hH : MonotoneOperator.IsMetricOperator H m M) {x : E}
    (hx : x ≠ 0) : m ≤ M ∧ 0 < M :=
  have hle := le_of_mul_le_mul_right ((hH.lower_le x).trans (hH.le_upper x))
    (sq_pos_of_pos (norm_pos_iff.mpr hx))
  ⟨hle, hH.pos_lower.trans_le hle⟩

/-- `0 < τ ≤ 1 / M` forces `0 < M` and `M ≤ 1 / τ`. -/
private lemma pos_upper_and_le_inv {τ : ℝ} (hτ0 : 0 < τ) (hτM : τ ≤ 1 / M) :
    0 < M ∧ M ≤ 1 / τ := by
  have hM : 0 < M := by by_contra h; push Not at h; linarith [one_div_nonpos.mpr h]
  have hmul : τ * M ≤ 1 := (le_div_iff₀ hM).mp (by simpa [one_div] using hτM)
  exact ⟨hM, (le_div_iff₀ hτ0).mpr (by linarith)⟩

/-- Optimality subdifferential inclusion for `TauCeti.proximalMap ψ τ z`. -/
private lemma proximalMap_subdiff_mem [CompleteSpace E] (hψ : IsGammaZero ψ) {τ : ℝ≥0}
    (hτ : 0 < τ) (z : E) : (τ : ℝ)⁻¹ • (z - TauCeti.proximalMap ψ τ z) ∈
      TauCeti.subdifferential (innerₗ E) ψ (TauCeti.proximalMap ψ τ z) :=
  (TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hψ.isProper
    hψ.convex_epigraph hτ).mp (TauCeti.proximalMap_mem_moreauYosidaResolvent hψ.isProper
    hψ.convex_epigraph hψ.lowerSemicontinuous hτ z)

/-! ### 1. Symmetric operator norm, spectral bounds, and proximal bridge -/

/-- Pointwise operator bound `‖H x‖ ≤ M * ‖x‖` for `m I ⪯ H ⪯ M I`. -/
theorem norm_apply_le_of_isMetricOperator (hH : MonotoneOperator.IsMetricOperator H m M) (x : E) :
    ‖H x‖ ≤ M * ‖x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  · calc ‖H x‖ ≤ Real.sqrt M * MonotoneOperator.metricNorm H x :=
            MonotoneOperator.norm_apply_le_sqrt_upper_mul_metricNorm hH x
      _ ≤ Real.sqrt M * (Real.sqrt M * ‖x‖) := mul_le_mul_of_nonneg_left
            (MonotoneOperator.metricNorm_le_sqrt_upper_mul_norm hH x) (Real.sqrt_nonneg M)
      _ = M * ‖x‖ := by rw [← mul_assoc, Real.mul_self_sqrt (bounds_of_ne_zero hH hx).2.le]

/-- On a nontrivial inner product space, metric-operator spectral bounds satisfy `m ≤ M`. -/
theorem le_of_isMetricOperator [Nontrivial E] (hH : MonotoneOperator.IsMetricOperator H m M) :
    m ≤ M := let ⟨_, hv⟩ := exists_ne (0 : E); (bounds_of_ne_zero hH hv).1

/-- Operator norm bound `‖H‖ ≤ M` for a metric operator with `0 ≤ M`. -/
theorem norm_le_of_isMetricOperator (hH : MonotoneOperator.IsMetricOperator H m M) (hM : 0 ≤ M) :
    ‖H‖ ≤ M := ContinuousLinearMap.opNorm_le_bound H hM (norm_apply_le_of_isMetricOperator hH)

/-- Lower norm bound `m * ‖x‖ ≤ ‖H x‖` for `m I ⪯ H ⪯ M I`. -/
theorem lower_mul_norm_le_norm_apply (hH : MonotoneOperator.IsMetricOperator H m M) (x : E) :
    m * ‖x‖ ≤ ‖H x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  · exact le_of_mul_le_mul_right (by nlinarith [hH.lower_le x, real_inner_le_norm x (H x)])
      (norm_pos_iff.mpr hx)

/-- Co-coercivity bound `‖H x‖ ^ 2 ≤ M * ⟪x, H x⟫_ℝ` for `m I ⪯ H ⪯ M I`. -/
theorem norm_apply_sq_le_upper_mul_inner (hH : MonotoneOperator.IsMetricOperator H m M) (x : E) :
    ‖H x‖ ^ 2 ≤ M * ⟪x, H x⟫_ℝ := by
  by_cases hx : x = 0
  · simp [hx]
  · have hle := MonotoneOperator.norm_apply_le_sqrt_upper_mul_metricNorm hH x
    have hsq : ‖H x‖ ^ 2 ≤ (Real.sqrt M * MonotoneOperator.metricNorm H x) ^ 2 := by
      nlinarith [norm_nonneg (H x),
        mul_nonneg (Real.sqrt_nonneg M) (MonotoneOperator.metricNorm_nonneg H x)]
    rwa [mul_pow, Real.sq_sqrt (bounds_of_ne_zero hH hx).2.le,
      MonotoneOperator.metricNorm_sq hH] at hsq

/-- Replacing the upper spectral bound of a metric operator by `‖H‖`. -/
theorem isMetricOperator_opNorm (hH : MonotoneOperator.IsMetricOperator H m M) :
    MonotoneOperator.IsMetricOperator H m ‖H‖ :=
  ⟨hH.isSymmetric, hH.pos_lower, hH.lower_le, fun x ↦ by
    have := mul_le_mul_of_nonneg_left (H.le_opNorm x) (norm_nonneg x)
    linarith [real_inner_le_norm x (H x), show ‖x‖ * (‖H‖ * ‖x‖) = ‖H‖ * ‖x‖ ^ 2 by ring]⟩

/-- Positive scalar scaling preserves `MonotoneOperator.IsMetricOperator`. -/
theorem isMetricOperator_smul (hH : MonotoneOperator.IsMetricOperator H m M) {c : ℝ} (hc : 0 < c) :
    MonotoneOperator.IsMetricOperator (c • H) (c * m) (c * M) :=
  ⟨fun x y ↦ by simp only [ContinuousLinearMap.coe_coe, smul_apply, real_inner_smul_left,
      real_inner_smul_right, hH.inner_symm],
    mul_pos hc hH.pos_lower,
    fun x ↦ by rw [smul_apply, real_inner_smul_right, mul_assoc]
               exact mul_le_mul_of_nonneg_left (hH.lower_le x) hc.le,
    fun x ↦ by rw [smul_apply, real_inner_smul_right, mul_assoc]
               exact mul_le_mul_of_nonneg_left (hH.le_upper x) hc.le⟩

/-- Any positive multiple of the identity is a metric operator with bounds `(c, c)`. -/
theorem isMetricOperator_smul_id {c : ℝ} (hc : 0 < c) :
    MonotoneOperator.IsMetricOperator (c • ContinuousLinearMap.id ℝ E) c c := by
  simpa using isMetricOperator_smul (E := E) MonotoneOperator.isMetricOperator_id hc

/-- Adding `c • I` (`c > 0`) to a symmetric PSD operator yields bounds `(c, ‖H‖ + c)`. -/
theorem isMetricOperator_add_smul_id (hsym : H.toLinearMap.IsSymmetric)
    (hpsd : ∀ x : E, 0 ≤ ⟪x, H x⟫_ℝ) {c : ℝ} (hc : 0 < c) :
    MonotoneOperator.IsMetricOperator (H + c • ContinuousLinearMap.id ℝ E) c (‖H‖ + c) :=
  ⟨fun x y ↦ by
      simp only [ContinuousLinearMap.coe_coe, add_apply, smul_apply, ContinuousLinearMap.id_apply,
        inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
      exact congrArg (· + c * ⟪x, y⟫_ℝ) (hsym x y),
    hc,
    fun x ↦ by simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, inner_add_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq]; linarith [hpsd x],
    fun x ↦ by
      simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, inner_add_right,
        real_inner_smul_right, real_inner_self_eq_norm_sq]
      have := mul_le_mul_of_nonneg_left (H.le_opNorm x) (norm_nonneg x)
      linarith [real_inner_le_norm x (H x), show ‖x‖ * (‖H‖ * ‖x‖) = ‖H‖ * ‖x‖ ^ 2 by ring]⟩

/-- With identity metric `Λ = I`, `weightedProx ψ I τ z = TauCeti.proximalMap ψ τ z`. -/
theorem weightedProx_id_eq_proximalMap [CompleteSpace E] (hψ : IsGammaZero ψ) {τ : ℝ≥0}
    (hτ : 0 < τ) (z : E) :
    weightedProx ψ (ContinuousLinearMap.id ℝ E) (τ : ℝ) z = TauCeti.proximalMap ψ τ z := by
  symm; rw [eq_weightedProx_iff hψ MonotoneOperator.isMetricOperator_id (NNReal.coe_pos.mpr hτ)]
  simpa [one_div] using proximalMap_subdiff_mem hψ hτ z

/-- With metric `Λ = (1 / τ) • I` and unit step, `weightedProx` agrees with `proximalMap`. -/
theorem weightedProx_smul_id_eq_proximalMap [CompleteSpace E] (hψ : IsGammaZero ψ) {τ : ℝ≥0}
    (hτ : 0 < τ) (z : E) : weightedProx ψ ((1 / (τ : ℝ)) • ContinuousLinearMap.id ℝ E) 1 z =
      TauCeti.proximalMap ψ τ z := by
  symm; rw [eq_weightedProx_iff hψ
    (isMetricOperator_smul_id (one_div_pos.mpr (NNReal.coe_pos.mpr hτ))) zero_lt_one]
  simpa [one_div] using proximalMap_subdiff_mem hψ hτ z

/-- Solving `min_p Q_{c I}(p; x)` gives `prox_{c⁻¹ Ψ}(x - c⁻¹ ∇f(x))` (Eq. (23)). -/
theorem add_quadApproxMinimizer_smul_id_eq_proximalMap [CompleteSpace E] (hψ : IsGammaZero ψ)
    {c : ℝ} (hc : 0 < c) (x : E) :
    x + quadApproxMinimizer grad ψ (c • ContinuousLinearMap.id ℝ E) x =
      TauCeti.proximalMap ψ ⟨c⁻¹, inv_nonneg.mpr hc.le⟩ (x - c⁻¹ • grad x) := by
  set τ : ℝ≥0 := ⟨c⁻¹, inv_nonneg.mpr hc.le⟩; have hτ : 0 < τ := NNReal.coe_pos.mp (inv_pos.mpr hc)
  rw [← weightedProx_smul_id_eq_proximalMap hψ hτ,
    ← show c = 1 / (τ : ℝ) by rw [one_div]; exact (inv_inv c).symm,
    eq_weightedProx_iff hψ (isMetricOperator_smul_id hc) zero_lt_one]
  set pStar := quadApproxMinimizer grad ψ (c • ContinuousLinearMap.id ℝ E) x
  have hvec : (1 / 1 : ℝ) • (c • ContinuousLinearMap.id ℝ E) ((x - c⁻¹ • grad x) - (x + pStar)) =
      -(grad x + (c • ContinuousLinearMap.id ℝ E) pStar) := by
    simp only [div_one, one_smul, smul_apply, ContinuousLinearMap.id_apply]
    rw [show (x - c⁻¹ • grad x) - (x + pStar) = -(c⁻¹ • grad x + pStar) by abel,
      smul_neg, smul_add, smul_inv_smul₀ hc.ne']
  rw [hvec]; exact quadApproxMinimizer_spec (grad := grad) hψ (isMetricOperator_smul_id hc) x

/-! ### 2. Strong convexity of `Q_H` (`eq:qg`) -/

/-- Metric quadratic growth of `Q_H(·; x)` around its exact minimizer `p*`. -/
theorem quadApproxReal_sub_minVal_ge_half_inner [CompleteSpace E] (hψ : IsGammaZero ψ)
    (hH : MonotoneOperator.IsMetricOperator H m M) {x p : E} (hp : ψ (x + p) ≠ ⊤) :
    (1 / 2 : ℝ) * ⟪p - quadApproxMinimizer grad ψ H x,
        H (p - quadApproxMinimizer grad ψ H x)⟫_ℝ ≤
      quadApproxReal grad ψ H x p - quadApproxMinVal grad ψ H x := by
  set pStar := quadApproxMinimizer grad ψ H x
  have hsub := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ E)
    (quadApproxMinimizer_spec (grad := grad) hψ hH x) hp
  simp only [innerₗ_apply_apply] at hsub
  rw [show x + p - (x + pStar) = p - pStar by abel, inner_neg_right, real_inner_comm] at hsub
  have hquad := quadSmooth_sub hH (grad x) pStar (p - pStar); rw [add_sub_cancel] at hquad
  rw [quadApproxMinVal_def, quadApproxReal_def, quadApproxReal_def]; linarith

/-- Strong convexity quadratic growth (`eq:qg`): `(m / 2) * ‖p - p*‖ ^ 2 ≤ Q_H(p; x) - Q_H*(x)`. -/
theorem quadApproxReal_sub_minVal_ge_half_mul_norm_sq [CompleteSpace E] (hψ : IsGammaZero ψ)
    (hH : MonotoneOperator.IsMetricOperator H m M) {x p : E} (hp : ψ (x + p) ≠ ⊤) :
    (m / 2) * ‖p - quadApproxMinimizer grad ψ H x‖ ^ 2 ≤
      quadApproxReal grad ψ H x p - quadApproxMinVal grad ψ H x := by
  linarith [quadApproxReal_sub_minVal_ge_half_inner (grad := grad) hψ hH hp,
    hH.lower_le (p - quadApproxMinimizer grad ψ H x)]

/-- Distance to `p*` bounded by `√(2 / m) * √(Q_H(p; x) - Q_H*(x))`. -/
theorem norm_sub_quadApproxMinimizer_le [CompleteSpace E] (hψ : IsGammaZero ψ)
    (hH : MonotoneOperator.IsMetricOperator H m M) {x p : E} (hp : ψ (x + p) ≠ ⊤) :
    ‖p - quadApproxMinimizer grad ψ H x‖ ≤ Real.sqrt (2 / m) *
        Real.sqrt (quadApproxReal grad ψ H x p - quadApproxMinVal grad ψ H x) := by
  have hm := hH.pos_lower
  have hmul := mul_le_mul_of_nonneg_left
    (quadApproxReal_sub_minVal_ge_half_mul_norm_sq (grad := grad) hψ hH hp)
    (by positivity : (0 : ℝ) ≤ 2 / m)
  rw [← mul_assoc, show 2 / m * (m / 2) = 1 by field_simp [hm.ne'], one_mul] at hmul
  rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_sq (norm_nonneg _)]
  exact Real.sqrt_le_sqrt hmul

/-- Bound on `‖p*‖` from `-Q_H*(x)` via `norm_sub_quadApproxMinimizer_le` at `p = 0`. -/
theorem norm_quadApproxMinimizer_le_sqrt [CompleteSpace E] (hψ : IsGammaZero ψ)
    (hH : MonotoneOperator.IsMetricOperator H m M) {x : E} (hx : ψ x ≠ ⊤) :
    ‖quadApproxMinimizer grad ψ H x‖ ≤
      Real.sqrt (2 / m) * Real.sqrt (-quadApproxMinVal grad ψ H x) := by
  simpa [quadApproxReal_zero] using
    norm_sub_quadApproxMinimizer_le (grad := grad) hψ hH (p := 0) (by simpa using hx)

/-! ### 3. Subdifferential PL inequality (Eq. (12) left) and step bound (`eq:pbound`) -/

/-- Subdifferential PL inequality (Eq. (12) left / `eq:PG`). -/
theorem two_mul_quadApproxReal_sub_minVal_le_norm_sq [CompleteSpace E] (hψ : IsGammaZero ψ)
    (hH : MonotoneOperator.IsMetricOperator H m M) {x p r : E}
    (hr : r ∈ quadApproxSubdiff grad ψ H x p) :
    2 * m * (quadApproxReal grad ψ H x p - quadApproxMinVal grad ψ H x) ≤ ‖r‖ ^ 2 := by
  set pStar := quadApproxMinimizer grad ψ H x; have hm := hH.pos_lower
  have hsub := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ E)
    ((mem_quadApproxSubdiff_iff hψ hH).mp hr) (quadApproxMinimizer_ne_top (grad := grad) hψ hH x)
  simp only [innerₗ_apply_apply] at hsub; rw [show x + pStar - (x + p) = pStar - p by abel] at hsub
  have hquad := quadSmooth_sub hH (grad x) p (pStar - p); rw [add_sub_cancel] at hquad
  have hinner : ⟪pStar - p, r - grad x - H p⟫_ℝ =
      ⟪pStar - p, r⟫_ℝ - ⟪grad x + H p, pStar - p⟫_ℝ := by
    rw [inner_sub_right, inner_sub_right, inner_add_left, real_inner_comm (grad x),
      real_inner_comm (H p)]; ring
  have hcs : -⟪pStar - p, r⟫_ℝ ≤ ‖pStar - p‖ * ‖r‖ := by
    rw [← inner_neg_left, ← norm_neg (pStar - p)]; exact real_inner_le_norm _ _
  have hgap : quadApproxReal grad ψ H x p - quadApproxMinVal grad ψ H x ≤
      ‖pStar - p‖ * ‖r‖ - (m / 2) * ‖pStar - p‖ ^ 2 := by
    rw [quadApproxMinVal_def, quadApproxReal_def, quadApproxReal_def]
    linarith [hH.lower_le (pStar - p)]
  have := mul_le_mul_of_nonneg_left hgap (by positivity : (0 : ℝ) ≤ 2 * m)
  nlinarith [sq_nonneg (m * ‖pStar - p‖ - ‖r‖)]

/-- Subgradient error bound `‖p - p*‖ ≤ ‖r‖ / m` for `r ∈ ∂Q_H(p; x)`. -/
theorem norm_sub_quadApproxMinimizer_le_div_of_mem_quadApproxSubdiff [CompleteSpace E]
    (hψ : IsGammaZero ψ) (hH : MonotoneOperator.IsMetricOperator H m M) {x p r : E}
    (hr : r ∈ quadApproxSubdiff grad ψ H x p) :
    ‖p - quadApproxMinimizer grad ψ H x‖ ≤ ‖r‖ / m := by
  set pStar := quadApproxMinimizer grad ψ H x
  have hmono := hψ.isMaximalMonotone_subdifferential.isSetMonotone
    ((mem_quadApproxSubdiff_iff hψ hH).mp hr) (quadApproxMinimizer_spec (grad := grad) hψ hH x)
  rw [show (x + p) - (x + pStar) = p - pStar by abel,
    show (r - grad x - H p) - -(grad x + H pStar) = r - H (p - pStar) by rw [map_sub]; abel,
    inner_sub_right] at hmono
  have hprod : m * ‖p - pStar‖ ^ 2 ≤ ‖p - pStar‖ * ‖r‖ := by
    linarith [hH.lower_le (p - pStar), real_inner_le_norm (p - pStar) r]
  rw [le_div_iff₀ hH.pos_lower]
  by_cases hd : p - pStar = 0
  · simp [hd, norm_nonneg]
  · nlinarith [norm_pos_iff.mpr hd]

/-- Step norm bound (`eq:pbound`): `‖p‖ ≤ m⁻¹ * ‖r‖ + ‖p*‖` for `r ∈ ∂Q_H(p; x)`. -/
theorem norm_le_inv_mul_norm_add_minimizer [CompleteSpace E] (hψ : IsGammaZero ψ)
    (hH : MonotoneOperator.IsMetricOperator H m M) {x p r : E}
    (hr : r ∈ quadApproxSubdiff grad ψ H x p) :
    ‖p‖ ≤ m⁻¹ * ‖r‖ + ‖quadApproxMinimizer grad ψ H x‖ := by
  set pStar := quadApproxMinimizer grad ψ H x
  have htri : ‖p‖ ≤ ‖p - pStar‖ + ‖pStar‖ := by
    simpa [sub_add_cancel] using norm_add_le (p - pStar) pStar
  have hdiv := norm_sub_quadApproxMinimizer_le_div_of_mem_quadApproxSubdiff hψ hH hr
  rw [div_eq_inv_mul] at hdiv; linarith

/-! ### 4. Proximal-gradient descent and error bounds for `Q_H` (Eqs. (12) & (13)) -/

/-- The proximal-gradient iterate `x + p̄_τ` always lies in `dom(Ψ)`. -/
theorem proxGradPoint_ne_top [CompleteSpace E] (hψ : IsGammaZero ψ) {τ : ℝ≥0}
    (hτ0 : 0 < (τ : ℝ)) (x p : E) : ψ (x + proxGradPoint grad ψ H τ x p) ≠ ⊤ := by
  rw [proxGradPoint_def, add_sub_cancel]
  exact TauCeti.apply_proximalMap_ne_top hψ.isProper hψ.convex_epigraph hψ.lowerSemicontinuous
    (NNReal.coe_pos.mp hτ0) _

/-- First-order optimality inclusion for `p̄_τ = proxGradPoint grad ψ H τ x p`. -/
theorem proxGradPoint_subdiff_mem [CompleteSpace E] (hψ : IsGammaZero ψ) {τ : ℝ≥0}
    (hτ0 : 0 < (τ : ℝ)) (x p : E) :
    (τ : ℝ)⁻¹ • (p - proxGradPoint grad ψ H τ x p) - (grad x + H p) ∈
      TauCeti.subdifferential (innerₗ E) ψ (x + proxGradPoint grad ψ H τ x p) := by
  have hmem := proximalMap_subdiff_mem hψ (NNReal.coe_pos.mp hτ0)
    ((x + p) - (τ : ℝ) • (grad x + H p))
  have hxbar : x + proxGradPoint grad ψ H τ x p =
      TauCeti.proximalMap ψ τ ((x + p) - (τ : ℝ) • (grad x + H p)) := by
    rw [proxGradPoint_def, add_sub_cancel]
  rw [hxbar]
  rwa [show (τ : ℝ)⁻¹ • ((x + p) - (τ : ℝ) • (grad x + H p) -
        TauCeti.proximalMap ψ τ ((x + p) - (τ : ℝ) • (grad x + H p))) =
      (τ : ℝ)⁻¹ • (p - proxGradPoint grad ψ H τ x p) - (grad x + H p) by
    rw [← hxbar, show (x + p) - (τ : ℝ) • (grad x + H p) - (x + proxGradPoint grad ψ H τ x p) =
      (p - proxGradPoint grad ψ H τ x p) - (τ : ℝ) • (grad x + H p) by abel,
      smul_sub, inv_smul_smul₀ hτ0.ne']] at hmem

/-- Sufficient decrease of one proximal-gradient step on `Q_H(·; x)` for `0 < τ ≤ 1 / M`. -/
theorem quadApproxReal_proxGradPoint_sub_le [CompleteSpace E] (hψ : IsGammaZero ψ)
    (hH : MonotoneOperator.IsMetricOperator H m M) {τ : ℝ≥0} (hτ0 : 0 < (τ : ℝ))
    (hτM : (τ : ℝ) ≤ 1 / M) {x p : E} (hxp : ψ (x + p) ≠ ⊤) :
    (1 / (2 * (τ : ℝ))) * gradMappingNorm grad ψ H τ x p ^ 2 ≤
      quadApproxReal grad ψ H x p - quadApproxReal grad ψ H x (proxGradPoint grad ψ H τ x p) := by
  set pBar := proxGradPoint grad ψ H τ x p; obtain ⟨_, hMinv⟩ := pos_upper_and_le_inv hτ0 hτM
  have hsub := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ E)
    (proxGradPoint_subdiff_mem (grad := grad) (H := H) hψ hτ0 x p) hxp
  simp only [innerₗ_apply_apply] at hsub
  rw [show (x + p) - (x + pBar) = p - pBar by abel, inner_sub_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq] at hsub
  have hquad := quadSmooth_sub hH (grad x) p (pBar - p); rw [add_sub_cancel] at hquad
  have hHupp : ⟪pBar - p, H (pBar - p)⟫_ℝ ≤ (1 / (τ : ℝ)) * ‖p - pBar‖ ^ 2 :=
    (hH.le_upper (pBar - p)).trans <| by
      rw [norm_sub_rev]; exact mul_le_mul_of_nonneg_right hMinv (sq_nonneg _)
  have hcomm : ⟪grad x + H p, pBar - p⟫_ℝ = -⟪p - pBar, grad x + H p⟫_ℝ := by
    rw [real_inner_comm, show pBar - p = -(p - pBar) by abel, inner_neg_left]
  have halg : (1 / (2 * (τ : ℝ))) * ‖p - pBar‖ ^ 2 =
      (τ : ℝ)⁻¹ * ‖p - pBar‖ ^ 2 - (1 / 2 : ℝ) * ((1 / (τ : ℝ)) * ‖p - pBar‖ ^ 2) := by
    field_simp [hτ0.ne']; ring
  rw [gradMappingNorm_def, quadApproxReal_def, quadApproxReal_def]; linarith

/-- Subproblem gap lower bound `(1 / (2 τ)) * G^τ_H(p; x)^2 ≤ Q_H(p; x) - Q_H*(x)`. -/
theorem half_div_tau_mul_gradMappingNorm_sq_le [CompleteSpace E] (hψ : IsGammaZero ψ)
    (hH : MonotoneOperator.IsMetricOperator H m M) {τ : ℝ≥0} (hτ0 : 0 < (τ : ℝ))
    (hτM : (τ : ℝ) ≤ 1 / M) {x p : E} (hxp : ψ (x + p) ≠ ⊤) :
    (1 / (2 * (τ : ℝ))) * gradMappingNorm grad ψ H τ x p ^ 2 ≤
      quadApproxReal grad ψ H x p - quadApproxMinVal grad ψ H x := by
  linarith [quadApproxReal_proxGradPoint_sub_le (grad := grad) hψ hH hτ0 hτM hxp,
    quadApproxMinVal_le (grad := grad) hψ hH
      (proxGradPoint_ne_top (grad := grad) (H := H) hψ hτ0 x p)]

/-- Sharp upper-curvature bound `(M / 2) * G^τ_H(p; x)^2 ≤ Q_H(p; x) - Q_H*(x)`. -/
theorem half_mul_upper_mul_gradMappingNorm_sq_le [CompleteSpace E] (hψ : IsGammaZero ψ)
    (hH : MonotoneOperator.IsMetricOperator H m M) {τ : ℝ≥0} (hτ0 : 0 < (τ : ℝ))
    (hτM : (τ : ℝ) ≤ 1 / M) {x p : E} (hxp : ψ (x + p) ≠ ⊤) :
    (M / 2) * gradMappingNorm grad ψ H τ x p ^ 2 ≤
      quadApproxReal grad ψ H x p - quadApproxMinVal grad ψ H x := by
  obtain ⟨_, hMinv⟩ := pos_upper_and_le_inv hτ0 hτM
  have hcoeff : M / 2 ≤ 1 / (2 * (τ : ℝ)) := by
    linarith [show 1 / (2 * (τ : ℝ)) = (1 / (τ : ℝ)) / 2 by ring]
  exact (mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)).trans
    (half_div_tau_mul_gradMappingNorm_sq_le (grad := grad) hψ hH hτ0 hτM hxp)

/-- Repaired Eq. (12) right bound (all `M > 0`): `m M G^2 ≤ 2 m (Q_H(p; x) - Q_H*(x))`. -/
theorem mul_gradMappingNorm_sq_le_two_mul [CompleteSpace E] (hψ : IsGammaZero ψ)
    (hH : MonotoneOperator.IsMetricOperator H m M) {τ : ℝ≥0} (hτ0 : 0 < (τ : ℝ))
    (hτM : (τ : ℝ) ≤ 1 / M) {x p : E} (hxp : ψ (x + p) ≠ ⊤) :
    m * M * gradMappingNorm grad ψ H τ x p ^ 2 ≤
      2 * m * (quadApproxReal grad ψ H x p - quadApproxMinVal grad ψ H x) := by
  have hm := hH.pos_lower
  linarith [mul_le_mul_of_nonneg_left
    (half_mul_upper_mul_gradMappingNorm_sq_le (grad := grad) hψ hH hτ0 hτM hxp)
    (by positivity : (0 : ℝ) ≤ 2 * m)]

/-- Printed Eq. (12) right bound `(m / M) G^2 ≤ 2 m (Q_H(p; x) - Q_H*(x))`, valid for `1 ≤ M`. -/
theorem div_mul_gradMappingNorm_sq_le_two_mul_of_one_le [CompleteSpace E] (hψ : IsGammaZero ψ)
    (hH : MonotoneOperator.IsMetricOperator H m M) {τ : ℝ≥0} (hτ0 : 0 < (τ : ℝ))
    (hτM : (τ : ℝ) ≤ 1 / M) (hM1 : 1 ≤ M) {x p : E} (hxp : ψ (x + p) ≠ ⊤) :
    (m / M) * gradMappingNorm grad ψ H τ x p ^ 2 ≤
      2 * m * (quadApproxReal grad ψ H x p - quadApproxMinVal grad ψ H x) := by
  have hcoeff : m / M ≤ m * M := by
    rw [div_le_iff₀ (zero_lt_one.trans_le hM1)]
    nlinarith [hH.pos_lower, show 1 ≤ M * M by nlinarith]
  exact (mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)).trans
    (mul_gradMappingNorm_sq_le_two_mul (grad := grad) hψ hH hτ0 hτM hxp)

/-- Sharp direct proximal-gradient error bound for `Q_H`. -/
theorem norm_sub_quadApproxMinimizer_le_gradMappingNorm_sharp [CompleteSpace E]
    (hψ : IsGammaZero ψ) (hH : MonotoneOperator.IsMetricOperator H m M) {τ : ℝ≥0}
    (hτ0 : 0 < (τ : ℝ)) (hτM : (τ : ℝ) ≤ 1 / M) (x p : E) :
    ‖p - quadApproxMinimizer grad ψ H x‖ ≤
      ((1 + m * (τ : ℝ) + M * (τ : ℝ)) / (m * (τ : ℝ))) * gradMappingNorm grad ψ H τ x p := by
  set pBar := proxGradPoint grad ψ H τ x p; set pStar := quadApproxMinimizer grad ψ H x
  have hmono := hψ.isMaximalMonotone_subdifferential.isSetMonotone
    (proxGradPoint_subdiff_mem (grad := grad) (H := H) hψ hτ0 x p)
    (quadApproxMinimizer_spec (grad := grad) hψ hH x)
  have hdiff : ((τ : ℝ)⁻¹ • (p - pBar) - (grad x + H p)) - -(grad x + H pStar) =
      ((τ : ℝ)⁻¹ • (p - pBar) - H (p - pBar)) - H (pBar - pStar) := by
    have hHs : H p - H pStar = H (p - pBar) + H (pBar - pStar) := by
      rw [← map_sub, ← map_add]; congr 1; abel
    calc _ = (τ : ℝ)⁻¹ • (p - pBar) - (H p - H pStar) := by abel
      _ = _ := by rw [hHs]; abel
  rw [show (x + pBar) - (x + pStar) = pBar - pStar by abel, hdiff, inner_sub_right] at hmono
  have hvec : ‖(τ : ℝ)⁻¹ • (p - pBar) - H (p - pBar)‖ ≤ ((τ : ℝ)⁻¹ + M) * ‖p - pBar‖ := by
    have h1 := norm_sub_le ((τ : ℝ)⁻¹ • (p - pBar)) (H (p - pBar))
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hτ0.le)] at h1
    linarith [norm_apply_le_of_isMetricOperator hH (p - pBar)]
  have hlin : m * ‖pBar - pStar‖ ≤ ((τ : ℝ)⁻¹ + M) * ‖p - pBar‖ := by
    by_cases hd : pBar - pStar = 0
    · obtain ⟨hMpos, _⟩ := pos_upper_and_le_inv hτ0 hτM; rw [hd, norm_zero, mul_zero]; positivity
    · have := mul_le_mul_of_nonneg_left hvec (norm_nonneg (pBar - pStar))
      have := real_inner_le_norm (pBar - pStar) ((τ : ℝ)⁻¹ • (p - pBar) - H (p - pBar))
      exact le_of_mul_le_mul_right (by nlinarith [hH.lower_le (pBar - pStar)]) (norm_pos_iff.mpr hd)
  have hbar : ‖pBar - pStar‖ ≤ ((1 + M * (τ : ℝ)) / (m * (τ : ℝ))) * ‖p - pBar‖ := by
    have := (le_div_iff₀' hH.pos_lower).mpr hlin
    linarith [show ((τ : ℝ)⁻¹ + M) * ‖p - pBar‖ / m =
      ((1 + M * (τ : ℝ)) / (m * (τ : ℝ))) * ‖p - pBar‖ by field_simp [hH.pos_lower.ne', hτ0.ne']]
  have htri : ‖p - pStar‖ ≤ ‖p - pBar‖ + ‖pBar - pStar‖ := by
    simpa [sub_add_sub_cancel] using norm_add_le (p - pBar) (pBar - pStar)
  have halg : (1 + (1 + M * (τ : ℝ)) / (m * (τ : ℝ))) * ‖p - pBar‖ =
      ((1 + m * (τ : ℝ) + M * (τ : ℝ)) / (m * (τ : ℝ))) * ‖p - pBar‖ := by
    field_simp [hH.pos_lower.ne', hτ0.ne']; ring
  rw [gradMappingNorm_def]; linarith

/-- Drusvyatskiy–Lewis Cor. 3.6 error bound (`eq:eb2`). -/
theorem norm_sub_quadApproxMinimizer_le_gradMappingNorm [CompleteSpace E] (hψ : IsGammaZero ψ)
    (hH : MonotoneOperator.IsMetricOperator H m M) {τ : ℝ≥0} (hτ0 : 0 < (τ : ℝ))
    (hτM : (τ : ℝ) ≤ 1 / M) (x p : E) : ‖p - quadApproxMinimizer grad ψ H x‖ ≤
      ((2 * m⁻¹ + (τ : ℝ)) * (1 + M * (τ : ℝ)) / (τ : ℝ)) * gradMappingNorm grad ψ H τ x p := by
  obtain ⟨hMpos, _⟩ := pos_upper_and_le_inv hτ0 hτM; have hm := hH.pos_lower
  have hcoeff : (1 + m * (τ : ℝ) + M * (τ : ℝ)) / (m * (τ : ℝ)) ≤
      (2 * m⁻¹ + (τ : ℝ)) * (1 + M * (τ : ℝ)) / (τ : ℝ) := by
    have hEq : (2 * m⁻¹ + (τ : ℝ)) * (1 + M * (τ : ℝ)) / (τ : ℝ) -
        (1 + m * (τ : ℝ) + M * (τ : ℝ)) / (m * (τ : ℝ)) =
        (1 + M * (τ : ℝ) + m * M * (τ : ℝ) ^ 2) / (m * (τ : ℝ)) := by
      field_simp [hm.ne', hτ0.ne']; ring
    linarith [show (0 : ℝ) ≤ (1 + M * (τ : ℝ) + m * M * (τ : ℝ) ^ 2) / (m * (τ : ℝ)) by positivity]
  exact (norm_sub_quadApproxMinimizer_le_gradMappingNorm_sharp
    (grad := grad) hψ hH hτ0 hτM x p).trans
    (mul_le_mul_of_nonneg_right hcoeff (gradMappingNorm_nonneg _ _ _ _ _ _))

/-- Suboptimality upper bound at the proximal-gradient point `p̄_τ` (Eq. (13) / `eq:EB`). -/
theorem quadApproxReal_proxGradPoint_sub_minVal_le [CompleteSpace E] (hψ : IsGammaZero ψ)
    (hH : MonotoneOperator.IsMetricOperator H m M) {τ : ℝ≥0} (hτ0 : 0 < (τ : ℝ))
    (hτM : (τ : ℝ) ≤ 1 / M) (x p : E) :
    quadApproxReal grad ψ H x (proxGradPoint grad ψ H τ x p) - quadApproxMinVal grad ψ H x ≤
      (((2 * m⁻¹ + (τ : ℝ)) * (1 + M * (τ : ℝ)) / (τ : ℝ) - 1 / 2) / (τ : ℝ)) *
        gradMappingNorm grad ψ H τ x p ^ 2 := by
  set pBar := proxGradPoint grad ψ H τ x p; set pStar := quadApproxMinimizer grad ψ H x
  obtain ⟨_, hMinv⟩ := pos_upper_and_le_inv hτ0 hτM
  have hsub := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ E)
    (proxGradPoint_subdiff_mem (grad := grad) (H := H) hψ hτ0 x p)
    (quadApproxMinimizer_ne_top (grad := grad) hψ hH x)
  simp only [innerₗ_apply_apply] at hsub
  rw [show (x + pStar) - (x + pBar) = pStar - pBar by abel, inner_sub_right,
    real_inner_smul_right] at hsub
  change (ψ (x + pBar)).toReal + ((τ : ℝ)⁻¹ * ⟪pStar - pBar, p - pBar⟫_ℝ -
    ⟪pStar - pBar, grad x + H p⟫_ℝ) ≤ (ψ (x + pStar)).toReal at hsub
  have hqBar := quadSmooth_sub hH (grad x) p (pBar - p)
  have hqStar := quadSmooth_sub hH (grad x) p (pStar - p); rw [add_sub_cancel] at hqBar hqStar
  have hHBar : ⟪pBar - p, H (pBar - p)⟫_ℝ ≤ (1 / (τ : ℝ)) * ‖p - pBar‖ ^ 2 :=
    (hH.le_upper (pBar - p)).trans <| by
      rw [norm_sub_rev]; exact mul_le_mul_of_nonneg_right hMinv (sq_nonneg _)
  have hlin : ⟪grad x + H p, pBar - p⟫_ℝ - ⟪grad x + H p, pStar - p⟫_ℝ +
      ⟪pStar - pBar, grad x + H p⟫_ℝ = 0 := by
    rw [← inner_sub_right, real_inner_comm (grad x + H p) (pStar - pBar), ← inner_add_right,
      show (pBar - p) - (pStar - p) + (pStar - pBar) = (0 : E) by abel, inner_zero_right]
  have hsplit : ⟪pStar - pBar, p - pBar⟫_ℝ = ‖p - pBar‖ ^ 2 - ⟪p - pStar, p - pBar⟫_ℝ := by
    rw [show pStar - pBar = (p - pBar) - (p - pStar) by abel, inner_sub_left,
      real_inner_self_eq_norm_sq]
  have hdist : quadApproxReal grad ψ H x pBar - quadApproxMinVal grad ψ H x ≤
      -(1 / (2 * (τ : ℝ))) * ‖p - pBar‖ ^ 2 + (1 / (τ : ℝ)) * ‖p - pStar‖ * ‖p - pBar‖ := by
    have h2 : (τ : ℝ)⁻¹ * ⟪p - pStar, p - pBar⟫_ℝ ≤ (1 / (τ : ℝ)) * ‖p - pStar‖ * ‖p - pBar‖ := by
      rw [one_div, mul_assoc]
      exact mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) (inv_nonneg.mpr hτ0.le)
    have h3 : (1 / 2 : ℝ) * ((1 / (τ : ℝ)) * ‖p - pBar‖ ^ 2) - (τ : ℝ)⁻¹ * ‖p - pBar‖ ^ 2 =
        -(1 / (2 * (τ : ℝ))) * ‖p - pBar‖ ^ 2 := by field_simp [hτ0.ne']; ring
    rw [hsplit, mul_sub] at hsub; rw [quadApproxMinVal_def]
    change quadApproxReal grad ψ H x pBar - quadApproxReal grad ψ H x pStar ≤ _
    rw [quadApproxReal_def, quadApproxReal_def]; linarith [hH.inner_nonneg (pStar - p)]
  have heb := norm_sub_quadApproxMinimizer_le_gradMappingNorm (grad := grad) hψ hH hτ0 hτM x p
  rw [gradMappingNorm_def] at heb ⊢
  have := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left heb (one_div_nonneg.mpr hτ0.le)) (norm_nonneg (p - pBar))
  have hrhs : -(1 / (2 * (τ : ℝ))) * ‖p - pBar‖ ^ 2 +
      (1 / (τ : ℝ)) * (((2 * m⁻¹ + (τ : ℝ)) * (1 + M * (τ : ℝ)) / (τ : ℝ)) * ‖p - pBar‖) *
        ‖p - pBar‖ =
      (((2 * m⁻¹ + (τ : ℝ)) * (1 + M * (τ : ℝ)) / (τ : ℝ) - 1 / 2) / (τ : ℝ)) *
        ‖p - pBar‖ ^ 2 := by field_simp [hτ0.ne']; ring
  linarith

/-- Eq. (13) (`eq:EB`) rearranged. -/
theorem gradMappingNorm_sq_ge_of_proxGradPoint [CompleteSpace E] (hψ : IsGammaZero ψ)
    (hH : MonotoneOperator.IsMetricOperator H m M) {τ : ℝ≥0} (hτ0 : 0 < (τ : ℝ))
    (hτM : (τ : ℝ) ≤ 1 / M) (x p : E) :
    (τ : ℝ) * ((2 * m⁻¹ + (τ : ℝ)) * (1 + M * (τ : ℝ)) / (τ : ℝ) - 1 / 2)⁻¹ *
        (quadApproxReal grad ψ H x (proxGradPoint grad ψ H τ x p) - quadApproxMinVal grad ψ H x) ≤
      gradMappingNorm grad ψ H τ x p ^ 2 := by
  obtain ⟨hMpos, _⟩ := pos_upper_and_le_inv hτ0 hτM; have hm := hH.pos_lower
  set C := (2 * m⁻¹ + (τ : ℝ)) * (1 + M * (τ : ℝ)) / (τ : ℝ) - 1 / 2
  have hCpos : 0 < C := by
    have hgt : (τ : ℝ) < (2 * m⁻¹ + (τ : ℝ)) * (1 + M * (τ : ℝ)) := by
      linarith [show 0 < 2 * m⁻¹ * (1 + M * (τ : ℝ)) by positivity,
        show 0 < (τ : ℝ) * (M * (τ : ℝ)) by positivity]
    dsimp only [C]; linarith [(one_lt_div hτ0).mpr hgt]
  have := mul_le_mul_of_nonneg_left
    (quadApproxReal_proxGradPoint_sub_minVal_le (grad := grad) hψ hH hτ0 hτM x p)
    (by positivity : 0 ≤ (τ : ℝ) * C⁻¹)
  linarith [show (τ : ℝ) * C⁻¹ * (C / (τ : ℝ) * gradMappingNorm grad ψ H τ x p ^ 2) =
      gradMappingNorm grad ψ H τ x p ^ 2 by field_simp [hτ0.ne', hCpos.ne']]

end Papers.arxiv_2012_02522
