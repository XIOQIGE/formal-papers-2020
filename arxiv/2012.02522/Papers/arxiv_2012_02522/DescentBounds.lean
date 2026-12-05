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

public import Papers.arxiv_2012_02522.SubproblemBounds

import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Local Subproblem Lipschitz Bounds, Armijo Descent, and Sharpness Estimates

Local Lipschitz bounds on exact quadratic subproblem minimizers (Wright Lemma 3.2), Armijo
backtracking step-size lower bounds (Lee–Wright Lemma 3), metric projection and `Q_H*` decrease
estimates (Lee–Wright Lemmas 5 and 7 / Tseng–Yun Lemma 3), and Bolte's level-set distance bound,
proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2012_02522

open Filter Set Topology
open scoped InnerProductSpace NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {f : E → ℝ} {grad : E → E} {ψ : E → EReal} {H : E →L[ℝ] E} {L m M : ℝ}

/-- `x ≠ 0` forces `m ≤ M` and `0 < M` for `m I ⪯ H ⪯ M I`. -/
private lemma bounds_of_ne_zero (hH : MonotoneOperator.IsMetricOperator H m M) {x : E}
    (hx : x ≠ 0) : m ≤ M ∧ 0 < M :=
  have hle := le_of_mul_le_mul_right ((hH.lower_le x).trans (hH.le_upper x))
    (sq_pos_of_pos (norm_pos_iff.mpr hx))
  ⟨hle, hH.pos_lower.trans_le hle⟩

/-- Jensen inequality for `ψ ∈ Γ₀` along `x + t • (y - x)`. -/
private lemma psi_add_smul_le (hψ : IsGammaZero ψ) {x y : E} {t : ℝ} (hx : ψ x ≠ ⊤)
    (hy : ψ y ≠ ⊤) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : ψ (x + t • (y - x)) ≠ ⊤ ∧
      (ψ (x + t • (y - x))).toReal ≤ (1 - t) * (ψ x).toReal + t * (ψ y).toReal := by
  have hle := TauCeti.le_coe_of_convex_epigraph hψ.convex_epigraph hx hy (sub_nonneg.mpr ht1) ht0
    (sub_add_cancel 1 t)
  rw [← show x + t • (y - x) = (1 - t) • x + t • y by rw [smul_sub, sub_smul, one_smul]; abel]
    at hle
  have htop : ψ (x + t • (y - x)) ≠ ⊤ := fun ht ↦ by
    rw [ht, top_le_iff] at hle; exact EReal.coe_ne_top _ hle
  exact ⟨htop, by rwa [← EReal.coe_toReal htop (hψ.ne_bot _), EReal.coe_le_coe_iff] at hle⟩

/-- `quadApproxMinimizer grad ψ H x = 0` implies `unitProxStep grad ψ x = 0`. -/
private lemma unitProxStep_eq_zero_of_minimizer_eq_zero [CompleteSpace E] (hψ : IsGammaZero ψ)
    (hH : MonotoneOperator.IsMetricOperator H m M) {x : E}
    (hp0 : quadApproxMinimizer grad ψ H x = 0) : unitProxStep grad ψ x = 0 :=
  (unitProxStep_eq_zero_iff hψ x).mpr <| by
    rw [zero_mem_compositeSubdiff_iff]
    simpa [hp0] using quadApproxMinimizer_spec (grad := grad) hψ hH x

/-! ### 5. Wright Lemma 3.2: local Lipschitz bound on `p*(x)` -/

/-- At a first-order stationary point `xStar`, the exact quadratic subproblem minimizer is `0`. -/
theorem quadApproxMinimizer_eq_zero_of_stationary [CompleteSpace E] (hψ : IsGammaZero ψ)
    (hH : MonotoneOperator.IsMetricOperator H m M) {xStar : E}
    (hstat : (0 : E) ∈ compositeSubdiff grad ψ xStar) :
    quadApproxMinimizer grad ψ H xStar = 0 := by
  symm; rw [eq_quadApproxMinimizer_iff hψ hH]; simpa using zero_mem_compositeSubdiff_iff.mp hstat

/-- Pointwise Wright Lemma 3.2 bound: `‖p*(x)‖ ≤ max 1 ((2 * L + M) / m) * ‖x - xStar‖`. -/
theorem norm_quadApproxMinimizer_le_of_grad_lip [CompleteSpace E] (hψ : IsGammaZero ψ)
    (hH : MonotoneOperator.IsMetricOperator H m M) {x xStar : E}
    (hstat : (0 : E) ∈ compositeSubdiff grad ψ xStar) (hL : 0 ≤ L)
    (hlip : ‖grad x - grad xStar‖ ≤ L * ‖x - xStar‖) :
    ‖quadApproxMinimizer grad ψ H x‖ ≤ max 1 ((2 * L + M) / m) * ‖x - xStar‖ := by
  set pStar := quadApproxMinimizer grad ψ H x
  have hmono := hψ.isMaximalMonotone_subdifferential.isSetMonotone
    (quadApproxMinimizer_spec (grad := grad) hψ hH x) (zero_mem_compositeSubdiff_iff.mp hstat)
  rw [show (x + pStar) - xStar = (x - xStar) + pStar by abel,
    show -(grad x + H pStar) - -grad xStar = (grad xStar - grad x) - H pStar by abel,
    inner_add_left, inner_sub_right (x - xStar), inner_sub_right pStar] at hmono
  have hlip' : ‖grad xStar - grad x‖ ≤ L * ‖x - xStar‖ := by rwa [norm_sub_rev]
  have h1 : ⟪x - xStar, grad xStar - grad x⟫_ℝ ≤ L * ‖x - xStar‖ ^ 2 := by
    have := mul_le_mul_of_nonneg_left hlip' (norm_nonneg (x - xStar))
    linarith [real_inner_le_norm (x - xStar) (grad xStar - grad x)]
  have h2 : ⟪pStar, grad xStar - grad x⟫_ℝ ≤ L * ‖x - xStar‖ * ‖pStar‖ := by
    have := mul_le_mul_of_nonneg_left hlip' (norm_nonneg pStar)
    linarith [real_inner_le_norm pStar (grad xStar - grad x)]
  have h3 : -⟪x - xStar, H pStar⟫_ℝ ≤ M * ‖x - xStar‖ * ‖pStar‖ := by
    have hcs : -⟪x - xStar, H pStar⟫_ℝ ≤ ‖x - xStar‖ * ‖H pStar‖ := by
      rw [← inner_neg_left, ← norm_neg (x - xStar)]; exact real_inner_le_norm _ _
    linarith [mul_le_mul_of_nonneg_left (norm_apply_le_of_isMetricOperator hH pStar)
      (norm_nonneg (x - xStar))]
  have hquad : m * ‖pStar‖ ^ 2 ≤ L * ‖x - xStar‖ ^ 2 + (L + M) * ‖x - xStar‖ * ‖pStar‖ := by
    linarith [hH.lower_le pStar]
  by_cases hle : ‖pStar‖ ≤ ‖x - xStar‖
  · exact (by linarith : ‖pStar‖ ≤ 1 * ‖x - xStar‖).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · push Not at hle
    have hLsq : L * ‖x - xStar‖ ^ 2 ≤ L * ‖x - xStar‖ * ‖pStar‖ := by
      nlinarith [mul_nonneg hL (norm_nonneg (x - xStar))]
    have hmle : m * ‖pStar‖ ≤ (2 * L + M) * ‖x - xStar‖ :=
      le_of_mul_le_mul_right (by nlinarith) (lt_of_le_of_lt (norm_nonneg _) hle)
    have hdiv : ‖pStar‖ ≤ ((2 * L + M) / m) * ‖x - xStar‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hH.pos_lower]; linarith
    exact hdiv.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

/-- Wright Lemma 3.2 (`eq:pt`): uniform local Lipschitz bound on `p*(x)`. -/
theorem norm_quadApproxMinimizer_le_of_isLocallyLSmoothAt [CompleteSpace E] {xStar : E}
    (hψ : IsGammaZero ψ) (hsmooth : IsLocallyLSmoothAt L f grad xStar)
    (hstat : (0 : E) ∈ compositeSubdiff grad ψ xStar) :
    ∀ᶠ x in 𝓝 xStar, ∀ (H : E →L[ℝ] E), MonotoneOperator.IsMetricOperator H m M →
      ‖quadApproxMinimizer grad ψ H x‖ ≤ max 1 ((2 * L + M) / m) * ‖x - xStar‖ := by
  rcases isLocallyLSmoothAt_iff.mp hsmooth with ⟨hL, U, hU, _, hlip⟩
  filter_upwards [hU] with x hx H hH
  exact norm_quadApproxMinimizer_le_of_grad_lip hψ hH hstat hL.le
    (hlip x hx xStar (mem_of_mem_nhds hU))

/-- Uniform neighborhood bound on `‖x + p*(x) - xStar‖`. -/
theorem norm_add_quadApproxMinimizer_sub_le [CompleteSpace E] {xStar : E}
    (hψ : IsGammaZero ψ) (hsmooth : IsLocallyLSmoothAt L f grad xStar)
    (hstat : (0 : E) ∈ compositeSubdiff grad ψ xStar) :
    ∀ᶠ x in 𝓝 xStar, ∀ (H : E →L[ℝ] E), MonotoneOperator.IsMetricOperator H m M →
      ‖x + quadApproxMinimizer grad ψ H x - xStar‖ ≤
        (1 + max 1 ((2 * L + M) / m)) * ‖x - xStar‖ := by
  filter_upwards [norm_quadApproxMinimizer_le_of_isLocallyLSmoothAt (m := m) (M := M) hψ hsmooth
    hstat] with x hx H hH
  have htri : ‖x + quadApproxMinimizer grad ψ H x - xStar‖ ≤
      ‖x - xStar‖ + ‖quadApproxMinimizer grad ψ H x‖ := by
    simpa [show x + quadApproxMinimizer grad ψ H x - xStar =
      (x - xStar) + quadApproxMinimizer grad ψ H x by abel] using
      norm_add_le (x - xStar) (quadApproxMinimizer grad ψ H x)
  linarith [hx H hH]

/-! ### 6. Armijo line-search step-size lower bound (Lee–Wright Lemma 3) -/

/-- Composite objective change along `x + α • p` (`α ∈ [0, 1]`) for globally `L`-smooth `f`. -/
theorem compositeObj_add_smul_sub_le {α : ℝ} (hf : TauCeti.HasLipschitzGrad L f grad)
    (hψ : IsGammaZero ψ) (hH : MonotoneOperator.IsMetricOperator H m M) {x p : E} (hx : ψ x ≠ ⊤)
    (hxp : ψ (x + p) ≠ ⊤) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) : ψ (x + α • p) ≠ ⊤ ∧
      TauCeti.compositeObj f ψ (x + α • p) - TauCeti.compositeObj f ψ x ≤
        α * quadApproxReal grad ψ H x p + (α / 2) * (α * L - m) * ‖p‖ ^ 2 := by
  obtain ⟨hα_top, hψ_le⟩ := psi_add_smul_le hψ hx hxp hα0 hα1
  rw [add_sub_cancel_left] at hα_top hψ_le
  have hf_le := hf.apply_le_add_inner_add_div_norm_sq x (x + α • p)
  rw [add_sub_cancel_left, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hα0, mul_pow]
    at hf_le
  refine ⟨hα_top, ?_⟩; rw [TauCeti.compositeObj_def, TauCeti.compositeObj_def, quadApproxReal_def]
  linarith [mul_le_mul_of_nonneg_left (hH.lower_le p) (by linarith : 0 ≤ α / 2)]

/-- Any `α ∈ [0, 1]` with `α * L ≤ m` satisfies `SatisfiesArmijo` when `Q_H(p; x) ≤ 0`, `γ ≤ 1`. -/
theorem satisfiesArmijo_of_mul_le {γ α : ℝ} (hf : TauCeti.HasLipschitzGrad L f grad)
    (hψ : IsGammaZero ψ) (hH : MonotoneOperator.IsMetricOperator H m M) (hγ1 : γ ≤ 1)
    {x p : E} (hx : ψ x ≠ ⊤) (hxp : ψ (x + p) ≠ ⊤) (hQ : quadApproxReal grad ψ H x p ≤ 0)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hαL : α * L ≤ m) : SatisfiesArmijo f ψ grad H γ x p α := by
  obtain ⟨hα_top, hdesc⟩ := compositeObj_add_smul_sub_le hf hψ hH hx hxp hα0 hα1
  have hquad_np : (α / 2) * (α * L - m) * ‖p‖ ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (by linarith) (sub_nonpos.mpr hαL)) (sq_nonneg _)
  have hγQ : (1 - γ) * (α * quadApproxReal grad ψ H x p) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hγ1) (mul_nonpos_of_nonneg_of_nonpos hα0 hQ)
  rw [satisfiesArmijo_iff]; refine ⟨hx, hxp, ?_⟩
  rw [TauCeti.erealCompositeObj_eq_coe_compositeObj (hψ.ne_bot _) hα_top,
    TauCeti.erealCompositeObj_eq_coe_compositeObj (hψ.ne_bot x) hx,
    ← EReal.coe_add, EReal.coe_le_coe_iff]; linarith

/-- When `L ≤ m`, unit step size `α = 1` automatically satisfies the Armijo condition. -/
theorem satisfiesArmijo_one_of_le {γ : ℝ} (hf : TauCeti.HasLipschitzGrad L f grad)
    (hψ : IsGammaZero ψ) (hH : MonotoneOperator.IsMetricOperator H m M) (hγ1 : γ ≤ 1)
    (hLm : L ≤ m) {x p : E} (hx : ψ x ≠ ⊤) (hxp : ψ (x + p) ≠ ⊤)
    (hQ : quadApproxReal grad ψ H x p ≤ 0) : SatisfiesArmijo f ψ grad H γ x p 1 :=
  satisfiesArmijo_of_mul_le hf hψ hH hγ1 hx hxp hQ zero_le_one le_rfl (by linarith)

/-- Every `α ∈ [0, min 1 (m / L)]` satisfies the Armijo condition when `0 < L`, `Q_H(p; x) ≤ 0`. -/
theorem satisfiesArmijo_of_le {γ α : ℝ} (hf : TauCeti.HasLipschitzGrad L f grad) (hL : 0 < L)
    (hψ : IsGammaZero ψ) (hH : MonotoneOperator.IsMetricOperator H m M) (hγ1 : γ ≤ 1)
    {x p : E} (hx : ψ x ≠ ⊤) (hxp : ψ (x + p) ≠ ⊤) (hQ : quadApproxReal grad ψ H x p ≤ 0)
    (hα0 : 0 ≤ α) (hα : α ≤ min 1 (m / L)) : SatisfiesArmijo f ψ grad H γ x p α :=
  satisfiesArmijo_of_mul_le hf hψ hH hγ1 hx hxp hQ hα0 (hα.trans (min_le_left _ _))
    ((le_div_iff₀ hL).mp (hα.trans (min_le_right _ _)))

/-- Uniform positive lower bound `min 1 (β * m / L) ≤ α` on backtracking step sizes. -/
theorem isBacktrackingStep_ge {γ β α : ℝ} (hf : TauCeti.HasLipschitzGrad L f grad) (hL : 0 < L)
    (hψ : IsGammaZero ψ) (hH : MonotoneOperator.IsMetricOperator H m M) (hγ1 : γ ≤ 1)
    (hβ0 : 0 < β) (hβ1 : β < 1) {x p : E} (hx : ψ x ≠ ⊤) (hxp : ψ (x + p) ≠ ⊤)
    (hQ : quadApproxReal grad ψ H x p ≤ 0) (hbt : IsBacktrackingStep f ψ grad H γ β x p α) :
    min 1 (β * m / L) ≤ α := by
  rcases isBacktrackingStep_iff.mp hbt with ⟨k, rfl, _, hmin⟩
  cases k with
  | zero => simp
  | succ k =>
    have hgt : min 1 (m / L) < β ^ k := by
      by_contra hle; push Not at hle
      exact hmin k (Nat.lt_succ_self k)
        (satisfiesArmijo_of_le hf hL hψ hH hγ1 hx hxp hQ (pow_nonneg hβ0.le k) hle)
    have hml : m / L < β ^ k := by
      rcases le_or_gt 1 (m / L) with h1 | h1
      · rw [min_eq_left h1] at hgt; linarith [pow_le_one₀ hβ0.le hβ1.le (n := k)]
      · rwa [min_eq_right h1.le] at hgt
    exact (min_le_right _ _).trans <| by
      rw [pow_succ', mul_div_assoc]; exact (mul_lt_mul_of_pos_left hml hβ0).le

/-- Existence and uniqueness of the Armijo backtracking step size `α`. -/
theorem existsUnique_isBacktrackingStep {γ β : ℝ} (hf : TauCeti.HasLipschitzGrad L f grad)
    (hL : 0 < L) (hψ : IsGammaZero ψ) (hH : MonotoneOperator.IsMetricOperator H m M) (hγ1 : γ ≤ 1)
    (hβ0 : 0 < β) (hβ1 : β < 1) {x p : E} (hx : ψ x ≠ ⊤) (hxp : ψ (x + p) ≠ ⊤)
    (hQ : quadApproxReal grad ψ H x p ≤ 0) :
    ∃! α : ℝ, IsBacktrackingStep f ψ grad H γ β x p α := by
  classical
  have hex : ∃ k : ℕ, SatisfiesArmijo f ψ grad H γ x p (β ^ k) := by
    obtain ⟨k, hk⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hβ0.le hβ1).eventually
      (Iio_mem_nhds (lt_min zero_lt_one (div_pos hH.pos_lower hL)))).exists
    exact ⟨k, satisfiesArmijo_of_le hf hL hψ hH hγ1 hx hxp hQ (pow_nonneg hβ0.le k) hk.le⟩
  refine ⟨β ^ Nat.find hex, isBacktrackingStep_iff.mpr
    ⟨Nat.find hex, rfl, Nat.find_spec hex, fun j hj ↦ Nat.find_min hex hj⟩, ?_⟩
  intro α hα; rcases isBacktrackingStep_iff.mp hα with ⟨k, rfl, hk, hmin⟩
  rw [le_antisymm
    (by by_contra hgt; push Not at hgt; exact hmin (Nat.find hex) hgt (Nat.find_spec hex))
    (Nat.find_min' hex hk)]

/-- Existence of a backtracking step size `α ∈ [min 1 (β * m / L), 1]`. -/
theorem exists_isBacktrackingStep {γ β : ℝ} (hf : TauCeti.HasLipschitzGrad L f grad) (hL : 0 < L)
    (hψ : IsGammaZero ψ) (hH : MonotoneOperator.IsMetricOperator H m M) (hγ1 : γ ≤ 1)
    (hβ0 : 0 < β) (hβ1 : β < 1) {x p : E} (hx : ψ x ≠ ⊤) (hxp : ψ (x + p) ≠ ⊤)
    (hQ : quadApproxReal grad ψ H x p ≤ 0) :
    ∃ α : ℝ, IsBacktrackingStep f ψ grad H γ β x p α ∧ min 1 (β * m / L) ≤ α ∧ α ≤ 1 := by
  obtain ⟨α, hbt, _⟩ := existsUnique_isBacktrackingStep hf hL hψ hH hγ1 hβ0 hβ1 hx hxp hQ
  exact ⟨α, hbt, isBacktrackingStep_ge hf hL hψ hH hγ1 hβ0 hβ1 hx hxp hQ hbt,
    hbt.le_one hβ0.le hβ1.le⟩

/-! ### 7. Lee–Wright Lemma 5 (`eq:Q0`) and projection distance to `solutionSet` -/

/-- On a nonempty closed convex set `Ω`, `Optimization.metricProj` realizes `Metric.infDist`. -/
theorem norm_sub_metricProj_eq_infDist [CompleteSpace E] {Ω : Set E} (hne : Ω.Nonempty)
    (hclosed : IsClosed Ω) (hconv : Convex ℝ Ω) (x : E) :
    ‖x - Optimization.metricProj Ω x‖ = Metric.infDist x Ω := by
  set p := Optimization.metricProj Ω x
  apply le_antisymm
  · rw [Metric.le_infDist hne]; intro y hy; rw [dist_eq_norm]
    have hexp : ‖x - y‖ ^ 2 = ‖x - p‖ ^ 2 - 2 * ⟪x - p, y - p⟫_ℝ + ‖y - p‖ ^ 2 := by
      rw [show x - y = (x - p) - (y - p) by abel, norm_sub_sq_real]
    nlinarith [Optimization.inner_sub_metricProj_le_zero hne hclosed hconv x hy,
      norm_nonneg (x - p), norm_nonneg (x - y), sq_nonneg ‖y - p‖]
  · rw [← dist_eq_norm]
    exact Metric.infDist_le_dist_of_mem (Optimization.metricProj_mem hne hclosed hconv x)

/-- For continuous convex `f` and `ψ ∈ Γ₀` with `Ω ≠ ∅`, `‖x - P_Ω(x)‖ = dist(x, Ω)`. -/
theorem norm_sub_metricProj_solutionSet_eq_infDist [CompleteSpace E]
    (hf_cont : Continuous f) (hf_conv : ConvexOn ℝ Set.univ f) (hψ : IsGammaZero ψ)
    (hΩ : (solutionSet f ψ).Nonempty) (x : E) :
    ‖x - Optimization.metricProj (solutionSet f ψ) x‖ = Metric.infDist x (solutionSet f ψ) :=
  norm_sub_metricProj_eq_infDist hΩ (isClosed_solutionSet hf_cont hψ)
    (convex_solutionSet hf_conv hψ) x

/-- Lee–Wright Lemma 5 along a ray `x + t • (xStar - x)` (`t ∈ [0, 1]`) toward `xStar ∈ Ω`. -/
theorem quadApproxMinVal_le_convex_comb [CompleteSpace E] (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_deriv : ∀ z : E, HasFDerivAt f (innerSL ℝ (grad z)) z) (hψ : IsGammaZero ψ)
    (hH : MonotoneOperator.IsMetricOperator H m M) {x xStar : E} (hx : ψ x ≠ ⊤)
    (hxStar : xStar ∈ solutionSet f ψ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    quadApproxMinVal grad ψ H x ≤
      t * (TauCeti.compositeObj f ψ xStar - TauCeti.compositeObj f ψ x) +
        (t ^ 2 / 2) * ⟪x - xStar, H (x - xStar)⟫_ℝ := by
  set p := t • (xStar - x)
  obtain ⟨hp_top, hψ_le⟩ := psi_add_smul_le hψ hx (ne_top_of_mem_solutionSet hψ hxStar) ht.1 ht.2
  have hmin := quadApproxMinVal_le (grad := grad) hψ hH hp_top; rw [quadApproxReal_def] at hmin
  have hgrad_le : ⟪grad x, p⟫_ℝ ≤ t * (f xStar - f x) := by
    simp only [p, real_inner_smul_right]
    nlinarith [hf_conv.add_inner_le_of_hasFDerivAt (hf_deriv x) xStar, ht.1]
  have hquad_eq : (1 / 2 : ℝ) * ⟪p, H p⟫_ℝ = (t ^ 2 / 2) * ⟪x - xStar, H (x - xStar)⟫_ℝ := by
    simp only [p, map_smul, real_inner_smul_left, real_inner_smul_right,
      show xStar - x = -(x - xStar) by abel, map_neg, inner_neg_left, inner_neg_right]; ring
  rw [TauCeti.compositeObj_def, TauCeti.compositeObj_def]; linarith

/-- Lee–Wright Lemma 5 (`eq:Q0`) with spectral upper bound `M`. -/
theorem quadApproxMinVal_le_infDist_upper [CompleteSpace E] (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_deriv : ∀ z : E, HasFDerivAt f (innerSL ℝ (grad z)) z) (hψ : IsGammaZero ψ)
    (hH : MonotoneOperator.IsMetricOperator H m M) (hΩ : (solutionSet f ψ).Nonempty)
    {x : E} (hx : ψ x ≠ ⊤) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    quadApproxMinVal grad ψ H x ≤
      -t * objGap f ψ x + (t ^ 2 / 2) * M * Metric.infDist x (solutionSet f ψ) ^ 2 := by
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun z ↦ (hf_deriv z).continuousAt
  set xStar := Optimization.metricProj (solutionSet f ψ) x
  have hxStar : xStar ∈ solutionSet f ψ := Optimization.metricProj_mem hΩ
    (isClosed_solutionSet hf_cont hψ) (convex_solutionSet hf_conv hψ) x
  have hbase := quadApproxMinVal_le_convex_comb hf_conv hf_deriv hψ hH hx hxStar ht
  have hgap : TauCeti.compositeObj f ψ xStar - TauCeti.compositeObj f ψ x = -objGap f ψ x := by
    rw [objGap_apply, compositeMinVal_eq_of_mem_solutionSet hψ hxStar]; ring
  have hupp := hH.le_upper (x - xStar)
  rw [norm_sub_metricProj_solutionSet_eq_infDist hf_cont hf_conv hψ hΩ x] at hupp
  rw [hgap] at hbase; linarith [mul_le_mul_of_nonneg_left hupp (by positivity : 0 ≤ t ^ 2 / 2)]

/-- Lee–Wright Lemma 5 (`eq:Q0`) with operator norm `‖H‖`. -/
theorem quadApproxMinVal_le_infDist [CompleteSpace E] (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_deriv : ∀ z : E, HasFDerivAt f (innerSL ℝ (grad z)) z) (hψ : IsGammaZero ψ)
    (hH : MonotoneOperator.IsMetricOperator H m M) (hΩ : (solutionSet f ψ).Nonempty)
    {x : E} (hx : ψ x ≠ ⊤) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    quadApproxMinVal grad ψ H x ≤
      -t * objGap f ψ x + (t ^ 2 / 2) * ‖H‖ * Metric.infDist x (solutionSet f ψ) ^ 2 :=
  quadApproxMinVal_le_infDist_upper hf_conv hf_deriv hψ (isMetricOperator_opNorm hH) hΩ hx ht

/-! ### 8. Tseng–Yun Lemma 3 / Lee–Wright Lemma 7 (`eq:penultimate` step bound) -/

/-- Tseng–Yun Lemma 3 / Lee–Wright Lemma 7 comparison between `G = unitProxStep grad ψ x`
and `p* = quadApproxMinimizer grad ψ H x`. -/
theorem norm_unitProxStep_le_mul_norm_quadApproxMinimizer [CompleteSpace E] (hψ : IsGammaZero ψ)
    (hH : MonotoneOperator.IsMetricOperator H m M) (x : E) :
    ‖unitProxStep grad ψ x‖ ≤ ((1 + m⁻¹ + Real.sqrt (1 - 2 * M⁻¹ + m⁻¹ ^ 2)) / 2) * M *
        ‖quadApproxMinimizer grad ψ H x‖ := by
  set pStar := quadApproxMinimizer grad ψ H x; set G := unitProxStep grad ψ x
  by_cases hp0 : pStar = 0
  · simp [hp0, G, unitProxStep_eq_zero_of_minimizer_eq_zero hψ hH hp0]
  · obtain ⟨hmM, hMpos⟩ := bounds_of_ne_zero hH hp0; have hm := hH.pos_lower; set q := H pStar
    have hGspec : -(grad x + G) ∈ TauCeti.subdifferential (innerₗ E) ψ (x + G) := by
      simpa [G, unitProxStep_def] using
        quadApproxMinimizer_spec (grad := grad) hψ MonotoneOperator.isMetricOperator_id x
    have hmono := hψ.isMaximalMonotone_subdifferential.isSetMonotone
      (quadApproxMinimizer_spec (grad := grad) hψ hH x) hGspec
    rw [show (x + pStar) - (x + G) = pStar - G by abel,
      show -(grad x + q) - -(grad x + G) = G - q by abel, inner_sub_left, inner_sub_right,
      inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm q G] at hmono
    have hsum_inner : ⟪pStar + q, G⟫_ℝ = ⟪pStar, G⟫_ℝ + ⟪q, G⟫_ℝ := inner_add_left pStar q G
    have hquad_G : ‖G‖ ^ 2 + ⟪pStar, q⟫_ℝ ≤ ‖pStar + q‖ * ‖G‖ := by
      linarith [real_inner_le_norm (pStar + q) G]
    have h2G : 2 * ‖G‖ ≤ ‖pStar + q‖ + ‖pStar - q‖ := by
      have hdisc : ‖pStar + q‖ ^ 2 - 4 * ⟪pStar, q⟫_ℝ = ‖pStar - q‖ ^ 2 := by
        rw [norm_add_sq_real, norm_sub_sq_real]; ring
      nlinarith [norm_nonneg (pStar - q),
        show (2 * ‖G‖ - ‖pStar + q‖) ^ 2 ≤ ‖pStar - q‖ ^ 2 by nlinarith]
    have hp_le_q : ‖pStar‖ ≤ m⁻¹ * ‖q‖ := by
      rw [inv_mul_eq_div, le_div_iff₀' hm]; exact lower_mul_norm_le_norm_apply hH pStar
    have hadd_le : ‖pStar + q‖ ≤ (1 + m⁻¹) * ‖q‖ := by linarith [norm_add_le pStar q]
    have hinner_ge : M⁻¹ * ‖q‖ ^ 2 ≤ ⟪pStar, q⟫_ℝ := by
      rw [inv_mul_eq_div, div_le_iff₀' hMpos]; exact norm_apply_sq_le_upper_mul_inner hH pStar
    have hrad_nn : 0 ≤ 1 - 2 * M⁻¹ + m⁻¹ ^ 2 := by nlinarith [inv_anti₀ hm hmM, sq_nonneg (1 - m⁻¹)]
    have hsub_le : ‖pStar - q‖ ≤ Real.sqrt (1 - 2 * M⁻¹ + m⁻¹ ^ 2) * ‖q‖ := by
      have hp_sq : ‖pStar‖ ^ 2 ≤ m⁻¹ ^ 2 * ‖q‖ ^ 2 := by
        rw [← mul_pow]
        nlinarith [norm_nonneg pStar, mul_nonneg (inv_nonneg.mpr hm.le) (norm_nonneg q)]
      rw [← Real.sqrt_sq (norm_nonneg (pStar - q)), ← Real.sqrt_sq (norm_nonneg q),
        ← Real.sqrt_mul hrad_nn]
      exact Real.sqrt_le_sqrt (by rw [norm_sub_sq_real]; linarith)
    calc ‖G‖ ≤ ((1 + m⁻¹ + Real.sqrt (1 - 2 * M⁻¹ + m⁻¹ ^ 2)) / 2) * ‖q‖ := by linarith
      _ ≤ ((1 + m⁻¹ + Real.sqrt (1 - 2 * M⁻¹ + m⁻¹ ^ 2)) / 2) * (M * ‖pStar‖) :=
            mul_le_mul_of_nonneg_left (norm_apply_le_of_isMetricOperator hH pStar) (by positivity)
      _ = ((1 + m⁻¹ + Real.sqrt (1 - 2 * M⁻¹ + m⁻¹ ^ 2)) / 2) * M * ‖pStar‖ := by ring

/-- Tseng–Yun Lemma 3 / Lee–Wright Lemma 7 decrease bound (`eq:penultimate`). -/
theorem unitProxStep_norm_sq_le_neg_quadApproxMinVal [CompleteSpace E] (hψ : IsGammaZero ψ)
    (hH : MonotoneOperator.IsMetricOperator H m M) {x : E} (hx : ψ x ≠ ⊤) :
    (2 * m) / (M ^ 2 * (1 + m⁻¹ + Real.sqrt (1 - 2 * M⁻¹ + m⁻¹ ^ 2)) ^ 2) *
        ‖unitProxStep grad ψ x‖ ^ 2 ≤ -quadApproxMinVal grad ψ H x := by
  set pStar := quadApproxMinimizer grad ψ H x; set G := unitProxStep grad ψ x
  by_cases hp0 : pStar = 0
  · rw [show G = 0 from unitProxStep_eq_zero_of_minimizer_eq_zero hψ hH hp0,
      norm_zero, zero_pow two_ne_zero, mul_zero]
    linarith [quadApproxMinVal_nonpos (grad := grad) hψ hH hx]
  · obtain ⟨_, hMpos⟩ := bounds_of_ne_zero hH hp0; have hm := hH.pos_lower
    set S := 1 + m⁻¹ + Real.sqrt (1 - 2 * M⁻¹ + m⁻¹ ^ 2); have hSpos : 0 < S := by positivity
    have hG_le := norm_unitProxStep_le_mul_norm_quadApproxMinimizer (grad := grad) hψ hH x
    have hG_sq : 4 * ‖G‖ ^ 2 ≤ (M ^ 2 * S ^ 2) * ‖pStar‖ ^ 2 := by
      have h1 : 2 * ‖G‖ ≤ (M * S) * ‖pStar‖ := by linarith
      have h2 : (2 * ‖G‖) ^ 2 ≤ ((M * S) * ‖pStar‖) ^ 2 := by
        nlinarith [norm_nonneg G, mul_nonneg (mul_nonneg hMpos.le hSpos.le) (norm_nonneg pStar)]
      linarith [show (2 * ‖G‖) ^ 2 = 4 * ‖G‖ ^ 2 by ring,
        show ((M * S) * ‖pStar‖) ^ 2 = (M ^ 2 * S ^ 2) * ‖pStar‖ ^ 2 by ring]
    have hqg : (m / 2) * ‖pStar‖ ^ 2 ≤ -quadApproxMinVal grad ψ H x := by
      simpa [quadApproxReal_zero, pStar] using
        quadApproxReal_sub_minVal_ge_half_mul_norm_sq (grad := grad) hψ hH (p := 0)
          (by simpa using hx)
    refine (?_ : (2 * m) / (M ^ 2 * S ^ 2) * ‖G‖ ^ 2 ≤ (m / 2) * ‖pStar‖ ^ 2).trans hqg
    rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos (sq_pos_of_pos hMpos) (sq_pos_of_pos hSpos))]
    nlinarith

/-! ### 9. Bolte (2017) level-set distance bound (`lemma:bdddist`) -/

/-- Bolte (2017) level-set distance bound (`lemma:bdddist`). -/
theorem infDist_solutionSet_le_of_sharpness [CompleteSpace E] {ζ ξ θ ξBar : ℝ}
    (hf_cont : Continuous f) (hf_conv : ConvexOn ℝ Set.univ f) (hψ : IsGammaZero ψ)
    (hΩ : (solutionSet f ψ).Nonempty) (hsharp : SatisfiesSharpness f ψ ζ ξ θ) (hθ0 : 0 ≤ θ)
    {x : E} (hx : x ∈ levelSet f ψ ξBar) :
    ζ * Metric.infDist x (solutionSet f ψ) ≤ max (ξ ^ θ) (ξ ^ (θ - 1) * ξBar) := by
  rcases satisfiesSharpness_iff.mp hsharp with ⟨_, hξ, hbound⟩
  rcases mem_levelSet_iff.mp hx with ⟨hx_top, hx_le⟩
  by_cases hle : objGap f ψ x ≤ ξ
  · exact ((hbound x (mem_levelSet_iff.mpr ⟨hx_top, hle⟩)).trans
      (Real.rpow_le_rpow (objGap_nonneg hψ hΩ hx_top) hle hθ0)).trans (le_max_left _ _)
  · push Not at hle; have hΔpos : 0 < objGap f ψ x := hξ.trans hle
    set t := ξ / objGap f ψ x; have ht0 : 0 < t := div_pos hξ hΔpos
    have ht1 : t < 1 := (div_lt_one hΔpos).mpr hle
    have hcl := isClosed_solutionSet hf_cont hψ; have hcv := convex_solutionSet hf_conv hψ
    set xBar := Optimization.metricProj (solutionSet f ψ) x
    have hxBar_mem : xBar ∈ solutionSet f ψ := Optimization.metricProj_mem hΩ hcl hcv x
    have hxBar_top : ψ xBar ≠ ⊤ := ne_top_of_mem_solutionSet hψ hxBar_mem
    set y := (1 - t) • xBar + t • x
    have hy_top : ψ y ≠ ⊤ := TauCeti.convex_setOf_ne_top hψ.convex_epigraph hxBar_top hx_top
      (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel 1 t)
    have hy_obj := (TauCeti.convexOn_compositeObj hf_conv hψ.convex_epigraph hψ.ne_bot).2
      hxBar_top hx_top (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel 1 t)
    simp only [smul_eq_mul] at hy_obj
    have hy_gap_le : objGap f ψ y ≤ ξ := by
      rw [objGap_apply]; have hmin_eq := compositeMinVal_eq_of_mem_solutionSet hψ hxBar_mem
      have ht_cancel : t * objGap f ψ x = ξ := div_mul_cancel₀ ξ hΔpos.ne'
      rw [objGap_apply] at ht_cancel; nlinarith
    have hy_sharp : ζ * Metric.infDist y (solutionSet f ψ) ≤ ξ ^ θ :=
      (hbound y (mem_levelSet_iff.mpr ⟨hy_top, hy_gap_le⟩)).trans
        (Real.rpow_le_rpow (objGap_nonneg hψ hΩ hy_top) hy_gap_le hθ0)
    have hy_sub : y - xBar = t • (x - xBar) := by simp only [y, sub_smul, one_smul, smul_sub]; abel
    have hproj_y : xBar = Optimization.metricProj (solutionSet f ψ) y :=
      (Optimization.eq_metricProj_iff hΩ hcl hcv).mpr ⟨hxBar_mem, fun z hz ↦ by
        rw [hy_sub, real_inner_smul_left]
        exact mul_nonpos_of_nonneg_of_nonpos ht0.le
          (Optimization.inner_sub_metricProj_le_zero hΩ hcl hcv x hz)⟩
    rw [← norm_sub_metricProj_solutionSet_eq_infDist hf_cont hf_conv hψ hΩ y, ← hproj_y, hy_sub,
      norm_smul, Real.norm_of_nonneg ht0.le,
      norm_sub_metricProj_solutionSet_eq_infDist hf_cont hf_conv hψ hΩ x] at hy_sharp
    have hmul : ζ * Metric.infDist x (solutionSet f ψ) ≤ ξ ^ (θ - 1) * objGap f ψ x := by
      have := mul_le_mul_of_nonneg_right hy_sharp (by positivity : 0 ≤ objGap f ψ x / ξ)
      have hlhs : ζ * (t * Metric.infDist x (solutionSet f ψ)) * (objGap f ψ x / ξ) =
          ζ * Metric.infDist x (solutionSet f ψ) := by
        dsimp only [t]; field_simp [hξ.ne', hΔpos.ne']
      rw [Real.rpow_sub hξ, Real.rpow_one]
      linarith [show ξ ^ θ * (objGap f ψ x / ξ) = (ξ ^ θ / ξ) * objGap f ψ x by ring]
    exact (hmul.trans (mul_le_mul_of_nonneg_left hx_le (Real.rpow_nonneg hξ.le _))).trans
      (le_max_right _ _)

/-- Additive corollary of Bolte's bound: `ζ * dist(x, Ω) ≤ ξ^θ + ξ^(θ - 1) * ξBar`. -/
theorem infDist_solutionSet_le_add_of_sharpness [CompleteSpace E] {ζ ξ θ ξBar : ℝ}
    (hf_cont : Continuous f) (hf_conv : ConvexOn ℝ Set.univ f) (hψ : IsGammaZero ψ)
    (hΩ : (solutionSet f ψ).Nonempty) (hsharp : SatisfiesSharpness f ψ ζ ξ θ) (hθ0 : 0 ≤ θ)
    {x : E} (hx : x ∈ levelSet f ψ ξBar) :
    ζ * Metric.infDist x (solutionSet f ψ) ≤ ξ ^ θ + ξ ^ (θ - 1) * ξBar := by
  have hξ : 0 < ξ := (satisfiesSharpness_iff.mp hsharp).2.1
  rcases mem_levelSet_iff.mp hx with ⟨hx_top, hx_le⟩
  have hξBar : 0 ≤ ξBar := (objGap_nonneg hψ hΩ hx_top).trans hx_le
  exact (infDist_solutionSet_le_of_sharpness hf_cont hf_conv hψ hΩ hsharp hθ0 hx).trans (max_le
    (le_add_of_nonneg_right (mul_nonneg (Real.rpow_nonneg hξ.le _) hξBar))
    (le_add_of_nonneg_left (Real.rpow_nonneg hξ.le θ)))

end Papers.arxiv_2012_02522
