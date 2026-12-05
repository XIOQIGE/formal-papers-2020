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

public import Papers.arxiv_2012_02522.Defs
public import Papers.arxiv_2012_02522.GlobalConvergence
public import Papers.arxiv_2012_02522.SubproblemBounds
public import Papers.arxiv_2012_02522.TwoStageConvergence

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Counterexamples to Source Discrepancies in Sections 1–4 (`arXiv:2012.02522v5`)

Self-contained, genuine-carrier counterexamples demonstrating why four printed claims in Sections
1–4 of `vmmanifold-arxiv.tex` (`arXiv:2012.02522v5`) require the
sharpness repairs used in this formalization, proved under standard Lean axioms with all standing
and local assumptions intact:

1. **Example 1 (`ex:conv`, lines 236–266)**: with `H_t = I`, `p^{t*} ≠ x̂ - x^t` for every
   `a_t > 0` (`counterexample_ex1_subproblem_minimizer_ne`), and `‖r^t‖ → 2 / 5 ≠ 1`
   (`counterexample_ex1_subdiff_norm_tendsto_two_fifths`).
2. **`eq:PG` right-hand inequality (lines 631–635)**: for `M < 1` (`H = (1/4) I`,
   `τ = 4 = 1/M`), `2 m (Q_t(p^t) - Q_t*) < (m / M) G^τ_{H_t}(p^t; x^t)^2`
   (`counterexample_eq12_gradMapping`).
3. **Theorem 4, Part 3 (`thm:rate`, `eq:sublinear`, lines 1283–1296)**: an ISQA trajectory on `ℝ`
   with `θ = 0`, `H_t = I`, `η = 0`, `α_t = 1` violates `eq:sublinear` at `t = 2 > t₀ = 0`
   (`counterexample_thm4_part3`).
4. **Lemma 3 (`lemma:Hbound`, lines 1589–1621)**: the printed real-ceiling round bounds become
   strictly negative when `L < β m` or `L < β²` (`counterexample_lemma3_variant1_neg_ceil`,
   `counterexample_lemma3_variant2_neg_ceil`).
-/

public section

noncomputable section

namespace Papers.arxiv_2012_02522

open Filter Set Topology
open scoped InnerProductSpace NNReal

section Helpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma isGammaZero_zero_fun : IsGammaZero (fun _ : E ↦ (0 : EReal)) := by
  rw [isGammaZero_iff, TauCeti.isProper_iff]
  refine ⟨⟨fun _ ↦ EReal.coe_ne_bot 0, 0, EReal.coe_ne_top 0⟩, fun p hp q hq a b ha hb _ ↦ ?_,
    lowerSemicontinuous_const⟩
  change (0 : EReal) ≤ ((a * p.2 + b * q.2 : ℝ) : EReal)
  have hp' : (0 : ℝ) ≤ p.2 := EReal.coe_le_coe_iff.mp hp
  have hq' : (0 : ℝ) ≤ q.2 := EReal.coe_le_coe_iff.mp hq
  exact EReal.coe_le_coe_iff.mpr (by nlinarith)

private lemma mem_subdifferential_zero_fun_iff (x v : E) :
    v ∈ TauCeti.subdifferential (innerₗ E) (fun _ : E ↦ (0 : EReal)) x ↔ v = 0 := by
  rw [TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ E)
    (f := fun _ : E ↦ (0 : EReal)) (fun _ ↦ EReal.coe_ne_bot 0) (EReal.coe_ne_top 0)]
  refine ⟨fun h ↦ ?_, fun h y _ ↦ by simp [h]⟩
  have hv := h (x + v) (EReal.coe_ne_top 0)
  simp only [EReal.toReal_zero, zero_add, add_sub_cancel_left, innerₗ_apply_apply,
    real_inner_self_eq_norm_sq] at hv
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg v])

private lemma proximalMap_zero_fun [CompleteSpace E] {τ : ℝ≥0} (hτ : 0 < τ) (z : E) :
    TauCeti.proximalMap (fun _ : E ↦ (0 : EReal)) τ z = z := by
  have hmem := (TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential
    isGammaZero_zero_fun.isProper isGammaZero_zero_fun.convex_epigraph hτ).mp
    (TauCeti.proximalMap_mem_moreauYosidaResolvent isGammaZero_zero_fun.isProper
      isGammaZero_zero_fun.convex_epigraph isGammaZero_zero_fun.lowerSemicontinuous hτ z)
  rw [mem_subdifferential_zero_fun_iff, smul_eq_zero] at hmem
  exact hmem.elim (fun h ↦ absurd (inv_eq_zero.mp h) (NNReal.coe_pos.mpr hτ).ne')
    fun h ↦ (sub_eq_zero.mp h).symm

private lemma isMetricOperator_smul_id_ce {c : ℝ} (hc : 0 < c) :
    MonotoneOperator.IsMetricOperator (c • ContinuousLinearMap.id ℝ E) c c :=
  ⟨fun _ _ ↦ by simp [inner_smul_left, inner_smul_right], hc,
    fun _ ↦ by simp [inner_smul_right], fun _ ↦ by simp [inner_smul_right]⟩

private lemma inner_real_eq_mul (a b : ℝ) : ⟪a, b⟫_ℝ = a * b := by
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

private lemma convexOn_mul_sq {c : ℝ} (hc : 0 ≤ c) :
    ConvexOn ℝ Set.univ (fun x : ℝ ↦ c * x ^ 2) :=
  ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
    have hsq : a * (c * x ^ 2) + b * (c * y ^ 2) - c * (a * x + b * y) ^ 2 =
        c * (a * b * (x - y) ^ 2) := by
      rw [show b = 1 - a by linarith]; ring
    have hnn : 0 ≤ c * (a * b * (x - y) ^ 2) := by positivity
    simp only [smul_eq_mul]; linarith⟩

private lemma hasLipschitzGrad_quad {c L : ℝ} (hL : 0 ≤ L) (hc : c = L / 2) :
    TauCeti.HasLipschitzGrad L (fun x : ℝ ↦ c * x ^ 2) (fun x : ℝ ↦ L * x) :=
  ⟨hL, fun z ↦ by
    have hd : HasDerivAt (fun x : ℝ ↦ c * x ^ 2) (L * z) z := by
      convert (hasDerivAt_pow 2 z).const_mul c using 1; subst hc; ring
    rw [hasDerivAt_iff_hasFDerivAt] at hd
    convert hd using 1; ext; simp,
  fun y z ↦ by rw [Real.norm_eq_abs, Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg hL]⟩

private abbrev R2 := EuclideanSpace ℝ (Fin 2)
private abbrev v2 (a b : ℝ) : R2 := WithLp.toLp 2 ![a, b]

private lemma norm_sq_r2 (x : R2) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

private lemma inner_r2 (x y : R2) : ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp [mul_comm]

private lemma norm_v2_sq (a b : ℝ) : ‖v2 a b‖ ^ 2 = a ^ 2 + b ^ 2 := by
  simpa [v2] using norm_sq_r2 (v2 a b)

end Helpers

/-! ### Section 1: Example 1 (`ex:conv`, lines 236–266) -/

section Ex1Counterexample

private lemma e1Reg_isGammaZero :
    IsGammaZero (fun x : R2 ↦ ((|x 0| + |x 1| : ℝ) : EReal)) := by
  rw [isGammaZero_iff, TauCeti.isProper_iff]
  refine ⟨⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩, fun p hp q hq a b ha hb _ ↦ ?_,
    (continuous_coe_real_ereal.comp (((EuclideanSpace.proj (0 : Fin 2)).continuous.abs).add
      ((EuclideanSpace.proj (1 : Fin 2)).continuous.abs))).lowerSemicontinuous⟩
  change (((|a * p.1 0 + b * q.1 0| + |a * p.1 1 + b * q.1 1|) : ℝ) : EReal) ≤
    ((a * p.2 + b * q.2 : ℝ) : EReal)
  rw [EReal.coe_le_coe_iff]
  have h0 := (abs_add_le (a * p.1 0) (b * q.1 0)).trans
    (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
  have h1 := (abs_add_le (a * p.1 1) (b * q.1 1)).trans
    (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
  nlinarith [EReal.coe_le_coe_iff.mp hp, EReal.coe_le_coe_iff.mp hq]

private lemma mem_subdifferential_e1Reg_iff (x v : R2) :
    v ∈ TauCeti.subdifferential (innerₗ R2) (fun z : R2 ↦ ((|z 0| + |z 1| : ℝ) : EReal)) x ↔
      (|v 0| ≤ 1 ∧ (0 < x 0 → v 0 = 1) ∧ (x 0 < 0 → v 0 = -1)) ∧
      (|v 1| ≤ 1 ∧ (0 < x 1 → v 1 = 1) ∧ (x 1 < 0 → v 1 = -1)) := by
  rw [TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ R2)
    (f := fun z : R2 ↦ ((|z 0| + |z 1| : ℝ) : EReal))
    (fun _ ↦ EReal.coe_ne_bot _) (EReal.coe_ne_top _)]
  simp only [EReal.toReal_coe, innerₗ_apply_apply]
  have h1d : ∀ (a s : ℝ), (∀ t : ℝ, |a| + (t - a) * s ≤ |t|) ↔
      |s| ≤ 1 ∧ (0 < a → s = 1) ∧ (a < 0 → s = -1) := fun a s ↦ by
    refine ⟨fun h ↦ ?_, fun ⟨hs, hp, hn⟩ t ↦ ?_⟩
    · have hhi : s ≤ 1 := by
        have := h (a + 1); rw [add_sub_cancel_left, one_mul] at this
        linarith [abs_add_le a 1, abs_one (α := ℝ)]
      have hlo : -1 ≤ s := by
        have := h (a - 1); rw [sub_sub_cancel_left] at this
        linarith [show |a - 1| ≤ |a| + 1 by simpa [sub_eq_add_neg, abs_neg] using abs_add_le a (-1)]
      refine ⟨abs_le.mpr ⟨hlo, hhi⟩, fun ha ↦ ?_, fun ha ↦ ?_⟩
      · have := h 0; rw [abs_zero, abs_of_pos ha, zero_sub] at this; nlinarith
      · have := h 0; rw [abs_zero, abs_of_neg ha, zero_sub] at this; nlinarith
    · have hst : t * s ≤ |t| := (le_abs_self _).trans <| by
        rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg t) hs
      rcases lt_trichotomy a 0 with ha | rfl | ha
      · rw [hn ha, abs_of_neg ha]; linarith [neg_le_abs t]
      · simp; linarith
      · rw [hp ha, abs_of_pos ha]; linarith [le_abs_self t]
  refine ⟨fun h ↦ ⟨(h1d (x 0) (v 0)).mp fun t ↦ ?_, (h1d (x 1) (v 1)).mp fun t ↦ ?_⟩,
    fun ⟨h0, h1⟩ y _ ↦ ?_⟩
  · have := h (v2 t (x 1)) (EReal.coe_ne_top _); rw [inner_r2] at this
    simp only [v2, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, sub_self, zero_mul,
      add_zero] at this; linarith
  · have := h (v2 (x 0) t) (EReal.coe_ne_top _); rw [inner_r2] at this
    simp only [v2, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, sub_self, zero_mul,
      zero_add] at this; linarith
  · rw [inner_r2]; simp only [PiLp.sub_apply]
    linarith [(h1d (x 0) (v 0)).mpr h0 (y 0), (h1d (x 1) (v 1)).mpr h1 (y 1)]

/-- Discrepancy 1a (`ex:conv`, lines 248–250): for `H_t = I` and `x^t = (2 + a, a)` with `a > 0`,
`p^{t*} ≠ x̂ - x^t`; moreover, for `0 < a ≤ 8 / 5`, the exact minimizer is `(-2a, -a)`. -/
theorem counterexample_ex1_subproblem_minimizer_ne {a : ℝ} (ha : 0 < a) :
    let grad : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun z ↦ WithLp.toLp 2 ![2 * z 0 - 5, 2 * z 1 - 3 / 5]
    let ψ : EuclideanSpace ℝ (Fin 2) → EReal := fun z ↦ ((|z 0| + |z 1| : ℝ) : EReal)
    let xHat : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2 + a, a]
    let I := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
    quadApproxMinimizer grad ψ I x ≠ xHat - x ∧
      (a ≤ 8 / 5 → quadApproxMinimizer grad ψ I x = WithLp.toLp 2 ![-2 * a, -a]) := by
  intro grad ψ xHat x I
  refine ⟨fun heq ↦ ?_, fun ha8 ↦ ?_⟩
  · have hmem := (eq_quadApproxMinimizer_iff (grad := grad) e1Reg_isGammaZero
      MonotoneOperator.isMetricOperator_id).mp heq.symm
    rw [mem_subdifferential_e1Reg_iff] at hmem
    have h0 := hmem.1.2.1 (by simp [x, xHat]); simp [x, xHat, grad] at h0; linarith
  · symm
    rw [eq_quadApproxMinimizer_iff (grad := grad) e1Reg_isGammaZero
      MonotoneOperator.isMetricOperator_id, mem_subdifferential_e1Reg_iff]
    refine ⟨⟨by simp [x, grad]; ring_nf; norm_num, fun _ ↦ by simp [x, grad]; linarith,
      fun hneg ↦ by simp [x] at hneg; linarith⟩,
      ⟨by rw [abs_le]; constructor <;> (simp [x, grad]; linarith),
      fun hpos ↦ by simp [x] at hpos,
      fun hneg ↦ by simp [x] at hneg⟩⟩

/-- Discrepancy 1b (`ex:conv`, `eq:subnorm`, lines 262–265): for `x^t = (2 + a_t, a_t)` with
`a_t > 0`, `a_t → 0`, `H_t = I`, and `p^t = x^{t+1} - x^t`, `∂_p Q_I(p^t; x^t)` is the singleton
`{(a_t + a_{t+1}, a_t + a_{t+1} + 2 / 5)}`, whose norm converges to `2 / 5 ≠ 1`. -/
theorem counterexample_ex1_subdiff_norm_tendsto_two_fifths {a : ℕ → ℝ} (ha_pos : ∀ t, 0 < a t)
    (ha_lim : Tendsto a atTop (𝓝 0)) :
    let grad : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun z ↦ WithLp.toLp 2 ![2 * z 0 - 5, 2 * z 1 - 3 / 5]
    let ψ : EuclideanSpace ℝ (Fin 2) → EReal := fun z ↦ ((|z 0| + |z 1| : ℝ) : EReal)
    let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![2 + a t, a t]
    let p : ℕ → EuclideanSpace ℝ (Fin 2) := fun t ↦ x (t + 1) - x t
    let r : ℕ → EuclideanSpace ℝ (Fin 2) :=
      fun t ↦ WithLp.toLp 2 ![a t + a (t + 1), a t + a (t + 1) + 2 / 5]
    (∀ t, quadApproxSubdiff grad ψ (ContinuousLinearMap.id ℝ _) (x t) (p t) = {r t}) ∧
      Tendsto (fun t ↦ ‖r t‖) atTop (𝓝 (2 / 5 : ℝ)) ∧
      ¬ Tendsto (fun t ↦ ‖r t‖) atTop (𝓝 (1 : ℝ)) := by
  intro grad ψ x p r
  have hsing : ∀ t, quadApproxSubdiff grad ψ (ContinuousLinearMap.id ℝ _) (x t) (p t) =
      {r t} := fun t ↦ by
    ext u
    rw [mem_quadApproxSubdiff_iff e1Reg_isGammaZero MonotoneOperator.isMetricOperator_id,
      mem_subdifferential_e1Reg_iff, mem_singleton_iff]
    have hx1 : x t + p t = x (t + 1) := add_sub_cancel _ _
    have h0pos : 0 < (x t + p t) 0 := by rw [hx1]; simp [x]; linarith [ha_pos (t + 1)]
    have h1pos : 0 < (x t + p t) 1 := by rw [hx1]; simpa [x] using ha_pos (t + 1)
    refine ⟨fun ⟨h0, h1⟩ ↦ ?_, ?_⟩
    · have hv0 := h0.2.1 h0pos; have hv1 := h1.2.1 h1pos
      ext i; fin_cases i
      · simp [x, p, grad, r] at hv0 ⊢; linarith
      · simp [x, p, grad, r] at hv1 ⊢; linarith
    · rintro rfl
      refine ⟨⟨?_, fun _ ↦ ?_, fun h ↦ absurd h0pos (not_lt_of_gt h)⟩,
        ⟨?_, fun _ ↦ ?_, fun h ↦ absurd h1pos (not_lt_of_gt h)⟩⟩ <;>
        simp [x, p, grad, r] <;> ring_nf <;> norm_num
  have hlim_r : Tendsto r atTop (𝓝 (v2 0 (2 / 5))) := by
    have hsum : Tendsto (fun t ↦ a t + a (t + 1)) atTop (𝓝 (0 : ℝ)) := by
      simpa using ha_lim.add (ha_lim.comp (tendsto_add_atTop_nat 1))
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq : Tendsto (fun t ↦ ‖r t - v2 0 (2 / 5)‖ ^ 2) atTop (𝓝 0) := by
      have heq : (fun t ↦ ‖r t - v2 0 (2 / 5)‖ ^ 2) = fun t ↦ 2 * (a t + a (t + 1)) ^ 2 :=
        funext fun t ↦ by rw [norm_sq_r2]; simp [r, v2]; ring
      rw [heq]; simpa using (hsum.pow 2).const_mul (2 : ℝ)
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hsq
  have hnorm_lim : Tendsto (fun t ↦ ‖r t‖) atTop (𝓝 (2 / 5 : ℝ)) := by
    have hval : ‖v2 (0 : ℝ) (2 / 5)‖ = 2 / 5 := by
      rw [← Real.sqrt_sq (norm_nonneg _), norm_v2_sq,
        show (0 : ℝ) ^ 2 + (2 / 5) ^ 2 = (2 / 5) ^ 2 by ring, Real.sqrt_sq (by norm_num)]
    exact hval ▸ hlim_r.norm
  exact ⟨hsing, hnorm_lim, fun h1 ↦ by
    have := tendsto_nhds_unique hnorm_lim h1; norm_num at this⟩

end Ex1Counterexample

/-! ### Section 2: `eq:PG` Right-Hand Inequality (lines 631–635) -/

section Eq12Counterexample

/-- Discrepancy 2 (`eq:PG`, lines 631–635): for `f(x) = (1/8) x²` (`L = 1/4`-smooth, convex),
`Ψ = 0 ∈ Γ₀`, `H = (1/4) I` (`m = M = 1/4`), `τ = 4 = 1 / M`, `x = 4`, `p = 0`, every hypothesis
of `eq:PG` holds, yet `2 m (Q_H(p; x) - Q_H*(x)) = 1 < 16 = (m / M) G^τ_H(p; x)²`
(while the repaired RHS `m M G^τ_H(p; x)² = 1` holds with equality). -/
theorem counterexample_eq12_gradMapping :
    let f : ℝ → ℝ := fun x ↦ (1 / 8 : ℝ) * x ^ 2
    let grad : ℝ → ℝ := fun x ↦ (1 / 4 : ℝ) * x
    let ψ : ℝ → EReal := fun _ ↦ 0
    let m : ℝ := 1 / 4
    let M : ℝ := 1 / 4
    let H : ℝ →L[ℝ] ℝ := m • ContinuousLinearMap.id ℝ ℝ
    let τ : ℝ≥0 := ⟨4, by norm_num⟩
    ConvexOn ℝ Set.univ f ∧ TauCeti.HasLipschitzGrad (1 / 4) f grad ∧ IsGammaZero ψ ∧
      (solutionSet f ψ).Nonempty ∧ MonotoneOperator.IsMetricOperator H m M ∧
      0 < (τ : ℝ) ∧ (τ : ℝ) ≤ 1 / M ∧
      2 * m * (quadApproxReal grad ψ H 4 0 - quadApproxMinVal grad ψ H 4) <
        (m / M) * gradMappingNorm grad ψ H τ 4 0 ^ 2 ∧
      m * M * gradMappingNorm grad ψ H τ 4 0 ^ 2 =
        2 * m * (quadApproxReal grad ψ H 4 0 - quadApproxMinVal grad ψ H 4) := by
  intro f grad ψ m M H τ
  have hΩ : (solutionSet f ψ).Nonempty := ⟨0, by
    rw [mem_solutionSet_iff]; intro y _
    change ((f 0 : ℝ) : EReal) + 0 ≤ ((f y : ℝ) : EReal) + 0
    simp only [add_zero, EReal.coe_le_coe_iff, f]; nlinarith⟩
  have hH : MonotoneOperator.IsMetricOperator H m M := isMetricOperator_smul_id_ce (by norm_num)
  have hτ : (τ : ℝ) = 4 := rfl
  have hτ_pos : (0 : ℝ≥0) < τ := by exact_mod_cast (by rw [hτ]; norm_num : (0 : ℝ) < (τ : ℝ))
  have hpStar : quadApproxMinimizer grad ψ H 4 = -4 := by
    symm; rw [eq_quadApproxMinimizer_iff (grad := grad) isGammaZero_zero_fun hH,
      mem_subdifferential_zero_fun_iff]; simp [grad, H, m]
  have hQmin : quadApproxMinVal grad ψ H 4 = -2 := by
    rw [quadApproxMinVal_def, hpStar, quadApproxReal_def]
    simp [grad, ψ, H, m]; ring
  have hG : gradMappingNorm grad ψ H τ 4 0 = 4 := by
    rw [gradMappingNorm_def, proxGradPoint_def, proximalMap_zero_fun hτ_pos]
    simp [grad, H, m, hτ]
  refine ⟨convexOn_mul_sq (by norm_num), hasLipschitzGrad_quad (by norm_num) (by norm_num),
    isGammaZero_zero_fun, hΩ, hH, by rw [hτ]; norm_num, by rw [hτ]; norm_num [M],
    by rw [quadApproxReal_zero, hQmin, hG]; norm_num [m, M],
    by rw [quadApproxReal_zero, hQmin, hG]; norm_num [m, M]⟩

end Eq12Counterexample

/-! ### Section 3: Theorem 4, Part 3 (`thm:rate`, `eq:sublinear`, lines 1283–1296) -/

section Thm4Counterexample

/-- Discrepancy 3 (`thm:rate`, `eq:sublinear`, lines 1283–1296): on `ℝ` with `f(x) = (1/20) x²`,
`Ψ = 0 ∈ Γ₀`, `H_t = I`, `η = 0`, `γ = β = 1/2`, `θ = 0`, `ξ = 1`, `ζ = 1/5`, `x^t = (9/10)^t`,
`p^t = -(1/10) x^t`, and `α_t = 1`, every standing hypothesis of Theorem 4 holds and `eq:bound`
fails at `t₀ = 0`, yet at `t = 2 > t₀`, `δ_2 / δ_0 = 6561 / 10000 > 1 / 2`, violating
`eq:sublinear`. -/
theorem counterexample_thm4_part3 :
    let f : ℝ → ℝ := fun x ↦ (1 / 20 : ℝ) * x ^ 2
    let grad : ℝ → ℝ := fun x ↦ (1 / 10 : ℝ) * x
    let ψ : ℝ → EReal := fun _ ↦ 0
    let H : ℕ → ℝ →L[ℝ] ℝ := fun _ ↦ ContinuousLinearMap.id ℝ ℝ
    let x : ℕ → ℝ := fun t ↦ (9 / 10 : ℝ) ^ t
    let p : ℕ → ℝ := fun t ↦ -(1 / 10 : ℝ) * x t
    let α : ℕ → ℝ := fun _ ↦ 1
    (solutionSet f ψ).Nonempty ∧ ConvexOn ℝ Set.univ f ∧
      TauCeti.HasLipschitzGrad (1 / 10) f grad ∧ IsGammaZero ψ ∧
      (∀ t, MonotoneOperator.IsMetricOperator (H t) 1 1) ∧
      (∀ t, SatisfiesMultiplicativeInexact grad ψ (H t) (x t) (p t) 0) ∧
      (∀ t, IsBacktrackingStep f ψ grad (H t) (1 / 2) (1 / 2) (x t) (p t) (α t)) ∧
      (∀ t, x (t + 1) = x t + α t • p t) ∧
      SatisfiesSharpness f ψ (1 / 5) 1 0 ∧ x 0 ∈ levelSet f ψ 1 ∧
      objGap f ψ (x 0) ≤ ((1 / 5 : ℝ) ^ 2 / 1) ^ (1 / (2 * (0 : ℝ) - 1)) ∧
      ((1 - 2 * (0 : ℝ)) * ∑ i ∈ Finset.Ico 0 2, α i) ^ (-(1 / (1 - 2 * (0 : ℝ)))) <
        objGap f ψ (x 2) / objGap f ψ (x 0) := by
  intro f grad ψ H x p α
  have h0sol : (0 : ℝ) ∈ solutionSet f ψ := by
    rw [mem_solutionSet_iff]; intro y _
    change ((f 0 : ℝ) : EReal) + 0 ≤ ((f y : ℝ) : EReal) + 0
    simp only [add_zero, EReal.coe_le_coe_iff, f]; nlinarith
  have hsol_eq : solutionSet f ψ = {0} := by
    ext y; rw [mem_singleton_iff]
    refine ⟨fun hy ↦ ?_, fun hy ↦ hy ▸ h0sol⟩
    have hle := (mem_solutionSet_iff.mp hy) (mem_univ 0)
    change ((f y : ℝ) : EReal) + 0 ≤ ((f 0 : ℝ) : EReal) + 0 at hle
    simp only [add_zero, EReal.coe_le_coe_iff, f] at hle; nlinarith
  have hFmin : compositeMinVal f ψ = 0 := by
    rw [compositeMinVal_eq_of_mem_solutionSet isGammaZero_zero_fun h0sol]
    simp [TauCeti.compositeObj_def, f]
  have hgap : ∀ z : ℝ, objGap f ψ z = (1 / 20 : ℝ) * z ^ 2 := fun z ↦ by
    rw [objGap_apply, hFmin]; simp [TauCeti.compositeObj_def, f, ψ]
  have hH : ∀ t, MonotoneOperator.IsMetricOperator (H t) 1 1 := fun _ ↦
    MonotoneOperator.isMetricOperator_id
  have hpStar : ∀ t, quadApproxMinimizer grad ψ (H t) (x t) = p t := fun t ↦ by
    symm; rw [eq_quadApproxMinimizer_iff (grad := grad) isGammaZero_zero_fun (hH t),
      mem_subdifferential_zero_fun_iff]; simp [grad, H, p]
  refine ⟨⟨0, h0sol⟩, convexOn_mul_sq (by norm_num),
    hasLipschitzGrad_quad (by norm_num) (by norm_num), isGammaZero_zero_fun, hH,
    fun t ↦ by
      rw [satisfiesMultiplicativeInexact_iff, quadApproxMinVal_def, hpStar t]
      exact ⟨EReal.coe_ne_top 0, EReal.coe_ne_top 0, by simp⟩,
    fun t ↦ by
      rw [isBacktrackingStep_iff]
      refine ⟨0, by simp [α], ?_, fun j hj ↦ absurd hj (Nat.not_lt_zero j)⟩
      rw [pow_zero, satisfiesArmijo_iff]
      refine ⟨EReal.coe_ne_top 0, EReal.coe_ne_top 0, ?_⟩
      rw [TauCeti.erealCompositeObj_def, TauCeti.erealCompositeObj_def]
      simp only [ψ, add_zero, ← EReal.coe_add, EReal.coe_le_coe_iff, quadApproxReal_def,
        EReal.toReal_zero, inner_real_eq_mul, H, ContinuousLinearMap.id_apply, one_smul, grad, p, f]
      nlinarith [sq_nonneg (x t)],
    fun t ↦ by simp only [x, p, α, one_smul, pow_succ]; ring,
    by rw [satisfiesSharpness_iff]; refine ⟨by norm_num, by norm_num, fun z hz ↦ ?_⟩
       rw [mem_levelSet_iff, hgap] at hz
       rw [hsol_eq, Metric.infDist_singleton, dist_zero_right, Real.norm_eq_abs, Real.rpow_zero]
       nlinarith [sq_abs z, abs_nonneg z],
    by rw [mem_levelSet_iff, hgap]; exact ⟨EReal.coe_ne_top 0, by simp [x]; norm_num⟩,
    by rw [hgap]; simp only [x, pow_zero]; norm_num [Real.rpow_neg_one],
    by rw [hgap, hgap, Finset.sum_Ico_eq_sum_range]
       simp only [α, x, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Nat.sub_zero,
         Nat.cast_ofNat]; norm_num [Real.rpow_neg_one]⟩

end Thm4Counterexample

/-! ### Section 4: Lemma 3 (`lemma:Hbound`, lines 1589–1621) -/

section Lemma3Counterexample

/-- Discrepancy 4a (`lemma:Hbound`, Variant 1, `eq:enlarge1`, line 1614): when `L = 1/4`, `m = 2`,
`β = 1/2` (`L < β m`), all hypotheses hold and Armijo succeeds at round `k = 0`, yet the printed
real ceiling `⌈log_{β⁻¹}(L / m)⌉ = -3` is strictly negative and cannot upper-bound any `k : ℕ`. -/
theorem counterexample_lemma3_variant1_neg_ceil :
    let f : ℝ → ℝ := fun x ↦ (1 / 8 : ℝ) * x ^ 2
    let grad : ℝ → ℝ := fun x ↦ (1 / 4 : ℝ) * x
    let ψ : ℝ → EReal := fun _ ↦ 0
    let H₀ : ℝ →L[ℝ] ℝ := (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
    let L : ℝ := 1 / 4
    let m : ℝ := 2
    let β : ℝ := 1 / 2
    TauCeti.HasLipschitzGrad L f grad ∧ 0 < L ∧ IsGammaZero ψ ∧
      MonotoneOperator.IsMetricOperator H₀ m m ∧ 0 < β ∧ β < 1 ∧
      SatisfiesArmijo f ψ grad H₀ (1 / 2) 1 0 1 ∧
      Int.ceil (Real.log (L / m) / Real.log β⁻¹) = -3 ∧
      ∀ k : ℕ, Int.ceil (Real.log (L / m) / Real.log β⁻¹) < (k : ℤ) := by
  intro f grad ψ H₀ L m β
  have hceil : Int.ceil (Real.log (L / m) / Real.log β⁻¹) = -3 := by
    have h2 : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
    have hlog : Real.log (L / m) / Real.log β⁻¹ = ((-3 : ℤ) : ℝ) := by
      rw [show L / m = (2 : ℝ) ^ (-3 : ℤ) by norm_num [L, m],
        show β⁻¹ = (2 : ℝ) by norm_num [β], Real.log_zpow]; field_simp [h2]
    rw [hlog, Int.ceil_intCast]
  refine ⟨hasLipschitzGrad_quad (by norm_num) (by norm_num), by norm_num [L], isGammaZero_zero_fun,
    isMetricOperator_smul_id_ce (by norm_num), by norm_num [β], by norm_num [β], ?_, hceil,
    fun k ↦ by omega⟩
  rw [satisfiesArmijo_iff, quadApproxReal_zero]; simp [TauCeti.erealCompositeObj_def, ψ]

/-- Discrepancy 4b (`lemma:Hbound`, Variant 2, `eq:enlarge2`, line 1619): when `L = 1/8`, `β = 1/2`
(`L < β²`), `H₀ = 0 ⪰ 0`, all hypotheses hold and Armijo succeeds at round `k = 0`, yet
`1 + ⌈log_{β⁻¹}(L)⌉ = -2 < 0 ≤ k` for every `k : ℕ`. -/
theorem counterexample_lemma3_variant2_neg_ceil :
    let f : ℝ → ℝ := fun x ↦ (1 / 16 : ℝ) * x ^ 2
    let grad : ℝ → ℝ := fun x ↦ (1 / 8 : ℝ) * x
    let ψ : ℝ → EReal := fun _ ↦ 0
    let H₀ : ℝ →L[ℝ] ℝ := 0
    let L : ℝ := 1 / 8
    let β : ℝ := 1 / 2
    TauCeti.HasLipschitzGrad L f grad ∧ 0 < L ∧ IsGammaZero ψ ∧
      H₀.toLinearMap.IsSymmetric ∧ (∀ v : ℝ, 0 ≤ ⟪v, H₀ v⟫_ℝ) ∧ 0 < β ∧ β < 1 ∧
      SatisfiesArmijo f ψ grad (additiveEnlargeMetric H₀ β 0) (1 / 2) 1 0 1 ∧
      1 + Int.ceil (Real.log L / Real.log β⁻¹) = -2 ∧
      ∀ k : ℕ, 1 + Int.ceil (Real.log L / Real.log β⁻¹) < (k : ℤ) := by
  intro f grad ψ H₀ L β
  have hceil : 1 + Int.ceil (Real.log L / Real.log β⁻¹) = -2 := by
    have h2 : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
    have hlog : Real.log L / Real.log β⁻¹ = ((-3 : ℤ) : ℝ) := by
      rw [show L = (2 : ℝ) ^ (-3 : ℤ) by norm_num [L],
        show β⁻¹ = (2 : ℝ) by norm_num [β], Real.log_zpow]; field_simp [h2]
    rw [hlog, Int.ceil_intCast]; norm_num
  refine ⟨hasLipschitzGrad_quad (by norm_num) (by norm_num), by norm_num [L], isGammaZero_zero_fun,
    fun _ _ ↦ by simp [H₀], fun _ ↦ by simp [H₀], by norm_num [β], by norm_num [β], ?_, hceil,
    fun k ↦ by omega⟩
  rw [satisfiesArmijo_iff, quadApproxReal_zero]; simp [TauCeti.erealCompositeObj_def, ψ]

end Lemma3Counterexample

end Papers.arxiv_2012_02522
