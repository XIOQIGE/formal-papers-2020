module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamas G. Molnar, Andrew W. Singletary,
   Gabor Orosz, Aaron D. Ames, "Safety-Critical Control of Compartmental Epidemiological Models
   with Measurement Delays", arXiv:2009.10262 (v2), https://arxiv.org/abs/2009.10262, DOI:
   https://doi.org/10.1109/LCSYS.2020.3040948. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2009_10262.CompartmentalModel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Input-to-State Safety Under Measurement Delays and Predictor Feedback

Formalizes Section IV of Molnár, Singletary, Orosz, and Ames (`arXiv:2009.10262v2`):
the state prediction error (Eq. (29)), the induced input disturbance (Eq. (30)), Lipschitz
disturbance bounds, the inflated barrier function and safe set (Eqs. (32)–(33)), input-to-state
safety under bounded prediction error (**Theorem 4**, Eqs. (32)–(35)), and exact state recovery
for model-based predictor feedback over the delay horizon `[t - τ, t]` (**Example 4**, Eq. (36)).

## Main declarations

* `Papers.arxiv_2009_10262.predictionError`,
  `Papers.arxiv_2009_10262.inputDisturbance`: state prediction error `x_p - x` and
  controller input disturbance `A x_p - A x`.
* `Papers.arxiv_2009_10262.inputDisturbance_abs_le_of_lipschitz`: Lipschitz bound
  `|A x_p - A x| ≤ c * ε` from `‖x_p - x‖ ≤ ε`.
* `Papers.arxiv_2009_10262.inflatedBarrier`,
  `Papers.arxiv_2009_10262.inflatedSafeSet`: disturbance-inflated barrier `h_d` and
  superlevel set `S_d`.
* `Papers.arxiv_2009_10262.predictor_feedback_issf`,
  `Papers.arxiv_2009_10262.predictor_feedback_issf_of_lipschitz`: **Theorem 4**, forward
  invariance of `S_d` under bounded input disturbance and Lipschitz predictor feedback.
* `Papers.arxiv_2009_10262.IsPredictorTrajectory`,
  `Papers.arxiv_2009_10262.model_predictor_exact_of_locallyLipschitz`: **Example 4**,
  exactness of model-based delay prediction when the closed-loop vector field is locally
  Lipschitz.

## Source correspondence

- `arXiv:2009.10262v2` (`lcss_acc.tex`), Section IV: Eqs. (29)–(31), Theorem 4 (Eqs. (32)–(35)),
  and Example 4 (Eq. (36)).
-/

@[expose] public section

open Filter Set

namespace Papers.arxiv_2009_10262

/-! ## 1. Prediction Error and Input Disturbance -/

/-- State prediction error `e = x_p - x` between predicted state `x_p` and true state `x`
(Eq. (29)). -/
def predictionError {E : Type*} [Sub E] (xp x : E) : E :=
  xp - x

theorem predictionError_def {E : Type*} [Sub E] (xp x : E) :
    predictionError xp x = xp - x := rfl

@[simp]
theorem predictionError_apply {E : Type*} [Sub E] (xp x : E) :
    predictionError xp x = xp - x := rfl

theorem predictionError_self {E : Type*} [AddGroup E] (x : E) :
    predictionError x x = 0 :=
  sub_self x

/-- Input disturbance `d = A(x_p) - A(x)` induced by evaluating feedback controller `A` at the
predicted state `x_p` instead of the true state `x` (Eq. (30)). -/
def inputDisturbance {E : Type*} (A : E → ℝ) (xp x : E) : ℝ :=
  A xp - A x

theorem inputDisturbance_def {E : Type*} (A : E → ℝ) (xp x : E) :
    inputDisturbance A xp x = A xp - A x := rfl

@[simp]
theorem inputDisturbance_apply {E : Type*} (A : E → ℝ) (xp x : E) :
    inputDisturbance A xp x = A xp - A x := rfl

theorem inputDisturbance_self {E : Type*} (A : E → ℝ) (x : E) :
    inputDisturbance A x x = 0 :=
  sub_self (A x)

/-- If `A : E → ℝ` is globally `c`-Lipschitz and the prediction error satisfies
`‖predictionError xp x‖ ≤ ε`, then `|inputDisturbance A xp x| ≤ c * ε`. -/
theorem inputDisturbance_abs_le_of_lipschitz {E : Type*} [SeminormedAddCommGroup E]
    {c : NNReal} {A : E → ℝ} (hA : LipschitzWith c A) {xp x : E} {ε : ℝ}
    (herr : ‖predictionError xp x‖ ≤ ε) :
    |inputDisturbance A xp x| ≤ (c : ℝ) * ε := by
  have hdist : dist (A xp) (A x) ≤ (c : ℝ) * dist xp x := hA.dist_le_mul xp x
  rw [Real.dist_eq, dist_eq_norm] at hdist
  exact hdist.trans (mul_le_mul_of_nonneg_left herr c.coe_nonneg)

/-! ## 2. Disturbance-Inflated Barrier Function and Safe Set -/

/-- Disturbance-inflated barrier function `h_d(x) = h(x) + (δ / α) * M_g` (Eq. (33)),
where `δ ≥ 0` bounds the input disturbance, `α > 0` is the class-`𝒦` gain, and `M_g ≥ 0`
bounds `|g_i(w)|` on the domain of interest. -/
noncomputable def inflatedBarrier {E : Type*} (h : E → ℝ) (δ α Mg : ℝ) (x : E) : ℝ :=
  h x + (δ / α) * Mg

theorem inflatedBarrier_def {E : Type*} (h : E → ℝ) (δ α Mg : ℝ) (x : E) :
    inflatedBarrier h δ α Mg x = h x + (δ / α) * Mg := rfl

@[simp]
theorem inflatedBarrier_apply {E : Type*} (h : E → ℝ) (δ α Mg : ℝ) (x : E) :
    inflatedBarrier h δ α Mg x = h x + (δ / α) * Mg := rfl

/-- Inflated safe set `𝒮_d = {x | h_d(x) ≥ 0}` associated to `inflatedBarrier h δ α Mg`
(Eqs. (32)–(33)). -/
noncomputable def inflatedSafeSet {E : Type*} (h : E → ℝ) (δ α Mg : ℝ) : Set E :=
  safeSet (inflatedBarrier h δ α Mg)

theorem inflatedSafeSet_def {E : Type*} (h : E → ℝ) (δ α Mg : ℝ) :
    inflatedSafeSet h δ α Mg = safeSet (inflatedBarrier h δ α Mg) := rfl

@[simp]
theorem mem_inflatedSafeSet_iff {E : Type*} {h : E → ℝ} {δ α Mg : ℝ} {x : E} :
    x ∈ inflatedSafeSet h δ α Mg ↔ 0 ≤ h x + (δ / α) * Mg := Iff.rfl

/-- For `δ ≥ 0`, `α > 0`, and `M_g ≥ 0`, the nominal safe set `𝒮` is contained in the
disturbance-inflated safe set `𝒮_d` (Theorem 4). -/
theorem safeSet_subset_inflatedSafeSet {E : Type*} (h : E → ℝ) {δ α Mg : ℝ}
    (hδ : 0 ≤ δ) (hα : 0 < α) (hMg : 0 ≤ Mg) :
    safeSet h ⊆ inflatedSafeSet h δ α Mg := by
  intro x hx
  have hnonneg : 0 ≤ (δ / α) * Mg := mul_nonneg (div_nonneg hδ hα.le) hMg
  rw [mem_inflatedSafeSet_iff]
  rw [mem_safeSet_iff] at hx
  linarith

/-- When the disturbance bound vanishes (`δ = 0`), the inflated safe set `𝒮_d` recovers the
nominal safe set `𝒮`. -/
@[simp]
theorem inflatedSafeSet_zero {E : Type*} (h : E → ℝ) (α Mg : ℝ) :
    inflatedSafeSet h 0 α Mg = safeSet h := by
  ext x
  simp

/-- Monotonicity of the inflated safe set with respect to the disturbance bound `δ`. -/
theorem inflatedSafeSet_mono_disturbance {E : Type*} (h : E → ℝ) {δ₁ δ₂ α Mg : ℝ}
    (hδ : δ₁ ≤ δ₂) (hα : 0 < α) (hMg : 0 ≤ Mg) :
    inflatedSafeSet h δ₁ α Mg ⊆ inflatedSafeSet h δ₂ α Mg := by
  intro x hx
  rw [mem_inflatedSafeSet_iff] at hx ⊢
  have hle : (δ₁ / α) * Mg ≤ (δ₂ / α) * Mg :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hδ hα.le) hMg
  linarith

/-! ## 3. Theorem 4: Input-to-State Safety Under Measurement Delays -/

/-- **Theorem 4**: For the disturbed closed-loop compartmental system
`\dot{w} = f(w) + g(w)(u + d)`, `\dot{z} = q(w) + r(z)` (Eq. (31)),
suppose on a domain `Ω` the control gain satisfies `|g_i(w)| ≤ M_g`, the nominal control input
`u(t)` satisfies the safety inequality `-φ_i(w(t)) - g_i(w(t)) u(t) ≥ 0` (Eq. (11)), and the
disturbance satisfies `|d(t)| ≤ δ` for all `t ≥ 0`. Then the inflated safe set `𝒮_d`
(Eqs. (32)–(33)) for `h(x) = C - w_i` is forward invariant: if `x(0) ∈ 𝒮_d`, then `x(t) ∈ 𝒮_d`
for all `t ≥ 0`. -/
theorem predictor_feedback_issf {n m : ℕ} (sys : CompartmentalSystem n m) (i : Fin n)
    {C α δ Mg : ℝ} (hα : 0 < α) (hδ : 0 ≤ δ) (hMg : 0 ≤ Mg)
    {u d : ℝ → ℝ} {Ω : Set ((Fin n → ℝ) × (Fin m → ℝ))}
    {x₀ : (Fin n → ℝ) × (Fin m → ℝ)} {x : ℝ → (Fin n → ℝ) × (Fin m → ℝ)}
    (hx : ODE.IsGlobalODESolutionIci (sys.disturbedField u d) x₀ x)
    (hxΩ : ∀ t, 0 ≤ t → x t ∈ Ω)
    (hg_bound : ∀ y ∈ Ω, |sys.g y.1 i| ≤ Mg)
    (hsafe : ∀ t, 0 ≤ t →
      0 ≤ -(sys.f (x t).1 i - α * (C - (x t).1 i)) - sys.g (x t).1 i * u t)
    (hd_bound : ∀ t, 0 ≤ t → |d t| ≤ δ)
    (hx₀ : x₀ ∈ inflatedSafeSet (multiplicativeBarrier i C) δ α Mg) :
    ∀ t, 0 ≤ t → x t ∈ inflatedSafeSet (multiplicativeBarrier i C) δ α Mg := by
  let gBar : (Fin n → ℝ) × (Fin m → ℝ) → ℝ := fun y ↦ y.1 i - C
  let dEff : ℝ → ℝ := fun s ↦ sys.g (x s).1 i * d s
  let g' : ℝ → ℝ := fun s ↦ (sys.disturbedField u d s (x s)).1 i
  have hg_cont : ContinuousOn (gBar ∘ x) (Ici 0) :=
    (((continuous_apply i).comp continuous_fst).sub continuous_const).comp_continuousOn
      hx.continuousOn
  have hg_deriv : ∀ s, 0 ≤ s → HasDerivWithinAt (gBar ∘ x) (g' s) (Ici s) s := by
    intro s hs
    have hxs : HasDerivWithinAt x (sys.disturbedField u d s (x s)) (Ici s) s :=
      (hx.hasDerivWithinAt hs).mono (Ici_subset_Ici.mpr hs)
    let L : ((Fin n → ℝ) × (Fin m → ℝ)) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin m → ℝ))
    simpa [gBar, g', L, Function.comp_def] using
      (L.hasFDerivAt.comp_hasDerivWithinAt s hxs).sub_const C
  have hg_le : ∀ s, 0 ≤ s → g' s ≤ -α * gBar (x s) + dEff s := by
    intro s hs
    have hs_safe := hsafe s hs
    dsimp only [g', gBar, dEff]
    rw [CompartmentalSystem.disturbedField_fst]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring_nf at hs_safe ⊢
    linarith
  have hd_le : ∀ s, 0 ≤ s → |dEff s| ≤ Mg * δ := by
    intro s hs
    dsimp only [dEff]
    rw [abs_mul]
    exact mul_le_mul (hg_bound (x s) (hxΩ s hs)) (hd_bound s hs) (abs_nonneg _) hMg
  have hx0_le : max (gBar (x 0)) 0 ≤ (δ / α) * Mg := by
    rw [hx.apply_zero]
    rw [mem_inflatedSafeSet_iff, multiplicativeBarrier_apply] at hx₀
    refine max_le ?_ (mul_nonneg (div_nonneg hδ hα.le) hMg)
    dsimp only [gBar]
    linarith
  intro t ht
  have hbound := ODE.issf_barrier_bound hα hg_cont hg_deriv hg_le hd_le ht
  have hmul : max (gBar (x 0)) 0 * Real.exp (-α * t) ≤ ((δ / α) * Mg) * Real.exp (-α * t) :=
    mul_le_mul_of_nonneg_right hx0_le (Real.exp_pos _).le
  rw [mem_inflatedSafeSet_iff, multiplicativeBarrier_apply]
  dsimp only [gBar] at hbound hmul
  have hexp_cancel :
      ((δ / α) * Mg) * Real.exp (-α * t) + (Mg * δ) / α * (1 - Real.exp (-α * t)) =
        (δ / α) * Mg := by
    ring
  linarith

/-- Corollary of Theorem 4 for predictor feedback `u(t) + d(t) = A(x_p(t))`
when `A` is globally `c`-Lipschitz and the prediction error satisfies `‖x_p(t) - x(t)‖ ≤ ε`
for all `t ≥ 0`: taking `δ = c * ε`, the inflated safe set `𝒮_d` is forward invariant. -/
theorem predictor_feedback_issf_of_lipschitz {n m : ℕ} (sys : CompartmentalSystem n m) (i : Fin n)
    {C α Mg ε : ℝ} {c : NNReal} (hα : 0 < α) (hMg : 0 ≤ Mg) (hε : 0 ≤ ε)
    (A : (Fin n → ℝ) × (Fin m → ℝ) → ℝ) (hA : LipschitzWith c A)
    {Ω : Set ((Fin n → ℝ) × (Fin m → ℝ))}
    {x₀ : (Fin n → ℝ) × (Fin m → ℝ)} {x xp : ℝ → (Fin n → ℝ) × (Fin m → ℝ)}
    (hx : ODE.IsGlobalODESolutionIci
      (sys.disturbedField (fun t ↦ A (x t)) (fun t ↦ inputDisturbance A (xp t) (x t))) x₀ x)
    (hxΩ : ∀ t, 0 ≤ t → x t ∈ Ω)
    (hg_bound : ∀ y ∈ Ω, |sys.g y.1 i| ≤ Mg)
    (hsafe : ∀ t, 0 ≤ t →
      0 ≤ -(sys.f (x t).1 i - α * (C - (x t).1 i)) - sys.g (x t).1 i * A (x t))
    (herr : ∀ t, 0 ≤ t → ‖predictionError (xp t) (x t)‖ ≤ ε)
    (hx₀ : x₀ ∈ inflatedSafeSet (multiplicativeBarrier i C) ((c : ℝ) * ε) α Mg) :
    ∀ t, 0 ≤ t → x t ∈ inflatedSafeSet (multiplicativeBarrier i C) ((c : ℝ) * ε) α Mg :=
  predictor_feedback_issf sys i hα (mul_nonneg c.coe_nonneg hε) hMg hx hxΩ hg_bound hsafe
    (fun t ht ↦ inputDisturbance_abs_le_of_lipschitz hA (herr t ht)) hx₀

/-! ## 4. Example 4: Model-Based Predictor Feedback -/

/-- Model-based delay predictor trajectory `x_p : ℝ → ℝ^{n+m}` (Example 4, Eq. (36)):
starting from the delayed measurement `x_p(t - τ) = x_delayed` with `τ ≥ 0`, `x_p` integrates
the delay-free closed-loop dynamics `\dot{w}_p(θ) = f(w_p(θ)) + g(w_p(θ)) A(x_p(θ))`,
`\dot{z}_p(θ) = q(w_p(θ)) + r(z_p(θ))` over `θ ∈ [t - τ, t]`. -/
def IsPredictorTrajectory {n m : ℕ} (sys : CompartmentalSystem n m)
    (A : (Fin n → ℝ) × (Fin m → ℝ) → ℝ) (t τ : ℝ)
    (x_delayed : (Fin n → ℝ) × (Fin m → ℝ))
    (xp : ℝ → (Fin n → ℝ) × (Fin m → ℝ)) : Prop :=
  0 ≤ τ ∧ xp (t - τ) = x_delayed ∧
    ∀ θ ∈ Icc (t - τ) t, HasDerivWithinAt xp (sys.closedLoopField A (xp θ)) (Icc (t - τ) t) θ

theorem isPredictorTrajectory_def {n m : ℕ} (sys : CompartmentalSystem n m)
    (A : (Fin n → ℝ) × (Fin m → ℝ) → ℝ) (t τ : ℝ)
    (x_delayed : (Fin n → ℝ) × (Fin m → ℝ))
    (xp : ℝ → (Fin n → ℝ) × (Fin m → ℝ)) :
    IsPredictorTrajectory sys A t τ x_delayed xp =
      (0 ≤ τ ∧ xp (t - τ) = x_delayed ∧
        ∀ θ ∈ Icc (t - τ) t,
          HasDerivWithinAt xp (sys.closedLoopField A (xp θ)) (Icc (t - τ) t) θ) := rfl

@[simp]
theorem isPredictorTrajectory_iff {n m : ℕ} {sys : CompartmentalSystem n m}
    {A : (Fin n → ℝ) × (Fin m → ℝ) → ℝ} {t τ : ℝ}
    {x_delayed : (Fin n → ℝ) × (Fin m → ℝ)}
    {xp : ℝ → (Fin n → ℝ) × (Fin m → ℝ)} :
    IsPredictorTrajectory sys A t τ x_delayed xp ↔
      0 ≤ τ ∧ xp (t - τ) = x_delayed ∧
        ∀ θ ∈ Icc (t - τ) t,
          HasDerivWithinAt xp (sys.closedLoopField A (xp θ)) (Icc (t - τ) t) θ := Iff.rfl

private lemma isLocalForwardODESol_shift_of_Icc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {v : E → E} {Ω : Set E} {t τ : ℝ} {x_delayed : E} {x : ℝ → E}
    (hτ : 0 ≤ τ) (hx0 : x (t - τ) = x_delayed) (hxΩ : ∀ θ ∈ Icc (t - τ) t, x θ ∈ Ω)
    (hxd : ∀ θ ∈ Icc (t - τ) t, HasDerivWithinAt x (v (x θ)) (Icc (t - τ) t) θ) :
    ODE.IsLocalForwardODESol v Ω x_delayed τ (fun s ↦ x ((t - τ) + s)) := by
  rw [ODE.isLocalForwardODESol_iff]
  refine ⟨hτ, by simp [hx0], ?_, ?_⟩
  · intro s hs
    apply hxΩ
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  · intro s hs
    have hθ : (t - τ) + s ∈ Icc (t - τ) t := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hφ : HasDerivWithinAt (fun r : ℝ ↦ (t - τ) + r) 1 (Icc 0 τ) s := by
      simpa using (hasDerivWithinAt_id s (Icc 0 τ)).const_add (t - τ)
    have hmaps : MapsTo (fun r : ℝ ↦ (t - τ) + r) (Icc 0 τ) (Icc (t - τ) t) := by
      intro r hr
      exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
    simpa [Function.comp_def] using (hxd ((t - τ) + s) hθ).scomp s hφ hmaps

/-- **Example 4** (Eq. (36)): When the delay-free closed-loop vector field
`sys.closedLoopField A` is locally Lipschitz on `Ω` and both the true trajectory `x` and the
model-based predictor trajectory `x_p` solve the closed-loop ODE inside `Ω` on `[t - τ, t]`
from the same delayed measurement `x(t - τ) = x_delayed`, the predicted state matches the true
state exactly (`x_p(t) = x(t)`), so both the prediction error and input disturbance vanish. -/
theorem model_predictor_exact_of_locallyLipschitz {n m : ℕ} (sys : CompartmentalSystem n m)
    (A : (Fin n → ℝ) × (Fin m → ℝ) → ℝ) {Ω : Set ((Fin n → ℝ) × (Fin m → ℝ))}
    (hLip : LocallyLipschitzOn Ω (sys.closedLoopField A))
    {t τ : ℝ} {x_delayed : (Fin n → ℝ) × (Fin m → ℝ)}
    {x xp : ℝ → (Fin n → ℝ) × (Fin m → ℝ)}
    (hτ : 0 ≤ τ) (hx_init : x (t - τ) = x_delayed)
    (hxΩ : ∀ θ ∈ Icc (t - τ) t, x θ ∈ Ω)
    (hxd : ∀ θ ∈ Icc (t - τ) t,
      HasDerivWithinAt x (sys.closedLoopField A (x θ)) (Icc (t - τ) t) θ)
    (hxp : IsPredictorTrajectory sys A t τ x_delayed xp)
    (hxpΩ : ∀ θ ∈ Icc (t - τ) t, xp θ ∈ Ω) :
    xp t = x t ∧ predictionError (xp t) (x t) = 0 ∧ inputDisturbance A (xp t) (x t) = 0 := by
  have hx_sol : ODE.IsLocalForwardODESol (sys.closedLoopField A) Ω x_delayed τ
      (fun s ↦ x ((t - τ) + s)) :=
    isLocalForwardODESol_shift_of_Icc hτ hx_init hxΩ hxd
  have hxp_sol : ODE.IsLocalForwardODESol (sys.closedLoopField A) Ω x_delayed τ
      (fun s ↦ xp ((t - τ) + s)) :=
    isLocalForwardODESol_shift_of_Icc hxp.1 hxp.2.1 hxpΩ hxp.2.2
  have heq := ODE.eqOn_Icc_of_locallyLipschitzOn hLip hxp_sol hx_sol (right_mem_Icc.mpr hτ)
  have hxpt : xp t = x t := by simpa [sub_add_cancel] using heq
  exact ⟨hxpt, by simp [hxpt], by simp [hxpt]⟩

/-! ## 5. Concrete SIR Inflated Safe Set Instantiation -/

/-- Non-degenerate US COVID-19 SIR state witness belonging to both the nominal safe set
`I ≤ 200000` and the disturbance-inflated safe set for any `δ ≥ 0`, `α > 0`, and `M_g ≥ 0`. -/
theorem usCovidSIR_mem_inflatedSafeSet {δ α Mg : ℝ} (hδ : 0 ≤ δ) (hα : 0 < α) (hMg : 0 ≤ Mg) :
    ((![30 * 10 ^ 6, 100000] : Fin 2 → ℝ), (![2900000] : Fin 1 → ℝ)) ∈
      inflatedSafeSet (multiplicativeBarrier 1 200000) δ α Mg := by
  refine safeSet_subset_inflatedSafeSet (multiplicativeBarrier 1 200000) hδ hα hMg ?_
  rw [mem_safeSet_iff, multiplicativeBarrier_apply]
  norm_num

end Papers.arxiv_2009_10262
