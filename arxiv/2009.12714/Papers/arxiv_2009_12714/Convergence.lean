module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vu Thai Luan, "Efficient exponential
   Runge--Kutta methods of high order: construction and implementation", arXiv:2009.12714v1,
   https://arxiv.org/abs/2009.12714. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2009_12714.SemigroupBounds

import PaperLib.Analysis.ODE.RosenbrockLinearization
import PaperLib.Analysis.SectorialCalculus.ParabolicSmoothing
import PaperLib.NumericalAnalysis.TimeIntegration.DiscreteGronwall
import PaperLib.NumericalAnalysis.TimeIntegration.ExponentialIntegrator.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import all Papers.arxiv_2009_12714.Defs

/-!
# Semigroup Strip Smoothness, Taylor Bounds, and Stage Expansions

Formalizes the technical convergence prerequisites for Section 3 (Theorem 3.1) of Vu Thai Luan,
*"Efficient exponential Runge--Kutta methods of high order: construction and implementation"*
(`arXiv:2009.12714v1`, BIT Numer. Math. 61 (2021), DOI `10.1007/s10543-020-00834-z`): Assumptions
1–2 (`IsMildSolutionOn`, `StripSmoothness`, `strip_lipschitz`, `strip_taylor1`, `strip_taylor2`),
defect-remainder master identities (`step_master_eq`), stage defect remainder estimates
(`stageDefectRem_{01,2,3,4}_le`), Duhamel remainder estimate (`norm_stepDuhRem_le`), and the
exact-start stage closeness and Taylor expansion theorem up to order 5
(`stage_exact_close_and_expansion`).
-/

public section

namespace Papers.arxiv_2009_12714

open Filter MeasureTheory NormedSpace NumericalAnalysis TauCeti.Semigroups
open scoped BigOperators Topology

universe u

section Assumptions

/-- Mild solution predicate for $u'(t) = A u(t) + g(t, u(t))$ on $[t_0, T_1]$ ($t_0 < T_1$). -/
def IsMildSolutionOn {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (S : StronglyContinuousSemigroup X) (g : ℝ → X → X) (t₀ T₁ : ℝ) (u : ℝ → X) : Prop :=
  t₀ < T₁ ∧ S.IsMildSolution (fun τ x ↦ g (t₀ + τ) x) (u t₀) (T₁ - t₀) (fun τ ↦ u (t₀ + τ))

/-- Definitional unfolding of `IsMildSolutionOn`. -/
theorem isMildSolutionOn_def {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (S : StronglyContinuousSemigroup X) (g : ℝ → X → X) (t₀ T₁ : ℝ) (u : ℝ → X) :
    IsMildSolutionOn S g t₀ T₁ u = (t₀ < T₁ ∧
      S.IsMildSolution (fun τ x ↦ g (t₀ + τ) x) (u t₀) (T₁ - t₀) (fun τ ↦ u (t₀ + τ))) := by
  unfold IsMildSolutionOn; rfl

/-- Characterization of `IsMildSolutionOn`. -/
@[simp]
theorem isMildSolutionOn_iff {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {S : StronglyContinuousSemigroup X} {g : ℝ → X → X} {t₀ T₁ : ℝ} {u : ℝ → X} :
    IsMildSolutionOn S g t₀ T₁ u ↔ t₀ < T₁ ∧
      S.IsMildSolution (fun τ x ↦ g (t₀ + τ) x) (u t₀) (T₁ - t₀) (fun τ ↦ u (t₀ + τ)) := by
  rw [isMildSolutionOn_def]

/-- Assumption 2 (strip smoothness along `u` on `[t₀, T₁]`): $f(t) = g(t, u(t))$ is $C^p$,
$w \mapsto g(t, w)$ is $C^2$ on $\{\|w - u(t)\| \le R\}$ with Lipschitz second derivative, and
$t \mapsto D_u g(t, u(t))$ is $C^{p-2}$ on $[t_0, T_1]$. -/
structure StripSmoothness {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (g : ℝ → X → X) (t₀ T₁ : ℝ) (u : ℝ → X) (p : ℕ) where
  /-- Strip radius $R > 0$ around the exact trajectory `u`. -/
  R : ℝ
  hR : 0 < R
  /-- Uniform bound on `f_deriv k` for `k ≤ p` on `[t₀, T₁]`. -/
  M_f : ℝ
  /-- Uniform bound on first spatial Fréchet derivative `D₁` on the strip. -/
  M₁ : ℝ
  /-- Uniform bound on second spatial Fréchet derivative `D₂` on the strip. -/
  M₂ : ℝ
  /-- Spatial Lipschitz constant for `D₂ t` relative to `u t` on the strip. -/
  M₃ : ℝ
  /-- Time Lipschitz constant for `t ↦ D₂ t (u t)` on `[t₀, T₁]`. -/
  M₂t : ℝ
  /-- Uniform bound on time derivatives `G₁_deriv k` for `k ≤ p - 2` on `[t₀, T₁]`. -/
  M_G : ℝ
  hM_f : 0 ≤ M_f
  hM₁ : 0 ≤ M₁
  hM₂ : 0 ≤ M₂
  hM₃ : 0 ≤ M₃
  hM₂t : 0 ≤ M₂t
  hM_G : 0 ≤ M_G
  /-- Derivatives $f^{(k)}(t) = \frac{d^k}{dt^k} g(t, u(t))$ along the exact solution. -/
  f_deriv : ℕ → ℝ → X
  hf0 : ∀ t ∈ Set.Icc t₀ T₁, f_deriv 0 t = g t (u t)
  hf_deriv : ∀ k < p, ∀ t ∈ Set.Icc t₀ T₁, HasDerivAt (f_deriv k) (f_deriv (k + 1) t) t
  hf_cont : ContinuousOn (f_deriv p) (Set.Icc t₀ T₁)
  hf_bound : ∀ k ≤ p, ∀ t ∈ Set.Icc t₀ T₁, ‖f_deriv k t‖ ≤ M_f
  /-- First spatial Fréchet derivative $D_u g(t, w)$ on the strip. -/
  D₁ : ℝ → X → (X →L[ℝ] X)
  /-- Second spatial Fréchet derivative $D_u^2 g(t, w)$ on the strip. -/
  D₂ : ℝ → X → (X →L[ℝ] X →L[ℝ] X)
  hg_fderiv : ∀ t ∈ Set.Icc t₀ T₁, ∀ w : X, ‖w - u t‖ ≤ R → HasFDerivAt (g t) (D₁ t w) w
  hD₁_bound : ∀ t ∈ Set.Icc t₀ T₁, ∀ w : X, ‖w - u t‖ ≤ R → ‖D₁ t w‖ ≤ M₁
  hD₁_fderiv : ∀ t ∈ Set.Icc t₀ T₁, ∀ w : X, ‖w - u t‖ ≤ R → HasFDerivAt (D₁ t) (D₂ t w) w
  hD₂_bound : ∀ t ∈ Set.Icc t₀ T₁, ∀ w : X, ‖w - u t‖ ≤ R → ‖D₂ t w‖ ≤ M₂
  hD₂_lip : ∀ t ∈ Set.Icc t₀ T₁, ∀ w : X, ‖w - u t‖ ≤ R →
    ‖D₂ t w - D₂ t (u t)‖ ≤ M₃ * ‖w - u t‖
  hD₂_time : ∀ s ∈ Set.Icc t₀ T₁, ∀ t ∈ Set.Icc t₀ T₁,
    ‖D₂ s (u s) - D₂ t (u t)‖ ≤ M₂t * |s - t|
  /-- Derivatives $\frac{d^k}{dt^k} D_u g(t, u(t))$ along the exact solution. -/
  G₁_deriv : ℕ → ℝ → (X →L[ℝ] X)
  hG0 : ∀ t ∈ Set.Icc t₀ T₁, G₁_deriv 0 t = D₁ t (u t)
  hG_deriv : ∀ j < p - 2, ∀ t ∈ Set.Icc t₀ T₁, HasDerivAt (G₁_deriv j) (G₁_deriv (j + 1) t) t
  hG_cont : ContinuousOn (G₁_deriv (p - 2)) (Set.Icc t₀ T₁)
  hG_bound : ∀ k ≤ p - 2, ∀ t ∈ Set.Icc t₀ T₁, ‖G₁_deriv k t‖ ≤ M_G

section StripBounds

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]

private theorem lipschitz_on_closedBall {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : X → Y} {F' : X → X →L[ℝ] Y} {c : X} {R M : ℝ}
    (hf : ∀ w : X, ‖w - c‖ ≤ R → HasFDerivAt F (F' w) w)
    (hM : ∀ w : X, ‖w - c‖ ≤ R → ‖F' w‖ ≤ M) {w₁ w₂ : X} (hw₁ : ‖w₁ - c‖ ≤ R)
    (hw₂ : ‖w₂ - c‖ ≤ R) : ‖F w₁ - F w₂‖ ≤ M * ‖w₁ - w₂‖ :=
  (convex_closedBall c R).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun w hw ↦ (hf w (mem_closedBall_iff_norm.mp hw)).hasFDerivWithinAt)
    (fun w hw ↦ hM w (mem_closedBall_iff_norm.mp hw))
    (mem_closedBall_iff_norm.mpr hw₂) (mem_closedBall_iff_norm.mpr hw₁)

/-- Spatial Lipschitz bound for $g(t, \cdot)$ on the strip $\{‖w - u(t)‖ \le R\}$. -/
theorem strip_lipschitz {g : ℝ → X → X} {t₀ T₁ : ℝ} {u : ℝ → X} {p : ℕ}
    (hs : StripSmoothness g t₀ T₁ u p) {t : ℝ} (ht : t ∈ Set.Icc t₀ T₁)
    {w₁ w₂ : X} (hw₁ : ‖w₁ - u t‖ ≤ hs.R) (hw₂ : ‖w₂ - u t‖ ≤ hs.R) :
    ‖g t w₁ - g t w₂‖ ≤ hs.M₁ * ‖w₁ - w₂‖ :=
  lipschitz_on_closedBall (hs.hg_fderiv t ht) (hs.hD₁_bound t ht) hw₁ hw₂

private theorem ray_norm_le {Δ : X} {R θ : ℝ} (hΔ : ‖Δ‖ ≤ R) (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    ‖θ • Δ‖ ≤ R := by
  rw [norm_smul, Real.norm_of_nonneg hθ.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) hθ.2).trans hΔ

private theorem deriv_ray_norm_le {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {φ φ' : ℝ → Y} (B B' : ℝ → ℝ) (hφ : ∀ θ ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (φ' θ) θ)
    (hφ0 : φ 0 = 0) (hB0 : 0 ≤ B 0) (hB : ∀ θ : ℝ, HasDerivAt B (B' θ) θ)
    (hbd : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ‖φ' θ‖ ≤ B' θ) : ‖φ 1‖ ≤ B 1 :=
  image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun θ hθ ↦ (hφ θ hθ).continuousAt.continuousWithinAt)
    (fun θ hθ ↦ (hφ θ ⟨hθ.1, hθ.2.le⟩).hasDerivWithinAt) (by simpa [hφ0] using hB0) hB
    (fun θ hθ ↦ hbd θ ⟨hθ.1, hθ.2.le⟩) (Set.right_mem_Icc.mpr zero_le_one)

private theorem taylor1_on_closedBall {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : X → Y} {F' : X → X →L[ℝ] Y} {c : X} {R L : ℝ}
    (hf : ∀ w : X, ‖w - c‖ ≤ R → HasFDerivAt F (F' w) w)
    (hlip : ∀ w : X, ‖w - c‖ ≤ R → ‖F' w - F' c‖ ≤ L * ‖w - c‖)
    {Δ : X} (hΔ : ‖Δ‖ ≤ R) : ‖F (c + Δ) - F c - F' c Δ‖ ≤ (L / 2) * ‖Δ‖ ^ 2 := by
  let φ : ℝ → Y := fun θ ↦ F (c + θ • Δ) - F c - θ • F' c Δ
  have hφ : ∀ θ ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (F' (c + θ • Δ) Δ - F' c Δ) θ := fun θ hθ ↦ by
    have hw : ‖c + θ • Δ - c‖ ≤ R := by rw [add_sub_cancel_left]; exact ray_norm_le hΔ hθ
    have hlin : HasDerivAt (fun s : ℝ ↦ c + s • Δ) Δ θ := by
      simpa using ((hasDerivAt_id θ).smul_const Δ).const_add c
    have h1 : HasDerivAt (fun s : ℝ ↦ F (c + s • Δ)) (F' (c + θ • Δ) Δ) θ :=
      (hf _ hw).comp_hasDerivAt θ hlin
    simpa [φ] using (h1.sub_const (F c)).fun_sub ((hasDerivAt_id θ).smul_const (F' c Δ))
  have hres := deriv_ray_norm_le (fun θ ↦ (L / 2) * ‖Δ‖ ^ 2 * θ ^ 2)
    (fun θ ↦ (L * ‖Δ‖ ^ 2) * θ) hφ (by simp [φ]) (by simp)
    (fun θ ↦ by convert (hasDerivAt_pow 2 θ).const_mul ((L / 2) * ‖Δ‖ ^ 2) using 1; ring)
    fun θ hθ ↦ by
      have hw : ‖c + θ • Δ - c‖ ≤ R := by rw [add_sub_cancel_left]; exact ray_norm_le hΔ hθ
      have hop := ((F' (c + θ • Δ) - F' c).le_opNorm Δ).trans
        (mul_le_mul_of_nonneg_right (hlip _ hw) (norm_nonneg Δ))
      rw [sub_apply, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hθ.1] at hop
      exact hop.trans_eq (by ring)
  simpa [φ] using hres.trans_eq (by ring)

/-- First-order spatial Taylor bound for $g(t, u(t) + \Delta)$ on $\{‖\Delta‖ \le R\}$. -/
theorem strip_taylor1 {g : ℝ → X → X} {t₀ T₁ : ℝ} {u : ℝ → X} {p : ℕ}
    (hs : StripSmoothness g t₀ T₁ u p) {t : ℝ} (ht : t ∈ Set.Icc t₀ T₁)
    {Δ : X} (hΔ : ‖Δ‖ ≤ hs.R) :
    ‖g t (u t + Δ) - g t (u t) - hs.D₁ t (u t) Δ‖ ≤ (hs.M₂ / 2) * ‖Δ‖ ^ 2 :=
  taylor1_on_closedBall (hs.hg_fderiv t ht) (fun _ hw ↦ lipschitz_on_closedBall
    (hs.hD₁_fderiv t ht) (hs.hD₂_bound t ht) hw (by simpa using hs.hR.le)) hΔ

/-- Second-order spatial Taylor bound for $g(t, u(t) + \Delta)$ on $\{‖\Delta‖ \le R\}$. -/
theorem strip_taylor2 {g : ℝ → X → X} {t₀ T₁ : ℝ} {u : ℝ → X} {p : ℕ}
    (hs : StripSmoothness g t₀ T₁ u p) {t : ℝ} (ht : t ∈ Set.Icc t₀ T₁)
    {Δ : X} (hΔ : ‖Δ‖ ≤ hs.R) :
    ‖g t (u t + Δ) - g t (u t) - hs.D₁ t (u t) Δ -
        (1 / 2 : ℝ) • hs.D₂ t (u t) Δ Δ‖ ≤ (hs.M₃ / 6) * ‖Δ‖ ^ 3 := by
  let φ : ℝ → X := fun θ ↦
    g t (u t + θ • Δ) - g t (u t) - θ • hs.D₁ t (u t) Δ - (θ ^ 2 / 2) • hs.D₂ t (u t) Δ Δ
  have hφ : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt φ (hs.D₁ t (u t + θ • Δ) Δ - hs.D₁ t (u t) Δ - θ • hs.D₂ t (u t) Δ Δ) θ :=
    fun θ hθ ↦ by
      have hw : ‖u t + θ • Δ - u t‖ ≤ hs.R := by rw [add_sub_cancel_left]; exact ray_norm_le hΔ hθ
      have hlin : HasDerivAt (fun s : ℝ ↦ u t + s • Δ) Δ θ := by
        simpa using ((hasDerivAt_id θ).smul_const Δ).const_add (u t)
      have h1 : HasDerivAt (fun s : ℝ ↦ g t (u t + s • Δ)) (hs.D₁ t (u t + θ • Δ) Δ) θ :=
        (hs.hg_fderiv t ht _ hw).comp_hasDerivAt θ hlin
      have h3 : HasDerivAt (fun s : ℝ ↦ (s ^ 2 / 2) • hs.D₂ t (u t) Δ Δ)
          (θ • hs.D₂ t (u t) Δ Δ) θ := by
        convert ((hasDerivAt_pow 2 θ).div_const 2).smul_const (hs.D₂ t (u t) Δ Δ) using 1
        congr 1; ring
      simpa [φ] using ((h1.sub_const (g t (u t))).fun_sub
        ((hasDerivAt_id θ).smul_const (hs.D₁ t (u t) Δ))).fun_sub h3
  have hres := deriv_ray_norm_le (fun θ ↦ (hs.M₃ / 6) * ‖Δ‖ ^ 3 * θ ^ 3)
    (fun θ ↦ ((hs.M₃ / 2) * ‖Δ‖ ^ 3) * θ ^ 2) hφ (by simp [φ]) (by simp)
    (fun θ ↦ by convert (hasDerivAt_pow 3 θ).const_mul ((hs.M₃ / 6) * ‖Δ‖ ^ 3) using 1; ring)
    fun θ hθ ↦ by
      have hD1 := taylor1_on_closedBall (hs.hD₁_fderiv t ht) (hs.hD₂_lip t ht)
        (ray_norm_le hΔ hθ)
      rw [map_smul] at hD1
      have hop := ((hs.D₁ t (u t + θ • Δ) - hs.D₁ t (u t) - θ • hs.D₂ t (u t) Δ).le_opNorm
        Δ).trans (mul_le_mul_of_nonneg_right hD1 (norm_nonneg Δ))
      rw [sub_apply, sub_apply, smul_apply, norm_smul, Real.norm_of_nonneg hθ.1] at hop
      exact hop.trans_eq (by ring)
  simpa [φ, one_div] using hres.trans_eq (by ring)

end StripBounds

section TaylorHelpers

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

private theorem shift_deriv_contOn {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {γ : ℕ → ℝ → Y} {t₀ T₁ : ℝ} {q m : ℕ} (hm : m + 1 ≤ q)
    (hd : ∀ j < q, ∀ t ∈ Set.Icc t₀ T₁, HasDerivAt (γ j) (γ (j + 1) t) t)
    (hc : ContinuousOn (γ q) (Set.Icc t₀ T₁)) {tₙ τ : ℝ} (htₙ : t₀ ≤ tₙ) (htτ : tₙ + τ ≤ T₁) :
    (∀ j < m + 1, ∀ s ∈ Set.Icc 0 τ,
      HasDerivAt (fun r ↦ γ j (tₙ + r)) (γ (j + 1) (tₙ + s)) s) ∧
    ContinuousOn (fun r ↦ γ (m + 1) (tₙ + r)) (Set.Icc 0 τ) := by
  have hsub : ∀ s ∈ Set.Icc (0 : ℝ) τ, tₙ + s ∈ Set.Icc t₀ T₁ :=
    fun s hs_m ↦ ⟨by linarith [hs_m.1], by linarith [hs_m.2]⟩
  refine ⟨fun j hj s hs_m ↦ ?_, ?_⟩
  · have h1 := (hd j (lt_of_lt_of_le hj hm) (tₙ + s) (hsub s hs_m)).scomp s
      (by simpa using (hasDerivAt_id s).const_add tₙ)
    exact (h1.congr_deriv (one_smul _ _)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  · rcases eq_or_lt_of_le hm with rfl | hlt
    · exact hc.comp (continuous_const_add tₙ).continuousOn hsub
    · exact ContinuousOn.comp (fun t ht ↦ (hd (m + 1) hlt t ht).continuousAt.continuousWithinAt)
        (continuous_const_add tₙ).continuousOn hsub

private theorem hasDeriv_shift_taylor_sub_le {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] {γ : ℕ → ℝ → Y} {t₀ T₁ M : ℝ} {q m : ℕ} (hm : m + 1 ≤ q)
    (hd : ∀ j < q, ∀ t ∈ Set.Icc t₀ T₁, HasDerivAt (γ j) (γ (j + 1) t) t)
    (hc : ContinuousOn (γ q) (Set.Icc t₀ T₁)) (hb : ∀ t ∈ Set.Icc t₀ T₁, ‖γ (m + 1) t‖ ≤ M)
    {tₙ τ : ℝ} (htₙ : t₀ ≤ tₙ) (hτ : 0 ≤ τ) (htτ : tₙ + τ ≤ T₁) :
    ‖γ 0 (tₙ + τ) - ∑ r ∈ Finset.range (m + 1), (τ ^ r / (r.factorial : ℝ)) • γ r tₙ‖ ≤
      M * τ ^ (m + 1) / ((m + 1).factorial : ℝ) := by
  obtain ⟨hderiv, hcont⟩ := shift_deriv_contOn hm hd hc htₙ htτ
  have hty := ODE.norm_sub_taylorSum_le_of_hasDerivAt (γ := fun j s ↦ γ j (tₙ + s))
    (fun j hj s hs_m ↦ hderiv j hj s (by rwa [Set.uIcc_of_le hτ] at hs_m))
    (by rwa [Set.uIcc_of_le hτ]) fun s hs_m ↦ by
      rw [Set.uIcc_of_le hτ] at hs_m; exact hb _ ⟨by linarith [hs_m.1], by linarith [hs_m.2]⟩
  simpa [abs_of_nonneg hτ] using hty

private theorem duhamel_mild_taylor_shift_le {S : StronglyContinuousSemigroup X}
    {ω M_S : ℝ} (hb : S.HasGrowthBound ω M_S) {g : ℝ → X → X} {t₀ T₁ : ℝ} {u : ℝ → X}
    (hmild : IsMildSolutionOn S g t₀ T₁ u) {p : ℕ} (hp : 1 ≤ p)
    (hs : StripSmoothness g t₀ T₁ u p) {m : ℕ} (hm : m + 1 ≤ p)
    {tₙ τ : ℝ} (htₙ : t₀ ≤ tₙ) (hτ : 0 ≤ τ) (htτ : tₙ + τ ≤ T₁) :
    ‖u (tₙ + τ) - (S.realOperator τ (u tₙ) + ∑ j ∈ Finset.range (m + 1),
        (τ ^ (j + 1)) • S.phiOperator (j + 1) τ (hs.f_deriv j tₙ))‖ ≤
      M_S * Real.exp (max ω 0 * τ) * hs.M_f / ((m + 2).factorial : ℝ) * τ ^ (m + 2) := by
  have hf_cont : ContinuousOn (fun s ↦ g (t₀ + s) (u (t₀ + s))) (Set.Icc 0 (T₁ - t₀)) :=
    (ContinuousOn.congr (fun t ht ↦ (hs.hf_deriv 0 hp t ht).continuousAt.continuousWithinAt)
      fun t ht ↦ (hs.hf0 t ht).symm).comp (continuous_const_add t₀).continuousOn
      fun s hs_m ↦ ⟨by linarith [hs_m.1], by linarith [hs_m.2]⟩
  obtain ⟨hderiv, hcont⟩ := shift_deriv_contOn hm hs.hf_deriv hs.hf_cont htₙ htτ
  have hdt := duhamel_mild_taylor_sub_le S hb hmild.2 hf_cont (sub_nonneg.mpr htₙ) hτ
    (by linarith) (γ := fun j s ↦ hs.f_deriv j (tₙ + s)) (fun s hs_m ↦ by
      rw [show t₀ + ((tₙ - t₀) + s) = tₙ + s by ring]
      exact hs.hf0 (tₙ + s) ⟨by linarith [hs_m.1], by linarith [hs_m.2]⟩)
    hderiv hcont fun s hs_m ↦
      hs.hf_bound (m + 1) hm (tₙ + s) ⟨by linarith [hs_m.1], by linarith [hs_m.2]⟩
  simpa [show t₀ + (tₙ - t₀ + τ) = tₙ + τ by ring, show t₀ + (tₙ - t₀) = tₙ by ring] using hdt

private theorem f_taylor_node_le {g : ℝ → X → X} {t₀ T₁ : ℝ} {u : ℝ → X} {p : ℕ}
    (hs : StripSmoothness g t₀ T₁ u p) {m : ℕ} (hm : m + 1 ≤ p) {c tₙ h : ℝ} (hc0 : 0 ≤ c)
    (hc1 : c ≤ 1) (htₙ : t₀ ≤ tₙ) (hh : 0 ≤ h) (htch : tₙ + c * h ≤ T₁) :
    ‖g (tₙ + c * h) (u (tₙ + c * h)) - g tₙ (u tₙ) - ∑ r ∈ Finset.range m,
        ((c * h) ^ (r + 1) / ((r + 1).factorial : ℝ)) • hs.f_deriv (r + 1) tₙ‖ ≤
      hs.M_f * h ^ (m + 1) / ((m + 1).factorial : ℝ) := by
  have hτ0 : 0 ≤ c * h := mul_nonneg hc0 hh
  have hty := hasDeriv_shift_taylor_sub_le (m := m) hm hs.hf_deriv hs.hf_cont
    (fun t ht ↦ hs.hf_bound (m + 1) hm t ht) htₙ hτ0 htch
  rw [Finset.sum_range_succ', pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul,
    hs.hf0 (tₙ + c * h) ⟨by linarith, htch⟩, hs.hf0 tₙ ⟨htₙ, by linarith⟩,
    sub_add_eq_sub_sub_swap] at hty
  exact hty.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hτ0 (mul_le_of_le_one_left hh hc1) (m + 1)) hs.hM_f) (by positivity))

private theorem G₁_taylor_node_le {g : ℝ → X → X} {t₀ T₁ : ℝ} {u : ℝ → X} {p : ℕ}
    (hs : StripSmoothness g t₀ T₁ u p) {m : ℕ} (hm : m + 1 ≤ p - 2) {c tₙ h : ℝ} (hc0 : 0 ≤ c)
    (hc1 : c ≤ 1) (htₙ : t₀ ≤ tₙ) (hh : 0 ≤ h) (htch : tₙ + c * h ≤ T₁) :
    ‖hs.D₁ (tₙ + c * h) (u (tₙ + c * h)) -
        ∑ k ∈ Finset.range (m + 1), ((c * h) ^ k / (k.factorial : ℝ)) • hs.G₁_deriv k tₙ‖ ≤
      hs.M_G * h ^ (m + 1) / ((m + 1).factorial : ℝ) := by
  have hτ0 : 0 ≤ c * h := mul_nonneg hc0 hh
  have hty := hasDeriv_shift_taylor_sub_le (m := m) hm hs.hG_deriv hs.hG_cont
    (fun t ht ↦ hs.hG_bound (m + 1) hm t ht) htₙ hτ0 htch
  rw [hs.hG0 (tₙ + c * h) ⟨by linarith, htch⟩] at hty
  exact hty.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hτ0 (mul_le_of_le_one_left hh hc1) (m + 1)) hs.hM_G) (by positivity))

end TaylorHelpers

end Assumptions

/-- Every tableau satisfying `SatisfiesThm31OrderConditions` for $2 \le p \le 5$ has $s > 0$. -/
theorem nonempty_of_satisfiesThm31OrderConditions {s p : ℕ} {T : ExpRKTableau s}
    (hord : ExpRKTableau.SatisfiesThm31OrderConditions.{u} T p) : 0 < s := by
  rcases hord with ⟨hp2, hp5, h2, h3, h4, h5⟩
  have hweak : T.WeakCond p := by
    rcases (by omega : p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5) with rfl | rfl | rfl | rfl
    · exact h2 rfl
    · exact (h3 rfl).2.2
    · exact (h4 rfl).2.2.2.2.2.2
    · exact (h5 rfl).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  by_contra! hs0; obtain rfl : s = 0 := Nat.eq_zero_of_le_zero hs0
  rw [ExpRKTableau.weakCond_iff, ExpRKTableau.psi_scalarZero] at hweak
  simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_sub, neg_eq_zero, inv_eq_zero,
    Nat.cast_eq_zero] at hweak
  exact Nat.factorial_ne_zero p hweak

section StageAndLocalTruncation

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- First internal stage expansion term $E_{2,i} = \psi_{2,i}(h; S) f'(t_n)$. -/
noncomputable def stageE2 {s p : ℕ} {g : ℝ → X → X} {t₀ T₁ : ℝ} {u : ℝ → X}
    (T : ExpRKTableau s) (S : StronglyContinuousSemigroup X)
    (hs : StripSmoothness g t₀ T₁ u p) (tₙ h : ℝ) (i : Fin s) : X :=
  evalPhiWeight (T.psiStage 2 i) S h (hs.f_deriv 1 tₙ)

/-- Definitional unfolding of `stageE2`. -/
theorem stageE2_def {s p : ℕ} {g : ℝ → X → X} {t₀ T₁ : ℝ} {u : ℝ → X}
    (T : ExpRKTableau s) (S : StronglyContinuousSemigroup X)
    (hs : StripSmoothness g t₀ T₁ u p) (tₙ h : ℝ) (i : Fin s) :
    stageE2 T S hs tₙ h i = evalPhiWeight (T.psiStage 2 i) S h (hs.f_deriv 1 tₙ) := by
  unfold stageE2; rfl

/-- Second internal stage expansion term
$E_{3,i} = \psi_{3,i}(h; S) f''(t_n) + \sum_{j < i} a_{ij}(h; S) J_n E_{2,j}$. -/
noncomputable def stageE3 {s p : ℕ} {g : ℝ → X → X} {t₀ T₁ : ℝ} {u : ℝ → X}
    (T : ExpRKTableau s) (S : StronglyContinuousSemigroup X)
    (hs : StripSmoothness g t₀ T₁ u p) (tₙ h : ℝ) (i : Fin s) : X :=
  evalPhiWeight (T.psiStage 3 i) S h (hs.f_deriv 2 tₙ) +
    ∑ j : Fin s, if (j : ℕ) < (i : ℕ) then
      evalPhiWeight (T.a i j) S h (hs.G₁_deriv 0 tₙ (stageE2 T S hs tₙ h j))
    else 0

/-- Definitional unfolding of `stageE3`. -/
theorem stageE3_def {s p : ℕ} {g : ℝ → X → X} {t₀ T₁ : ℝ} {u : ℝ → X}
    (T : ExpRKTableau s) (S : StronglyContinuousSemigroup X)
    (hs : StripSmoothness g t₀ T₁ u p) (tₙ h : ℝ) (i : Fin s) :
    stageE3 T S hs tₙ h i = evalPhiWeight (T.psiStage 3 i) S h (hs.f_deriv 2 tₙ) +
      ∑ j : Fin s, if (j : ℕ) < (i : ℕ) then
        evalPhiWeight (T.a i j) S h (hs.G₁_deriv 0 tₙ (stageE2 T S hs tₙ h j))
      else 0 := by
  unfold stageE3; rfl

/-- Third internal stage expansion term
$E_{4,i} = \psi_{4,i}(h; S) f'''(t_n) +
  \sum_{j < i} a_{ij}(h; S)(J_n E_{3,j} + c_j K_n E_{2,j})$. -/
noncomputable def stageE4 {s p : ℕ} {g : ℝ → X → X} {t₀ T₁ : ℝ} {u : ℝ → X}
    (T : ExpRKTableau s) (S : StronglyContinuousSemigroup X)
    (hs : StripSmoothness g t₀ T₁ u p) (tₙ h : ℝ) (i : Fin s) : X :=
  evalPhiWeight (T.psiStage 4 i) S h (hs.f_deriv 3 tₙ) +
    ∑ j : Fin s, if (j : ℕ) < (i : ℕ) then
      evalPhiWeight (T.a i j) S h
        (hs.G₁_deriv 0 tₙ (stageE3 T S hs tₙ h j) +
          (T.c j) • hs.G₁_deriv 1 tₙ (stageE2 T S hs tₙ h j))
    else 0

/-- Definitional unfolding of `stageE4`. -/
theorem stageE4_def {s p : ℕ} {g : ℝ → X → X} {t₀ T₁ : ℝ} {u : ℝ → X}
    (T : ExpRKTableau s) (S : StronglyContinuousSemigroup X)
    (hs : StripSmoothness g t₀ T₁ u p) (tₙ h : ℝ) (i : Fin s) :
    stageE4 T S hs tₙ h i = evalPhiWeight (T.psiStage 4 i) S h (hs.f_deriv 3 tₙ) +
      ∑ j : Fin s, if (j : ℕ) < (i : ℕ) then
        evalPhiWeight (T.a i j) S h
          (hs.G₁_deriv 0 tₙ (stageE3 T S hs tₙ h j) +
            (T.c j) • hs.G₁_deriv 1 tₙ (stageE2 T S hs tₙ h j))
      else 0 := by
  unfold stageE4; rfl

private theorem norm_evalPhiWeight_unit_le (S : StronglyContinuousSemigroup X) {ω M_S : ℝ}
    (hb : S.HasGrowthBound ω M_S) (w : PhiWeight) (hw : w.HasNonnegScales)
    {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1) :
    ‖evalPhiWeight w S h‖ ≤ M_S * Real.exp (max ω 0 * w.maxScale) * w.coeffBound := by
  have hM0 : 0 ≤ M_S := zero_le_one.trans hb.one_le
  refine (norm_evalPhiWeight_le w hw S hb hh0).trans ?_
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hM0) w.coeffBound_nonneg
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right w.maxScale_nonneg hh1) (le_max_right ω 0))

/-- Uniform operator-norm bounds for tableau weights and Duhamel operators on `0 ≤ h ≤ 1`. -/
theorem exists_tableau_op_bound (S : StronglyContinuousSemigroup X) {s : ℕ}
    (T : ExpRKTableau s) (hT_sc : T.HasNonnegScales) (hT_unit : T.HasUnitNodes) :
    ∃ ω M_S B₀ : ℝ, S.HasGrowthBound ω M_S ∧ 1 ≤ B₀ ∧ ∀ {h : ℝ}, 0 ≤ h → h ≤ 1 →
      (∀ i j : Fin s, ‖evalPhiWeight (T.a i j) S h‖ ≤ B₀) ∧
      (∀ i : Fin s, ‖evalPhiWeight (T.b i) S h‖ ≤ B₀) ∧
      (∀ k ∈ Finset.Icc 2 4, ∀ i : Fin s, ‖evalPhiWeight (T.psiStage k i) S h‖ ≤ B₀) ∧
      (∀ c ∈ Set.Icc (0 : ℝ) 1, ‖S.realOperator (c * h)‖ ≤ B₀ ∧
        ‖S.phiOperator 1 (c * h)‖ ≤ B₀ ∧
        ∀ m : ℕ, M_S * Real.exp (max ω 0 * (c * h)) / ((m + 2).factorial : ℝ) ≤ B₀) := by
  obtain ⟨ω, M_S, hb⟩ := S.existsGrowthBound
  have hM0 : 0 ≤ M_S := zero_le_one.trans hb.one_le
  let wB : PhiWeight → ℝ := fun w ↦ M_S * Real.exp (max ω 0 * w.maxScale) * w.coeffBound
  have hwB : ∀ w : PhiWeight, 0 ≤ wB w :=
    fun w ↦ mul_nonneg (mul_nonneg hM0 (Real.exp_pos _).le) w.coeffBound_nonneg
  let B_e := M_S * Real.exp (max ω 0 * 1)
  let B_a := ∑ i : Fin s, ∑ j : Fin s, wB (T.a i j)
  let B_b := ∑ i : Fin s, (wB (T.b i) + ∑ k ∈ Finset.Icc 2 4, wB (T.psiStage k i))
  have hBe0 : 0 ≤ B_e := by dsimp only [B_e]; positivity
  have hBa0 : 0 ≤ B_a := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hwB _
  have hBb0 : 0 ≤ B_b :=
    Finset.sum_nonneg fun _ _ ↦ add_nonneg (hwB _) (Finset.sum_nonneg fun _ _ ↦ hwB _)
  let B₀ : ℝ := 1 + B_e + B_a + B_b
  refine ⟨ω, M_S, B₀, hb, by dsimp only [B₀]; linarith only [hBe0, hBa0, hBb0],
    fun {h} hh0 hh1 ↦ ⟨?_, ?_, ?_, ?_⟩⟩
  · intro i j
    have h1 : ‖evalPhiWeight (T.a i j) S h‖ ≤ wB (T.a i j) :=
      norm_evalPhiWeight_unit_le S hb (T.a i j) (hT_sc.1 i j) hh0 hh1
    have hrow : wB (T.a i j) ≤ ∑ j' : Fin s, wB (T.a i j') :=
      Finset.single_le_sum (f := fun j' ↦ wB (T.a i j')) (fun j' _ ↦ hwB (T.a i j'))
        (Finset.mem_univ j)
    have hmat : ∑ j' : Fin s, wB (T.a i j') ≤ B_a :=
      Finset.single_le_sum (f := fun i' ↦ ∑ j' : Fin s, wB (T.a i' j'))
        (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ hwB (T.a i' j')) (Finset.mem_univ i)
    exact (h1.trans (hrow.trans hmat)).trans
      (by change B_a ≤ 1 + B_e + B_a + B_b; linarith only [hBe0, hBb0])
  · intro i
    have h1 : ‖evalPhiWeight (T.b i) S h‖ ≤ wB (T.b i) :=
      norm_evalPhiWeight_unit_le S hb (T.b i) (hT_sc.2 i) hh0 hh1
    have hrow : wB (T.b i) ≤ wB (T.b i) + ∑ k' ∈ Finset.Icc 2 4, wB (T.psiStage k' i) :=
      le_add_of_nonneg_right (Finset.sum_nonneg fun k' _ ↦ hwB (T.psiStage k' i))
    have hsum : wB (T.b i) + ∑ k' ∈ Finset.Icc 2 4, wB (T.psiStage k' i) ≤ B_b :=
      Finset.single_le_sum
        (f := fun i' ↦ wB (T.b i') + ∑ k' ∈ Finset.Icc 2 4, wB (T.psiStage k' i'))
        (fun i' _ ↦ add_nonneg (hwB (T.b i'))
          (Finset.sum_nonneg fun k' _ ↦ hwB (T.psiStage k' i')))
        (Finset.mem_univ i)
    exact (h1.trans (hrow.trans hsum)).trans
      (by change B_b ≤ 1 + B_e + B_a + B_b; linarith only [hBe0, hBa0])
  · intro k hk i
    have h1 : ‖evalPhiWeight (T.psiStage k i) S h‖ ≤ wB (T.psiStage k i) :=
      norm_evalPhiWeight_unit_le S hb (T.psiStage k i)
        (T.hasNonnegScales_psiStage hT_sc k (hT_unit i).1) hh0 hh1
    have hpsi_sum : wB (T.psiStage k i) ≤ ∑ k' ∈ Finset.Icc 2 4, wB (T.psiStage k' i) :=
      Finset.single_le_sum (f := fun k' ↦ wB (T.psiStage k' i))
        (fun k' _ ↦ hwB (T.psiStage k' i)) hk
    have hsum : wB (T.b i) + ∑ k' ∈ Finset.Icc 2 4, wB (T.psiStage k' i) ≤ B_b :=
      Finset.single_le_sum
        (f := fun i' ↦ wB (T.b i') + ∑ k' ∈ Finset.Icc 2 4, wB (T.psiStage k' i'))
        (fun i' _ ↦ add_nonneg (hwB (T.b i'))
          (Finset.sum_nonneg fun k' _ ↦ hwB (T.psiStage k' i')))
        (Finset.mem_univ i)
    have h2 : wB (T.psiStage k i) ≤ B_b :=
      (le_add_of_nonneg_of_le (hwB (T.b i)) hpsi_sum).trans hsum
    exact (h1.trans h2).trans
      (by change B_b ≤ 1 + B_e + B_a + B_b; linarith only [hBe0, hBa0])
  · intro c hc
    have hch0 : 0 ≤ c * h := mul_nonneg hc.1 hh0
    have hexp : M_S * Real.exp (max ω 0 * (c * h)) ≤ B_e :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        ((mul_le_of_le_one_left hh0 hc.2).trans hh1) (le_max_right ω 0))) hM0
    have hBe : B_e ≤ B₀ := by change B_e ≤ 1 + B_e + B_a + B_b; linarith only [hBa0, hBb0]
    refine ⟨(hb.norm_le_mul_exp_max_zero_mul_of_le hch0 le_rfl).trans (hexp.trans hBe),
      (norm_phiOperator_le_of_hasGrowthBound S hb 1 hch0).trans (by simpa using hexp.trans hBe),
      fun m ↦ (div_le_self (by positivity)
        (Nat.one_le_cast.mpr (m + 2).factorial_pos)).trans (hexp.trans hBe)⟩

private theorem geom_rec_eq (α β : ℝ) :
    ∀ k : ℕ, α + β * ∑ j ∈ Finset.range k, α * (1 + β) ^ j = α * (1 + β) ^ k
  | 0 => by simp
  | k + 1 => by rw [Finset.sum_range_succ, mul_add, ← add_assoc, geom_rec_eq α β k, pow_succ]; ring

/-- Taylor remainder of the internal stage defect
$D_{n,i} - \sum_{r=0}^{m-1} \frac{(c_i h)^{r+1}}{(r+1)!} f^{(r+1)}(t_n)$. -/
noncomputable def stageDefectRem {s p : ℕ} (T : ExpRKTableau s) (S : StronglyContinuousSemigroup X)
    {g : ℝ → X → X} {t₀ T₁ : ℝ} {u : ℝ → X} (hs : StripSmoothness g t₀ T₁ u p)
    (tₙ h : ℝ) (m : ℕ) (i : Fin s) : X :=
  T.semigroupStageDefect S g tₙ h (u tₙ) i -
    ∑ r ∈ Finset.range m, ((T.c i * h) ^ (r + 1) / ((r + 1).factorial : ℝ)) •
      hs.f_deriv (r + 1) tₙ

/-- Definitional unfolding of `stageDefectRem`. -/
theorem stageDefectRem_def {s p : ℕ} (T : ExpRKTableau s) (S : StronglyContinuousSemigroup X)
    {g : ℝ → X → X} {t₀ T₁ : ℝ} {u : ℝ → X} (hs : StripSmoothness g t₀ T₁ u p)
    (tₙ h : ℝ) (m : ℕ) (i : Fin s) :
    stageDefectRem T S hs tₙ h m i = T.semigroupStageDefect S g tₙ h (u tₙ) i -
      ∑ r ∈ Finset.range m, ((T.c i * h) ^ (r + 1) / ((r + 1).factorial : ℝ)) •
        hs.f_deriv (r + 1) tₙ := by
  unfold stageDefectRem; rfl

private noncomputable def stageDuhRem {s p : ℕ} (T : ExpRKTableau s)
    (S : StronglyContinuousSemigroup X)
    {g : ℝ → X → X} {t₀ T₁ : ℝ} {u : ℝ → X} (hs : StripSmoothness g t₀ T₁ u p)
    (tₙ h : ℝ) (m : ℕ) (i : Fin s) : X :=
  u (tₙ + T.c i * h) - (S.realOperator (T.c i * h) (u tₙ) +
    ∑ j ∈ Finset.range (m + 1), ((T.c i * h) ^ (j + 1)) •
      S.phiOperator (j + 1) (T.c i * h) (hs.f_deriv j tₙ))

/-- Duhamel variation-of-constants Taylor remainder for the exact solution at $t_n + h$. -/
noncomputable def stepDuhRem (S : StronglyContinuousSemigroup X)
    {g : ℝ → X → X} {t₀ T₁ : ℝ} {u : ℝ → X} {p : ℕ} (hs : StripSmoothness g t₀ T₁ u p)
    (tₙ h : ℝ) (m : ℕ) : X :=
  u (tₙ + h) - (S.realOperator h (u tₙ) +
    ∑ j ∈ Finset.range (m + 1), (h ^ (j + 1)) • S.phiOperator (j + 1) h (hs.f_deriv j tₙ))

/-- Definitional unfolding of `stepDuhRem`. -/
theorem stepDuhRem_def (S : StronglyContinuousSemigroup X)
    {g : ℝ → X → X} {t₀ T₁ : ℝ} {u : ℝ → X} {p : ℕ} (hs : StripSmoothness g t₀ T₁ u p)
    (tₙ h : ℝ) (m : ℕ) :
    stepDuhRem S hs tₙ h m = u (tₙ + h) - (S.realOperator h (u tₙ) +
      ∑ j ∈ Finset.range (m + 1), (h ^ (j + 1)) • S.phiOperator (j + 1) h (hs.f_deriv j tₙ)) := by
  unfold stepDuhRem; rfl

private theorem stage_master_eq {s p : ℕ} (T : ExpRKTableau s)
    (S : StronglyContinuousSemigroup X) {g : ℝ → X → X} {t₀ T₁ : ℝ} {u : ℝ → X}
    (hs : StripSmoothness g t₀ T₁ u p) {tₙ h : ℝ} (htₙ : tₙ ∈ Set.Icc t₀ T₁) (m : ℕ)
    (i : Fin s) :
    T.semigroupStage S g tₙ h (u tₙ) i - u (tₙ + T.c i * h) =
      (∑ r ∈ Finset.range m, (h ^ (r + 2)) •
        evalPhiWeight (T.psiStage (r + 2) i) S h (hs.f_deriv (r + 1) tₙ)) +
      h • ∑ j : Fin s, (if (j : ℕ) < (i : ℕ) then
        evalPhiWeight (T.a i j) S h (stageDefectRem T S hs tₙ h m j) else 0) -
      stageDuhRem T S hs tₙ h m i := by
  have hpsi : ∑ r ∈ Finset.range m, (h ^ (r + 2)) •
      evalPhiWeight (T.psiStage (r + 2) i) S h (hs.f_deriv (r + 1) tₙ) =
      (h • ∑ j : Fin s, if (j : ℕ) < (i : ℕ) then evalPhiWeight (T.a i j) S h
        (∑ r ∈ Finset.range m, ((T.c j * h) ^ (r + 1) / ((r + 1).factorial : ℝ)) •
          hs.f_deriv (r + 1) tₙ) else 0) -
      ∑ r ∈ Finset.range m, ((T.c i * h) ^ (r + 2)) •
        S.phiOperator (r + 2) (T.c i * h) (hs.f_deriv (r + 1) tₙ) := by
    have hterm : ∀ r ∈ Finset.range m, (h ^ (r + 2)) •
        evalPhiWeight (T.psiStage (r + 2) i) S h (hs.f_deriv (r + 1) tₙ) =
        (h • ∑ j : Fin s, if (j : ℕ) < (i : ℕ) then evalPhiWeight (T.a i j) S h
          (((T.c j * h) ^ (r + 1) / ((r + 1).factorial : ℝ)) • hs.f_deriv (r + 1) tₙ) else 0) -
        ((T.c i * h) ^ (r + 2)) • S.phiOperator (r + 2) (T.c i * h) (hs.f_deriv (r + 1) tₙ) := by
      intro r _; rw [T.psiStage_evalSemigroup (r + 2) i S h, sub_apply,
        sum_apply, smul_sub, Finset.smul_sum, Finset.smul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hlt : (j : ℕ) < (i : ℕ)
        · simp only [hlt, ↓reduceIte, smul_apply, _root_.map_smul, smul_smul, mul_pow]
          congr 1; rw [show r + 2 - 1 = r + 1 by omega]
          rw [pow_succ', show r + 1 = 1 + r by omega]; ring
        · simp [hlt]
      · rw [smul_apply, smul_smul, mul_pow, mul_comm (h ^ (r + 2))]
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.smul_sum]
    congr 1; refine congrArg (h • ·) ?_; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hlt : (j : ℕ) < (i : ℕ)
    · simp only [hlt, ↓reduceIte, _root_.map_sum]
    · simp [hlt]
  have hcomb : (h • ∑ j : Fin s, if (j : ℕ) < (i : ℕ) then evalPhiWeight (T.a i j) S h
        (∑ r ∈ Finset.range m, ((T.c j * h) ^ (r + 1) / ((r + 1).factorial : ℝ)) •
          hs.f_deriv (r + 1) tₙ) else 0) +
      (h • ∑ j : Fin s, if (j : ℕ) < (i : ℕ) then evalPhiWeight (T.a i j) S h
        (stageDefectRem T S hs tₙ h m j) else 0) =
      h • ∑ j : Fin s, if (j : ℕ) < (i : ℕ) then
        evalPhiWeight (T.a i j) S h (T.semigroupStageDefect S g tₙ h (u tₙ) j) else 0 := by
    rw [← smul_add, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hlt : (j : ℕ) < (i : ℕ)
    · simp only [hlt, ↓reduceIte, stageDefectRem]
      rw [← map_add, add_sub_cancel]
    · simp [hlt]
  have hduh : stageDuhRem T S hs tₙ h m i = u (tₙ + T.c i * h) -
      (S.realOperator (T.c i * h) (u tₙ) +
        (T.c i * h) • S.phiOperator 1 (T.c i * h) (g tₙ (u tₙ)) +
        ∑ r ∈ Finset.range m, ((T.c i * h) ^ (r + 2)) •
          S.phiOperator (r + 2) (T.c i * h) (hs.f_deriv (r + 1) tₙ)) := by
    dsimp only [stageDuhRem]
    rw [Finset.sum_range_succ']
    simp only [zero_add, pow_one, hs.hf0 tₙ htₙ, Nat.add_assoc]
    abel
  rw [T.semigroupStage_eq, ← hcomb, hpsi, hduh]; abel

/-- Exact-step master decomposition of $u_{n+1} - u(t_n + h)$ into order-defect weights
$\psi_{r+2}(h; S)$, weighted stage-defect remainders, and the step Duhamel remainder. -/
theorem step_master_eq {s p : ℕ} (T : ExpRKTableau s) (S : StronglyContinuousSemigroup X)
    {g : ℝ → X → X} {t₀ T₁ : ℝ} {u : ℝ → X} (hs : StripSmoothness g t₀ T₁ u p)
    {tₙ h : ℝ} (htₙ : tₙ ∈ Set.Icc t₀ T₁) (m : ℕ) :
    T.semigroupStep S g tₙ h (u tₙ) - u (tₙ + h) =
      (∑ r ∈ Finset.range m, (h ^ (r + 2)) •
        evalPhiWeight (T.psi (r + 2)) S h (hs.f_deriv (r + 1) tₙ)) +
      h • ∑ i : Fin s, evalPhiWeight (T.b i) S h (stageDefectRem T S hs tₙ h m i) -
      stepDuhRem S hs tₙ h m := by
  have hpsi : ∑ r ∈ Finset.range m, (h ^ (r + 2)) •
      evalPhiWeight (T.psi (r + 2)) S h (hs.f_deriv (r + 1) tₙ) =
      (h • ∑ i : Fin s, evalPhiWeight (T.b i) S h (∑ r ∈ Finset.range m,
        ((T.c i * h) ^ (r + 1) / ((r + 1).factorial : ℝ)) • hs.f_deriv (r + 1) tₙ)) -
      ∑ r ∈ Finset.range m, (h ^ (r + 2)) • S.phiOperator (r + 2) h (hs.f_deriv (r + 1) tₙ) := by
    have hterm : ∀ r ∈ Finset.range m, (h ^ (r + 2)) •
        evalPhiWeight (T.psi (r + 2)) S h (hs.f_deriv (r + 1) tₙ) =
        (h • ∑ i : Fin s, evalPhiWeight (T.b i) S h
          (((T.c i * h) ^ (r + 1) / ((r + 1).factorial : ℝ)) • hs.f_deriv (r + 1) tₙ)) -
        (h ^ (r + 2)) • S.phiOperator (r + 2) h (hs.f_deriv (r + 1) tₙ) := by
      intro r _; rw [T.psi_evalSemigroup (r + 2) S h, sub_apply,
        sum_apply, smul_sub, Finset.smul_sum, Finset.smul_sum]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_apply, smul_smul, _root_.map_smul, smul_smul, mul_pow]
      congr 1; rw [show r + 2 - 1 = r + 1 by omega]
      rw [pow_succ', show r + 1 = 1 + r by omega]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.smul_sum]
    congr 1; refine congrArg (h • ·) ?_; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ by rw [_root_.map_sum]
  have hcomb : (h • ∑ i : Fin s, evalPhiWeight (T.b i) S h (∑ r ∈ Finset.range m,
        ((T.c i * h) ^ (r + 1) / ((r + 1).factorial : ℝ)) • hs.f_deriv (r + 1) tₙ)) +
      (h • ∑ i : Fin s, evalPhiWeight (T.b i) S h (stageDefectRem T S hs tₙ h m i)) =
      h • ∑ i : Fin s, evalPhiWeight (T.b i) S h (T.semigroupStageDefect S g tₙ h (u tₙ) i) := by
    rw [← smul_add, ← Finset.sum_add_distrib]
    refine congrArg (h • ·) (Finset.sum_congr rfl fun i _ ↦ by
      rw [← map_add, stageDefectRem, add_sub_cancel])
  have hduh : stepDuhRem S hs tₙ h m = u (tₙ + h) -
      (S.realOperator h (u tₙ) + h • S.phiOperator 1 h (g tₙ (u tₙ)) +
        ∑ r ∈ Finset.range m, (h ^ (r + 2)) • S.phiOperator (r + 2) h (hs.f_deriv (r + 1) tₙ)) := by
    dsimp only [stepDuhRem]
    rw [Finset.sum_range_succ']
    simp only [zero_add, pow_one, hs.hf0 tₙ htₙ, Nat.add_assoc]
    abel
  rw [T.semigroupStep_def, ← hcomb, hpsi, hduh]; abel

private theorem stageDefectRem_eq_add {s p : ℕ} (T : ExpRKTableau s)
    (S : StronglyContinuousSemigroup X) {g : ℝ → X → X} {t₀ T₁ : ℝ} {u : ℝ → X}
    (hs : StripSmoothness g t₀ T₁ u p) (tₙ h : ℝ) (m : ℕ) (i : Fin s) :
    stageDefectRem T S hs tₙ h m i =
      (g (tₙ + T.c i * h) (u (tₙ + T.c i * h)) - g tₙ (u tₙ) -
        ∑ r ∈ Finset.range m, ((T.c i * h) ^ (r + 1) / ((r + 1).factorial : ℝ)) •
          hs.f_deriv (r + 1) tₙ) +
      (g (tₙ + T.c i * h) (T.semigroupStage S g tₙ h (u tₙ) i) -
        g (tₙ + T.c i * h) (u (tₙ + T.c i * h))) := by
  simp only [stageDefectRem, ExpRKTableau.semigroupStageDefect_def]; abel

/-- Order $0$/$1$ remainder bound for `stageDefectRem T S hs tₙ h m i`. -/
theorem stageDefectRem_01_le {s p : ℕ} (T : ExpRKTableau s)
    (S : StronglyContinuousSemigroup X) {g : ℝ → X → X} {t₀ T₁ : ℝ} {u : ℝ → X}
    (hs : StripSmoothness g t₀ T₁ u p) {m : ℕ} (hm : m + 1 ≤ p) {tₙ h : ℝ} (htₙ : t₀ ≤ tₙ)
    (hh : 0 ≤ h) (htch : tₙ + h ≤ T₁) {i : Fin s} (hc0 : 0 ≤ T.c i) (hc1 : T.c i ≤ 1)
    (hE : ‖T.semigroupStage S g tₙ h (u tₙ) i - u (tₙ + T.c i * h)‖ ≤ hs.R) :
    ‖stageDefectRem T S hs tₙ h m i‖ ≤
      hs.M_f * h ^ (m + 1) / ((m + 1).factorial : ℝ) +
      hs.M₁ * ‖T.semigroupStage S g tₙ h (u tₙ) i - u (tₙ + T.c i * h)‖ := by
  have htci : tₙ + T.c i * h ∈ Set.Icc t₀ T₁ :=
    ⟨by nlinarith, by nlinarith⟩
  rw [stageDefectRem_eq_add]
  refine (norm_add_le _ _).trans (add_le_add
    (f_taylor_node_le hs hm hc0 hc1 htₙ hh htci.2)
    (strip_lipschitz hs htci hE (by simpa using hs.hR.le)))

/-- Order $2$ defect-remainder estimate for `stageDefectRem T S hs tₙ h 2 i`. -/
theorem stageDefectRem_2_le {s p : ℕ} (T : ExpRKTableau s)
    (S : StronglyContinuousSemigroup X) {g : ℝ → X → X} {t₀ T₁ : ℝ} {u : ℝ → X}
    (hs : StripSmoothness g t₀ T₁ u p) (hp : 3 ≤ p) {tₙ h : ℝ} (htₙ : t₀ ≤ tₙ) (hh : 0 ≤ h)
    (htch : tₙ + h ≤ T₁) {i : Fin s} (hc0 : 0 ≤ T.c i) (hc1 : T.c i ≤ 1)
    (hE : ‖T.semigroupStage S g tₙ h (u tₙ) i - u (tₙ + T.c i * h)‖ ≤ hs.R) (e2 : X) :
    ‖stageDefectRem T S hs tₙ h 2 i - (h ^ 2) • hs.G₁_deriv 0 tₙ e2‖ ≤
      (hs.M_f / 6) * h ^ 3 + (hs.M₂ / 2) *
        ‖T.semigroupStage S g tₙ h (u tₙ) i - u (tₙ + T.c i * h)‖ ^ 2 +
      hs.M_G * h * ‖T.semigroupStage S g tₙ h (u tₙ) i - u (tₙ + T.c i * h)‖ +
      hs.M₁ * ‖T.semigroupStage S g tₙ h (u tₙ) i - u (tₙ + T.c i * h) - (h ^ 2) • e2‖ := by
  let E := T.semigroupStage S g tₙ h (u tₙ) i - u (tₙ + T.c i * h)
  have htci : tₙ + T.c i * h ∈ Set.Icc t₀ T₁ := ⟨by nlinarith, by nlinarith⟩
  have htn_mem : tₙ ∈ Set.Icc t₀ T₁ := ⟨htₙ, by linarith⟩
  have hft := f_taylor_node_le hs (m := 2) (by omega) hc0 hc1 htₙ hh htci.2
  have hst := strip_taylor1 hs htci hE
  rw [show u (tₙ + T.c i * h) + E = T.semigroupStage S g tₙ h (u tₙ) i by dsimp [E]; abel] at hst
  have hG := G₁_taylor_node_le hs (m := 0) (by omega) hc0 hc1 htₙ hh htci.2
  simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
    one_smul, zero_add] at hG
  have hG0 : ‖hs.G₁_deriv 0 tₙ‖ ≤ hs.M₁ := by
    rw [hs.hG0 tₙ htn_mem]
    exact hs.hD₁_bound tₙ htn_mem (u tₙ) (by simpa using hs.hR.le)
  have hsplit : stageDefectRem T S hs tₙ h 2 i - (h ^ 2) • hs.G₁_deriv 0 tₙ e2 =
      (g (tₙ + T.c i * h) (u (tₙ + T.c i * h)) - g tₙ (u tₙ) -
        ∑ r ∈ Finset.range 2, ((T.c i * h) ^ (r + 1) / ((r + 1).factorial : ℝ)) •
          hs.f_deriv (r + 1) tₙ) +
      (g (tₙ + T.c i * h) (T.semigroupStage S g tₙ h (u tₙ) i) -
        g (tₙ + T.c i * h) (u (tₙ + T.c i * h)) - hs.D₁ (tₙ + T.c i * h) (u (tₙ + T.c i * h)) E) +
      (hs.D₁ (tₙ + T.c i * h) (u (tₙ + T.c i * h)) - hs.G₁_deriv 0 tₙ) E +
      hs.G₁_deriv 0 tₙ (E - (h ^ 2) • e2) := by
    rw [stageDefectRem_eq_add]
    simp only [sub_apply, map_sub, _root_.map_smul]; abel
  have h1 : ‖(hs.D₁ (tₙ + T.c i * h) (u (tₙ + T.c i * h)) - hs.G₁_deriv 0 tₙ) E‖ ≤
      hs.M_G * h * ‖E‖ :=
    ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
      (by simpa [Nat.factorial] using hG) (norm_nonneg _))).trans_eq (by ring)
  have h2 : ‖hs.G₁_deriv 0 tₙ (E - (h ^ 2) • e2)‖ ≤ hs.M₁ * ‖E - (h ^ 2) • e2‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hG0 (norm_nonneg _))
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add (hft.trans_eq (by norm_num [Nat.factorial]; ring))
      hst)) h1)) h2)

/-- Order $3$ defect-remainder estimate for `stageDefectRem T S hs tₙ h 3 i`. -/
theorem stageDefectRem_3_le {s p : ℕ} (T : ExpRKTableau s)
    (S : StronglyContinuousSemigroup X) {g : ℝ → X → X} {t₀ T₁ : ℝ} {u : ℝ → X}
    (hs : StripSmoothness g t₀ T₁ u p) (hp : 4 ≤ p) {tₙ h : ℝ} (htₙ : t₀ ≤ tₙ) (hh : 0 ≤ h)
    (htch : tₙ + h ≤ T₁) {i : Fin s} (hc0 : 0 ≤ T.c i) (hc1 : T.c i ≤ 1)
    (hE : ‖T.semigroupStage S g tₙ h (u tₙ) i - u (tₙ + T.c i * h)‖ ≤ hs.R) (e2 e3 : X) :
    ‖stageDefectRem T S hs tₙ h 3 i - ((h ^ 2) • hs.G₁_deriv 0 tₙ e2 +
        (h ^ 3) • (hs.G₁_deriv 0 tₙ e3 + (T.c i) • hs.G₁_deriv 1 tₙ e2))‖ ≤
      (hs.M_f / 24) * h ^ 4 + (hs.M₂ / 2) *
        ‖T.semigroupStage S g tₙ h (u tₙ) i - u (tₙ + T.c i * h)‖ ^ 2 +
      (hs.M_G / 2) * h ^ 2 * ‖T.semigroupStage S g tₙ h (u tₙ) i - u (tₙ + T.c i * h)‖ +
      hs.M₁ * ‖T.semigroupStage S g tₙ h (u tₙ) i - u (tₙ + T.c i * h) -
        (h ^ 2) • e2 - (h ^ 3) • e3‖ +
      hs.M_G * h * ‖T.semigroupStage S g tₙ h (u tₙ) i - u (tₙ + T.c i * h) - (h ^ 2) • e2‖ := by
  let E := T.semigroupStage S g tₙ h (u tₙ) i - u (tₙ + T.c i * h)
  have htci : tₙ + T.c i * h ∈ Set.Icc t₀ T₁ := ⟨by nlinarith, by nlinarith⟩
  have htn_mem : tₙ ∈ Set.Icc t₀ T₁ := ⟨htₙ, by linarith⟩
  have hft := f_taylor_node_le hs (m := 3) (by omega) hc0 hc1 htₙ hh htci.2
  have hst := strip_taylor1 hs htci hE
  rw [show u (tₙ + T.c i * h) + E = T.semigroupStage S g tₙ h (u tₙ) i by dsimp [E]; abel] at hst
  have hG := G₁_taylor_node_le hs (m := 1) (by omega) hc0 hc1 htₙ hh htci.2
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hG
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul, pow_one,
    Nat.factorial_one] at hG
  have hG0 : ‖hs.G₁_deriv 0 tₙ‖ ≤ hs.M₁ := by
    rw [hs.hG0 tₙ htn_mem]; exact hs.hD₁_bound tₙ htn_mem (u tₙ) (by simpa using hs.hR.le)
  have hG1 : ‖hs.G₁_deriv 1 tₙ‖ ≤ hs.M_G := hs.hG_bound 1 (by omega) tₙ htn_mem
  have hsplit : stageDefectRem T S hs tₙ h 3 i - ((h ^ 2) • hs.G₁_deriv 0 tₙ e2 +
        (h ^ 3) • (hs.G₁_deriv 0 tₙ e3 + (T.c i) • hs.G₁_deriv 1 tₙ e2)) =
      (g (tₙ + T.c i * h) (u (tₙ + T.c i * h)) - g tₙ (u tₙ) -
        ∑ r ∈ Finset.range 3, ((T.c i * h) ^ (r + 1) / ((r + 1).factorial : ℝ)) •
          hs.f_deriv (r + 1) tₙ) +
      (g (tₙ + T.c i * h) (T.semigroupStage S g tₙ h (u tₙ) i) -
        g (tₙ + T.c i * h) (u (tₙ + T.c i * h)) - hs.D₁ (tₙ + T.c i * h) (u (tₙ + T.c i * h)) E) +
      (hs.D₁ (tₙ + T.c i * h) (u (tₙ + T.c i * h)) -
        (hs.G₁_deriv 0 tₙ + (T.c i * h) • hs.G₁_deriv 1 tₙ)) E +
      hs.G₁_deriv 0 tₙ (E - (h ^ 2) • e2 - (h ^ 3) • e3) +
      (T.c i * h) • hs.G₁_deriv 1 tₙ (E - (h ^ 2) • e2) := by
    rw [stageDefectRem_eq_add]
    generalize (∑ r ∈ Finset.range 3, ((T.c i * h) ^ (r + 1) / ((r + 1).factorial : ℝ)) •
      hs.f_deriv (r + 1) tₙ) = Sf
    simp only [sub_apply, add_apply, smul_apply, map_sub, _root_.map_smul, smul_add, smul_sub,
      smul_smul]
    rw [show h ^ 3 * T.c i = T.c i * h * h ^ 2 by ring]; abel
  have hG' : ‖hs.D₁ (tₙ + T.c i * h) (u (tₙ + T.c i * h)) -
      (hs.G₁_deriv 0 tₙ + (T.c i * h) • hs.G₁_deriv 1 tₙ)‖ ≤ (hs.M_G / 2) * h ^ 2 := by
    norm_num [Nat.factorial] at hG
    exact hG.trans_eq (by ring)
  have h1 : ‖(hs.D₁ (tₙ + T.c i * h) (u (tₙ + T.c i * h)) -
        (hs.G₁_deriv 0 tₙ + (T.c i * h) • hs.G₁_deriv 1 tₙ)) E‖ ≤ (hs.M_G / 2) * h ^ 2 * ‖E‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hG' (norm_nonneg _))
  have h2 : ‖hs.G₁_deriv 0 tₙ (E - (h ^ 2) • e2 - (h ^ 3) • e3)‖ ≤
      hs.M₁ * ‖E - (h ^ 2) • e2 - (h ^ 3) • e3‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hG0 (norm_nonneg _))
  have h3 : ‖(T.c i * h) • hs.G₁_deriv 1 tₙ (E - (h ^ 2) • e2)‖ ≤
      hs.M_G * h * ‖E - (h ^ 2) • e2‖ := by
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hc0 hh)]
    calc T.c i * h * ‖hs.G₁_deriv 1 tₙ (E - (h ^ 2) • e2)‖
        ≤ (1 * h) * (hs.M_G * ‖E - (h ^ 2) • e2‖) := mul_le_mul
          (mul_le_mul_of_nonneg_right hc1 hh) ((ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right hG1 (norm_nonneg _))) (norm_nonneg _)
          (mul_nonneg zero_le_one hh)
      _ = hs.M_G * h * ‖E - (h ^ 2) • e2‖ := by ring
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
      (hft.trans_eq (by norm_num [Nat.factorial]; ring)) hst)) h1)) h2)) h3)

/-- Order $4$ defect-remainder estimate for `stageDefectRem T S hs tₙ h 4 i`. -/
theorem stageDefectRem_4_le {s p : ℕ} (T : ExpRKTableau s)
    (S : StronglyContinuousSemigroup X) {g : ℝ → X → X} {t₀ T₁ : ℝ} {u : ℝ → X}
    (hs : StripSmoothness g t₀ T₁ u p) (hp : 5 ≤ p) {tₙ h : ℝ} (htₙ : t₀ ≤ tₙ) (hh : 0 ≤ h)
    (htch : tₙ + h ≤ T₁) {i : Fin s} (hc0 : 0 ≤ T.c i) (hc1 : T.c i ≤ 1)
    (hE : ‖T.semigroupStage S g tₙ h (u tₙ) i - u (tₙ + T.c i * h)‖ ≤ hs.R) (e2 e3 e4 : X) :
    ‖stageDefectRem T S hs tₙ h 4 i - ((h ^ 2) • hs.G₁_deriv 0 tₙ e2 +
        (h ^ 3) • (hs.G₁_deriv 0 tₙ e3 + (T.c i) • hs.G₁_deriv 1 tₙ e2) +
        (h ^ 4) • (hs.G₁_deriv 0 tₙ e4 + (T.c i) • hs.G₁_deriv 1 tₙ e3 +
          ((T.c i) ^ 2 / 2) • hs.G₁_deriv 2 tₙ e2 +
          (1 / 2 : ℝ) • hs.D₂ tₙ (u tₙ) e2 e2))‖ ≤
      (hs.M_f / 120) * h ^ 5 + (hs.M₃ / 6) *
        ‖T.semigroupStage S g tₙ h (u tₙ) i - u (tₙ + T.c i * h)‖ ^ 3 +
      (1 / 2 : ℝ) * (hs.M₂t * h * ‖T.semigroupStage S g tₙ h (u tₙ) i - u (tₙ + T.c i * h)‖ ^ 2 +
        hs.M₂ * ‖T.semigroupStage S g tₙ h (u tₙ) i - u (tₙ + T.c i * h) - (h ^ 2) • e2‖ *
          ‖T.semigroupStage S g tₙ h (u tₙ) i - u (tₙ + T.c i * h)‖ +
        hs.M₂ * ‖(h ^ 2) • e2‖ *
          ‖T.semigroupStage S g tₙ h (u tₙ) i - u (tₙ + T.c i * h) - (h ^ 2) • e2‖) +
      (hs.M_G / 6) * h ^ 3 * ‖T.semigroupStage S g tₙ h (u tₙ) i - u (tₙ + T.c i * h)‖ +
      hs.M₁ * ‖T.semigroupStage S g tₙ h (u tₙ) i - u (tₙ + T.c i * h) -
        (h ^ 2) • e2 - (h ^ 3) • e3 - (h ^ 4) • e4‖ +
      hs.M_G * h * ‖T.semigroupStage S g tₙ h (u tₙ) i - u (tₙ + T.c i * h) -
        (h ^ 2) • e2 - (h ^ 3) • e3‖ +
      (hs.M_G / 2) * h ^ 2 *
        ‖T.semigroupStage S g tₙ h (u tₙ) i - u (tₙ + T.c i * h) - (h ^ 2) • e2‖ := by
  let E := T.semigroupStage S g tₙ h (u tₙ) i - u (tₙ + T.c i * h)
  have htci : tₙ + T.c i * h ∈ Set.Icc t₀ T₁ := ⟨by nlinarith, by nlinarith⟩
  have htn_mem : tₙ ∈ Set.Icc t₀ T₁ := ⟨htₙ, by linarith⟩
  have hft := f_taylor_node_le hs (m := 4) (by omega) hc0 hc1 htₙ hh htci.2
  have hst := strip_taylor2 hs htci hE
  rw [show u (tₙ + T.c i * h) + E = T.semigroupStage S g tₙ h (u tₙ) i by dsimp [E]; abel] at hst
  have hG := G₁_taylor_node_le hs (m := 2) (by omega) hc0 hc1 htₙ hh htci.2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hG
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul, pow_one,
    Nat.factorial_one] at hG
  have hG0 : ‖hs.G₁_deriv 0 tₙ‖ ≤ hs.M₁ := by
    rw [hs.hG0 tₙ htn_mem]; exact hs.hD₁_bound tₙ htn_mem (u tₙ) (by simpa using hs.hR.le)
  have hG1 : ‖hs.G₁_deriv 1 tₙ‖ ≤ hs.M_G := hs.hG_bound 1 (by omega) tₙ htn_mem
  have hG2 : ‖hs.G₁_deriv 2 tₙ‖ ≤ hs.M_G := hs.hG_bound 2 (by omega) tₙ htn_mem
  have hD2_b : ‖hs.D₂ tₙ (u tₙ)‖ ≤ hs.M₂ := hs.hD₂_bound tₙ htn_mem (u tₙ) (by simpa using hs.hR.le)
  let G₂ := hs.G₁_deriv 0 tₙ + (T.c i * h) • hs.G₁_deriv 1 tₙ +
    ((T.c i * h) ^ 2 / 2) • hs.G₁_deriv 2 tₙ
  have hsplit : stageDefectRem T S hs tₙ h 4 i - ((h ^ 2) • hs.G₁_deriv 0 tₙ e2 +
        (h ^ 3) • (hs.G₁_deriv 0 tₙ e3 + (T.c i) • hs.G₁_deriv 1 tₙ e2) +
        (h ^ 4) • (hs.G₁_deriv 0 tₙ e4 + (T.c i) • hs.G₁_deriv 1 tₙ e3 +
          ((T.c i) ^ 2 / 2) • hs.G₁_deriv 2 tₙ e2 + (1 / 2 : ℝ) • hs.D₂ tₙ (u tₙ) e2 e2)) =
      (g (tₙ + T.c i * h) (u (tₙ + T.c i * h)) - g tₙ (u tₙ) -
        ∑ r ∈ Finset.range 4, ((T.c i * h) ^ (r + 1) / ((r + 1).factorial : ℝ)) •
          hs.f_deriv (r + 1) tₙ) +
      (g (tₙ + T.c i * h) (T.semigroupStage S g tₙ h (u tₙ) i) -
        g (tₙ + T.c i * h) (u (tₙ + T.c i * h)) - hs.D₁ (tₙ + T.c i * h) (u (tₙ + T.c i * h)) E -
        (1 / 2 : ℝ) • hs.D₂ (tₙ + T.c i * h) (u (tₙ + T.c i * h)) E E) +
      (1 / 2 : ℝ) • ((hs.D₂ (tₙ + T.c i * h) (u (tₙ + T.c i * h)) - hs.D₂ tₙ (u tₙ)) E E +
        hs.D₂ tₙ (u tₙ) (E - (h ^ 2) • e2) E +
        hs.D₂ tₙ (u tₙ) ((h ^ 2) • e2) (E - (h ^ 2) • e2)) +
      (hs.D₁ (tₙ + T.c i * h) (u (tₙ + T.c i * h)) - G₂) E +
      hs.G₁_deriv 0 tₙ (E - (h ^ 2) • e2 - (h ^ 3) • e3 - (h ^ 4) • e4) +
      (T.c i * h) • hs.G₁_deriv 1 tₙ (E - (h ^ 2) • e2 - (h ^ 3) • e3) +
      ((T.c i * h) ^ 2 / 2) • hs.G₁_deriv 2 tₙ (E - (h ^ 2) • e2) := by
    rw [stageDefectRem_eq_add]
    generalize (∑ r ∈ Finset.range 4, ((T.c i * h) ^ (r + 1) / ((r + 1).factorial : ℝ)) •
      hs.f_deriv (r + 1) tₙ) = Sf
    simp only [G₂, sub_apply, add_apply, smul_apply, map_sub, _root_.map_smul, smul_add, smul_sub,
      smul_smul]
    rw [show h ^ 3 * T.c i = T.c i * h * h ^ 2 by ring,
      show h ^ 4 * T.c i = T.c i * h * h ^ 3 by ring,
      show h ^ 4 * (T.c i ^ 2 / 2) = (T.c i * h) ^ 2 / 2 * h ^ 2 by ring,
      show h ^ 4 * (1 / 2 : ℝ) = (1 / 2 : ℝ) * (h ^ 2 * h ^ 2) by ring]; abel
  have hD2_t : ‖(hs.D₂ (tₙ + T.c i * h) (u (tₙ + T.c i * h)) - hs.D₂ tₙ (u tₙ)) E E‖ ≤
      hs.M₂t * h * ‖E‖ ^ 2 := by
    have ht := (hs.hD₂_time _ htci _ htn_mem).trans_eq (by
      rw [add_sub_cancel_left, abs_of_nonneg (mul_nonneg hc0 hh)])
    have hc_le : hs.M₂t * (T.c i * h) ≤ hs.M₂t * h :=
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hh hc1) hs.hM₂t
    calc ‖(hs.D₂ (tₙ + T.c i * h) (u (tₙ + T.c i * h)) - hs.D₂ tₙ (u tₙ)) E E‖
        ≤ ‖hs.D₂ (tₙ + T.c i * h) (u (tₙ + T.c i * h)) - hs.D₂ tₙ (u tₙ)‖ * ‖E‖ * ‖E‖ :=
          ContinuousLinearMap.le_opNorm₂ _ _ _
      _ ≤ (hs.M₂t * h) * ‖E‖ * ‖E‖ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (ht.trans hc_le) (norm_nonneg _)) (norm_nonneg _)
      _ = hs.M₂t * h * ‖E‖ ^ 2 := by ring
  have hD2_all : ‖(1 / 2 : ℝ) • ((hs.D₂ (tₙ + T.c i * h) (u (tₙ + T.c i * h)) -
        hs.D₂ tₙ (u tₙ)) E E + hs.D₂ tₙ (u tₙ) (E - (h ^ 2) • e2) E +
        hs.D₂ tₙ (u tₙ) ((h ^ 2) • e2) (E - (h ^ 2) • e2))‖ ≤
      (1 / 2 : ℝ) * (hs.M₂t * h * ‖E‖ ^ 2 + hs.M₂ * ‖E - (h ^ 2) • e2‖ * ‖E‖ +
        hs.M₂ * ‖(h ^ 2) • e2‖ * ‖E - (h ^ 2) • e2‖) := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add hD2_t ((ContinuousLinearMap.le_opNorm₂ _ _ _).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD2_b (norm_nonneg _))
          (norm_nonneg _))))) ((ContinuousLinearMap.le_opNorm₂ _ _ _).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD2_b (norm_nonneg _))
        (norm_nonneg _))))) (by positivity)
  have hG' : ‖hs.D₁ (tₙ + T.c i * h) (u (tₙ + T.c i * h)) - G₂‖ ≤ (hs.M_G / 6) * h ^ 3 := by
    dsimp only [G₂]; norm_num [Nat.factorial] at hG
    exact hG.trans_eq (by ring)
  have h1 : ‖(hs.D₁ (tₙ + T.c i * h) (u (tₙ + T.c i * h)) - G₂) E‖ ≤
      (hs.M_G / 6) * h ^ 3 * ‖E‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hG' (norm_nonneg _))
  have h2 : ‖hs.G₁_deriv 0 tₙ (E - (h ^ 2) • e2 - (h ^ 3) • e3 - (h ^ 4) • e4)‖ ≤
      hs.M₁ * ‖E - (h ^ 2) • e2 - (h ^ 3) • e3 - (h ^ 4) • e4‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hG0 (norm_nonneg _))
  have h3 : ‖(T.c i * h) • hs.G₁_deriv 1 tₙ (E - (h ^ 2) • e2 - (h ^ 3) • e3)‖ ≤
      hs.M_G * h * ‖E - (h ^ 2) • e2 - (h ^ 3) • e3‖ := by
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hc0 hh)]
    exact (mul_le_mul (mul_le_of_le_one_left hh hc1) ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right hG1 (norm_nonneg _))) (norm_nonneg _) hh).trans_eq (by ring)
  have h4 : ‖((T.c i * h) ^ 2 / 2) • hs.G₁_deriv 2 tₙ (E - (h ^ 2) • e2)‖ ≤
      (hs.M_G / 2) * h ^ 2 * ‖E - (h ^ 2) • e2‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have hsq : (T.c i * h) ^ 2 / 2 ≤ h ^ 2 / 2 := div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (mul_nonneg hc0 hh) (mul_le_of_le_one_left hh hc1) 2) zero_le_two
    exact (mul_le_mul hsq ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right hG2 (norm_nonneg _))) (norm_nonneg _) (by positivity)).trans_eq
      (by ring)
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
        (hft.trans_eq (by norm_num [Nat.factorial]; ring)) hst)) hD2_all)) h1)) h2)) h3)) h4)

private theorem norm_stageDuhRem_le {s p : ℕ} (T : ExpRKTableau s)
    (S : StronglyContinuousSemigroup X) {ω M_S B₀ : ℝ} (hb : S.HasGrowthBound ω M_S)
    (hB : ∀ {h : ℝ}, 0 ≤ h → h ≤ 1 → ∀ c ∈ Set.Icc (0 : ℝ) 1, ∀ m : ℕ,
      M_S * Real.exp (max ω 0 * (c * h)) / ((m + 2).factorial : ℝ) ≤ B₀)
    {g : ℝ → X → X} {t₀ T₁ : ℝ} {u : ℝ → X} (hmild : IsMildSolutionOn S g t₀ T₁ u)
    (hp : 1 ≤ p) (hs : StripSmoothness g t₀ T₁ u p) {m : ℕ} (hm : m + 1 ≤ p)
    {tₙ h : ℝ} (htₙ : t₀ ≤ tₙ) (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (htch : tₙ + h ≤ T₁)
    {i : Fin s} (hc0 : 0 ≤ T.c i) (hc1 : T.c i ≤ 1) :
    ‖stageDuhRem T S hs tₙ h m i‖ ≤ B₀ * hs.M_f * h ^ (m + 2) := by
  have hM0 : 0 ≤ M_S := zero_le_one.trans hb.one_le
  have hB₀0 : 0 ≤ B₀ := by
    have h0 := hB hh0 hh1 0 (Set.left_mem_Icc.mpr zero_le_one) 0
    have h0_nn : 0 ≤ M_S * Real.exp (max ω 0 * (0 * h)) / ((0 + 2).factorial : ℝ) := by positivity
    exact h0_nn.trans h0
  have hdt := duhamel_mild_taylor_shift_le hb hmild hp hs hm htₙ (mul_nonneg hc0 hh0)
    (by nlinarith)
  have hpow : (T.c i * h) ^ (m + 2) ≤ h ^ (m + 2) :=
    pow_le_pow_left₀ (mul_nonneg hc0 hh0) (mul_le_of_le_one_left hh0 hc1) (m + 2)
  have h1 : M_S * Real.exp (max ω 0 * (T.c i * h)) * hs.M_f / ((m + 2).factorial : ℝ) ≤
      B₀ * hs.M_f := by
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (hB hh0 hh1 _ ⟨hc0, hc1⟩ m) hs.hM_f
  exact hdt.trans (mul_le_mul h1 hpow (by positivity) (mul_nonneg hB₀0 hs.hM_f))

/-- Duhamel variation-of-constants Taylor remainder bound for `stepDuhRem`. -/
theorem norm_stepDuhRem_le (S : StronglyContinuousSemigroup X)
    {ω M_S B₀ : ℝ} (hb : S.HasGrowthBound ω M_S)
    (hB : ∀ {h : ℝ}, 0 ≤ h → h ≤ 1 → ∀ c ∈ Set.Icc (0 : ℝ) 1, ∀ m : ℕ,
      M_S * Real.exp (max ω 0 * (c * h)) / ((m + 2).factorial : ℝ) ≤ B₀)
    {g : ℝ → X → X} {t₀ T₁ : ℝ} {u : ℝ → X} {p : ℕ} (hmild : IsMildSolutionOn S g t₀ T₁ u)
    (hp : 1 ≤ p) (hs : StripSmoothness g t₀ T₁ u p) {m : ℕ} (hm : m + 1 ≤ p)
    {tₙ h : ℝ} (htₙ : t₀ ≤ tₙ) (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (htch : tₙ + h ≤ T₁) :
    ‖stepDuhRem S hs tₙ h m‖ ≤ B₀ * hs.M_f * h ^ (m + 2) := by
  have hdt := duhamel_mild_taylor_shift_le hb hmild hp hs hm htₙ hh0 htch
  have h1 := hB hh0 hh1 1 (Set.right_mem_Icc.mpr zero_le_one) m
  rw [one_mul] at h1
  have h1' : M_S * Real.exp (max ω 0 * h) * hs.M_f / ((m + 2).factorial : ℝ) ≤ B₀ * hs.M_f := by
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right h1 hs.hM_f
  exact hdt.trans (mul_le_mul_of_nonneg_right h1' (by positivity))

private theorem sum_fin_lt_eq_sum_range {s : ℕ} (f : ℕ → ℝ) (i : Fin s) :
    (∑ j : Fin s, if (j : ℕ) < (i : ℕ) then f j else 0) = ∑ m ∈ Finset.range (i : ℕ), f m := by
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ if k < (i : ℕ) then f k else 0),
    ← Finset.sum_filter]
  refine Finset.sum_congr (by ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega)
    fun _ _ ↦ rfl

private theorem norm_sum_aOp_le {s : ℕ} (T : ExpRKTableau s) (S : StronglyContinuousSemigroup X)
    {h : ℝ} {i : Fin s} {B₀ : ℝ} (hBa : ∀ i j : Fin s, ‖evalPhiWeight (T.a i j) S h‖ ≤ B₀)
    (v : Fin s → X) {b : ℝ} (hb : 0 ≤ b) (hB₀ : 0 ≤ B₀)
    (hv : ∀ j : Fin s, (j : ℕ) < (i : ℕ) → ‖v j‖ ≤ b) :
    ‖∑ j : Fin s, if (j : ℕ) < (i : ℕ) then evalPhiWeight (T.a i j) S h (v j) else 0‖ ≤
      (s : ℝ) * B₀ * b := by
  have hterm : ∀ j : Fin s,
      ‖if (j : ℕ) < (i : ℕ) then evalPhiWeight (T.a i j) S h (v j) else 0‖ ≤ B₀ * b := by
    intro j
    by_cases hlt : (j : ℕ) < (i : ℕ)
    · simp only [hlt, ↓reduceIte]
      exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hBa i j) (hv j hlt)
        (norm_nonneg _) hB₀)
    · simp only [hlt, ↓reduceIte, norm_zero]; positivity
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ ↦ hterm j).trans ?_)
  simp [Finset.sum_const, nsmul_eq_mul]; ring_nf; rfl

/-- Exact-start stage closeness (`‖Û_i - u(tₙ + c_i h)‖ ≤ min (R/2) (C h²)`) and Taylor
expansions up to $O(h^p)$ for $2 \le p \le 5$. -/
theorem stage_exact_close_and_expansion {s p : ℕ} {T : ExpRKTableau s}
    (hT_sc : T.HasNonnegScales) (hT_unit : T.HasUnitNodes)
    (S : StronglyContinuousSemigroup X) {g : ℝ → X → X} {t₀ T₁ : ℝ} {u : ℝ → X}
    (hmild : IsMildSolutionOn S g t₀ T₁ u) (hp : 2 ≤ p)
    (hs : StripSmoothness g t₀ T₁ u p) :
    ∃ C_st > 0, ∃ h_st > 0, ∀ tₙ h : ℝ, t₀ ≤ tₙ → 0 < h → h ≤ h_st → tₙ + h ≤ T₁ →
      ∀ i : Fin s,
        let E := T.semigroupStage S g tₙ h (u tₙ) i - u (tₙ + T.c i * h)
        ‖E‖ ≤ hs.R / 2 ∧ ‖E‖ ≤ C_st * h ^ 2 ∧
        ‖stageE2 T S hs tₙ h i‖ ≤ C_st ∧
        (3 ≤ p → ‖stageE3 T S hs tₙ h i‖ ≤ C_st ∧
          ‖E - (h ^ 2) • stageE2 T S hs tₙ h i‖ ≤ C_st * h ^ 3) ∧
        (4 ≤ p → ‖stageE4 T S hs tₙ h i‖ ≤ C_st ∧
          ‖E - (h ^ 2) • stageE2 T S hs tₙ h i -
            (h ^ 3) • stageE3 T S hs tₙ h i‖ ≤ C_st * h ^ 4) ∧
        (5 ≤ p → ‖E - (h ^ 2) • stageE2 T S hs tₙ h i -
          (h ^ 3) • stageE3 T S hs tₙ h i -
          (h ^ 4) • stageE4 T S hs tₙ h i‖ ≤ C_st * h ^ 5) := by
  obtain ⟨ω, M_S, B₀, hb, h1B₀, hB⟩ := exists_tableau_op_bound S T hT_sc hT_unit
  have hB₀0 : 0 ≤ B₀ := zero_le_one.trans h1B₀
  have hM_f := hs.hM_f
  have hM₁ := hs.hM₁
  have hM₂ := hs.hM₂
  have hM₃ := hs.hM₃
  have hM_G := hs.hM_G
  let α₂ := B₀ * hs.M_f + (s : ℝ) * B₀ * hs.M_f
  let β₂ := B₀ * hs.M₁
  let C₂ := α₂ * (1 + β₂) ^ s
  let C_e2 := B₀ * hs.M_f
  let C_e3 := B₀ * hs.M_f + (s : ℝ) * B₀ * (hs.M₁ * C_e2)
  let C_e4 := B₀ * hs.M_f + (s : ℝ) * B₀ * (hs.M₁ * C_e3 + hs.M_G * C_e2)
  let C₃ := B₀ * hs.M_f + (s : ℝ) * B₀ * (hs.M_f / 2 + hs.M₁ * C₂)
  let C₄ := B₀ * hs.M_f + (s : ℝ) * B₀ *
    (hs.M_f / 6 + (hs.M₂ / 2) * C₂ ^ 2 + hs.M_G * C₂ + hs.M₁ * C₃)
  let C₅ := B₀ * hs.M_f + (s : ℝ) * B₀ *
    (hs.M_f / 24 + (hs.M₂ / 2) * C₂ ^ 2 + (hs.M_G / 2) * C₂ + hs.M₁ * C₄ + hs.M_G * C₃)
  let C_st := max 1 (max C₂ (max C_e2 (max C_e3 (max C_e4 (max C₃ (max C₄ C₅))))))
  have hC_pos : 0 < C_st := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hC₂_nn : 0 ≤ C₂ := mul_nonneg (by dsimp [α₂]; positivity) (by dsimp [β₂]; positivity)
  let h_st := min 1 ((hs.R / 2) / C_st)
  have hh_st : 0 < h_st := lt_min zero_lt_one (div_pos (half_pos hs.hR) hC_pos)
  refine ⟨C_st, hC_pos, h_st, hh_st, fun tₙ h htₙ hh0 hhh htnh i ↦ ?_⟩
  have hh1 : h ≤ 1 := hhh.trans (min_le_left _ _)
  have hhR : C_st * h ^ 2 ≤ hs.R / 2 := by
    have hle1 : h ≤ (hs.R / 2) / C_st := hhh.trans (min_le_right _ _)
    have hle2 : h ^ 2 ≤ h := by nlinarith
    exact (mul_le_mul_of_nonneg_left (hle2.trans hle1) hC_pos.le).trans_eq
      (mul_div_cancel₀ _ hC_pos.ne')
  obtain ⟨hBa, _, hBpsi, hBop⟩ := hB hh0.le hh1
  have hE2_bd : ∀ j : Fin s, ‖stageE2 T S hs tₙ h j‖ ≤ C_e2 := fun j ↦ by
    rw [stageE2_def]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hBpsi 2 (by simp) j)
      (hs.hf_bound 1 (by omega) tₙ ⟨htₙ, by linarith⟩) (norm_nonneg _) hB₀0)
  have hE_close : ∀ k : ℕ, ∀ j : Fin s, (j : ℕ) ≤ k →
      ‖T.semigroupStage S g tₙ h (u tₙ) j - u (tₙ + T.c j * h)‖ ≤
        α₂ * (1 + β₂) ^ (j : ℕ) * h ^ 2 ∧
      ‖T.semigroupStage S g tₙ h (u tₙ) j - u (tₙ + T.c j * h)‖ ≤ hs.R / 2 := by
    intro k; induction k with
    | zero =>
      intro j hj
      have hj0 : (j : ℕ) = 0 := Nat.eq_zero_of_le_zero hj
      have hm := stage_master_eq T S hs ⟨htₙ, by linarith⟩ (h := h) 0 j
      simp only [Finset.range_zero, Finset.sum_empty, hj0, not_lt_zero, ↓reduceIte,
        Finset.sum_const_zero, smul_zero, zero_add, zero_sub] at hm
      have hduh := norm_stageDuhRem_le T S hb (fun {h'} h0 h1 c hc m ↦
        (hB h0 h1).2.2.2 c hc |>.2.2 m) hmild (by omega) hs (m := 0) (by omega) htₙ hh0.le hh1
        htnh (hT_unit j).1 (hT_unit j).2
      rw [hm, norm_neg, hj0]
      have h1 : ‖stageDuhRem T S hs tₙ h 0 j‖ ≤ α₂ * (1 + β₂) ^ 0 * h ^ 2 :=
        hduh.trans (by
          rw [pow_zero]; dsimp [α₂]
          nlinarith [show (0 : ℝ) ≤ (s : ℝ) * B₀ * hs.M_f by positivity])
      have h2 : α₂ * (1 + β₂) ^ 0 * h ^ 2 ≤ C_st * h ^ 2 := by
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg h)
        have : α₂ * (1 + β₂) ^ 0 ≤ C₂ := mul_le_mul_of_nonneg_left
          (one_le_pow₀ (le_add_of_nonneg_right (by dsimp [β₂]; positivity)))
          (by dsimp [α₂]; positivity)
        exact this.trans (le_trans (le_max_left _ _) (le_max_right _ _))
      exact ⟨h1, (h1.trans h2).trans hhR⟩
    | succ k ih =>
      intro j hj
      rcases Nat.lt_or_eq_of_le hj with hlt | heq
      · exact ih j (Nat.lt_succ_iff.mp hlt)
      · have hm := stage_master_eq T S hs ⟨htₙ, by linarith⟩ (h := h) 0 j
        simp only [Finset.range_zero, Finset.sum_empty, zero_add] at hm
        have hduh := norm_stageDuhRem_le T S hb (fun {h'} h0 h1 c hc m ↦
          (hB h0 h1).2.2.2 c hc |>.2.2 m) hmild (by omega) hs (m := 0) (by omega) htₙ hh0.le hh1
          htnh (hT_unit j).1 (hT_unit j).2
        have hsum_le : ‖h • ∑ l : Fin s, if (l : ℕ) < (j : ℕ) then
            evalPhiWeight (T.a j l) S h (stageDefectRem T S hs tₙ h 0 l) else 0‖ ≤
            (s : ℝ) * B₀ * hs.M_f * h ^ 2 +
              β₂ * (∑ l : Fin s, if (l : ℕ) < (j : ℕ) then α₂ * (1 + β₂) ^ (l : ℕ) else 0) *
                h ^ 2 := by
          rw [norm_smul, Real.norm_of_nonneg hh0.le]
          have hterm : ∀ l : Fin s, ‖if (l : ℕ) < (j : ℕ) then
              evalPhiWeight (T.a j l) S h (stageDefectRem T S hs tₙ h 0 l) else 0‖ ≤
              (B₀ * hs.M_f) * h + (β₂ * (if (l : ℕ) < (j : ℕ) then
                α₂ * (1 + β₂) ^ (l : ℕ) else 0)) * h ^ 2 := fun l ↦ by
            by_cases hlj : (l : ℕ) < (j : ℕ)
            · simp only [hlj, ↓reduceIte]
              have ihl := ih l (by omega)
              have hdef := stageDefectRem_01_le T S hs (m := 0) (by omega) htₙ hh0.le htnh
                (hT_unit l).1 (hT_unit l).2 (ihl.2.trans (by linarith [hs.hR]))
              have h1 := ((ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul (hBa j l) hdef (norm_nonneg _) hB₀0)).trans
                (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left ihl.1
                  hM₁)) hB₀0)
              dsimp only [β₂]; simpa [pow_one] using h1.trans_eq (by ring)
            · simp only [hlj, ↓reduceIte, norm_zero, mul_zero]; positivity
          calc h * ‖∑ l : Fin s, _‖
              ≤ h * ∑ l : Fin s, ((B₀ * hs.M_f) * h +
                  (β₂ * (if (l : ℕ) < (j : ℕ) then α₂ * (1 + β₂) ^ (l : ℕ) else 0)) * h ^ 2) :=
                mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦
                  hterm l)) hh0.le
            _ ≤ (s : ℝ) * B₀ * hs.M_f * h ^ 2 + β₂ * (∑ l : Fin s,
                  if (l : ℕ) < (j : ℕ) then α₂ * (1 + β₂) ^ (l : ℕ) else 0) * h ^ 2 := by
                rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                  nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum, mul_add]
                have h3 : h ^ 3 ≤ h ^ 2 := by nlinarith
                have hnn : 0 ≤ β₂ * ∑ l : Fin s,
                    if (l : ℕ) < (j : ℕ) then α₂ * (1 + β₂) ^ (l : ℕ) else 0 :=
                  mul_nonneg (by dsimp [β₂]; positivity) (Finset.sum_nonneg fun _ _ ↦ by
                    split_ifs <;> positivity)
                calc h * ((s : ℝ) * (B₀ * hs.M_f * h)) +
                      h * (β₂ * (∑ l : Fin s, if (l : ℕ) < (j : ℕ) then
                        α₂ * (1 + β₂) ^ (l : ℕ) else 0) * h ^ 2)
                    = (s : ℝ) * B₀ * hs.M_f * h ^ 2 + (β₂ * ∑ l : Fin s,
                        if (l : ℕ) < (j : ℕ) then α₂ * (1 + β₂) ^ (l : ℕ) else 0) * h ^ 3 := by
                      ring
                  _ ≤ (s : ℝ) * B₀ * hs.M_f * h ^ 2 + (β₂ * ∑ l : Fin s,
                        if (l : ℕ) < (j : ℕ) then α₂ * (1 + β₂) ^ (l : ℕ) else 0) * h ^ 2 :=
                      add_le_add le_rfl (mul_le_mul_of_nonneg_left h3 hnn)
        rw [sum_fin_lt_eq_sum_range (fun m ↦ α₂ * (1 + β₂) ^ m) j] at hsum_le
        have htot : ‖T.semigroupStage S g tₙ h (u tₙ) j - u (tₙ + T.c j * h)‖ ≤
            α₂ * (1 + β₂) ^ (j : ℕ) * h ^ 2 := by
          rw [hm]; refine (norm_sub_le _ _).trans ?_
          have h1 := add_le_add hsum_le (by simpa using hduh)
          calc ‖h • ∑ l : Fin s, _‖ + ‖stageDuhRem T S hs tₙ h 0 j‖
              ≤ (α₂ + β₂ * ∑ m ∈ Finset.range (j : ℕ), α₂ * (1 + β₂) ^ m) * h ^ 2 := by
                dsimp only [α₂]; linarith
            _ = α₂ * (1 + β₂) ^ (j : ℕ) * h ^ 2 := by rw [geom_rec_eq]
        have h1β : 1 ≤ 1 + β₂ := by dsimp [β₂]; exact le_add_of_nonneg_right (mul_nonneg hB₀0 hM₁)
        have hC2 : α₂ * (1 + β₂) ^ (j : ℕ) ≤ C₂ :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1β j.isLt.le) (by dsimp [α₂]; positivity)
        have hC : α₂ * (1 + β₂) ^ (j : ℕ) * h ^ 2 ≤ C_st * h ^ 2 :=
          mul_le_mul_of_nonneg_right (hC2.trans (le_trans (le_max_left _ _) (le_max_right _ _)))
            (sq_nonneg h)
        exact ⟨htot, (htot.trans hC).trans hhR⟩
  have hE2_all : ∀ j : Fin s,
      ‖T.semigroupStage S g tₙ h (u tₙ) j - u (tₙ + T.c j * h)‖ ≤ C₂ * h ^ 2 ∧
      ‖T.semigroupStage S g tₙ h (u tₙ) j - u (tₙ + T.c j * h)‖ ≤ hs.R / 2 := fun j ↦ by
    have hj := hE_close s j j.isLt.le
    have h1β : 1 ≤ 1 + β₂ := by dsimp [β₂]; exact le_add_of_nonneg_right (mul_nonneg hB₀0 hM₁)
    exact ⟨hj.1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ h1β j.isLt.le) (by dsimp [α₂]; positivity)) (sq_nonneg h)), hj.2⟩
  have hE3_bd : ∀ j : Fin s, ‖stageE3 T S hs tₙ h j‖ ≤ C_e3 := fun j ↦ by
    rw [stageE3_def]
    refine (norm_add_le _ _).trans (add_le_add ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul (hBpsi 3 (by simp) j) (hs.hf_bound 2 (by omega) tₙ ⟨htₙ, by linarith⟩)
        (norm_nonneg _) hB₀0)) (norm_sum_aOp_le T S hBa _ (b := hs.M₁ * C_e2)
          (by positivity) hB₀0 fun l _ ↦ by
            have hG0 : ‖hs.G₁_deriv 0 tₙ‖ ≤ hs.M₁ := by
              rw [hs.hG0 tₙ ⟨htₙ, by linarith⟩]
              exact hs.hD₁_bound tₙ ⟨htₙ, by linarith⟩ (u tₙ) (by simpa using hs.hR.le)
            exact (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul hG0 (hE2_bd l) (norm_nonneg _) hM₁)))
  have hrem3 : ∀ j : Fin s,
      ‖T.semigroupStage S g tₙ h (u tₙ) j - u (tₙ + T.c j * h) -
        (h ^ 2) • stageE2 T S hs tₙ h j‖ ≤ C₃ * h ^ 3 := fun j ↦ by
    have hm := stage_master_eq T S hs ⟨htₙ, by linarith⟩ (h := h) 1 j
    rw [Finset.sum_range_one, ← stageE2_def] at hm
    have hm' : T.semigroupStage S g tₙ h (u tₙ) j - u (tₙ + T.c j * h) -
        (h ^ 2) • stageE2 T S hs tₙ h j =
        h • ∑ l : Fin s, (if (l : ℕ) < (j : ℕ) then
          evalPhiWeight (T.a j l) S h (stageDefectRem T S hs tₙ h 1 l) else 0) -
        stageDuhRem T S hs tₙ h 1 j := by rw [hm]; abel
    rw [hm']
    have hsum := norm_sum_aOp_le (i := j) T S hBa (fun l ↦ stageDefectRem T S hs tₙ h 1 l)
      (b := (hs.M_f / 2 + hs.M₁ * C₂) * h ^ 2) (by positivity) hB₀0 fun l _ ↦ by
        have hl := stageDefectRem_01_le T S hs (m := 1) (by omega) htₙ hh0.le htnh
          (hT_unit l).1 (hT_unit l).2 ((hE2_all l).2.trans (by linarith [hs.hR]))
        norm_num [Nat.factorial] at hl
        exact (hl.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hE2_all l).1 hM₁))).trans_eq
          (by ring)
    have hduh := norm_stageDuhRem_le T S hb (fun {h'} h0 h1 c hc m ↦
      (hB h0 h1).2.2.2 c hc |>.2.2 m) hmild (by omega) hs (m := 1) (by omega) htₙ hh0.le hh1
      htnh (hT_unit j).1 (hT_unit j).2
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg hh0.le]
    exact (add_le_add (mul_le_mul_of_nonneg_left hsum hh0.le) hduh).trans_eq
      (by dsimp [C₃]; ring)
  have hE4_bd : 3 ≤ p → ∀ j : Fin s, ‖stageE4 T S hs tₙ h j‖ ≤ C_e4 := fun hp3 j ↦ by
    rw [stageE4_def]
    refine (norm_add_le _ _).trans (add_le_add ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul (hBpsi 4 (by simp) j) (hs.hf_bound 3 (by omega) tₙ ⟨htₙ, by linarith⟩)
        (norm_nonneg _) hB₀0)) (norm_sum_aOp_le T S hBa _ (b := hs.M₁ * C_e3 + hs.M_G * C_e2)
          (by positivity) hB₀0 fun l _ ↦ by
            have hG0 : ‖hs.G₁_deriv 0 tₙ‖ ≤ hs.M₁ := by
              rw [hs.hG0 tₙ ⟨htₙ, by linarith⟩]
              exact hs.hD₁_bound tₙ ⟨htₙ, by linarith⟩ (u tₙ) (by simpa using hs.hR.le)
            have hG1 : ‖hs.G₁_deriv 1 tₙ‖ ≤ hs.M_G :=
              hs.hG_bound 1 (by omega) tₙ ⟨htₙ, by linarith⟩
            refine (norm_add_le _ _).trans (add_le_add ((ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul hG0 (hE3_bd l) (norm_nonneg _) hM₁)) ?_)
            rw [norm_smul, Real.norm_of_nonneg (hT_unit l).1]
            exact (mul_le_mul (hT_unit l).2 ((ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul hG1 (hE2_bd l) (norm_nonneg _) hM_G))
              (norm_nonneg _) zero_le_one).trans_eq (one_mul _)))
  have hrem4 : 3 ≤ p → ∀ j : Fin s,
      ‖T.semigroupStage S g tₙ h (u tₙ) j - u (tₙ + T.c j * h) -
        (h ^ 2) • stageE2 T S hs tₙ h j - (h ^ 3) • stageE3 T S hs tₙ h j‖ ≤ C₄ * h ^ 4 :=
    fun hp3 j ↦ by
      have hm := stage_master_eq T S hs ⟨htₙ, by linarith⟩ (h := h) 2 j
      rw [Finset.sum_range_succ, Finset.sum_range_one, ← stageE2_def] at hm
      simp only [Nat.reduceAdd, Nat.zero_add] at hm
      have hsplit : T.semigroupStage S g tₙ h (u tₙ) j - u (tₙ + T.c j * h) -
          (h ^ 2) • stageE2 T S hs tₙ h j - (h ^ 3) • stageE3 T S hs tₙ h j =
          h • ∑ l : Fin s, (if (l : ℕ) < (j : ℕ) then evalPhiWeight (T.a j l) S h
            (stageDefectRem T S hs tₙ h 2 l - (h ^ 2) • hs.G₁_deriv 0 tₙ (stageE2 T S hs tₙ h l))
          else 0) - stageDuhRem T S hs tₙ h 2 j := by
        rw [hm, stageE3_def, smul_add]
        have hsub : (h • ∑ l : Fin s, if (l : ℕ) < (j : ℕ) then
            evalPhiWeight (T.a j l) S h (stageDefectRem T S hs tₙ h 2 l) else 0) -
            h ^ 3 • (∑ l : Fin s, if (l : ℕ) < (j : ℕ) then
              evalPhiWeight (T.a j l) S h (hs.G₁_deriv 0 tₙ (stageE2 T S hs tₙ h l)) else 0) =
            h • ∑ l : Fin s, if (l : ℕ) < (j : ℕ) then evalPhiWeight (T.a j l) S h
              (stageDefectRem T S hs tₙ h 2 l -
                (h ^ 2) • hs.G₁_deriv 0 tₙ (stageE2 T S hs tₙ h l)) else 0 := by
          rw [show h ^ 3 = h * h ^ 2 by ring, ← smul_smul, ← smul_sub, Finset.smul_sum,
            ← Finset.sum_sub_distrib]
          congr 1; refine Finset.sum_congr rfl fun l _ ↦ ?_
          by_cases hlt : (l : ℕ) < (j : ℕ)
          · simp only [hlt, ↓reduceIte, map_sub, _root_.map_smul]
          · simp [hlt]
        rw [← hsub]; abel
      rw [hsplit]
      have hsum := norm_sum_aOp_le (i := j) T S hBa _
        (b := (hs.M_f / 6 + (hs.M₂ / 2) * C₂ ^ 2 + hs.M_G * C₂ + hs.M₁ * C₃) * h ^ 3)
        (by positivity) hB₀0 fun l _ ↦ by
          have hl := stageDefectRem_2_le T S hs hp3 htₙ hh0.le htnh (hT_unit l).1
            (hT_unit l).2 ((hE2_all l).2.trans (by linarith [hs.hR])) (stageE2 T S hs tₙ h l)
          have hE2 := (hE2_all l).1
          have hE3 := hrem3 l
          have hsq : ‖T.semigroupStage S g tₙ h (u tₙ) l - u (tₙ + T.c l * h)‖ ^ 2 ≤
              C₂ ^ 2 * h ^ 3 := by
            have h1 := pow_le_pow_left₀ (norm_nonneg _) hE2 2
            have h43 : h ^ 4 ≤ h ^ 3 := by
              calc h ^ 4 = h ^ 3 * h := by ring
                _ ≤ h ^ 3 * 1 := mul_le_mul_of_nonneg_left hh1 (by positivity)
                _ = h ^ 3 := mul_one _
            calc ‖_‖ ^ 2 ≤ C₂ ^ 2 * h ^ 4 := by
                  simpa [mul_pow, pow_succ] using h1.trans_eq (by ring)
              _ ≤ C₂ ^ 2 * h ^ 3 := mul_le_mul_of_nonneg_left h43 (sq_nonneg _)
          have h_c : hs.M_G * h * ‖T.semigroupStage S g tₙ h (u tₙ) l - u (tₙ + T.c l * h)‖ ≤
              hs.M_G * (C₂ * h ^ 3) := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left
              ((mul_le_mul_of_nonneg_left hE2 hh0.le).trans_eq (by ring)) hM_G
          exact (hl.trans (add_le_add (add_le_add (add_le_add le_rfl
            (mul_le_mul_of_nonneg_left hsq (by positivity))) h_c)
            (mul_le_mul_of_nonneg_left hE3 hM₁))).trans_eq (by ring)
      have hduh := norm_stageDuhRem_le T S hb (fun {h'} h0 h1 c hc m ↦
        (hB h0 h1).2.2.2 c hc |>.2.2 m) hmild (by omega) hs (m := 2) (by omega) htₙ hh0.le hh1
        htnh (hT_unit j).1 (hT_unit j).2
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg hh0.le]
      exact (add_le_add (mul_le_mul_of_nonneg_left hsum hh0.le) hduh).trans_eq
        (by dsimp [C₄]; ring)
  have hC₂_le : C₂ ≤ C_st := le_max_of_le_right <| le_max_left _ _
  have hCe2_le : C_e2 ≤ C_st :=
    le_max_of_le_right <| le_max_of_le_right <| le_max_left _ _
  have hCe3_le : C_e3 ≤ C_st :=
    le_max_of_le_right <| le_max_of_le_right <| le_max_of_le_right <| le_max_left _ _
  have hCe4_le : C_e4 ≤ C_st :=
    le_max_of_le_right <| le_max_of_le_right <| le_max_of_le_right <|
      le_max_of_le_right <| le_max_left _ _
  have hC₃_le : C₃ ≤ C_st :=
    le_max_of_le_right <| le_max_of_le_right <| le_max_of_le_right <|
      le_max_of_le_right <| le_max_of_le_right <| le_max_left _ _
  have hC₄_le : C₄ ≤ C_st :=
    le_max_of_le_right <| le_max_of_le_right <| le_max_of_le_right <|
      le_max_of_le_right <| le_max_of_le_right <| le_max_of_le_right <| le_max_left _ _
  have hC₅_le : C₅ ≤ C_st :=
    le_max_of_le_right <| le_max_of_le_right <| le_max_of_le_right <|
      le_max_of_le_right <| le_max_of_le_right <| le_max_of_le_right <| le_max_right _ _
  refine ⟨(hE2_all i).2, (hE2_all i).1.trans (mul_le_mul_of_nonneg_right hC₂_le (sq_nonneg h)),
    (hE2_bd i).trans hCe2_le, ?_, ?_, ?_⟩
  · intro _
    exact ⟨(hE3_bd i).trans hCe3_le,
      (hrem3 i).trans (mul_le_mul_of_nonneg_right hC₃_le (by positivity))⟩
  · intro hp4
    exact ⟨(hE4_bd (by omega) i).trans hCe4_le,
      (hrem4 (by omega) i).trans (mul_le_mul_of_nonneg_right hC₄_le (by positivity))⟩
  · intro hp5
    have hm := stage_master_eq T S hs ⟨htₙ, by linarith⟩ (h := h) 3 i
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, ← stageE2_def] at hm
    simp only [Nat.reduceAdd, Nat.zero_add] at hm
    have hsplit : T.semigroupStage S g tₙ h (u tₙ) i - u (tₙ + T.c i * h) -
        (h ^ 2) • stageE2 T S hs tₙ h i - (h ^ 3) • stageE3 T S hs tₙ h i -
        (h ^ 4) • stageE4 T S hs tₙ h i =
        h • ∑ l : Fin s, (if (l : ℕ) < (i : ℕ) then evalPhiWeight (T.a i l) S h
          (stageDefectRem T S hs tₙ h 3 l -
            ((h ^ 2) • hs.G₁_deriv 0 tₙ (stageE2 T S hs tₙ h l) +
              (h ^ 3) • (hs.G₁_deriv 0 tₙ (stageE3 T S hs tₙ h l) +
                (T.c l) • hs.G₁_deriv 1 tₙ (stageE2 T S hs tₙ h l))))
        else 0) - stageDuhRem T S hs tₙ h 3 i := by
      rw [hm, stageE3_def, stageE4_def, smul_add, smul_add]
      have hsub : (h • ∑ l : Fin s, if (l : ℕ) < (i : ℕ) then
          evalPhiWeight (T.a i l) S h (stageDefectRem T S hs tₙ h 3 l) else 0) -
          h ^ 3 • (∑ l : Fin s, if (l : ℕ) < (i : ℕ) then
            evalPhiWeight (T.a i l) S h (hs.G₁_deriv 0 tₙ (stageE2 T S hs tₙ h l)) else 0) -
          h ^ 4 • (∑ l : Fin s, if (l : ℕ) < (i : ℕ) then evalPhiWeight (T.a i l) S h
            (hs.G₁_deriv 0 tₙ (stageE3 T S hs tₙ h l) +
              (T.c l) • hs.G₁_deriv 1 tₙ (stageE2 T S hs tₙ h l)) else 0) =
          h • ∑ l : Fin s, if (l : ℕ) < (i : ℕ) then evalPhiWeight (T.a i l) S h
            (stageDefectRem T S hs tₙ h 3 l -
              ((h ^ 2) • hs.G₁_deriv 0 tₙ (stageE2 T S hs tₙ h l) +
                (h ^ 3) • (hs.G₁_deriv 0 tₙ (stageE3 T S hs tₙ h l) +
                  (T.c l) • hs.G₁_deriv 1 tₙ (stageE2 T S hs tₙ h l)))) else 0 := by
        rw [show h ^ 3 = h * h ^ 2 by ring, show h ^ 4 = h * h ^ 3 by ring,
          ← smul_smul, ← smul_smul, ← smul_sub, ← smul_sub, Finset.smul_sum, Finset.smul_sum,
          ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        congr 1; refine Finset.sum_congr rfl fun l _ ↦ ?_
        by_cases hlt : (l : ℕ) < (i : ℕ)
        · simp only [hlt, ↓reduceIte, map_sub, map_add, _root_.map_smul]
          rw [show h * h ^ 2 = h ^ 3 by ring]; abel
        · simp [hlt]
      rw [← hsub]; abel
    rw [hsplit]
    have hsum := norm_sum_aOp_le (i := i) T S hBa _
      (b := (hs.M_f / 24 + (hs.M₂ / 2) * C₂ ^ 2 + (hs.M_G / 2) * C₂ +
        hs.M₁ * C₄ + hs.M_G * C₃) * h ^ 4)
      (by positivity) hB₀0 fun l _ ↦ by
        have hl := stageDefectRem_3_le T S hs (by omega) htₙ hh0.le htnh (hT_unit l).1
          (hT_unit l).2 ((hE2_all l).2.trans (by linarith [hs.hR]))
          (stageE2 T S hs tₙ h l) (stageE3 T S hs tₙ h l)
        have hE2 := (hE2_all l).1
        have hE3 := hrem3 l
        have hE4 := hrem4 (by omega) l
        have hsq : ‖T.semigroupStage S g tₙ h (u tₙ) l - u (tₙ + T.c l * h)‖ ^ 2 ≤
            C₂ ^ 2 * h ^ 4 := by
          have h1 := pow_le_pow_left₀ (norm_nonneg _) hE2 2
          simpa [mul_pow] using h1.trans_eq (by ring)
        have h_c : (hs.M_G / 2) * h ^ 2 *
            ‖T.semigroupStage S g tₙ h (u tₙ) l - u (tₙ + T.c l * h)‖ ≤
            (hs.M_G / 2) * (C₂ * h ^ 4) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left
            ((mul_le_mul_of_nonneg_left hE2 (sq_nonneg h)).trans_eq (by ring)) (by positivity)
        have h_e3 : hs.M_G * h *
            ‖T.semigroupStage S g tₙ h (u tₙ) l - u (tₙ + T.c l * h) -
              (h ^ 2) • stageE2 T S hs tₙ h l‖ ≤
            hs.M_G * (C₃ * h ^ 4) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left
            ((mul_le_mul_of_nonneg_left hE3 hh0.le).trans_eq (by ring)) hM_G
        exact (hl.trans (add_le_add (add_le_add (add_le_add (add_le_add le_rfl
          (mul_le_mul_of_nonneg_left hsq (by positivity))) h_c)
          (mul_le_mul_of_nonneg_left hE4 hM₁)) h_e3)).trans_eq (by ring)
    have hduh := norm_stageDuhRem_le T S hb (fun {h'} h0 h1 c hc m ↦
      (hB h0 h1).2.2.2 c hc |>.2.2 m) hmild (by omega) hs (by omega : 3 + 1 ≤ p) htₙ
      hh0.le hh1 htnh (hT_unit i).1 (hT_unit i).2
    refine ((norm_sub_le _ _).trans ?_).trans (mul_le_mul_of_nonneg_right hC₅_le (by positivity))
    rw [norm_smul, Real.norm_of_nonneg hh0.le]
    exact (add_le_add (mul_le_mul_of_nonneg_left hsum hh0.le) hduh).trans_eq (by dsimp [C₅]; ring)

end StageAndLocalTruncation

end Papers.arxiv_2009_12714
