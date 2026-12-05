module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Riccardo Fazio, Salvatore Iacono, "A
   Non-Iterative Transformation Method for a Class of Free Boundary Value Problems Governed by
   ODEs", arXiv:2003.05485 (v1), https://arxiv.org/abs/2003.05485. Original paper copyright (c)
   2020 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2003_05485.TransformationMethod

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Transform
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Tubular Flow Reactors, First-Order Autonomous Systems, and Translation-Invariance Limits

This module formalizes Sections 5 and 6 of Riccardo Fazio and Salvatore Iacono, *"A Non-Iterative
Transformation Method for a Class of Free Boundary Value Problems Governed by ODEs"*
(`arXiv:2003.05485v1`), under standard Lean axioms.

In Section 5, we formalize the axial-dispersion tubular flow reactor free boundary value problem for
an $n$-th order irreversible reaction $\mathrm{A}^n \to \mathrm{B}$:
$$\frac{\mathrm{d}^2 u}{\mathrm{d}x^2} = N_{\mathrm{Pe}}\!\left(\frac{\mathrm{d}u}{\mathrm{d}x} +
R u^n\right), \quad u(0) - \frac{1}{N_{\mathrm{Pe}}} \frac{\mathrm{d}u}{\mathrm{d}x}(0) = 1, \quad
u(s) = \tau, \quad \frac{\mathrm{d}u}{\mathrm{d}x}(s) = 0,$$
prove the exact differential and integral Danckwerts mass-balance identities, establish strict
spatial decay, inlet bounds $\tau < u(0) < 1$, reactor-length enclosures, global existence and
uniqueness of $(s, u)$ for every $N_{\mathrm{Pe}} > 0$, $R > 0$, $n \in \mathbb{N}$, and $\tau \in
(0, 1)$, prove sharpness of the admissible window $\tau \in (0, 1)$ when $n \ge 1$ (and
nonexistence for $\tau \ge 1$ for all $n$), and specialize to the benchmark parameters
$N_{\mathrm{Pe}} = 6$, $R = 2$, $n = 2$, $\tau = 1 / 10$.

In Section 6, we extend the non-iterative transformation method to $d$-component first-order
autonomous systems $\frac{\mathrm{d}\mathbf{u}}{\mathrm{d}x} = \mathbf{q}(\mathbf{u})$ with
$u_j(0) = u_{j0}$ and $\mathbf{u}(s) = \mathbf{u}_s$, construct the invertible $d = 2$ linear Robin
phase embedding, and prove that a $C^1$ second-order ODE $u'' = F(x, u, u')$ is invariant under the
spatial translation group $(x, u) \mapsto (x + \mu, u)$ if and only if $F$ is autonomous, together
with an explicit non-autonomous counterexample.

## Main declarations

* **Tubular flow reactor model and Danckwerts mass balance**:
  `tubularReactorOmega`, `contDiff_tubularReactorOmega`, `locallyLipschitz_tubularReactorOmega`,
  `tubularDanckwertsFlux`, `IsTubularReactorSol`, `hasDerivAt_tubularDanckwertsFlux`,
  `tubularDanckwertsFlux_sub_eq_integral`, `IsTubularReactorSol.mass_balance_integral`,
  `IsTubularReactorSol.length_eq_of_zero_order`.
* **Qualitative bounds, existence, uniqueness, sharpness, and benchmark specialization**:
  `tubularBackward_pos_and_flux_lower`, `IsTubularReactorSol.strictAntiOn_and_bounds`,
  `IsTubularReactorSol.length_bounds`, `existsUnique_isTubularReactorSol`,
  `not_exists_isTubularReactorSol_of_one_le`, `not_exists_isTubularReactorSol_zero_exit`,
  `exists_isTubularReactorSol_iff_mem_Ioo`, `tubularReactor_ntmReconstruct`,
  `tubularReactor_benchmark_spec`.
* **First-order autonomous systems and $d = 2$ Robin reduction**:
  `translateVecProfile`, `translateVecProfileEquiv`, `ntmReconstructVecProfile`,
  `isIntegralCurveOn_translateVecProfile_iff`, `IsFirstOrderSystemFreeBVPSol`,
  `IsSystemAuxBackwardIVPSol`, `isFirstOrderSystemFreeBVPSol_ntmReconstruct`,
  `isSystemAuxBackwardIVPSol_of_isFirstOrderSystemFreeBVPSol`,
  `exists_isFirstOrderSystemFreeBVPSol_iff_exists_systemAuxBackwardIVPSol`,
  `systemAuxBackwardIVPSol_shift_eq`, `systemNtmReconstruct_independent_of_sStar`,
  `robinPhaseEncode`, `robinPhaseDecode`, `robinSystemField`,
  `isSecondOrderFreeBVPSol_iff_robinFirstOrderSystem`, `isTubularReactorSol_iff_firstOrderSystem`.
* **Characterization of translation invariance and non-autonomous limitation**:
  `IsTranslationInvariantSecondOrderODE`, `isTranslationInvariantSecondOrderODE_of_autonomous`,
  `autonomous_of_isTranslationInvariantSecondOrderODE`,
  `isTranslationInvariantSecondOrderODE_iff_autonomous`, `nonAutonomousCoordODE`,
  `not_isTranslationInvariantSecondOrderODE_coord`.

## Source correspondence

* `FazioNTMFree2019.tex`, Section 5 (lines 251–298), `TAB3.tex`,
  and `TAB4.tex`:
  * `\label{eq:free:tubular}`: `tubularReactorOmega`, `tubularDanckwertsFlux`,
    `IsTubularReactorSol`, `IsTubularReactorSol.mass_balance_integral`,
    `IsTubularReactorSol.strictAntiOn_and_bounds`, `IsTubularReactorSol.length_bounds`,
    `existsUnique_isTubularReactorSol`, `exists_isTubularReactorSol_iff_mem_Ioo`.
  * Benchmark parameters $N_{\mathrm{Pe}} = 6$, $R = 2$, $n = 2$, $\tau = 0.1$ (line 277,
    `\label{Fazio:Iacono:tb1}`, `\label{Fazio:Iacono:tb2}`, `\label{fig:tubular}`):
    `tubularReactor_ntmReconstruct`, `tubularReactor_benchmark_spec`.
* `FazioNTMFree2019.tex`, Section 1 (line 60) and Section 6
  (lines 299–329):
  * `\label{psystem}`: `IsFirstOrderSystemFreeBVPSol`, `IsSystemAuxBackwardIVPSol`,
    `isFirstOrderSystemFreeBVPSol_ntmReconstruct`,
    `exists_isFirstOrderSystemFreeBVPSol_iff_exists_systemAuxBackwardIVPSol`,
    `systemNtmReconstruct_independent_of_sStar`,
    `isSecondOrderFreeBVPSol_iff_robinFirstOrderSystem`.
  * Concluding limitation remarks (lines 60, 321–324): `IsTranslationInvariantSecondOrderODE`,
    `isTranslationInvariantSecondOrderODE_iff_autonomous`,
    `not_isTranslationInvariantSecondOrderODE_coord`.
-/

@[expose] public section

open Filter Function intervalIntegral MeasureTheory Metric Set
open scoped ContDiff NNReal Pointwise Topology

namespace Papers.arxiv_2003_05485

/-! ## 1. Tubular Flow Reactor Model, Danckwerts Flux, and Regularity -/

private lemma mvt_sub_eq_mul_of_hasDerivAt {f f' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf_cont : ContinuousOn f (Icc a b)) (hf' : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x) :
    ∃ c ∈ Ioo a b, f b - f a = f' c * (b - a) := by
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hab hf_cont hf'
  exact ⟨c, hc, ((eq_div_iff (sub_ne_zero.mpr hab.ne')).mp hslope).symm⟩

private lemma le_of_deriv_nonneg_on_Icc {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf_cont : ContinuousOn f (Icc a b)) (hf' : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hnonneg : ∀ x ∈ Ioo a b, 0 ≤ f' x) : f a ≤ f b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · obtain ⟨c, hc, heq⟩ := mvt_sub_eq_mul_of_hasDerivAt hlt hf_cont hf'
    have hprod : 0 ≤ f' c * (b - a) := mul_nonneg (hnonneg c hc) (sub_nonneg.mpr hlt.le)
    linarith

private lemma lt_of_deriv_pos_on_Icc {f f' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf_cont : ContinuousOn f (Icc a b)) (hf' : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hpos : ∀ x ∈ Ioo a b, 0 < f' x) : f a < f b := by
  obtain ⟨c, hc, heq⟩ := mvt_sub_eq_mul_of_hasDerivAt hab hf_cont hf'
  have hprod : 0 < f' c * (b - a) := mul_pos (hpos c hc) (sub_pos.mpr hab)
  linarith

private lemma strictMonoOn_Icc_of_deriv_pos {f f' : ℝ → ℝ} {a b : ℝ}
    (hf_cont : ContinuousOn f (Icc a b)) (hf' : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hpos : ∀ x ∈ Ioo a b, 0 < f' x) : StrictMonoOn f (Icc a b) := by
  intro x₁ hx₁ x₂ hx₂ hlt
  exact lt_of_deriv_pos_on_Icc hlt (hf_cont.mono (Icc_subset_Icc hx₁.1 hx₂.2))
    (fun x hx ↦ hf' x ⟨lt_of_le_of_lt hx₁.1 hx.1, lt_of_lt_of_le hx.2 hx₂.2⟩)
    (fun x hx ↦ hpos x ⟨lt_of_le_of_lt hx₁.1 hx.1, lt_of_lt_of_le hx.2 hx₂.2⟩)

/-- Right-hand side $\Omega(u, v) = N_{\mathrm{Pe}}(v + R u^n)$ governing the axial-dispersion
tubular flow reactor ODE $u'' = N_{\mathrm{Pe}}(u' + R u^n)$ for an $n$-th order chemical reaction.
-/
def tubularReactorOmega (NPe R : ℝ) (n : ℕ) (u v : ℝ) : ℝ := NPe * (v + R * u ^ n)

/-- Defining equation for `tubularReactorOmega`. -/
theorem tubularReactorOmega_def (NPe R : ℝ) (n : ℕ) (u v : ℝ) :
    tubularReactorOmega NPe R n u v = NPe * (v + R * u ^ n) := rfl

@[simp, grind =]
lemma tubularReactorOmega_apply (NPe R : ℝ) (n : ℕ) (u v : ℝ) :
    tubularReactorOmega NPe R n u v = NPe * (v + R * u ^ n) := rfl

/-- `Function.uncurry (tubularReactorOmega NPe R n)` is $C^k$ smooth on $\mathbb{R} \times
\mathbb{R}$ for every smoothness order $k$. -/
theorem contDiff_tubularReactorOmega (NPe R : ℝ) (n : ℕ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (Function.uncurry (tubularReactorOmega NPe R n)) := by
  have heq : Function.uncurry (tubularReactorOmega NPe R n) =
      fun p : ℝ × ℝ ↦ NPe * (p.2 + R * p.1 ^ n) := funext fun _ ↦ rfl
  rw [heq]
  exact contDiff_const.mul (contDiff_snd.add (contDiff_const.mul (contDiff_fst.pow n)))

/-- Continuity of `Function.uncurry (tubularReactorOmega NPe R n)`. -/
theorem continuous_tubularReactorOmega (NPe R : ℝ) (n : ℕ) :
    Continuous (Function.uncurry (tubularReactorOmega NPe R n)) :=
  (contDiff_tubularReactorOmega NPe R n (k := 0)).continuous

private lemma locallyLipschitz_pow_real (n : ℕ) : LocallyLipschitz (fun u : ℝ ↦ u ^ n) := by
  intro a
  refine ⟨n * (‖a‖₊ + 1) ^ (n - 1), ball a 1, ball_mem_nhds a zero_lt_one, ?_⟩
  refine (convex_ball a 1).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
    (f' := fun x : ℝ ↦ (n : ℝ) * x ^ (n - 1))
    (fun x _ ↦ (hasDerivAt_pow n x).hasDerivWithinAt) fun x hx ↦ ?_
  have hx_bound : ‖x‖₊ ≤ ‖a‖₊ + 1 := by
    change ‖x‖ ≤ ‖a‖ + 1
    have hd : ‖x - a‖ < 1 := by simpa [dist_eq_norm] using mem_ball.mp hx
    linarith [norm_le_norm_sub_add x a]
  rw [nnNorm_mul, nnNorm_pow, Real.nnNorm_natCast]
  exact mul_le_mul' le_rfl (pow_le_pow_left' hx_bound (n - 1))

private lemma lipschitzWith_const_mul_real (c : ℝ) : LipschitzWith ‖c‖₊ (fun x : ℝ ↦ c * x) :=
  LipschitzWith.of_dist_le_mul fun a b ↦ by simp [Real.dist_eq, ← mul_sub, abs_mul]

/-- Ball-wise local Lipschitz regularity of `Function.uncurry (tubularReactorOmega NPe R n)`. -/
theorem locallyLipschitz_tubularReactorOmega (NPe R : ℝ) (n : ℕ) :
    ∀ p : ℝ × ℝ, ∃ r > 0, ∃ K,
      LipschitzOnWith K (Function.uncurry (tubularReactorOmega NPe R n)) (Metric.ball p r) := by
  rw [← locallyLipschitz_uncurry_iff]
  have hpow : LocallyLipschitz (fun p : ℝ × ℝ ↦ p.1 ^ n) :=
    (locallyLipschitz_pow_real n).comp LipschitzWith.prod_fst.locallyLipschitz
  have hRpow : LocallyLipschitz (fun p : ℝ × ℝ ↦ R * p.1 ^ n) :=
    (lipschitzWith_const_mul_real R).locallyLipschitz.comp hpow
  have hsum : LocallyLipschitz (fun p : ℝ × ℝ ↦ p.2 + R * p.1 ^ n) := fun p ↦ by
    obtain ⟨K₁, t₁, ht₁, h₁⟩ := LipschitzWith.prod_snd.locallyLipschitz p
    obtain ⟨K₂, t₂, ht₂, h₂⟩ := hRpow p
    exact ⟨K₁ + K₂, t₁ ∩ t₂, inter_mem ht₁ ht₂,
      (h₁.mono inter_subset_left).add (h₂.mono inter_subset_right)⟩
  exact (lipschitzWith_const_mul_real NPe).locallyLipschitz.comp hsum

/-- Dimensionless convective-diffusive Danckwerts molar flux functional
$(u, v) \mapsto u - N_{\mathrm{Pe}}^{-1} v$ evaluating the reactor inlet boundary condition. -/
noncomputable def tubularDanckwertsFlux (NPe u v : ℝ) : ℝ :=
  leftBoundaryEval 1 (-NPe⁻¹) u v

/-- Defining equation for `tubularDanckwertsFlux`. -/
theorem tubularDanckwertsFlux_def (NPe u v : ℝ) :
    tubularDanckwertsFlux NPe u v = leftBoundaryEval 1 (-NPe⁻¹) u v := rfl

@[simp, grind =]
lemma tubularDanckwertsFlux_apply (NPe u v : ℝ) :
    tubularDanckwertsFlux NPe u v = u - NPe⁻¹ * v := by
  rw [tubularDanckwertsFlux_def, leftBoundaryEval_apply]; ring

/-- Solution predicate for the tubular flow reactor free boundary value problem with Peclet group
$N_{\mathrm{Pe}}$, reaction rate group $R$, reaction order $n$, exit residual fraction $\tau$,
reactor length $s > 0$, and concentration profile $u : \mathbb{R} \to \mathbb{R}$. -/
def IsTubularReactorSol (NPe R : ℝ) (n : ℕ) (τ s : ℝ) (u : ℝ → ℝ) : Prop :=
  IsSecondOrderFreeBVPSol (tubularReactorOmega NPe R n) 1 (-NPe⁻¹) 1 τ 0 s u

/-- Defining equation for `IsTubularReactorSol`. -/
theorem isTubularReactorSol_def (NPe R : ℝ) (n : ℕ) (τ s : ℝ) (u : ℝ → ℝ) :
    IsTubularReactorSol NPe R n τ s u =
      IsSecondOrderFreeBVPSol (tubularReactorOmega NPe R n) 1 (-NPe⁻¹) 1 τ 0 s u := rfl

@[simp, grind =]
theorem isTubularReactorSol_iff {NPe R : ℝ} {n : ℕ} {τ s : ℝ} {u : ℝ → ℝ} :
    IsTubularReactorSol NPe R n τ s u ↔
      IsSecondOrderFreeBVPSol (tubularReactorOmega NPe R n) 1 (-NPe⁻¹) 1 τ 0 s u := Iff.rfl

namespace IsTubularReactorSol

variable {NPe R : ℝ} {n : ℕ} {τ s : ℝ} {u : ℝ → ℝ}

theorem pos (h : IsTubularReactorSol NPe R n τ s u) : 0 < s :=
  (isTubularReactorSol_iff.mp h).pos

theorem to_isRightFreeBoundaryODESol (h : IsTubularReactorSol NPe R n τ s u) :
    IsRightFreeBoundaryODESol (tubularReactorOmega NPe R n) τ 0 0 s u :=
  (isTubularReactorSol_iff.mp h).to_isRightFreeBoundaryODESol

theorem danckwerts_inlet (h : IsTubularReactorSol NPe R n τ s u) :
    tubularDanckwertsFlux NPe (u 0) (derivWithin u (Icc 0 s) 0) = 1 := by
  rw [tubularDanckwertsFlux_def]; exact (isTubularReactorSol_iff.mp h).left_boundary

theorem eval_exit (h : IsTubularReactorSol NPe R n τ s u) : u s = τ :=
  (isTubularReactorSol_iff.mp h).eval_right

theorem derivWithin_exit (h : IsTubularReactorSol NPe R n τ s u) :
    derivWithin u (Icc 0 s) s = 0 :=
  (isTubularReactorSol_iff.mp h).derivWithin_right

/-- Inlet gradient formula $u'(0) = N_{\mathrm{Pe}}(u(0) - 1)$ whenever $N_{\mathrm{Pe}} \ne 0$. -/
theorem derivWithin_zero_eq (h : IsTubularReactorSol NPe R n τ s u) (hNPe : NPe ≠ 0) :
    derivWithin u (Icc 0 s) 0 = NPe * (u 0 - 1) := by
  have hin := h.danckwerts_inlet
  rw [tubularDanckwertsFlux_apply] at hin
  have hmul : NPe * (u 0 - NPe⁻¹ * derivWithin u (Icc 0 s) 0) = NPe * 1 :=
    congr_arg (NPe * ·) hin
  have hcancel : NPe * (NPe⁻¹ * derivWithin u (Icc 0 s) 0) = derivWithin u (Icc 0 s) 0 := by
    rw [← mul_assoc, mul_inv_cancel₀ hNPe, one_mul]
  linarith

end IsTubularReactorSol

/-! ## 2. Exact Danckwerts Differential and Integral Mass-Balance Identities -/

/-- **Differential Danckwerts Flux Identity (interior form)**: along any solution of
$u'' = N_{\mathrm{Pe}}(u' + R u^n)$ on $(a, b)$ with $N_{\mathrm{Pe}} \ne 0$, the convective-
diffusive flux $x \mapsto u(x) - N_{\mathrm{Pe}}^{-1} u'(x)$ has derivative $-R u(x)^n$ on
$(a, b)$. -/
theorem hasDerivAt_tubularDanckwertsFlux {NPe R : ℝ} {n : ℕ} {B C a b : ℝ} {u : ℝ → ℝ}
    (hNPe : NPe ≠ 0) (h : IsRightFreeBoundaryODESol (tubularReactorOmega NPe R n) B C a b u)
    {x : ℝ} (hx : x ∈ Ioo a b) :
    HasDerivAt (fun y ↦ u y - NPe⁻¹ * deriv u y) (-R * (u x) ^ n) x := by
  refine ((h.hasDerivAt hx).sub ((h.hasDerivAt_deriv hx).const_mul NPe⁻¹)).congr_deriv ?_
  rw [tubularReactorOmega_apply, ← mul_assoc, inv_mul_cancel₀ hNPe, one_mul]; ring

/-- **Differential Danckwerts Flux Identity (closed-interval form)**: along any solution of
`IsRightFreeBoundaryODESol (tubularReactorOmega NPe R n) B C a b u` with $N_{\mathrm{Pe}} \ne 0$,
the closed-interval Danckwerts flux has derivative $-R u(x)^n$ within $[a, b]$ at every
$x \in [a, b]$. -/
theorem hasDerivWithinAt_tubularDanckwertsFlux {NPe R : ℝ} {n : ℕ} {B C a b : ℝ} {u : ℝ → ℝ}
    (hNPe : NPe ≠ 0) (h : IsRightFreeBoundaryODESol (tubularReactorOmega NPe R n) B C a b u)
    {x : ℝ} (hx : x ∈ Icc a b) :
    HasDerivWithinAt
      (fun y ↦ tubularDanckwertsFlux NPe (u y) (derivWithin u (Icc a b) y))
      (-R * (u x) ^ n) (Icc a b) x := by
  have hphase := isIntegralCurveOn_phase_of_isRightFreeBoundaryODESol
    (continuous_tubularReactorOmega NPe R n) h x hx
  have hu_d : HasDerivWithinAt u (derivWithin u (Icc a b) x) (Icc a b) x :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt x hphase
  have hv_d : HasDerivWithinAt (derivWithin u (Icc a b))
      (tubularReactorOmega NPe R n (u x) (derivWithin u (Icc a b) x)) (Icc a b) x :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt x hphase
  have heq : (fun y ↦ tubularDanckwertsFlux NPe (u y) (derivWithin u (Icc a b) y)) =
      fun y ↦ u y - NPe⁻¹ * derivWithin u (Icc a b) y :=
    funext fun _ ↦ tubularDanckwertsFlux_apply NPe _ _
  rw [heq]
  refine (hu_d.sub (hv_d.const_mul NPe⁻¹)).congr_deriv ?_
  rw [tubularReactorOmega_apply, ← mul_assoc, inv_mul_cancel₀ hNPe, one_mul]; ring

/-- **Integral Danckwerts Flux Balance on $[a, b]$**: the drop in Danckwerts flux across $[a, b]$
equals the integrated reaction consumption $R \int_a^b u(x)^n\,\mathrm{d}x$. -/
theorem tubularDanckwertsFlux_sub_eq_integral {NPe R : ℝ} {n : ℕ} {B C a b : ℝ} {u : ℝ → ℝ}
    (hNPe : NPe ≠ 0) (h : IsRightFreeBoundaryODESol (tubularReactorOmega NPe R n) B C a b u) :
    tubularDanckwertsFlux NPe (u a) (derivWithin u (Icc a b) a) -
      tubularDanckwertsFlux NPe B C = R * ∫ x in a..b, (u x) ^ n := by
  let E : ℝ → ℝ := fun y ↦ tubularDanckwertsFlux NPe (u y) (derivWithin u (Icc a b) y)
  have hE_cont : ContinuousOn E (Icc a b) :=
    fun x hx ↦ (hasDerivWithinAt_tubularDanckwertsFlux hNPe h hx).continuousWithinAt
  have hE_int : ∀ x ∈ Ioo a b, HasDerivAt E (-R * (u x) ^ n) x := fun x hx ↦
    (hasDerivWithinAt_tubularDanckwertsFlux hNPe h
      (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
  have hu_pow_cont : ContinuousOn (fun x ↦ (u x) ^ n) (uIcc a b) := by
    rw [uIcc_of_le h.lt.le]; exact h.continuousOn.pow n
  have hint_neg : IntervalIntegrable (fun x ↦ -R * (u x) ^ n) volume a b :=
    (continuousOn_const.mul hu_pow_cont).intervalIntegrable
  have hftc := integral_eq_sub_of_hasDerivAt_of_le h.lt.le hE_cont hE_int hint_neg
  have hmul : ∫ x in a..b, (-R * (u x) ^ n) = -R * ∫ x in a..b, (u x) ^ n := by simp [neg_mul]
  have hEb : E b = tubularDanckwertsFlux NPe B C := by
    dsimp [E]; rw [h.eval_right, h.derivWithin_right]
  linarith

/-- **Global Mass-Balance Identity for Tubular Flow Reactors**: total fractional reactant
conversion $1 - \tau$ equals $R \int_0^s u(x)^n\,\mathrm{d}x$ whenever $N_{\mathrm{Pe}} \ne 0$. -/
theorem IsTubularReactorSol.mass_balance_integral {NPe R : ℝ} {n : ℕ} {τ s : ℝ} {u : ℝ → ℝ}
    (h : IsTubularReactorSol NPe R n τ s u) (hNPe : NPe ≠ 0) :
    1 - τ = R * ∫ x in (0 : ℝ)..s, (u x) ^ n := by
  have hbal := tubularDanckwertsFlux_sub_eq_integral hNPe h.to_isRightFreeBoundaryODESol
  rw [h.danckwerts_inlet, tubularDanckwertsFlux_apply, mul_zero, sub_zero] at hbal
  exact hbal

/-- For a zero-order reaction ($n = 0$) with $N_{\mathrm{Pe}} \ne 0$ and $R \ne 0$, the exact
reactor length is $s = (1 - \tau) / R$. -/
theorem IsTubularReactorSol.length_eq_of_zero_order {NPe R τ s : ℝ} {u : ℝ → ℝ}
    (h : IsTubularReactorSol NPe R 0 τ s u) (hNPe : NPe ≠ 0) (hR : R ≠ 0) :
    s = (1 - τ) / R := by
  have hbal := h.mass_balance_integral hNPe
  simp only [pow_zero, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at hbal
  exact (eq_div_iff hR).mpr (by linarith)

/-! ## 3. Backward Phase Analysis, Existence, Uniqueness, Sharpness, and Benchmark -/

/-- Along any backward phase trajectory $\gamma : [0, T] \to \mathbb{R} \times \mathbb{R}$ starting
at $(\tau, 0)$ with $N_{\mathrm{Pe}} > 0$, $R > 0$, and $\tau > 0$: $y_1$ and the backward
Danckwerts flux $\Phi(t) = y_1(t) + N_{\mathrm{Pe}}^{-1} y_2(t)$ are strictly increasing on
$[0, T]$, $y_1(t) > \tau$ and $y_2(t) > 0$ on $(0, T]$, and $\Phi(t) \ge \tau + R \tau^n t$
(strictly when $n \ge 1$ and $t \in (0, T]$). -/
theorem tubularBackward_pos_and_flux_lower {NPe R : ℝ} {n : ℕ} {τ T : ℝ} {γ : ℝ → ℝ × ℝ}
    (hNPe : 0 < NPe) (hR : 0 < R) (hτ : 0 < τ)
    (hγ : ODE.IsLocalForwardODESol
      (backwardPhaseField (tubularReactorOmega NPe R n)) univ (τ, 0) T γ) :
    StrictMonoOn (fun t ↦ (γ t).1) (Icc 0 T) ∧
      StrictMonoOn (fun t ↦ (γ t).1 + NPe⁻¹ * (γ t).2) (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, τ ≤ (γ t).1 ∧ 0 ≤ (γ t).2 ∧
        τ + R * τ ^ n * t ≤ (γ t).1 + NPe⁻¹ * (γ t).2) ∧
      (∀ t ∈ Ioc 0 T, τ < (γ t).1 ∧ 0 < (γ t).2 ∧
        (1 ≤ n → τ + R * τ ^ n * t < (γ t).1 + NPe⁻¹ * (γ t).2)) := by
  let y₁ : ℝ → ℝ := fun t ↦ (γ t).1
  let y₂ : ℝ → ℝ := fun t ↦ (γ t).2
  let W : ℝ → ℝ := fun t ↦ Real.exp (NPe * t) * y₂ t
  let Φ : ℝ → ℝ := fun t ↦ y₁ t + NPe⁻¹ * y₂ t
  have hy₁_zero : y₁ 0 = τ := congr_arg Prod.fst hγ.apply_zero
  have hy₂_zero : y₂ 0 = 0 := congr_arg Prod.snd hγ.apply_zero
  have hy₁_cont : ContinuousOn y₁ (Icc 0 T) := continuous_fst.comp_continuousOn hγ.continuousOn
  have hy₂_cont : ContinuousOn y₂ (Icc 0 T) := continuous_snd.comp_continuousOn hγ.continuousOn
  have hy₁_d : ∀ t ∈ Ioo 0 T, HasDerivAt y₁ (y₂ t) t := fun t ht ↦
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t
      (hγ.hasDerivWithinAt (Ioo_subset_Icc_self ht))).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hy₂_d : ∀ t ∈ Ioo 0 T, HasDerivAt y₂ (NPe * (-y₂ t + R * (y₁ t) ^ n)) t := fun t ht ↦
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t
      (hγ.hasDerivWithinAt (Ioo_subset_Icc_self ht))).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hW_cont : ContinuousOn W (Icc 0 T) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul hy₂_cont
  have hW_d : ∀ t ∈ Ioo 0 T,
      HasDerivAt W (Real.exp (NPe * t) * (NPe * R * (y₁ t) ^ n)) t := fun t ht ↦ by
    have hexp : HasDerivAt (fun s ↦ Real.exp (NPe * s)) (Real.exp (NPe * t) * NPe) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul NPe).exp
    exact (hexp.mul (hy₂_d t ht)).congr_deriv (by ring)
  have hy₁_pos_all : ∀ t ∈ Icc 0 T, τ / 2 < y₁ t := by
    by_contra hnot
    push Not at hnot
    let S : Set ℝ := {t ∈ Icc 0 T | y₁ t ≤ τ / 2}
    obtain ⟨t_wit, ht_wit_icc, ht_wit_le⟩ := hnot
    have hS_ne : S.Nonempty := ⟨t_wit, ht_wit_icc, ht_wit_le⟩
    have hS_bdd : BddBelow S := ⟨0, fun t ht ↦ ht.1.1⟩
    let t₁ : ℝ := sInf S
    have ht₁_icc : t₁ ∈ Icc 0 T :=
      ⟨le_csInf hS_ne fun t ht ↦ ht.1.1,
        (csInf_le hS_bdd ⟨ht_wit_icc, ht_wit_le⟩).trans ht_wit_icc.2⟩
    have ht₁_le : y₁ t₁ ≤ τ / 2 := by
      by_contra hgt
      push Not at hgt
      obtain ⟨δ, hδ, hball⟩ :=
        Metric.mem_nhdsWithin_iff.mp (hy₁_cont t₁ ht₁_icc (Ioi_mem_nhds hgt))
      obtain ⟨s, hsS, hs_lt⟩ := exists_lt_of_csInf_lt hS_ne (lt_add_of_pos_right t₁ hδ)
      have ht₁_le_s : t₁ ≤ s := csInf_le hS_bdd hsS
      have hs_dist : s ∈ ball t₁ δ ∩ Icc 0 T :=
        ⟨by rw [mem_ball, Real.dist_eq, abs_of_nonneg (by linarith)]; linarith, hsS.1⟩
      have hs_gt : τ / 2 < y₁ s := hball hs_dist
      linarith [hsS.2]
    have ht₁_pos : 0 < t₁ := by
      rcases eq_or_lt_of_le ht₁_icc.1 with h0 | hpos
      · rw [← h0, hy₁_zero] at ht₁_le; linarith
      · exact hpos
    have hpos_before : ∀ t ∈ Ioo 0 t₁, 0 < y₁ t := fun t ht ↦ by
      have hnotS : t ∉ S := notMem_of_lt_csInf ht.2 hS_bdd
      have ht_icc : t ∈ Icc 0 T := ⟨ht.1.le, ht.2.le.trans ht₁_icc.2⟩
      have hgt : τ / 2 < y₁ t := by
        by_contra hle; exact hnotS ⟨ht_icc, le_of_not_gt hle⟩
      linarith
    have hy₂_nonneg_before : ∀ t ∈ Ioo 0 t₁, 0 ≤ y₂ t := fun t ht ↦ by
      have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc le_rfl (ht.2.le.trans ht₁_icc.2)
      have hW0_le : W 0 ≤ W t := le_of_deriv_nonneg_on_Icc ht.1.le (hW_cont.mono hsub)
        (fun s hs ↦ hW_d s ⟨hs.1, lt_of_lt_of_le (lt_trans hs.2 ht.2) ht₁_icc.2⟩)
        (fun s hs ↦ by
          have hs_pos : 0 < y₁ s := hpos_before s ⟨hs.1, lt_trans hs.2 ht.2⟩
          positivity)
      have hW0 : W 0 = 0 := by simp [W, hy₂_zero]
      rw [hW0] at hW0_le
      exact nonneg_of_mul_nonneg_right hW0_le (Real.exp_pos _)
    have hy₁_ge : y₁ 0 ≤ y₁ t₁ :=
      le_of_deriv_nonneg_on_Icc ht₁_pos.le (hy₁_cont.mono (Icc_subset_Icc le_rfl ht₁_icc.2))
        (fun s hs ↦ hy₁_d s ⟨hs.1, lt_of_lt_of_le hs.2 ht₁_icc.2⟩) hy₂_nonneg_before
    rw [hy₁_zero] at hy₁_ge
    linarith
  have hy₁_pos : ∀ t ∈ Icc 0 T, 0 < y₁ t := fun t ht ↦ by linarith [hy₁_pos_all t ht]
  have hW_strict : StrictMonoOn W (Icc 0 T) :=
    strictMonoOn_Icc_of_deriv_pos hW_cont hW_d fun t ht ↦ by
      have hyt : 0 < y₁ t := hy₁_pos t (Ioo_subset_Icc_self ht); positivity
  have hy₂_pos : ∀ t ∈ Ioc 0 T, 0 < y₂ t := fun t ht ↦ by
    have hlt : W 0 < W t := hW_strict ⟨le_rfl, hγ.nonneg⟩ ⟨ht.1.le, ht.2⟩ ht.1
    have hW0 : W 0 = 0 := by simp [W, hy₂_zero]
    rw [hW0] at hlt
    exact pos_of_mul_pos_right hlt (Real.exp_pos _).le
  have hy₂_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ y₂ t := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | hpos
    · simp [hy₂_zero]
    · exact (hy₂_pos t ⟨hpos, ht.2⟩).le
  have hy₁_strict : StrictMonoOn y₁ (Icc 0 T) :=
    strictMonoOn_Icc_of_deriv_pos hy₁_cont hy₁_d fun t ht ↦ hy₂_pos t ⟨ht.1, ht.2.le⟩
  have hy₁_ge : ∀ t ∈ Icc 0 T, τ ≤ y₁ t := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | hpos
    · exact hy₁_zero.symm.le
    · rw [← hy₁_zero]; exact (hy₁_strict ⟨le_rfl, hγ.nonneg⟩ ht hpos).le
  have hy₁_gt : ∀ t ∈ Ioc 0 T, τ < y₁ t := fun t ht ↦ by
    rw [← hy₁_zero]; exact hy₁_strict ⟨le_rfl, hγ.nonneg⟩ ⟨ht.1.le, ht.2⟩ ht.1
  have hΦ_cont : ContinuousOn Φ (Icc 0 T) := hy₁_cont.add (continuousOn_const.mul hy₂_cont)
  have hΦ_d : ∀ t ∈ Ioo 0 T, HasDerivAt Φ (R * (y₁ t) ^ n) t := fun t ht ↦ by
    refine ((hy₁_d t ht).add ((hy₂_d t ht).const_mul NPe⁻¹)).congr_deriv ?_
    rw [← mul_assoc, inv_mul_cancel₀ hNPe.ne', one_mul]; ring
  have hΦ_strict : StrictMonoOn Φ (Icc 0 T) :=
    strictMonoOn_Icc_of_deriv_pos hΦ_cont hΦ_d fun t ht ↦ by
      have hyt : 0 < y₁ t := hy₁_pos t (Ioo_subset_Icc_self ht); positivity
  let ΔΦ : ℝ → ℝ := fun t ↦ Φ t - (τ + R * τ ^ n * t)
  have hΔΦ_cont : ContinuousOn ΔΦ (Icc 0 T) :=
    hΦ_cont.sub (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
  have hΔΦ_d : ∀ t ∈ Ioo 0 T, HasDerivAt ΔΦ (R * ((y₁ t) ^ n - τ ^ n)) t := fun t ht ↦ by
    have hlin : HasDerivAt (fun s ↦ τ + R * τ ^ n * s) (R * τ ^ n) t := by
      simpa using ((hasDerivAt_id t).const_mul (R * τ ^ n)).const_add τ
    exact ((hΦ_d t ht).sub hlin).congr_deriv (by ring)
  have hΦ_lower : ∀ t ∈ Icc 0 T, τ + R * τ ^ n * t ≤ Φ t := fun t ht ↦ by
    have hle := le_of_deriv_nonneg_on_Icc ht.1 (hΔΦ_cont.mono (Icc_subset_Icc le_rfl ht.2))
      (fun s hs ↦ hΔΦ_d s ⟨hs.1, lt_of_lt_of_le hs.2 ht.2⟩)
      (fun s hs ↦ mul_nonneg hR.le
        (sub_nonneg.mpr (pow_le_pow_left₀ hτ.le (hy₁_ge s ⟨hs.1.le, hs.2.le.trans ht.2⟩) n)))
    have h0 : ΔΦ 0 = 0 := by simp [ΔΦ, Φ, hy₁_zero, hy₂_zero]
    linarith
  have hΦ_strict_lower : ∀ t ∈ Ioc 0 T, 1 ≤ n → τ + R * τ ^ n * t < Φ t := fun t ht hn ↦ by
    have hlt := lt_of_deriv_pos_on_Icc ht.1 (hΔΦ_cont.mono (Icc_subset_Icc le_rfl ht.2))
      (fun s hs ↦ hΔΦ_d s ⟨hs.1, lt_of_lt_of_le hs.2 ht.2⟩)
      (fun s hs ↦ mul_pos hR (sub_pos.mpr
        (pow_lt_pow_left₀ (hy₁_gt s ⟨hs.1, hs.2.le.trans ht.2⟩) hτ.le (Nat.ne_of_gt hn))))
    have h0 : ΔΦ 0 = 0 := by simp [ΔΦ, Φ, hy₁_zero, hy₂_zero]
    linarith
  exact ⟨hy₁_strict, hΦ_strict,
    fun t ht ↦ ⟨hy₁_ge t ht, hy₂_nonneg t ht, hΦ_lower t ht⟩,
    fun t ht ↦ ⟨hy₁_gt t ht, hy₂_pos t ht, hΦ_strict_lower t ht⟩⟩

/-- **Monotonicity and Inlet Bounds for Tubular Flow Reactor Solutions**: any solution $(s, u)$ of
`IsTubularReactorSol NPe R n τ s u` with $N_{\mathrm{Pe}} > 0$, $R > 0$, and $\tau > 0$ is strictly
decreasing on $[0, s]$, satisfies $\tau < u(0) < 1$ and $u'(0) < 0$, and has $u'(x) < 0$ and
$\tau < u(x) < u(0)$ on $(0, s)$. -/
theorem IsTubularReactorSol.strictAntiOn_and_bounds {NPe R : ℝ} {n : ℕ} {τ s : ℝ} {u : ℝ → ℝ}
    (h : IsTubularReactorSol NPe R n τ s u) (hNPe : 0 < NPe) (hR : 0 < R) (hτ : 0 < τ) :
    StrictAntiOn u (Icc 0 s) ∧ (τ < u 0 ∧ u 0 < 1) ∧ derivWithin u (Icc 0 s) 0 < 0 ∧
      (∀ x ∈ Ioo 0 s, deriv u x < 0 ∧ τ < u x ∧ u x < u 0) := by
  have hback : ODE.IsLocalForwardODESol
      (backwardPhaseField (tubularReactorOmega NPe R n)) univ (τ, 0) s
      (fun t ↦ (u (s - t), -derivWithin u (Icc 0 s) (s - t))) := by
    simpa [sub_zero, neg_zero] using isLocalForwardODESol_backward_of_isRightFreeBoundaryODESol
      (continuous_tubularReactorOmega NPe R n) h.to_isRightFreeBoundaryODESol
  obtain ⟨hy₁_strict, _, _, hpos_ioc⟩ := tubularBackward_pos_and_flux_lower hNPe hR hτ hback
  have hanti : StrictAntiOn u (Icc 0 s) := fun x₁ hx₁ x₂ hx₂ hlt ↦ by
    have ht₁ : s - x₁ ∈ Icc 0 s := ⟨by linarith [hx₁.2], by linarith [hx₁.1]⟩
    have ht₂ : s - x₂ ∈ Icc 0 s := ⟨by linarith [hx₂.2], by linarith [hx₂.1]⟩
    have hst := hy₁_strict ht₂ ht₁ (by linarith)
    simp only [sub_sub_cancel] at hst; exact hst
  obtain ⟨hu0_gt, hv0_pos, _⟩ := hpos_ioc s ⟨h.pos, le_rfl⟩
  simp only [sub_self] at hu0_gt hv0_pos
  have hd0_neg : derivWithin u (Icc 0 s) 0 < 0 := by linarith
  have hin := h.danckwerts_inlet
  rw [tubularDanckwertsFlux_apply] at hin
  have hprod_neg : NPe⁻¹ * derivWithin u (Icc 0 s) 0 < 0 :=
    mul_neg_of_pos_of_neg (inv_pos.mpr hNPe) hd0_neg
  refine ⟨hanti, ⟨hu0_gt, by linarith⟩, hd0_neg, fun x hx ↦ ?_⟩
  obtain ⟨_, hvx_pos, _⟩ := hpos_ioc (s - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
  simp only [sub_sub_cancel] at hvx_pos
  rw [derivWithin_Icc_eq_deriv_of_mem_Ioo u hx] at hvx_pos
  exact ⟨by linarith, h.eval_exit ▸ hanti (Ioo_subset_Icc_self hx) ⟨h.pos.le, le_rfl⟩ hx.2,
    hanti ⟨le_rfl, h.pos.le⟩ (Ioo_subset_Icc_self hx) hx.1⟩

/-- **Explicit Reactor Length Enclosures**: for $N_{\mathrm{Pe}} > 0$, $R > 0$, and $\tau > 0$,
every solution $(s, u)$ satisfies $(1 - \tau) / R \le s \le (1 - \tau) / (R \tau^n)$, and for
$n \ge 1$ satisfies $(1 - \tau) / R < (1 - \tau) / (R u(0)^n) < s < (1 - \tau) / (R \tau^n)$. -/
theorem IsTubularReactorSol.length_bounds {NPe R : ℝ} {n : ℕ} {τ s : ℝ} {u : ℝ → ℝ}
    (h : IsTubularReactorSol NPe R n τ s u) (hNPe : 0 < NPe) (hR : 0 < R) (hτ : 0 < τ) :
    ((1 - τ) / R ≤ s ∧ s ≤ (1 - τ) / (R * τ ^ n)) ∧
      (1 ≤ n → (1 - τ) / R < (1 - τ) / (R * (u 0) ^ n) ∧
        (1 - τ) / (R * (u 0) ^ n) < s ∧ s < (1 - τ) / (R * τ ^ n)) := by
  obtain ⟨hanti, ⟨hu0_gt, hu0_lt_one⟩, _, hint_bds⟩ := h.strictAntiOn_and_bounds hNPe hR hτ
  have hback : ODE.IsLocalForwardODESol
      (backwardPhaseField (tubularReactorOmega NPe R n)) univ (τ, 0) s
      (fun t ↦ (u (s - t), -derivWithin u (Icc 0 s) (s - t))) := by
    simpa [sub_zero, neg_zero] using isLocalForwardODESol_backward_of_isRightFreeBoundaryODESol
      (continuous_tubularReactorOmega NPe R n) h.to_isRightFreeBoundaryODESol
  obtain ⟨_, _, h_icc, h_ioc⟩ := tubularBackward_pos_and_flux_lower hNPe hR hτ hback
  have hΦs : u 0 + NPe⁻¹ * (-derivWithin u (Icc 0 s) 0) = 1 := by
    have hin := h.danckwerts_inlet; rw [tubularDanckwertsFlux_apply] at hin; linarith
  have hRτ_pos : 0 < R * τ ^ n := by positivity
  have hupper_le : s ≤ (1 - τ) / (R * τ ^ n) := by
    have hlow := (h_icc s ⟨h.pos.le, le_rfl⟩).2.2
    simp only [sub_self] at hlow; rw [hΦs] at hlow
    exact (le_div_iff₀ hRτ_pos).mpr (by linarith)
  let E : ℝ → ℝ := fun y ↦ tubularDanckwertsFlux NPe (u y) (derivWithin u (Icc 0 s) y)
  have hE_cont : ContinuousOn E (Icc 0 s) :=
    fun x hx ↦ (hasDerivWithinAt_tubularDanckwertsFlux hNPe.ne'
      h.to_isRightFreeBoundaryODESol hx).continuousWithinAt
  have hE_d : ∀ x ∈ Ioo 0 s, HasDerivAt E (-R * (u x) ^ n) x := fun x hx ↦
    (hasDerivWithinAt_tubularDanckwertsFlux hNPe.ne' h.to_isRightFreeBoundaryODESol
      (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
  have hE0 : E 0 = 1 := h.danckwerts_inlet
  have hEs : E s = τ := by
    dsimp [E]; rw [h.eval_exit, h.derivWithin_exit, tubularDanckwertsFlux_apply, mul_zero, sub_zero]
  have hlower_le : (1 - τ) / R ≤ s := by
    let G : ℝ → ℝ := fun x ↦ E x + R * x
    have hG_cont : ContinuousOn G (Icc 0 s) :=
      hE_cont.add (continuousOn_const.mul continuousOn_id)
    have hG_d : ∀ x ∈ Ioo 0 s, HasDerivAt G (R * (1 - (u x) ^ n)) x := fun x hx ↦
      ((hE_d x hx).add ((hasDerivAt_id x).const_mul R)).congr_deriv (by ring)
    have hGle := le_of_deriv_nonneg_on_Icc h.pos.le hG_cont hG_d fun x hx ↦ by
      obtain ⟨_, hux_gt, hux_lt⟩ := hint_bds x hx
      have hpow_le : (u x) ^ n ≤ 1 := by
        simpa using pow_le_pow_left₀ (lt_trans hτ hux_gt).le (lt_trans hux_lt hu0_lt_one).le n
      exact mul_nonneg hR.le (sub_nonneg.mpr hpow_le)
    have hG0 : G 0 = 1 := by simp [G, hE0]
    have hGs : G s = τ + R * s := by simp [G, hEs]
    exact (div_le_iff₀ hR).mpr (by linarith)
  refine ⟨⟨hlower_le, hupper_le⟩, fun hn ↦ ?_⟩
  have hu0_pos : 0 < u 0 := lt_trans hτ hu0_gt
  have hRu0_pos : 0 < R * (u 0) ^ n := by positivity
  have hupper_lt : s < (1 - τ) / (R * τ ^ n) := by
    have hlow_strict := (h_ioc s ⟨h.pos, le_rfl⟩).2.2 hn
    simp only [sub_self] at hlow_strict; rw [hΦs] at hlow_strict
    exact (lt_div_iff₀ hRτ_pos).mpr (by linarith)
  have hmid_lt_s : (1 - τ) / (R * (u 0) ^ n) < s := by
    let H : ℝ → ℝ := fun x ↦ E x + R * (u 0) ^ n * x
    have hH_cont : ContinuousOn H (Icc 0 s) :=
      hE_cont.add (continuousOn_const.mul continuousOn_id)
    have hH_d : ∀ x ∈ Ioo 0 s, HasDerivAt H (R * ((u 0) ^ n - (u x) ^ n)) x := fun x hx ↦
      ((hE_d x hx).add ((hasDerivAt_id x).const_mul (R * (u 0) ^ n))).congr_deriv (by ring)
    have hHlt := lt_of_deriv_pos_on_Icc h.pos hH_cont hH_d fun x hx ↦ by
      obtain ⟨_, hux_gt, hux_lt_u0⟩ := hint_bds x hx
      exact mul_pos hR (sub_pos.mpr
        (pow_lt_pow_left₀ hux_lt_u0 (lt_trans hτ hux_gt).le (Nat.ne_of_gt hn)))
    have hH0 : H 0 = 1 := by simp [H, hE0]
    have hHs : H s = τ + R * (u 0) ^ n * s := by simp [H, hEs]
    exact (div_lt_iff₀ hRu0_pos).mpr (by linarith)
  have h1_sub_pos : 0 < 1 - τ := by linarith [lt_trans hu0_gt hu0_lt_one]
  have hpow_lt_one : (u 0) ^ n < 1 := by
    simpa using pow_lt_pow_left₀ hu0_lt_one hu0_pos.le (Nat.ne_of_gt hn)
  have hdiv_lt : (1 - τ) / R < (1 - τ) / (R * (u 0) ^ n) :=
    (div_lt_div_iff₀ hR hRu0_pos).mpr
      (mul_lt_mul_of_pos_left (mul_lt_of_lt_one_right hR hpow_lt_one) h1_sub_pos)
  exact ⟨hdiv_lt, hmid_lt_s, hupper_lt⟩

/-- **Global Existence and Uniqueness for the Tubular Flow Reactor Free BVP**: for every
$N_{\mathrm{Pe}} > 0$, $R > 0$, $n \in \mathbb{N}$, and $\tau \in (0, 1)$, there exists a unique
reactor length $s > 0$ and a unique concentration profile $u$ on $[0, s]$ solving
`IsTubularReactorSol NPe R n τ s u`. -/
theorem existsUnique_isTubularReactorSol {NPe R : ℝ} (n : ℕ) {τ : ℝ}
    (hNPe : 0 < NPe) (hR : 0 < R) (hτ₀ : 0 < τ) (hτ₁ : τ < 1) :
    ∃ s u, IsTubularReactorSol NPe R n τ s u ∧
      ∀ s' u', IsTubularReactorSol NPe R n τ s' u' → s' = s ∧ EqOn u' u (Icc 0 s) := by
  let v := backwardPhaseField (tubularReactorOmega NPe R n)
  have hv_lip : LocallyLipschitzOn univ v :=
    (locallyLipschitz_backwardPhaseField
      (locallyLipschitz_tubularReactorOmega NPe R n)).locallyLipschitzOn
  have hex_reach : ∃ T₁ > (0 : ℝ), ∃ γ : ℝ → ℝ × ℝ,
      ODE.IsLocalForwardODESol v univ (τ, 0) T₁ γ ∧ 1 ≤ (γ T₁).1 + NPe⁻¹ * (γ T₁).2 := by
    rcases ODE.exists_globalForwardODESol_or_compact_exit isOpen_univ hv_lip (mem_univ (τ, 0)) with
      ⟨γ, hγ, _⟩ | ⟨_, _, γ, _, hγ, _, hexit⟩
    · have hRτ_pos : 0 < R * τ ^ n := by positivity
      let T₁ : ℝ := (1 - τ) / (R * τ ^ n)
      have hT₁_pos : 0 < T₁ := div_pos (by linarith) hRτ_pos
      have hγ_loc := hγ.restrict_Icc hT₁_pos.le
      obtain ⟨_, _, h_icc, _⟩ := tubularBackward_pos_and_flux_lower hNPe hR hτ₀ hγ_loc
      have hlow := (h_icc T₁ ⟨hT₁_pos.le, le_rfl⟩).2.2
      have hcancel : τ + R * τ ^ n * T₁ = 1 := by
        dsimp [T₁]; rw [mul_div_cancel₀ _ hRτ_pos.ne']; ring
      exact ⟨T₁, hT₁_pos, γ, hγ_loc, by linarith⟩
    · let K : Set (ℝ × ℝ) := Icc τ 2 ×ˢ Icc 0 (2 * NPe)
      obtain ⟨t₀, ht₀, hout⟩ := hexit K (isCompact_Icc.prod isCompact_Icc) (subset_univ K)
      have hnotK : γ t₀ ∉ K := hout t₀ ⟨le_rfl, ht₀.2⟩
      have hγ_loc := hγ.restrict_Icc ht₀.1 ht₀.2
      obtain ⟨_, _, h_icc, _⟩ := tubularBackward_pos_and_flux_lower hNPe hR hτ₀ hγ_loc
      obtain ⟨hy₁_ge, hy₂_ge, _⟩ := h_icc t₀ ⟨ht₀.1, le_rfl⟩
      have hΦ_gt_two : 2 < (γ t₀).1 + NPe⁻¹ * (γ t₀).2 := by
        by_contra hle; push Not at hle; apply hnotK
        have hy₁_le : (γ t₀).1 ≤ 2 := by
          have : 0 ≤ NPe⁻¹ * (γ t₀).2 := mul_nonneg (inv_nonneg.mpr hNPe.le) hy₂_ge
          linarith
        have hy₂_le : (γ t₀).2 ≤ 2 * NPe := by
          have hmul := mul_le_mul_of_nonneg_left hle hNPe.le
          have h1 : NPe * ((γ t₀).1 + NPe⁻¹ * (γ t₀).2) = NPe * (γ t₀).1 + (γ t₀).2 := by
            rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hNPe.ne', one_mul]
          have h2 : 0 ≤ NPe * (γ t₀).1 := mul_nonneg hNPe.le (hτ₀.le.trans hy₁_ge)
          linarith
        exact ⟨⟨hy₁_ge, hy₁_le⟩, ⟨hy₂_ge, hy₂_le⟩⟩
      have ht₀_pos : 0 < t₀ := by
        rcases eq_or_lt_of_le ht₀.1 with h0 | hpos
        · rw [← h0, hγ_loc.apply_zero] at hΦ_gt_two
          simp only [mul_zero, add_zero] at hΦ_gt_two; linarith
        · exact hpos
      exact ⟨t₀, ht₀_pos, γ, hγ_loc, by linarith⟩
  obtain ⟨T₁, hT₁_pos, γ, hγ, hΦ_T₁⟩ := hex_reach
  let Φ : ℝ → ℝ := fun t ↦ (γ t).1 + NPe⁻¹ * (γ t).2
  have hΦ_cont : ContinuousOn Φ (Icc 0 T₁) :=
    (continuous_fst.comp_continuousOn hγ.continuousOn).add
      (continuousOn_const.mul (continuous_snd.comp_continuousOn hγ.continuousOn))
  have hΦ0 : Φ 0 = τ := by simp [Φ, hγ.apply_zero]
  obtain ⟨s, hs_icc, hΦs⟩ := intermediate_value_Icc hT₁_pos.le hΦ_cont ⟨by linarith, hΦ_T₁⟩
  have hs_pos : 0 < s := by
    rcases eq_or_lt_of_le hs_icc.1 with rfl | hpos
    · linarith
    · exact hpos
  have hγ_s : ODE.IsLocalForwardODESol
      (backwardPhaseField (tubularReactorOmega NPe R n)) univ (τ, -(0 : ℝ)) s γ := by
    simpa [neg_zero] using hγ.restrict_Icc hs_pos.le hs_icc.2
  let u : ℝ → ℝ := fun x ↦ (γ (s - x)).1
  have hright : IsRightFreeBoundaryODESol (tubularReactorOmega NPe R n) τ 0 0 s u := by
    simpa [u, sub_self] using
      isRightFreeBoundaryODESol_of_isLocalForwardODESol_backward (sStar := s) hγ_s hs_pos
  have hd0 : derivWithin u (Icc 0 s) 0 = -(γ s).2 := by
    simpa [u, sub_self, sub_zero] using derivWithin_of_isLocalForwardODESol_backward hγ_s hs_pos
      (sStar := s) (xStar := 0) (by simp [hs_pos.le])
  have hsol : IsTubularReactorSol NPe R n τ s u := by
    rw [isTubularReactorSol_iff, isSecondOrderFreeBVPSol_iff_rightODESol]
    refine ⟨hright, ?_⟩
    rw [leftBoundaryEval_apply, hd0]
    have hu0 : u 0 = (γ s).1 := by simp [u]
    rw [hu0]; linarith [hΦs]
  refine ⟨s, u, hsol, fun s' u' hsol' ↦ ?_⟩
  have hfirst_of_sol : ∀ {σ : ℝ} {w : ℝ → ℝ}, IsTubularReactorSol NPe R n τ σ w →
      ∀ x ∈ Ioc 0 σ, leftBoundaryEval 1 (-NPe⁻¹) (w x) (derivWithin w (Icc 0 σ) x) ≠ 1 := by
    intro σ w hw x hx
    have hback_w : ODE.IsLocalForwardODESol
        (backwardPhaseField (tubularReactorOmega NPe R n)) univ (τ, 0) σ
        (fun t ↦ (w (σ - t), -derivWithin w (Icc 0 σ) (σ - t))) := by
      simpa [sub_zero, neg_zero] using isLocalForwardODESol_backward_of_isRightFreeBoundaryODESol
        (continuous_tubularReactorOmega NPe R n) hw.to_isRightFreeBoundaryODESol
    obtain ⟨_, hΦw_strict, _, _⟩ := tubularBackward_pos_and_flux_lower hNPe hR hτ₀ hback_w
    have ht_lt : σ - x < σ := by linarith [hx.1]
    have hstrict := hΦw_strict ⟨by linarith [hx.2], ht_lt.le⟩ ⟨hw.pos.le, le_rfl⟩ ht_lt
    simp only [sub_sub_cancel, sub_self] at hstrict
    have hin_w := hw.danckwerts_inlet
    rw [tubularDanckwertsFlux_apply] at hin_w
    rw [leftBoundaryEval_apply]; linarith
  obtain ⟨hs_eq, hu_eq⟩ := ntmReconstruct_independent_of_sStar
    (locallyLipschitz_tubularReactorOmega NPe R n)
    (isAuxBackwardIVPSol_iff.mpr hsol'.to_isRightFreeBoundaryODESol)
    (isAuxBackwardIVPSol_iff.mpr hsol.to_isRightFreeBoundaryODESol)
    (isTubularReactorSol_iff.mp hsol').left_boundary (hfirst_of_sol hsol')
    (isTubularReactorSol_iff.mp hsol).left_boundary (hfirst_of_sol hsol)
  simp only [ntmFreeBoundary_apply, sub_zero, ntmReconstructProfile_def, neg_zero,
    translateProfile_zero] at hs_eq hu_eq
  exact ⟨hs_eq, hs_eq ▸ hu_eq⟩

/-- **Sharpness at Upper Threshold ($\tau \ge 1$)**: for $N_{\mathrm{Pe}} > 0$ and $R > 0$, no
tubular flow reactor solution exists when $\tau \ge 1$. -/
theorem not_exists_isTubularReactorSol_of_one_le {NPe R : ℝ} (n : ℕ) {τ : ℝ}
    (hNPe : 0 < NPe) (hR : 0 < R) (hτ : 1 ≤ τ) :
    ¬ ∃ s u, IsTubularReactorSol NPe R n τ s u := by
  rintro ⟨s, u, hsol⟩
  obtain ⟨_, ⟨hu0_gt, hu0_lt_one⟩, _, _⟩ :=
    hsol.strictAntiOn_and_bounds hNPe hR (lt_of_lt_of_le zero_lt_one hτ)
  linarith

/-- **Sharpness at Complete Conversion ($\tau = 0$, $n \ge 1$)**: for any positive reaction order
$n \ge 1$, complete conversion $\tau = 0$ cannot be achieved in finite reactor length. -/
theorem not_exists_isTubularReactorSol_zero_exit {NPe R : ℝ} {n : ℕ} (hn : 1 ≤ n) :
    ¬ ∃ s u, IsTubularReactorSol NPe R n 0 s u := by
  rintro ⟨s, u, hsol⟩
  have hzero_pow : (0 : ℝ) ^ n = 0 := zero_pow (Nat.ne_of_gt hn)
  have hconst_aux : IsAuxBackwardIVPSol (tubularReactorOmega NPe R n) 0 0 s 0 (fun _ ↦ 0) := by
    rw [isAuxBackwardIVPSol_iff]
    exact isRightFreeBoundaryODESol_of_hasDerivAt (u' := fun _ ↦ 0) hsol.pos
      (fun x _ ↦ hasDerivAt_const x 0) continuousOn_const
      (fun x _ ↦ by simpa [tubularReactorOmega_apply, hzero_pow] using hasDerivAt_const x (0 : ℝ))
      rfl rfl
  obtain ⟨hu0_eq, hd0_eq⟩ := auxBackwardIVPSol_shift_eq
    (locallyLipschitz_tubularReactorOmega NPe R n)
    (isAuxBackwardIVPSol_iff.mpr hsol.to_isRightFreeBoundaryODESol) hconst_aux
    (t := s) ⟨hsol.pos.le, le_min (by linarith) (by linarith)⟩
  simp only [sub_self] at hu0_eq hd0_eq
  have hd_const : derivWithin (fun _ : ℝ ↦ (0 : ℝ)) (Icc 0 s) 0 = 0 := by
    rw [derivWithin_Icc_eq_deriv_of_differentiableAt hsol.pos ⟨le_rfl, hsol.pos.le⟩
      (differentiableAt_const 0)]
    exact deriv_const 0 (0 : ℝ)
  have hin := hsol.danckwerts_inlet
  rw [tubularDanckwertsFlux_apply, hu0_eq, hd0_eq, hd_const] at hin
  norm_num at hin

/-- **Sharp Admissible Exit-Concentration Characterization ($n \ge 1$)**: for $N_{\mathrm{Pe}} > 0$,
$R > 0$, $n \ge 1$, and $\tau \ge 0$, `IsTubularReactorSol` admits a solution iff $\tau \in (0,
1)$. -/
theorem exists_isTubularReactorSol_iff_mem_Ioo {NPe R : ℝ} {n : ℕ} {τ : ℝ}
    (hNPe : 0 < NPe) (hR : 0 < R) (hn : 1 ≤ n) (hτ_nonneg : 0 ≤ τ) :
    (∃ s u, IsTubularReactorSol NPe R n τ s u) ↔ τ ∈ Ioo 0 1 := by
  constructor
  · intro hex
    rcases eq_or_lt_of_le hτ_nonneg with rfl | hτ_pos
    · exact False.elim (not_exists_isTubularReactorSol_zero_exit hn hex)
    · refine ⟨hτ_pos, ?_⟩
      by_contra hge
      exact not_exists_isTubularReactorSol_of_one_le n hNPe hR (not_lt.mp hge) hex
  · rintro ⟨hτ₀, hτ₁⟩
    obtain ⟨s, u, hsol, _⟩ := existsUnique_isTubularReactorSol n hNPe hR hτ₀ hτ₁
    exact ⟨s, u, hsol⟩

/-- **Non-Iterative TM Auxiliary Backward IVP Existence for Tubular Reactors**: from any terminal
abscissa $s^* \in \mathbb{R}$, backward integration hits a unique first Danckwerts event point
$x_0^* < s^*$ whose reconstruction solves `IsTubularReactorSol`. -/
theorem tubularReactor_ntmReconstruct {NPe R : ℝ} (n : ℕ) {τ : ℝ} (sStar : ℝ)
    (hNPe : 0 < NPe) (hR : 0 < R) (hτ₀ : 0 < τ) (hτ₁ : τ < 1) :
    ∃ x0Star uStar,
      IsAuxBackwardIVPSol (tubularReactorOmega NPe R n) τ 0 sStar x0Star uStar ∧
        tubularDanckwertsFlux NPe (uStar x0Star)
          (derivWithin uStar (Icc x0Star sStar) x0Star) = 1 ∧
        (∀ x ∈ Ioc x0Star sStar,
          tubularDanckwertsFlux NPe (uStar x) (derivWithin uStar (Icc x0Star sStar) x) ≠ 1) ∧
        IsTubularReactorSol NPe R n τ
          (ntmFreeBoundary sStar x0Star) (ntmReconstructProfile x0Star uStar) := by
  obtain ⟨s, u, hsol, _⟩ := existsUnique_isTubularReactorSol n hNPe hR hτ₀ hτ₁
  obtain ⟨_, haux, hev, _, _⟩ :=
    isAuxBackwardIVPSol_of_isSecondOrderFreeBVPSol (isTubularReactorSol_iff.mp hsol) sStar
  refine ⟨sStar - s, translateProfile (sStar - s) u, haux,
    by rwa [tubularDanckwertsFlux_def], ?_, ?_⟩
  · intro x hx
    have hx_orig : x - (sStar - s) ∈ Ioc 0 s := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hback_u : ODE.IsLocalForwardODESol
        (backwardPhaseField (tubularReactorOmega NPe R n)) univ (τ, 0) s
        (fun t ↦ (u (s - t), -derivWithin u (Icc 0 s) (s - t))) := by
      simpa [sub_zero, neg_zero] using isLocalForwardODESol_backward_of_isRightFreeBoundaryODESol
        (continuous_tubularReactorOmega NPe R n) hsol.to_isRightFreeBoundaryODESol
    obtain ⟨_, hΦ_strict, _, _⟩ := tubularBackward_pos_and_flux_lower hNPe hR hτ₀ hback_u
    have ht_lt : s - (x - (sStar - s)) < s := by linarith [hx_orig.1]
    have hlt := hΦ_strict ⟨by linarith [hx_orig.2], ht_lt.le⟩ ⟨hsol.pos.le, le_rfl⟩ ht_lt
    simp only [sub_sub_cancel, sub_self] at hlt
    have hd_shift := derivWithin_Icc_translateProfile_sub (sStar - s) 0 s x u
    rw [zero_add, add_sub_cancel] at hd_shift
    rw [tubularDanckwertsFlux_apply, translateProfile_apply, hd_shift]
    have hin := hsol.danckwerts_inlet
    rw [tubularDanckwertsFlux_apply] at hin; linarith
  · rw [isTubularReactorSol_iff]; exact isSecondOrderFreeBVPSol_ntmReconstruct haux hev

/-- **Benchmark Specialization ($N_{\mathrm{Pe}} = 6$, $R = 2$, $n = 2$, $\tau = 1 / 10$)**:
unique existence, strict concentration decay, exact mass balance $\int_0^s u^2 = 9 / 20$, inlet
bounds $1 / 10 < u(0) < 1$ and $u'(0) = 6 (u(0) - 1) \in (-27 / 5, 0)$, and reactor-length
enclosure $9 / 20 < s < 45$. -/
theorem tubularReactor_benchmark_spec :
    ∃ s u, IsTubularReactorSol 6 2 2 (1 / 10) s u ∧
      (9 / 20 < s ∧ s < 45) ∧ (1 / 10 < u 0 ∧ u 0 < 1) ∧
      derivWithin u (Icc 0 s) 0 = 6 * (u 0 - 1) ∧
      (-27 / 5 < derivWithin u (Icc 0 s) 0 ∧ derivWithin u (Icc 0 s) 0 < 0) ∧
      StrictAntiOn u (Icc 0 s) ∧ ∫ x in (0 : ℝ)..s, (u x) ^ 2 = 9 / 20 ∧
      ∀ s' u', IsTubularReactorSol 6 2 2 (1 / 10) s' u' →
        s' = s ∧ EqOn u' u (Icc 0 s) := by
  have hNPe : (0 : ℝ) < 6 := by norm_num
  have hR : (0 : ℝ) < 2 := by norm_num
  have hτ₀ : (0 : ℝ) < 1 / 10 := by norm_num
  have hτ₁ : (1 / 10 : ℝ) < 1 := by norm_num
  obtain ⟨s, u, hsol, huniq⟩ := existsUnique_isTubularReactorSol 2 hNPe hR hτ₀ hτ₁
  obtain ⟨hanti, ⟨hu0_gt, hu0_lt⟩, hd0_neg, _⟩ := hsol.strictAntiOn_and_bounds hNPe hR hτ₀
  obtain ⟨h1, h2, h3⟩ := (hsol.length_bounds hNPe hR hτ₀).2 (by decide)
  have hs_low : 9 / 20 < s := by
    have hnum : (1 - (1 / 10 : ℝ)) / 2 = 9 / 20 := by norm_num
    linarith [lt_trans h1 h2]
  have hs_high : s < 45 := by
    have hnum : (1 - (1 / 10 : ℝ)) / (2 * (1 / 10 : ℝ) ^ 2) = 45 := by norm_num
    linarith [h3]
  have hd0_eq : derivWithin u (Icc 0 s) 0 = 6 * (u 0 - 1) := hsol.derivWithin_zero_eq (by norm_num)
  have hbal := hsol.mass_balance_integral (by norm_num)
  exact ⟨s, u, hsol, ⟨hs_low, hs_high⟩, ⟨hu0_gt, hu0_lt⟩, hd0_eq, ⟨by linarith, hd0_neg⟩,
    hanti, by linarith, huniq⟩

/-! ## 4. First-Order Autonomous Systems and Non-Iterative Transformation Method -/

/-- Spatial translation pushforward $\mathbf{u}^*(x^*) = \mathbf{u}(x^* - \mu)$ of a $d$-component
vector profile $\mathbf{u} : \mathbb{R} \to (\mathrm{Fin}\; d \to \mathbb{R})$. -/
def translateVecProfile {d : ℕ} (μ : ℝ) (u : ℝ → (Fin d → ℝ)) (xStar : ℝ) : Fin d → ℝ :=
  u (xStar - μ)

/-- Defining equation for `translateVecProfile`. -/
theorem translateVecProfile_def {d : ℕ} (μ : ℝ) (u : ℝ → (Fin d → ℝ)) (xStar : ℝ) :
    translateVecProfile μ u xStar = u (xStar - μ) := rfl

@[simp, grind =]
lemma translateVecProfile_apply {d : ℕ} (μ : ℝ) (u : ℝ → (Fin d → ℝ)) (xStar : ℝ) :
    translateVecProfile μ u xStar = u (xStar - μ) := rfl

@[simp]
lemma translateVecProfile_zero {d : ℕ} (u : ℝ → (Fin d → ℝ)) : translateVecProfile 0 u = u := by
  ext x j; simp

/-- Additive group action law for `translateVecProfile`. -/
theorem translateVecProfile_add {d : ℕ} (μ₁ μ₂ : ℝ) (u : ℝ → (Fin d → ℝ)) :
    translateVecProfile (μ₁ + μ₂) u = translateVecProfile μ₁ (translateVecProfile μ₂ u) := by
  ext x j; simp [sub_sub, add_comm μ₁ μ₂]

theorem translateVecProfile_neg_cancel {d : ℕ} (μ : ℝ) (u : ℝ → (Fin d → ℝ)) :
    translateVecProfile (-μ) (translateVecProfile μ u) = u := by
  rw [← translateVecProfile_add, neg_add_cancel, translateVecProfile_zero]

theorem translateVecProfile_cancel_neg {d : ℕ} (μ : ℝ) (u : ℝ → (Fin d → ℝ)) :
    translateVecProfile μ (translateVecProfile (-μ) u) = u := by
  rw [← translateVecProfile_add, add_neg_cancel, translateVecProfile_zero]

/-- Vector profile translation bundled as an additive equivalence. -/
def translateVecProfileEquiv (d : ℕ) (μ : ℝ) : (ℝ → (Fin d → ℝ)) ≃+ (ℝ → (Fin d → ℝ)) where
  toFun := translateVecProfile μ
  invFun := translateVecProfile (-μ)
  left_inv := translateVecProfile_neg_cancel μ
  right_inv := translateVecProfile_cancel_neg μ
  map_add' _ _ := by ext x j; simp

/-- Defining equation for `translateVecProfileEquiv`. -/
theorem translateVecProfileEquiv_def (d : ℕ) (μ : ℝ) :
    (translateVecProfileEquiv d μ : (ℝ → (Fin d → ℝ)) → (ℝ → (Fin d → ℝ))) =
      translateVecProfile μ := rfl

@[simp, grind =]
lemma translateVecProfileEquiv_apply {d : ℕ} (μ : ℝ) (u : ℝ → (Fin d → ℝ)) :
    translateVecProfileEquiv d μ u = translateVecProfile μ u := rfl

@[simp, grind =]
lemma translateVecProfileEquiv_symm_apply {d : ℕ} (μ : ℝ) (u : ℝ → (Fin d → ℝ)) :
    (translateVecProfileEquiv d μ).symm u = translateVecProfile (-μ) u := rfl

/-- Non-iterative TM reconstructed vector profile $\mathbf{u}(x) = \mathbf{u}^*(x + x_0^*)$. -/
def ntmReconstructVecProfile {d : ℕ} (x0Star : ℝ)
    (uStar : ℝ → (Fin d → ℝ)) : ℝ → (Fin d → ℝ) :=
  translateVecProfile (-x0Star) uStar

/-- Defining equation for `ntmReconstructVecProfile`. -/
theorem ntmReconstructVecProfile_def {d : ℕ} (x0Star : ℝ) (uStar : ℝ → (Fin d → ℝ)) :
    ntmReconstructVecProfile x0Star uStar = translateVecProfile (-x0Star) uStar := rfl

@[simp, grind =]
lemma ntmReconstructVecProfile_apply {d : ℕ} (x0Star : ℝ)
    (uStar : ℝ → (Fin d → ℝ)) (x : ℝ) :
    ntmReconstructVecProfile x0Star uStar x = uStar (x + x0Star) := by
  simp [ntmReconstructVecProfile_def, sub_neg_eq_add]

theorem ntmReconstructVecProfile_zero {d : ℕ} (x0Star : ℝ) (uStar : ℝ → (Fin d → ℝ)) :
    ntmReconstructVecProfile x0Star uStar 0 = uStar x0Star := by simp

private lemma vadd_Icc_eq_add {a b μ : ℝ} : μ +ᵥ Icc a b = Icc (a + μ) (b + μ) := by
  ext y
  simp only [Set.mem_vadd_set, mem_Icc, vadd_eq_add]
  exact ⟨fun ⟨z, ⟨hz₁, hz₂⟩, hzy⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨hy₁, hy₂⟩ ↦ ⟨y - μ, ⟨by linarith, by linarith⟩, by ring⟩⟩

/-- **Translation Invariance of Autonomous Vector Integral Curves**: $\mathbf{u}^*$ is an integral
curve of $\mathbf{q}$ on $[a + \mu, b + \mu]$ iff $\mathbf{u}$ is an integral curve on $[a, b]$. -/
theorem isIntegralCurveOn_translateVecProfile_iff
    {d : ℕ} {q : (Fin d → ℝ) → (Fin d → ℝ)} {a b μ : ℝ} {u : ℝ → (Fin d → ℝ)} :
    IsIntegralCurveOn (translateVecProfile μ u) (fun _ ↦ q) (Icc (a + μ) (b + μ)) ↔
      IsIntegralCurveOn u (fun _ ↦ q) (Icc a b) := by
  rw [← vadd_Icc_eq_add]
  exact isIntegralCurveOn_comp_sub (γ := u) (v := fun _ ↦ q) (s := Icc a b) (dt := μ)

/-- Solution predicate for the $d$-component first-order autonomous free boundary value problem:
$s > 0$, $\frac{\mathrm{d}\mathbf{u}}{\mathrm{d}x} = \mathbf{q}(\mathbf{u})$ on $[0, s]$,
$u_j(0) = u_{j0}$, and $\mathbf{u}(s) = \mathbf{u}_s$. -/
def IsFirstOrderSystemFreeBVPSol {d : ℕ} (q : (Fin d → ℝ) → (Fin d → ℝ))
    (j : Fin d) (uj0 : ℝ) (us : Fin d → ℝ) (s : ℝ) (u : ℝ → (Fin d → ℝ)) : Prop :=
  0 < s ∧ IsIntegralCurveOn u (fun _ ↦ q) (Icc 0 s) ∧ u 0 j = uj0 ∧ u s = us

/-- Defining equation for `IsFirstOrderSystemFreeBVPSol`. -/
theorem isFirstOrderSystemFreeBVPSol_def {d : ℕ} (q : (Fin d → ℝ) → (Fin d → ℝ))
    (j : Fin d) (uj0 : ℝ) (us : Fin d → ℝ) (s : ℝ) (u : ℝ → (Fin d → ℝ)) :
    IsFirstOrderSystemFreeBVPSol q j uj0 us s u =
      (0 < s ∧ IsIntegralCurveOn u (fun _ ↦ q) (Icc 0 s) ∧ u 0 j = uj0 ∧ u s = us) := rfl

@[simp, grind =]
theorem isFirstOrderSystemFreeBVPSol_iff {d : ℕ} {q : (Fin d → ℝ) → (Fin d → ℝ)}
    {j : Fin d} {uj0 : ℝ} {us : Fin d → ℝ} {s : ℝ} {u : ℝ → (Fin d → ℝ)} :
    IsFirstOrderSystemFreeBVPSol q j uj0 us s u ↔
      0 < s ∧ IsIntegralCurveOn u (fun _ ↦ q) (Icc 0 s) ∧ u 0 j = uj0 ∧ u s = us := Iff.rfl

/-- Solution predicate for the auxiliary backward initial value problem for a $d$-component
autonomous system integrated from $s^*$ down to $x_0^* < s^*$ with $\mathbf{u}^*(s^*) =
\mathbf{u}_s$. -/
def IsSystemAuxBackwardIVPSol {d : ℕ} (q : (Fin d → ℝ) → (Fin d → ℝ))
    (us : Fin d → ℝ) (sStar x0Star : ℝ) (uStar : ℝ → (Fin d → ℝ)) : Prop :=
  x0Star < sStar ∧ IsIntegralCurveOn uStar (fun _ ↦ q) (Icc x0Star sStar) ∧ uStar sStar = us

/-- Defining equation for `IsSystemAuxBackwardIVPSol`. -/
theorem isSystemAuxBackwardIVPSol_def {d : ℕ} (q : (Fin d → ℝ) → (Fin d → ℝ))
    (us : Fin d → ℝ) (sStar x0Star : ℝ) (uStar : ℝ → (Fin d → ℝ)) :
    IsSystemAuxBackwardIVPSol q us sStar x0Star uStar =
      (x0Star < sStar ∧ IsIntegralCurveOn uStar (fun _ ↦ q) (Icc x0Star sStar) ∧
        uStar sStar = us) := rfl

@[simp, grind =]
theorem isSystemAuxBackwardIVPSol_iff {d : ℕ} {q : (Fin d → ℝ) → (Fin d → ℝ)}
    {us : Fin d → ℝ} {sStar x0Star : ℝ} {uStar : ℝ → (Fin d → ℝ)} :
    IsSystemAuxBackwardIVPSol q us sStar x0Star uStar ↔
      x0Star < sStar ∧ IsIntegralCurveOn uStar (fun _ ↦ q) (Icc x0Star sStar) ∧
        uStar sStar = us := Iff.rfl

/-- **Non-Iterative TM Reconstruction for First-Order Autonomous Systems**: if $\mathbf{u}^*$ solves
the auxiliary backward system IVP on $[x_0^*, s^*]$ and $u_j^*(x_0^*) = u_{j0}$, then
$s = s^* - x_0^* > 0$ and $\mathbf{u}(x) = \mathbf{u}^*(x + x_0^*)$ solves
`IsFirstOrderSystemFreeBVPSol`. -/
theorem isFirstOrderSystemFreeBVPSol_ntmReconstruct
    {d : ℕ} {q : (Fin d → ℝ) → (Fin d → ℝ)} {j : Fin d} {uj0 : ℝ} {us : Fin d → ℝ}
    {sStar x0Star : ℝ} {uStar : ℝ → (Fin d → ℝ)}
    (haux : IsSystemAuxBackwardIVPSol q us sStar x0Star uStar) (hev : uStar x0Star j = uj0) :
    IsFirstOrderSystemFreeBVPSol q j uj0 us
      (ntmFreeBoundary sStar x0Star) (ntmReconstructVecProfile x0Star uStar) := by
  obtain ⟨hlt, hint, hright⟩ := isSystemAuxBackwardIVPSol_iff.mp haux
  refine ⟨ntmFreeBoundary_pos_iff.mpr hlt, ?_, by simpa using hev, by simp [hright]⟩
  have htr := (isIntegralCurveOn_translateVecProfile_iff
    (a := x0Star) (b := sStar) (μ := -x0Star)).mpr hint
  simpa only [ntmReconstructVecProfile_def, ntmFreeBoundary_apply, add_neg_cancel,
    sub_eq_add_neg] using htr

/-- Bundled reconstruction specification including the missing initial vector
$\mathbf{u}(0) = \mathbf{u}^*(x_0^*)$. -/
theorem systemNtmReconstruct_spec
    {d : ℕ} {q : (Fin d → ℝ) → (Fin d → ℝ)} {j : Fin d} {uj0 : ℝ} {us : Fin d → ℝ}
    {sStar x0Star : ℝ} {uStar : ℝ → (Fin d → ℝ)}
    (haux : IsSystemAuxBackwardIVPSol q us sStar x0Star uStar) (hev : uStar x0Star j = uj0) :
    0 < ntmFreeBoundary sStar x0Star ∧
      IsFirstOrderSystemFreeBVPSol q j uj0 us
        (ntmFreeBoundary sStar x0Star) (ntmReconstructVecProfile x0Star uStar) ∧
      ntmReconstructVecProfile x0Star uStar 0 = uStar x0Star :=
  ⟨ntmFreeBoundary_pos_iff.mpr haux.1,
    isFirstOrderSystemFreeBVPSol_ntmReconstruct haux hev,
    ntmReconstructVecProfile_zero x0Star uStar⟩

/-- **Converse System Reduction**: any solution $(s, \mathbf{u})$ of `IsFirstOrderSystemFreeBVPSol`
translates to an auxiliary backward system IVP solution from any $s^* \in \mathbb{R}$. -/
theorem isSystemAuxBackwardIVPSol_of_isFirstOrderSystemFreeBVPSol
    {d : ℕ} {q : (Fin d → ℝ) → (Fin d → ℝ)} {j : Fin d} {uj0 : ℝ} {us : Fin d → ℝ}
    {s : ℝ} {u : ℝ → (Fin d → ℝ)}
    (hsol : IsFirstOrderSystemFreeBVPSol q j uj0 us s u) (sStar : ℝ) :
    sStar - s < sStar ∧
      IsSystemAuxBackwardIVPSol q us sStar (sStar - s) (translateVecProfile (sStar - s) u) ∧
      translateVecProfile (sStar - s) u (sStar - s) j = uj0 ∧
      ntmFreeBoundary sStar (sStar - s) = s ∧
      ntmReconstructVecProfile (sStar - s) (translateVecProfile (sStar - s) u) = u := by
  obtain ⟨hs, hint, hj0, hright⟩ := isFirstOrderSystemFreeBVPSol_iff.mp hsol
  have htr := (isIntegralCurveOn_translateVecProfile_iff
    (a := 0) (b := s) (μ := sStar - s)).mpr hint
  rw [zero_add, add_sub_cancel] at htr
  refine ⟨sub_lt_self sStar hs, ⟨sub_lt_self sStar hs, htr, by simp [hright]⟩,
    by simpa using hj0, by simp, ?_⟩
  rw [ntmReconstructVecProfile_def, translateVecProfile_neg_cancel]

/-- **Exact Existence Equivalence for First-Order Autonomous Systems**: for every $s^* \in
\mathbb{R}$, `IsFirstOrderSystemFreeBVPSol` admits a solution iff the auxiliary backward system IVP
from $s^*$ admits a solution hitting $u_j^*(x_0^*) = u_{j0}$. -/
theorem exists_isFirstOrderSystemFreeBVPSol_iff_exists_systemAuxBackwardIVPSol
    {d : ℕ} (q : (Fin d → ℝ) → (Fin d → ℝ)) (j : Fin d) (uj0 : ℝ) (us : Fin d → ℝ) (sStar : ℝ) :
    (∃ s u, IsFirstOrderSystemFreeBVPSol q j uj0 us s u) ↔
      ∃ x0Star uStar, IsSystemAuxBackwardIVPSol q us sStar x0Star uStar ∧ uStar x0Star j = uj0 := by
  refine ⟨fun ⟨s, u, hsol⟩ ↦ ?_, fun ⟨x0Star, uStar, haux, hev⟩ ↦
    ⟨ntmFreeBoundary sStar x0Star, ntmReconstructVecProfile x0Star uStar,
      isFirstOrderSystemFreeBVPSol_ntmReconstruct haux hev⟩⟩
  obtain ⟨_, haux, hev, _, _⟩ :=
    isSystemAuxBackwardIVPSol_of_isFirstOrderSystemFreeBVPSol hsol sStar
  exact ⟨sStar - s, translateVecProfile (sStar - s) u, haux, hev⟩

/-- Reversing time via $t = s^* - x^*$ converts `IsSystemAuxBackwardIVPSol` into a local forward ODE
solution of $-\mathbf{q}$ starting at $\mathbf{u}_s$. -/
theorem isLocalForwardODESol_neg_of_isSystemAuxBackwardIVPSol
    {d : ℕ} {q : (Fin d → ℝ) → (Fin d → ℝ)} {us : Fin d → ℝ}
    {sStar x0Star : ℝ} {uStar : ℝ → (Fin d → ℝ)}
    (h : IsSystemAuxBackwardIVPSol q us sStar x0Star uStar) :
    ODE.IsLocalForwardODESol (fun y ↦ -q y) univ us (sStar - x0Star)
      (fun t ↦ uStar (sStar - t)) := by
  obtain ⟨hlt, hint, hright⟩ := isSystemAuxBackwardIVPSol_iff.mp h
  have hmaps : MapsTo (fun τ : ℝ ↦ sStar - τ) (Icc 0 (sStar - x0Star)) (Icc x0Star sStar) :=
    fun τ hτ ↦ ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  refine ⟨sub_nonneg.mpr hlt.le, by simp [hright], fun _ _ ↦ mem_univ _, fun t ht ↦ ?_⟩
  have hsub_d : HasDerivWithinAt (fun τ : ℝ ↦ sStar - τ) (-1) (Icc 0 (sStar - x0Star)) t := by
    simpa using ((hasDerivAt_id t).const_sub sStar).hasDerivWithinAt
  simpa [Function.comp_def] using (hint (sStar - t) (hmaps ht)).scomp t hsub_d hmaps

/-- Reversing time from a local forward ODE solution of $-\mathbf{q}$ on $[0, T]$ ($T > 0$)
produces an auxiliary backward system IVP solution on $[s^* - T, s^*]$. -/
theorem isSystemAuxBackwardIVPSol_of_isLocalForwardODESol_neg
    {d : ℕ} {q : (Fin d → ℝ) → (Fin d → ℝ)} {U : Set (Fin d → ℝ)} {us : Fin d → ℝ}
    {T sStar : ℝ} {γ : ℝ → (Fin d → ℝ)}
    (hγ : ODE.IsLocalForwardODESol (fun y ↦ -q y) U us T γ) (hT : 0 < T) :
    IsSystemAuxBackwardIVPSol q us sStar (sStar - T) (fun xStar ↦ γ (sStar - xStar)) := by
  have hmaps : MapsTo (fun y : ℝ ↦ sStar - y) (Icc (sStar - T) sStar) (Icc 0 T) :=
    fun y hy ↦ ⟨by linarith [hy.2], by linarith [hy.1]⟩
  refine ⟨sub_lt_self sStar hT, fun xStar hx ↦ ?_, by simp [hγ.apply_zero]⟩
  have hsub_d : HasDerivWithinAt (fun y : ℝ ↦ sStar - y) (-1) (Icc (sStar - T) sStar) xStar := by
    simpa using ((hasDerivAt_id xStar).const_sub sStar).hasDerivWithinAt
  simpa [Function.comp_def] using (hγ.hasDerivWithinAt (hmaps hx)).scomp xStar hsub_d hmaps

/-- **Backward Shift Uniqueness for Locally Lipschitz Systems**: auxiliary backward system IVP
solutions with terminal state $\mathbf{u}_s$ agree at equal backward distances. -/
theorem systemAuxBackwardIVPSol_shift_eq
    {d : ℕ} {q : (Fin d → ℝ) → (Fin d → ℝ)} {us : Fin d → ℝ}
    {sStar₁ x0Star₁ sStar₂ x0Star₂ t : ℝ} {uStar₁ uStar₂ : ℝ → (Fin d → ℝ)}
    (hq : ∀ p : Fin d → ℝ, ∃ r > 0, ∃ K, LipschitzOnWith K q (Metric.ball p r))
    (h₁ : IsSystemAuxBackwardIVPSol q us sStar₁ x0Star₁ uStar₁)
    (h₂ : IsSystemAuxBackwardIVPSol q us sStar₂ x0Star₂ uStar₂)
    (ht : t ∈ Icc 0 (min (sStar₁ - x0Star₁) (sStar₂ - x0Star₂))) :
    uStar₁ (sStar₁ - t) = uStar₂ (sStar₂ - t) := by
  have hlip_neg : LocallyLipschitzOn univ (fun y : Fin d → ℝ ↦ -q y) :=
    LocallyLipschitz.locallyLipschitzOn fun p ↦ by
      obtain ⟨r, hr, K, hK⟩ := hq p
      exact ⟨K, ball p r, ball_mem_nhds p hr,
        (one_mul K) ▸ LipschitzWith.id.neg.comp_lipschitzOnWith hK⟩
  exact ODE.eqOn_Icc_min_of_locallyLipschitzOn hlip_neg
    (isLocalForwardODESol_neg_of_isSystemAuxBackwardIVPSol h₁)
    (isLocalForwardODESol_neg_of_isSystemAuxBackwardIVPSol h₂) ht

/-- **Independence of $s^*$ for Locally Lipschitz First-Order Autonomous Systems**: the first
backward crossing where $u_j^* = u_{j0}$ reconstructs the exact same free boundary $s$ and profile
on $[0, s]$ regardless of $s^*$. -/
theorem systemNtmReconstruct_independent_of_sStar
    {d : ℕ} {q : (Fin d → ℝ) → (Fin d → ℝ)} {j : Fin d} {uj0 : ℝ} {us : Fin d → ℝ}
    {sStar₁ x0Star₁ sStar₂ x0Star₂ : ℝ} {uStar₁ uStar₂ : ℝ → (Fin d → ℝ)}
    (hq : ∀ p : Fin d → ℝ, ∃ r > 0, ∃ K, LipschitzOnWith K q (Metric.ball p r))
    (h₁ : IsSystemAuxBackwardIVPSol q us sStar₁ x0Star₁ uStar₁)
    (h₂ : IsSystemAuxBackwardIVPSol q us sStar₂ x0Star₂ uStar₂)
    (hev₁ : uStar₁ x0Star₁ j = uj0) (hfirst₁ : ∀ x ∈ Ioc x0Star₁ sStar₁, uStar₁ x j ≠ uj0)
    (hev₂ : uStar₂ x0Star₂ j = uj0) (hfirst₂ : ∀ x ∈ Ioc x0Star₂ sStar₂, uStar₂ x j ≠ uj0) :
    ntmFreeBoundary sStar₁ x0Star₁ = ntmFreeBoundary sStar₂ x0Star₂ ∧
      EqOn (ntmReconstructVecProfile x0Star₁ uStar₁) (ntmReconstructVecProfile x0Star₂ uStar₂)
        (Icc 0 (ntmFreeBoundary sStar₁ x0Star₁)) := by
  have hT₁ : 0 < sStar₁ - x0Star₁ := sub_pos.mpr h₁.1
  have hT₂ : 0 < sStar₂ - x0Star₂ := sub_pos.mpr h₂.1
  have hT_eq : sStar₁ - x0Star₁ = sStar₂ - x0Star₂ := by
    rcases lt_trichotomy (sStar₁ - x0Star₁) (sStar₂ - x0Star₂) with hlt | heq | hgt
    · exfalso
      have heq_vec := systemAuxBackwardIVPSol_shift_eq hq h₁ h₂ ⟨hT₁.le, le_min le_rfl hlt.le⟩
      rw [sub_sub_cancel] at heq_vec
      exact hfirst₂ (sStar₂ - (sStar₁ - x0Star₁)) ⟨by linarith, by linarith⟩
        ((congr_fun heq_vec j).symm.trans hev₁)
    · exact heq
    · exfalso
      have heq_vec := systemAuxBackwardIVPSol_shift_eq hq h₁ h₂ ⟨hT₂.le, le_min hgt.le le_rfl⟩
      rw [sub_sub_cancel] at heq_vec
      exact hfirst₁ (sStar₁ - (sStar₂ - x0Star₂)) ⟨by linarith, by linarith⟩
        ((congr_fun heq_vec j).trans hev₂)
  refine ⟨hT_eq, fun x hx ↦ ?_⟩
  rw [ntmFreeBoundary_apply] at hx
  have heq_vec := systemAuxBackwardIVPSol_shift_eq (t := sStar₁ - x0Star₁ - x) hq h₁ h₂
    ⟨by linarith [hx.2], le_min (by linarith [hx.1]) (by linarith [hx.1, hT_eq])⟩
  have hs₁ : sStar₁ - (sStar₁ - x0Star₁ - x) = x + x0Star₁ := by ring
  have hs₂ : sStar₂ - (sStar₁ - x0Star₁ - x) = x + x0Star₂ := by linarith
  rw [ntmReconstructVecProfile_apply, ntmReconstructVecProfile_apply, ← hs₁, ← hs₂]
  exact heq_vec

/-! ## 5. Canonical `d = 2` Embedding of Second-Order Free BVPs into First-Order Systems -/

/-- Linear phase-space encoding $(u, v) \mapsto (A_1 u + A_2 v,\; -A_2 u + A_1 v)$ placing the
general Robin boundary functional $A_1 u + A_2 v$ in coordinate $0$. -/
def robinPhaseEncode (A₁ A₂ u v : ℝ) : Fin 2 → ℝ :=
  fun i ↦ if i = 0 then leftBoundaryEval A₁ A₂ u v else -A₂ * u + A₁ * v

/-- Defining equation for `robinPhaseEncode`. -/
theorem robinPhaseEncode_def (A₁ A₂ u v : ℝ) (i : Fin 2) :
    robinPhaseEncode A₁ A₂ u v i =
      if i = 0 then leftBoundaryEval A₁ A₂ u v else -A₂ * u + A₁ * v := rfl

@[simp, grind =]
lemma robinPhaseEncode_zero (A₁ A₂ u v : ℝ) :
    robinPhaseEncode A₁ A₂ u v 0 = leftBoundaryEval A₁ A₂ u v := rfl

@[simp, grind =]
lemma robinPhaseEncode_one (A₁ A₂ u v : ℝ) :
    robinPhaseEncode A₁ A₂ u v 1 = -A₂ * u + A₁ * v := rfl

/-- Inverse linear phase-space decoding recovering $(u, v)$ whenever $(A_1, A_2) \ne (0, 0)$. -/
noncomputable def robinPhaseDecode (A₁ A₂ : ℝ) (z : Fin 2 → ℝ) : ℝ × ℝ :=
  ((A₁ * z 0 - A₂ * z 1) / (A₁ ^ 2 + A₂ ^ 2), (A₂ * z 0 + A₁ * z 1) / (A₁ ^ 2 + A₂ ^ 2))

/-- Defining equation for `robinPhaseDecode`. -/
theorem robinPhaseDecode_def (A₁ A₂ : ℝ) (z : Fin 2 → ℝ) :
    robinPhaseDecode A₁ A₂ z =
      ((A₁ * z 0 - A₂ * z 1) / (A₁ ^ 2 + A₂ ^ 2),
        (A₂ * z 0 + A₁ * z 1) / (A₁ ^ 2 + A₂ ^ 2)) := rfl

@[simp, grind =]
lemma robinPhaseDecode_fst (A₁ A₂ : ℝ) (z : Fin 2 → ℝ) :
    (robinPhaseDecode A₁ A₂ z).1 = (A₁ * z 0 - A₂ * z 1) / (A₁ ^ 2 + A₂ ^ 2) := rfl

@[simp, grind =]
lemma robinPhaseDecode_snd (A₁ A₂ : ℝ) (z : Fin 2 → ℝ) :
    (robinPhaseDecode A₁ A₂ z).2 = (A₂ * z 0 + A₁ * z 1) / (A₁ ^ 2 + A₂ ^ 2) := rfl

private lemma sq_add_sq_pos_of_ne_zero {A₁ A₂ : ℝ} (hA : A₁ ≠ 0 ∨ A₂ ≠ 0) :
    0 < A₁ ^ 2 + A₂ ^ 2 :=
  hA.elim (fun h₁ ↦ add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h₁) (sq_nonneg A₂))
    (fun h₂ ↦ add_pos_of_nonneg_of_pos (sq_nonneg A₁) (sq_pos_of_ne_zero h₂))

/-- Left-inverse identity for `robinPhaseDecode` and `robinPhaseEncode`. -/
theorem robinPhaseDecode_encode {A₁ A₂ : ℝ} (hA : A₁ ≠ 0 ∨ A₂ ≠ 0) (u v : ℝ) :
    robinPhaseDecode A₁ A₂ (robinPhaseEncode A₁ A₂ u v) = (u, v) := by
  have hΔ : A₁ ^ 2 + A₂ ^ 2 ≠ 0 := (sq_add_sq_pos_of_ne_zero hA).ne'
  ext <;> simp only [robinPhaseDecode_fst, robinPhaseDecode_snd, robinPhaseEncode_zero,
    robinPhaseEncode_one, leftBoundaryEval_apply] <;> rw [div_eq_iff hΔ] <;> ring

/-- Right-inverse identity for `robinPhaseEncode` and `robinPhaseDecode`. -/
theorem robinPhaseEncode_decode {A₁ A₂ : ℝ} (hA : A₁ ≠ 0 ∨ A₂ ≠ 0) (z : Fin 2 → ℝ) :
    robinPhaseEncode A₁ A₂ (robinPhaseDecode A₁ A₂ z).1 (robinPhaseDecode A₁ A₂ z).2 = z := by
  have hΔ : A₁ ^ 2 + A₂ ^ 2 ≠ 0 := (sq_add_sq_pos_of_ne_zero hA).ne'
  ext ⟨_ | ⟨_ | i⟩, hi⟩
  · change leftBoundaryEval A₁ A₂ (robinPhaseDecode A₁ A₂ z).1 (robinPhaseDecode A₁ A₂ z).2 = z 0
    rw [leftBoundaryEval_apply, robinPhaseDecode_fst, robinPhaseDecode_snd]
    field_simp [hΔ]; ring
  · change -A₂ * (robinPhaseDecode A₁ A₂ z).1 + A₁ * (robinPhaseDecode A₁ A₂ z).2 = z 1
    rw [robinPhaseDecode_fst, robinPhaseDecode_snd]; field_simp [hΔ]; ring
  · omega

/-- Autonomous $d = 2$ vector field induced by $u'' = \Omega(u, u')$ in rotated Robin coordinates.
-/
noncomputable def robinSystemField (Ω : ℝ → ℝ → ℝ) (A₁ A₂ : ℝ) (z : Fin 2 → ℝ) : Fin 2 → ℝ :=
  let p := robinPhaseDecode A₁ A₂ z
  robinPhaseEncode A₁ A₂ p.2 (Ω p.1 p.2)

/-- Defining equation for `robinSystemField`. -/
theorem robinSystemField_def (Ω : ℝ → ℝ → ℝ) (A₁ A₂ : ℝ) (z : Fin 2 → ℝ) :
    robinSystemField Ω A₁ A₂ z =
      robinPhaseEncode A₁ A₂ (robinPhaseDecode A₁ A₂ z).2
        (Ω (robinPhaseDecode A₁ A₂ z).1 (robinPhaseDecode A₁ A₂ z).2) := rfl

/-- **Forward Embedding of Second-Order Free BVPs into First-Order Autonomous Systems**: when
$\Omega$ is continuous and $(A_1, A_2) \ne (0, 0)$, every `IsSecondOrderFreeBVPSol` lifts to a
$d = 2$ `IsFirstOrderSystemFreeBVPSol` with single-component left condition $z_0(0) = A_3$. -/
theorem isFirstOrderSystemFreeBVPSol_of_isSecondOrderFreeBVPSol
    {Ω : ℝ → ℝ → ℝ} {A₁ A₂ A₃ B C s : ℝ} {u : ℝ → ℝ}
    (hΩ : Continuous (Function.uncurry Ω)) (hA : A₁ ≠ 0 ∨ A₂ ≠ 0)
    (hsol : IsSecondOrderFreeBVPSol Ω A₁ A₂ A₃ B C s u) :
    IsFirstOrderSystemFreeBVPSol (robinSystemField Ω A₁ A₂) 0 A₃
      (robinPhaseEncode A₁ A₂ B C) s
      (fun x ↦ robinPhaseEncode A₁ A₂ (u x) (derivWithin u (Icc 0 s) x)) := by
  have hphase := isIntegralCurveOn_phase_of_isRightFreeBoundaryODESol hΩ
    hsol.to_isRightFreeBoundaryODESol
  refine ⟨hsol.pos, fun x hx ↦ ?_, hsol.left_boundary, ?_⟩
  · rw [hasDerivWithinAt_pi]
    rintro ⟨_ | ⟨_ | i⟩, hi⟩
    · have hi0 : (⟨0, hi⟩ : Fin 2) = 0 := rfl
      have hu_d : HasDerivWithinAt u (derivWithin u (Icc 0 s) x) (Icc 0 s) x :=
        (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt x (hphase x hx)
      have hv_d : HasDerivWithinAt (derivWithin u (Icc 0 s))
          (Ω (u x) (derivWithin u (Icc 0 s) x)) (Icc 0 s) x :=
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt x (hphase x hx)
      dsimp only
      rw [hi0, robinSystemField_def, robinPhaseDecode_encode hA, robinPhaseEncode_zero,
        leftBoundaryEval_apply]
      exact (hu_d.const_mul A₁).add (hv_d.const_mul A₂)
    · have hi1 : (⟨0 + 1, hi⟩ : Fin 2) = 1 := rfl
      have hu_d : HasDerivWithinAt u (derivWithin u (Icc 0 s) x) (Icc 0 s) x :=
        (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt x (hphase x hx)
      have hv_d : HasDerivWithinAt (derivWithin u (Icc 0 s))
          (Ω (u x) (derivWithin u (Icc 0 s) x)) (Icc 0 s) x :=
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt x (hphase x hx)
      dsimp only
      rw [hi1, robinSystemField_def, robinPhaseDecode_encode hA, robinPhaseEncode_one]
      exact (hu_d.const_mul (-A₂)).add (hv_d.const_mul A₁)
    · omega
  · dsimp only; rw [hsol.eval_right, hsol.derivWithin_right]

/-- **Converse Recovery of Second-Order Free BVPs from First-Order Autonomous Systems**: when
$(A_1, A_2) \ne (0, 0)$, any $d = 2$ solution $\mathbf{z}$ of `robinSystemField Ω A₁ A₂` decodes to
a scalar solution of `IsSecondOrderFreeBVPSol Ω A₁ A₂ A₃ B C s`. -/
theorem isSecondOrderFreeBVPSol_of_isFirstOrderSystemFreeBVPSol
    {Ω : ℝ → ℝ → ℝ} {A₁ A₂ A₃ B C s : ℝ} {z : ℝ → (Fin 2 → ℝ)} (hA : A₁ ≠ 0 ∨ A₂ ≠ 0)
    (hz : IsFirstOrderSystemFreeBVPSol (robinSystemField Ω A₁ A₂) 0 A₃
      (robinPhaseEncode A₁ A₂ B C) s z) :
    IsSecondOrderFreeBVPSol Ω A₁ A₂ A₃ B C s (fun x ↦ (robinPhaseDecode A₁ A₂ (z x)).1) ∧
      ∀ x ∈ Icc 0 s,
        robinPhaseEncode A₁ A₂ (robinPhaseDecode A₁ A₂ (z x)).1
          (derivWithin (fun y ↦ (robinPhaseDecode A₁ A₂ (z y)).1) (Icc 0 s) x) = z x := by
  obtain ⟨hs, hint, hz0, hzs⟩ := isFirstOrderSystemFreeBVPSol_iff.mp hz
  have hΔ : A₁ ^ 2 + A₂ ^ 2 ≠ 0 := (sq_add_sq_pos_of_ne_zero hA).ne'
  let u : ℝ → ℝ := fun x ↦ (robinPhaseDecode A₁ A₂ (z x)).1
  let v : ℝ → ℝ := fun x ↦ (robinPhaseDecode A₁ A₂ (z x)).2
  have hz_cont : ContinuousOn z (Icc 0 s) := fun x hx ↦ (hint x hx).continuousWithinAt
  have hz0_d : ∀ x ∈ Icc 0 s,
      HasDerivWithinAt (fun y ↦ z y 0) (A₁ * v x + A₂ * Ω (u x) (v x)) (Icc 0 s) x :=
    fun x hx ↦ by
      simpa only [robinSystemField_def, robinPhaseEncode_zero, leftBoundaryEval_apply] using
        (hasDerivWithinAt_pi.mp (hint x hx)) 0
  have hz1_d : ∀ x ∈ Icc 0 s,
      HasDerivWithinAt (fun y ↦ z y 1) (-A₂ * v x + A₁ * Ω (u x) (v x)) (Icc 0 s) x :=
    fun x hx ↦ by
      simpa only [robinSystemField_def, robinPhaseEncode_one] using
        (hasDerivWithinAt_pi.mp (hint x hx)) 1
  have hu_d : ∀ x ∈ Icc 0 s, HasDerivWithinAt u (v x) (Icc 0 s) x := fun x hx ↦ by
    refine ((((hz0_d x hx).const_mul A₁).sub ((hz1_d x hx).const_mul A₂)).div_const
      (A₁ ^ 2 + A₂ ^ 2)).congr_deriv ?_
    rw [div_eq_iff hΔ]; ring
  have hv_cont : ContinuousOn v (Icc 0 s) :=
    ((continuousOn_const.mul ((continuous_apply 0).comp_continuousOn hz_cont)).add
      (continuousOn_const.mul ((continuous_apply 1).comp_continuousOn hz_cont))).div_const _
  have hv_d : ∀ x ∈ Ioo 0 s, HasDerivAt v (Ω (u x) (v x)) x := fun x hx ↦ by
    have h0 := (hz0_d x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
    have h1 := (hz1_d x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
    refine (((h0.const_mul A₂).add (h1.const_mul A₁)).div_const (A₁ ^ 2 + A₂ ^ 2)).congr_deriv ?_
    rw [div_eq_iff hΔ]; ring
  have hdecode_s : (u s, v s) = (B, C) := by
    change robinPhaseDecode A₁ A₂ (z s) = (B, C); rw [hzs, robinPhaseDecode_encode hA]
  have hright := isRightFreeBoundaryODESol_of_hasDerivWithinAt hs hu_d hv_cont hv_d
    (congr_arg Prod.fst hdecode_s) (congr_arg Prod.snd hdecode_s)
  have hd_eq : ∀ x ∈ Icc 0 s, derivWithin u (Icc 0 s) x = v x :=
    fun x hx ↦ (hu_d x hx).derivWithin (uniqueDiffOn_Icc hs x hx)
  refine ⟨isSecondOrderFreeBVPSol_iff_rightODESol.mpr ⟨hright, ?_⟩, fun x hx ↦ ?_⟩
  · rw [hd_eq 0 ⟨le_rfl, hs.le⟩]
    simpa only [robinPhaseEncode_zero] using
      (congr_fun (robinPhaseEncode_decode hA (z 0)) 0).trans hz0
  · rw [hd_eq x hx]; exact robinPhaseEncode_decode hA (z x)

/-- **Exact Equivalence Between General Robin Second-Order Free BVPs and $d = 2$ Systems**. -/
theorem isSecondOrderFreeBVPSol_iff_robinFirstOrderSystem
    {Ω : ℝ → ℝ → ℝ} {A₁ A₂ A₃ B C s : ℝ}
    (hΩ : Continuous (Function.uncurry Ω)) (hA : A₁ ≠ 0 ∨ A₂ ≠ 0) :
    (∃ u, IsSecondOrderFreeBVPSol Ω A₁ A₂ A₃ B C s u) ↔
      (∃ z, IsFirstOrderSystemFreeBVPSol (robinSystemField Ω A₁ A₂) 0 A₃
        (robinPhaseEncode A₁ A₂ B C) s z) :=
  ⟨fun ⟨u, hu⟩ ↦ ⟨fun x ↦ robinPhaseEncode A₁ A₂ (u x) (derivWithin u (Icc 0 s) x),
      isFirstOrderSystemFreeBVPSol_of_isSecondOrderFreeBVPSol hΩ hA hu⟩,
    fun ⟨z, hz⟩ ↦ ⟨fun x ↦ (robinPhaseDecode A₁ A₂ (z x)).1,
      (isSecondOrderFreeBVPSol_of_isFirstOrderSystemFreeBVPSol hA hz).1⟩⟩

/-- Specialization of the $d = 2$ system equivalence to the Danckwerts tubular flow reactor. -/
theorem isTubularReactorSol_iff_firstOrderSystem (NPe R : ℝ) (n : ℕ) (τ s : ℝ) :
    (∃ u, IsTubularReactorSol NPe R n τ s u) ↔
      (∃ z, IsFirstOrderSystemFreeBVPSol
        (robinSystemField (tubularReactorOmega NPe R n) 1 (-NPe⁻¹)) 0 1
        (robinPhaseEncode 1 (-NPe⁻¹) τ 0) s z) := by
  simp only [isTubularReactorSol_iff]
  exact isSecondOrderFreeBVPSol_iff_robinFirstOrderSystem
    (continuous_tubularReactorOmega NPe R n) (Or.inl one_ne_zero)

/-! ## 6. Characterization of Translation-Invariant Second-Order ODEs and Limitations -/

/-- Invariance of $u''(x) = F(x, u(x), u'(x))$ under the spatial translation group
$(x, u) \mapsto (x + \mu, u)$ across all non-degenerate closed intervals $[a, b]$. -/
def IsTranslationInvariantSecondOrderODE (F : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ (μ a b : ℝ) (u : ℝ → ℝ), a < b → DifferentiableOn ℝ u (Icc a b) →
    ((∀ x ∈ Ioo a b, HasDerivAt (deriv u) (F x (u x) (deriv u x)) x) ↔
      (∀ xStar ∈ Ioo (a + μ) (b + μ),
        HasDerivAt (deriv (translateProfile μ u))
          (F xStar (translateProfile μ u xStar) (deriv (translateProfile μ u) xStar)) xStar))

/-- Defining equation for `IsTranslationInvariantSecondOrderODE`. -/
theorem isTranslationInvariantSecondOrderODE_def (F : ℝ → ℝ → ℝ → ℝ) :
    IsTranslationInvariantSecondOrderODE F =
      (∀ (μ a b : ℝ) (u : ℝ → ℝ), a < b → DifferentiableOn ℝ u (Icc a b) →
        ((∀ x ∈ Ioo a b, HasDerivAt (deriv u) (F x (u x) (deriv u x)) x) ↔
          (∀ xStar ∈ Ioo (a + μ) (b + μ),
            HasDerivAt (deriv (translateProfile μ u))
              (F xStar (translateProfile μ u xStar) (deriv (translateProfile μ u) xStar))
              xStar))) := rfl

@[simp, grind =]
theorem isTranslationInvariantSecondOrderODE_iff {F : ℝ → ℝ → ℝ → ℝ} :
    IsTranslationInvariantSecondOrderODE F ↔
      ∀ (μ a b : ℝ) (u : ℝ → ℝ), a < b → DifferentiableOn ℝ u (Icc a b) →
        ((∀ x ∈ Ioo a b, HasDerivAt (deriv u) (F x (u x) (deriv u x)) x) ↔
          (∀ xStar ∈ Ioo (a + μ) (b + μ),
            HasDerivAt (deriv (translateProfile μ u))
              (F xStar (translateProfile μ u xStar) (deriv (translateProfile μ u) xStar))
              xStar)) := Iff.rfl

/-- **Sufficiency**: every autonomous second-order right-hand side is translation-invariant. -/
theorem isTranslationInvariantSecondOrderODE_of_autonomous
    {F : ℝ → ℝ → ℝ → ℝ} (hF : ∀ x₁ x₂ u v, F x₁ u v = F x₂ u v) :
    IsTranslationInvariantSecondOrderODE F := by
  intro μ a b u _ _
  have hderiv_eq : deriv (translateProfile μ u) = translateProfile μ (deriv u) :=
    funext (deriv_translateProfile μ u)
  constructor
  · intro h xStar hxStar
    have hx : xStar - μ ∈ Ioo a b := ⟨by linarith [hxStar.1], by linarith [hxStar.2]⟩
    rw [hderiv_eq, translateProfile_apply, translateProfile_apply,
      hF xStar (xStar - μ) (u (xStar - μ)) (deriv u (xStar - μ))]
    exact hasDerivAt_translateProfile_iff.mpr (h (xStar - μ) hx)
  · intro hStar x hx
    have hxStar : x + μ ∈ Ioo (a + μ) (b + μ) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hd := hStar (x + μ) hxStar
    rw [hderiv_eq, translateProfile_apply, translateProfile_apply, add_sub_cancel_right,
      hF (x + μ) x (u x) (deriv u x)] at hd
    have hp := hasDerivAt_translateProfile_iff.mp hd
    rwa [add_sub_cancel_right] at hp

/-- **Necessity**: if $F$ is $C^1$ on $\mathbb{R} \times \mathbb{R} \times \mathbb{R}$ and
$u'' = F(x, u, u')$ is translation-invariant, then $F$ is autonomous. -/
theorem autonomous_of_isTranslationInvariantSecondOrderODE {F : ℝ → ℝ → ℝ → ℝ}
    (hF_smooth : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2))
    (hinv : IsTranslationInvariantSecondOrderODE F) :
    ∀ x₁ x₂ u₀ v₀, F x₁ u₀ v₀ = F x₂ u₀ v₀ := by
  intro x₁ x₂ u₀ v₀
  let V : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p ↦ (1, p.2.2, F p.1 p.2.1 p.2.2)
  have hV_smooth : ContDiff ℝ 1 V :=
    contDiff_const.prodMk ((contDiff_snd.comp contDiff_snd).prodMk hF_smooth)
  obtain ⟨α, hα_init, ε, hε, hα_d⟩ := (hV_smooth.contDiffAt
    (x := (x₁, u₀, v₀))).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ x₁
  have hα_fst : ∀ t ∈ Ioo (x₁ - ε) (x₁ + ε), (α t).1 = t := by
    intro t ht
    let g : ℝ → ℝ := fun s ↦ (α s).1 - s
    have hg_d : ∀ s ∈ Ioo (x₁ - ε) (x₁ + ε), HasDerivAt g 0 s := fun s hs ↦ by
      have h1 : HasDerivAt (fun r ↦ (α r).1) 1 s :=
        (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt s (hα_d s hs)
      exact (h1.sub (hasDerivAt_id s)).congr_deriv (sub_self 1)
    have hsub : Icc (min x₁ t) (max x₁ t) ⊆ Ioo (x₁ - ε) (x₁ + ε) := fun s hs ↦
      ⟨lt_of_lt_of_le (lt_min (by linarith) ht.1) hs.1,
        lt_of_le_of_lt hs.2 (max_lt (by linarith) ht.2)⟩
    have hg_cont : ContinuousOn g (Icc (min x₁ t) (max x₁ t)) :=
      fun s hs ↦ (hg_d s (hsub hs)).continuousAt.continuousWithinAt
    have hle₁ : g (min x₁ t) ≤ g (max x₁ t) :=
      le_of_deriv_nonneg_on_Icc min_le_max hg_cont
        (fun s hs ↦ hg_d s (hsub (Ioo_subset_Icc_self hs))) (fun _ _ ↦ le_rfl)
    have hle₂ : (fun s ↦ -g s) (min x₁ t) ≤ (fun s ↦ -g s) (max x₁ t) :=
      le_of_deriv_nonneg_on_Icc (f := fun s ↦ -g s) min_le_max hg_cont.neg
        (fun s hs ↦ (hg_d s (hsub (Ioo_subset_Icc_self hs))).neg.congr_deriv neg_zero)
        (fun _ _ ↦ le_rfl)
    have hgeq : g (min x₁ t) = g (max x₁ t) := by dsimp only at hle₂; linarith
    have hgx₁ : g x₁ = 0 := by dsimp [g]; rw [hα_init]; simp
    have hgt : g t = 0 := by
      rcases le_total x₁ t with hle | hge
      · rw [min_eq_left hle, max_eq_right hle, hgx₁] at hgeq; exact hgeq.symm
      · rw [min_eq_right hge, max_eq_left hge, hgx₁] at hgeq; exact hgeq
    dsimp [g] at hgt; linarith
  let u : ℝ → ℝ := fun t ↦ (α t).2.1
  let w : ℝ → ℝ := fun t ↦ (α t).2.2
  have hu_d_all : ∀ t ∈ Ioo (x₁ - ε) (x₁ + ε), HasDerivAt u (w t) t := fun t ht ↦
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
      ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t (hα_d t ht))
  have hw_d_all : ∀ t ∈ Ioo (x₁ - ε) (x₁ + ε), HasDerivAt w (F t (u t) (w t)) t := fun t ht ↦ by
    have h3 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
      ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t (hα_d t ht))
    exact h3.congr_deriv (by simp [V, u, w, hα_fst t ht])
  have hderiv_u_eq : ∀ t ∈ Ioo (x₁ - ε) (x₁ + ε), deriv u t = w t :=
    fun t ht ↦ (hu_d_all t ht).deriv
  let a : ℝ := x₁ - ε / 2
  let b : ℝ := x₁ + ε / 2
  have hab : a < b := by dsimp [a, b]; linarith
  have hIcc_sub : Icc a b ⊆ Ioo (x₁ - ε) (x₁ + ε) :=
    fun t ht ↦ ⟨by dsimp [a] at ht; linarith [ht.1], by dsimp [b] at ht; linarith [ht.2]⟩
  have hu_diff : DifferentiableOn ℝ u (Icc a b) :=
    fun t ht ↦ (hu_d_all t (hIcc_sub ht)).differentiableAt.differentiableWithinAt
  have hu_ode : ∀ t ∈ Ioo a b, HasDerivAt (deriv u) (F t (u t) (deriv u t)) t := fun t ht ↦ by
    have ht_big : t ∈ Ioo (x₁ - ε) (x₁ + ε) := hIcc_sub (Ioo_subset_Icc_self ht)
    rw [hderiv_u_eq t ht_big]
    exact (hw_d_all t ht_big).congr_of_eventuallyEq
      (eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht_big) fun s hs ↦ hderiv_u_eq s hs)
  have hd_orig : HasDerivAt (deriv u) (F x₁ (u x₁) (deriv u x₁)) x₁ :=
    hu_ode x₁ ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩
  have hd_shift := (hinv (x₂ - x₁) a b u hab hu_diff).mp hu_ode x₂
    ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩
  have hderiv_eq : deriv (translateProfile (x₂ - x₁) u) = translateProfile (x₂ - x₁) (deriv u) :=
    funext (deriv_translateProfile (x₂ - x₁) u)
  rw [hderiv_eq, translateProfile_apply, translateProfile_apply] at hd_shift
  have hd_pulled := hasDerivAt_translateProfile_iff.mp hd_shift
  rw [show x₂ - (x₂ - x₁) = x₁ by ring] at hd_pulled
  have heq_val : F x₁ (u x₁) (deriv u x₁) = F x₂ (u x₁) (deriv u x₁) := hd_orig.unique hd_pulled
  have hux₁ : u x₁ = u₀ := by dsimp [u]; rw [hα_init]
  have hdux₁ : deriv u x₁ = v₀ := by
    rw [hderiv_u_eq x₁ ⟨by linarith, by linarith⟩]; dsimp [w]; rw [hα_init]
  rwa [hux₁, hdux₁] at heq_val

/-- **Exact Characterization of Spatial Translation Invariance**: a $C^1$ second-order ODE
$u'' = F(x, u, u')$ is translation-invariant if and only if $F$ is autonomous. -/
theorem isTranslationInvariantSecondOrderODE_iff_autonomous {F : ℝ → ℝ → ℝ → ℝ}
    (hF_smooth : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2)) :
    IsTranslationInvariantSecondOrderODE F ↔ ∀ x₁ x₂ u v, F x₁ u v = F x₂ u v :=
  ⟨autonomous_of_isTranslationInvariantSecondOrderODE hF_smooth,
    isTranslationInvariantSecondOrderODE_of_autonomous⟩

/-- Explicit non-autonomous second-order right-hand side $F(x, u, v) = x$. -/
def nonAutonomousCoordODE (x _ _ : ℝ) : ℝ := x

/-- Defining equation for `nonAutonomousCoordODE`. -/
theorem nonAutonomousCoordODE_def (x u v : ℝ) : nonAutonomousCoordODE x u v = x := rfl

@[simp, grind =]
lemma nonAutonomousCoordODE_apply (x u v : ℝ) : nonAutonomousCoordODE x u v = x := rfl

/-- Concrete non-autonomous counterexample: $u(x) = x^3 / 6$ solves $u''(x) = x$ on $(0, 1)$,
whereas its translate $u^*(x^*) = u(x^* - 1)$ does not solve $(u^*)''(x^*) = x^*$ on $(1, 2)$. -/
theorem not_isTranslationInvariantSecondOrderODE_coord :
    (∀ x ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (deriv (fun y : ℝ ↦ y ^ 3 / 6))
        (nonAutonomousCoordODE x (x ^ 3 / 6) (deriv (fun y : ℝ ↦ y ^ 3 / 6) x)) x) ∧
    ¬ IsTranslationInvariantSecondOrderODE nonAutonomousCoordODE := by
  let u : ℝ → ℝ := fun y ↦ y ^ 3 / 6
  have hu' : ∀ y : ℝ, HasDerivAt u (y ^ 2 / 2) y :=
    fun y ↦ ((hasDerivAt_pow 3 y).div_const 6).congr_deriv (by ring)
  have hderiv_u : deriv u = fun y ↦ y ^ 2 / 2 := funext fun y ↦ (hu' y).deriv
  have hu'' : ∀ y : ℝ, HasDerivAt (deriv u) y y := fun y ↦ by
    rw [hderiv_u]; exact ((hasDerivAt_pow 2 y).div_const 2).congr_deriv (by ring)
  refine ⟨fun x _ ↦ by simpa [nonAutonomousCoordODE_apply] using hu'' x, fun hinv ↦ ?_⟩
  have hu_diff : DifferentiableOn ℝ u (Icc 0 1) :=
    fun y _ ↦ (hu' y).differentiableAt.differentiableWithinAt
  have hshift := (hinv 1 0 1 u zero_lt_one hu_diff).mp
    (fun x _ ↦ by simpa [nonAutonomousCoordODE_apply] using hu'' x)
    (3 / 2) ⟨by norm_num, by norm_num⟩
  rw [funext (deriv_translateProfile 1 u), nonAutonomousCoordODE_apply] at hshift
  have heq := (hu'' (3 / 2 - 1)).unique (hasDerivAt_translateProfile_iff.mp hshift)
  norm_num at heq

end Papers.arxiv_2003_05485
