module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sagar T. Sutar, Kishor D. Kucche, "Implicit
   Fractional Differential Equations in Banach Spaces via Picard and Weakly Picard Operator
   Theory", arXiv:2007.09139 (v1), https://arxiv.org/abs/2007.09139. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2007_09139.BieleckiSpace
public import PaperLib.Topology.FixedPoint.PicardOperator
public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import PaperLib.Analysis.FractionalCalculus.CaputoCauchy.Solution

/-!
# Existence, Uniqueness, and Data Dependence for Implicit Caputo FDEs

This module formalizes the integral-equation equivalence, existence and uniqueness via Picard
operator theory on the Mittag-Leffler–Bielecki Banach space, and continuous data dependence for
nonlinear implicit Caputo fractional differential equations in Banach spaces:
- the Riemann–Liouville-regularized Caputo derivative, its agreement with the classical Caputo
  derivative under $C^1$ and minimal regularity hypotheses, and the equivalence between the
  implicit Caputo initial value problem and the associated functional integral equation;
- the Picard integral operator $T$ on $C([0, T], E)$ and on `BieleckiSpace`, invariance of the
  closed ball $C(J, B_R)$ and the $\alpha$-Hölder ball $C_L^\alpha(J, B_R)$, contraction in the
  Bielecki norm, and global existence, uniqueness, and convergence of successive approximations;
- continuous data dependence on both the initial condition and the right-hand side in the
  Bielecki norm, together with initial-value, right-hand-side, and uniqueness corollaries and an
  explicit nonlinear witness on $\mathbb{R}$.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2007_09139

open MeasureTheory Set Filter
open scoped Topology

section RegularizedCaputoAndEquiv

/-- Helper: extending a continuous map on $[0, T]$ via `Set.projIcc` is continuous on $\mathbb{R}$.
-/
private lemma continuous_extendIcc {E : Type*} [NormedAddCommGroup E] {T : ℝ} (hT : 0 ≤ T)
    (u : C(Set.Icc (0 : ℝ) T, E)) :
    Continuous (fun s : ℝ ↦ u (Set.projIcc 0 T hT s)) :=
  u.continuous.comp continuous_projIcc

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Riemann–Liouville-regularized Caputo fractional derivative of order $\alpha$ with lower
terminal $0$:
${}^C D_{0^+}^\alpha x(t) = D_{0^+}^\alpha (x(\cdot) - x(0))(t)$. -/
noncomputable def regCaputoDeriv (α : ℝ) (x : ℝ → E) (t : ℝ) : E :=
  MeasureTheory.riemannLiouvilleDeriv α 0 (fun s ↦ x s - x 0) t

/-- Definitional unfolding of `regCaputoDeriv`. -/
lemma regCaputoDeriv_def (α : ℝ) (x : ℝ → E) (t : ℝ) :
    regCaputoDeriv α x t = MeasureTheory.riemannLiouvilleDeriv α 0 (fun s ↦ x s - x 0) t := by
  rfl

/-- On continuously differentiable functions on $[0, T]$, the regularized Caputo derivative agrees
with the classical Caputo derivative `MeasureTheory.caputoDeriv` on $(0, T)$. -/
theorem regCaputoDeriv_eq_caputoDeriv_of_contDiffOn [CompleteSpace E] {α T t : ℝ}
    (hα1 : α < 1) {x : ℝ → E} (hx : ContDiffOn ℝ 1 x (Set.Icc 0 T)) (ht : t ∈ Set.Ioo 0 T) :
    regCaputoDeriv α x t = MeasureTheory.caputoDeriv α 0 x t := by
  rw [regCaputoDeriv_def]
  have hy : ContDiffOn ℝ 1 (fun s ↦ x s - x 0) (Set.Icc 0 T) := hx.sub contDiffOn_const
  rw [MeasureTheory.riemannLiouvilleDeriv_eq_caputoDeriv_add hα1 hy ht, sub_self, smul_zero,
    add_zero, MeasureTheory.caputoDeriv_def, MeasureTheory.caputoDeriv_def]
  refine MeasureTheory.riemannLiouvilleIntegral_congr fun s _ ↦ ?_
  exact deriv_sub_const (x 0)

/-- Under minimal Caputo regularity on $[0, T]$, if the classical Caputo derivative agrees on
$(0, T)$ with a function $z$ continuous on $[0, T]$, then the regularized Caputo derivative also
equals $z$ (and hence `MeasureTheory.caputoDeriv`) on $(0, T)$. -/
theorem regCaputoDeriv_eq_caputoDeriv_of_minimal_reg [CompleteSpace E] {α T : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {x z : ℝ → E}
    (hx_cont : ContinuousOn x (Set.Icc 0 T))
    (hx_diff : ∀ s ∈ Set.Ioc 0 T, DifferentiableAt ℝ x s)
    (hx_rl : ∀ s ∈ Set.Ioc 0 T, RiemannLiouvilleIntegrable (1 - α) 0 (deriv x) s)
    (hz_cont : ContinuousOn z (Set.Icc 0 T))
    (hxz : ∀ s ∈ Set.Ioo 0 T, MeasureTheory.caputoDeriv α 0 x s = z s) :
    ∀ t ∈ Set.Ioo 0 T,
      regCaputoDeriv α x t = z t ∧ regCaputoDeriv α x t = MeasureTheory.caputoDeriv α 0 x t := by
  have hinv : ∀ s ∈ Set.Icc 0 T,
      MeasureTheory.riemannLiouvilleIntegral α 0 z s = x s - x 0 := by
    intro s hs
    have hcongr :
        MeasureTheory.riemannLiouvilleIntegral α 0 z s =
          MeasureTheory.riemannLiouvilleIntegral α 0 (MeasureTheory.caputoDeriv α 0 x) s :=
      MeasureTheory.riemannLiouvilleIntegral_congr fun u hu ↦
        (hxz u ⟨hu.1, hu.2.trans_le hs.2⟩).symm
    rw [hcongr]
    exact PaperLib.MeasureTheory.riemannLiouvilleIntegral_caputoDeriv_of_continuousOn_Icc hα0 hα1
      hx_cont hx_diff hx_rl s hs
  intro t ht
  have hreg : regCaputoDeriv α x t = z t := by
    rw [regCaputoDeriv_def, MeasureTheory.riemannLiouvilleDeriv_def]
    have hev :
        MeasureTheory.riemannLiouvilleIntegral (1 - α) 0 (fun s ↦ x s - x 0) =ᶠ[𝓝 t]
          MeasureTheory.riemannLiouvilleIntegral (1 - α) 0
            (MeasureTheory.riemannLiouvilleIntegral α 0 z) := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
      exact MeasureTheory.riemannLiouvilleIntegral_congr fun s hs ↦
        (hinv s ⟨hs.1.le, hs.2.le.trans hu.2.le⟩).symm
    rw [hev.deriv_eq, ← MeasureTheory.riemannLiouvilleDeriv_def]
    exact MeasureTheory.riemannLiouvilleDeriv_riemannLiouvilleIntegral hα0 hα1 hz_cont ht
  exact ⟨hreg, hreg.trans (hxz t ht).symm⟩

/-- Solution predicate for the fractional functional integral equation
$z(t) = f(t, x_0 + (I_{0^+}^\alpha z)(t), z(t))$ on $[0, T]$. -/
def IsFunctionalIntegralSol {α T : ℝ} (hα : 0 < α) (hT : 0 ≤ T)
    (f : Set.Icc (0 : ℝ) T → E → E → E) (x₀ : E) (z : C(Set.Icc (0 : ℝ) T, E)) : Prop :=
  ∀ t : Set.Icc (0 : ℝ) T, z t = f t (x₀ + rlIntegralMap α T hα hT z t) (z t)

/-- Definitional unfolding of `IsFunctionalIntegralSol`. -/
lemma isFunctionalIntegralSol_def {α T : ℝ} (hα : 0 < α) (hT : 0 ≤ T)
    (f : Set.Icc (0 : ℝ) T → E → E → E) (x₀ : E) :
    IsFunctionalIntegralSol hα hT f x₀ =
      fun z ↦ ∀ t : Set.Icc (0 : ℝ) T, z t = f t (x₀ + rlIntegralMap α T hα hT z t) (z t) := by
  rfl

/-- Pointwise characterization of `IsFunctionalIntegralSol`. -/
@[simp]
theorem isFunctionalIntegralSol_iff {α T : ℝ} (hα : 0 < α) (hT : 0 ≤ T)
    (f : Set.Icc (0 : ℝ) T → E → E → E) (x₀ : E) (z : C(Set.Icc (0 : ℝ) T, E)) :
    IsFunctionalIntegralSol hα hT f x₀ z ↔
      ∀ t : Set.Icc (0 : ℝ) T, z t = f t (x₀ + rlIntegralMap α T hα hT z t) (z t) := by
  rfl

/-- Integral reconstruction map $z \mapsto x_0 + I_{0^+}^\alpha z$ on $C([0, T], E)$. -/
noncomputable def integralReconstruction {α T : ℝ} (hα : 0 < α) (hT : 0 ≤ T)
    (x₀ : E) (z : C(Set.Icc (0 : ℝ) T, E)) : C(Set.Icc (0 : ℝ) T, E) :=
  ContinuousMap.const _ x₀ + rlIntegralMap α T hα hT z

/-- Definitional unfolding of `integralReconstruction`. -/
lemma integralReconstruction_def {α T : ℝ} (hα : 0 < α) (hT : 0 ≤ T) (x₀ : E) :
    integralReconstruction hα hT x₀ =
      fun z ↦ ContinuousMap.const _ x₀ + rlIntegralMap α T hα hT z := by
  rfl

/-- Pointwise evaluation of `integralReconstruction`. -/
@[simp]
theorem integralReconstruction_apply {α T : ℝ} (hα : 0 < α) (hT : 0 ≤ T)
    (x₀ : E) (z : C(Set.Icc (0 : ℝ) T, E)) (t : Set.Icc (0 : ℝ) T) :
    integralReconstruction hα hT x₀ z t = x₀ + rlIntegralMap α T hα hT z t := by
  rfl

/-- At $t = 0$, the reconstructed solution recovers the initial value $x_0$. -/
theorem integralReconstruction_zero {α T : ℝ} (hα : 0 < α) (hT : 0 ≤ T)
    (x₀ : E) (z : C(Set.Icc (0 : ℝ) T, E)) :
    integralReconstruction hα hT x₀ z ⟨0, ⟨le_rfl, hT⟩⟩ = x₀ := by
  rw [integralReconstruction_apply, rlIntegralMap_zero_time, add_zero]

/-- Solution predicate for the implicit Caputo fractional initial value problem
${}^C D_{0^+}^\alpha x(t) = f(t, x(t), {}^C D_{0^+}^\alpha x(t))$, $x(0) = x_0$, formulated via
the regularized Caputo derivative with continuous derivative function $z \in C([0, T], E)$. -/
def IsImplicitFDESol (α : ℝ) {T : ℝ} (hT : 0 ≤ T)
    (f : Set.Icc (0 : ℝ) T → E → E → E) (x₀ : E) (x : C(Set.Icc (0 : ℝ) T, E)) : Prop :=
  x ⟨0, ⟨le_rfl, hT⟩⟩ = x₀ ∧
    DifferentiableOn ℝ
      (MeasureTheory.riemannLiouvilleIntegral (1 - α) 0
        (fun s ↦ x (Set.projIcc 0 T hT s) - x₀))
      (Set.Ioo 0 T) ∧
    ∃ z : C(Set.Icc (0 : ℝ) T, E),
      (∀ t : Set.Icc (0 : ℝ) T, (0 : ℝ) < t → (t : ℝ) < T →
        regCaputoDeriv α (fun s ↦ x (Set.projIcc 0 T hT s)) (t : ℝ) = z t) ∧
      ∀ t : Set.Icc (0 : ℝ) T, z t = f t (x t) (z t)

/-- Definitional unfolding of `IsImplicitFDESol`. -/
lemma isImplicitFDESol_def (α : ℝ) {T : ℝ} (hT : 0 ≤ T)
    (f : Set.Icc (0 : ℝ) T → E → E → E) (x₀ : E) :
    IsImplicitFDESol α hT f x₀ = fun x ↦
      x ⟨0, ⟨le_rfl, hT⟩⟩ = x₀ ∧
        DifferentiableOn ℝ
          (MeasureTheory.riemannLiouvilleIntegral (1 - α) 0
            (fun s ↦ x (Set.projIcc 0 T hT s) - x₀))
          (Set.Ioo 0 T) ∧
        ∃ z : C(Set.Icc (0 : ℝ) T, E),
          (∀ t : Set.Icc (0 : ℝ) T, (0 : ℝ) < t → (t : ℝ) < T →
            regCaputoDeriv α (fun s ↦ x (Set.projIcc 0 T hT s)) (t : ℝ) = z t) ∧
          ∀ t : Set.Icc (0 : ℝ) T, z t = f t (x t) (z t) := by
  rfl

/-- Characterization of `IsImplicitFDESol`. -/
@[simp]
theorem isImplicitFDESol_iff (α : ℝ) {T : ℝ} (hT : 0 ≤ T)
    (f : Set.Icc (0 : ℝ) T → E → E → E) (x₀ : E) (x : C(Set.Icc (0 : ℝ) T, E)) :
    IsImplicitFDESol α hT f x₀ x ↔
      x ⟨0, ⟨le_rfl, hT⟩⟩ = x₀ ∧
        DifferentiableOn ℝ
          (MeasureTheory.riemannLiouvilleIntegral (1 - α) 0
            (fun s ↦ x (Set.projIcc 0 T hT s) - x₀))
          (Set.Ioo 0 T) ∧
        ∃ z : C(Set.Icc (0 : ℝ) T, E),
          (∀ t : Set.Icc (0 : ℝ) T, (0 : ℝ) < t → (t : ℝ) < T →
            regCaputoDeriv α (fun s ↦ x (Set.projIcc 0 T hT s)) (t : ℝ) = z t) ∧
          ∀ t : Set.Icc (0 : ℝ) T, z t = f t (x t) (z t) := by
  rfl

/-- Helper: if $x(0) = x_0$, $I_{0^+}^{1-\alpha}(x - x_0)$ is differentiable on $(0, T)$, and
${}^C D_{0^+}^\alpha x = z$ on $(0, T)$, then $x = x_0 + I_{0^+}^\alpha z$ on $[0, T]$. -/
private lemma eq_integralReconstruction_of_regCaputoDeriv [CompleteSpace E] {α T : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 ≤ T) (x₀ : E) (x z : C(Set.Icc (0 : ℝ) T, E))
    (hx0 : x ⟨0, ⟨le_rfl, hT⟩⟩ = x₀)
    (hdiff : DifferentiableOn ℝ
      (MeasureTheory.riemannLiouvilleIntegral (1 - α) 0
        (fun s ↦ x (Set.projIcc 0 T hT s) - x₀))
      (Set.Ioo 0 T))
    (hreg : ∀ t : Set.Icc (0 : ℝ) T, (0 : ℝ) < t → (t : ℝ) < T →
      regCaputoDeriv α (fun s ↦ x (Set.projIcc 0 T hT s)) (t : ℝ) = z t) :
    x = integralReconstruction hα0 hT x₀ z := by
  rcases hT.eq_or_lt with rfl | hTpos
  · ext t
    have ht0 : t = ⟨0, ⟨le_rfl, le_rfl⟩⟩ := Subtype.ext (le_antisymm t.2.2 t.2.1)
    subst ht0
    rw [hx0, integralReconstruction_zero]
  · let xExt : ℝ → E := fun s ↦ x (Set.projIcc 0 T hT s)
    let zExt : ℝ → E := fun s ↦ z (Set.projIcc 0 T hT s)
    have hxExt_cont : Continuous xExt := continuous_extendIcc hT x
    have hzExt_cont : Continuous zExt := continuous_extendIcc hT z
    have hxExt0 : xExt 0 = x₀ := by
      dsimp only [xExt]
      rw [Set.projIcc_of_mem hT ⟨le_rfl, hT⟩, hx0]
    let F : ℝ → E :=
      MeasureTheory.riemannLiouvilleIntegral (1 - α) 0 (fun s ↦ xExt s - x₀)
    have hF_cont : ContinuousOn F (Set.Icc 0 T) :=
      MeasureTheory.continuousOn_riemannLiouvilleIntegral (sub_pos.mpr hα1) hT
        (hxExt_cont.sub continuous_const).continuousOn
    have hF_deriv : ∀ s ∈ Set.Ioo 0 T, HasDerivAt F (zExt s) s := by
      intro s hs
      have hda : DifferentiableAt ℝ F s := hdiff.differentiableAt (isOpen_Ioo.mem_nhds hs)
      have hds : deriv F s = zExt s := by
        have hfun : (fun u ↦ xExt u - x₀) = (fun u ↦ xExt u - xExt 0) := by
          rw [hxExt0]
        have hreg_s := hreg ⟨s, ⟨hs.1.le, hs.2.le⟩⟩ hs.1 hs.2
        rw [regCaputoDeriv_def, MeasureTheory.riemannLiouvilleDeriv_def] at hreg_s
        dsimp only [F, zExt]
        rw [hfun, hreg_s, Set.projIcc_of_mem hT ⟨hs.1.le, hs.2.le⟩]
      rw [← hds]
      exact hda.hasDerivAt
    have hF_eq : ∀ t ∈ Set.Icc 0 T,
        F t = MeasureTheory.riemannLiouvilleIntegral (1 - α) 0
          (MeasureTheory.riemannLiouvilleIntegral α 0 zExt) t := by
      intro t ht
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
        (hF_cont.mono (Icc_subset_Icc_right ht.2))
        (fun s hs ↦ hF_deriv s ⟨hs.1, hs.2.trans_le ht.2⟩)
        (hzExt_cont.intervalIntegrable 0 t)
      have hF0 : F 0 = 0 := MeasureTheory.riemannLiouvilleIntegral_same (1 - α) 0 _
      rw [hF0, sub_zero, intervalIntegral.integral_of_le ht.1,
        integral_Ioc_eq_integral_Ioo] at hftc
      rw [← hftc, ← MeasureTheory.riemannLiouvilleIntegral_one 0 zExt t]
      have hsemi := MeasureTheory.riemannLiouvilleIntegral_riemannLiouvilleIntegral
        (sub_pos.mpr hα1) hα0 hzExt_cont.continuousOn ht
      rw [sub_add_cancel] at hsemi
      exact hsemi.symm
    let w : ℝ → E := fun s ↦ (xExt s - x₀) - MeasureTheory.riemannLiouvilleIntegral α 0 zExt s
    have hw_cont : ContinuousOn w (Set.Icc 0 T) :=
      (hxExt_cont.sub continuous_const).continuousOn.sub
        (MeasureTheory.continuousOn_riemannLiouvilleIntegral hα0 hT hzExt_cont.continuousOn)
    have hIw_zero : ∀ t ∈ Set.Icc 0 T,
        MeasureTheory.riemannLiouvilleIntegral (1 - α) 0 w t = 0 := by
      intro t ht
      have h1 : RiemannLiouvilleIntegrable (1 - α) 0 (fun s ↦ xExt s - x₀) t :=
        (hxExt_cont.sub continuous_const).continuousOn.riemannLiouvilleIntegrable
          (sub_pos.mpr hα1)
      have h2 : RiemannLiouvilleIntegrable (1 - α) 0
          (MeasureTheory.riemannLiouvilleIntegral α 0 zExt) t :=
        ((MeasureTheory.continuousOn_riemannLiouvilleIntegral hα0 hT
          hzExt_cont.continuousOn).mono (Icc_subset_Icc_right ht.2)).riemannLiouvilleIntegrable
          (sub_pos.mpr hα1)
      change MeasureTheory.riemannLiouvilleIntegral (1 - α) 0
        ((fun s ↦ xExt s - x₀) - MeasureTheory.riemannLiouvilleIntegral α 0 zExt) t = 0
      rw [MeasureTheory.riemannLiouvilleIntegral_sub h1 h2]
      exact sub_eq_zero.mpr (hF_eq t ht)
    have hint_w_zero : ∀ t ∈ Set.Icc 0 T, ∫ s in (0 : ℝ)..t, w s = 0 := by
      intro t ht
      rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo,
        ← MeasureTheory.riemannLiouvilleIntegral_one 0 w t]
      have hsemi := MeasureTheory.riemannLiouvilleIntegral_riemannLiouvilleIntegral
        hα0 (sub_pos.mpr hα1) hw_cont ht
      rw [add_sub_cancel] at hsemi
      rw [← hsemi]
      have hcongr :
          MeasureTheory.riemannLiouvilleIntegral α 0
            (MeasureTheory.riemannLiouvilleIntegral (1 - α) 0 w) t =
          MeasureTheory.riemannLiouvilleIntegral α 0 (0 : ℝ → E) t :=
        MeasureTheory.riemannLiouvilleIntegral_congr fun s hs ↦
          hIw_zero s ⟨hs.1.le, hs.2.le.trans ht.2⟩
      rw [hcongr, MeasureTheory.riemannLiouvilleIntegral_zero]
    have hw_Ioo : ∀ t ∈ Set.Ioo 0 T, w t = 0 := by
      intro t ht
      have hw_at : ContinuousAt w t := hw_cont.continuousAt (Icc_mem_nhds ht.1 ht.2)
      have hderiv1 : HasDerivAt (fun u ↦ ∫ s in (0 : ℝ)..u, w s) (w t) t :=
        intervalIntegral.integral_hasDerivAt_right
          ((hw_cont.mono (Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc ht.1.le)
          (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo
            (hw_cont.mono Ioo_subset_Icc_self) t ht) hw_at
      have hev : (fun u ↦ ∫ s in (0 : ℝ)..u, w s) =ᶠ[𝓝 t] fun _ ↦ (0 : E) := by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
        exact hint_w_zero u ⟨hu.1.le, hu.2.le⟩
      have hderiv0 : HasDerivAt (fun u ↦ ∫ s in (0 : ℝ)..u, w s) 0 t :=
        (hasDerivAt_const t (0 : E)).congr_of_eventuallyEq hev
      exact hderiv1.unique hderiv0
    have hw_Icc : ∀ t ∈ Set.Icc 0 T, w t = 0 := by
      intro t ht
      have hmem : t ∈ closure (Set.Ioo 0 T) := by
        rw [closure_Ioo hTpos.ne]
        exact ht
      have : (𝓝[Set.Ioo 0 T] t).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hmem
      have ht1 : Tendsto w (𝓝[Set.Ioo 0 T] t) (𝓝 (w t)) :=
        (hw_cont t ht).mono_left (nhdsWithin_mono t Ioo_subset_Icc_self)
      have ht2 : Tendsto w (𝓝[Set.Ioo 0 T] t) (𝓝 (0 : E)) :=
        tendsto_const_nhds.congr' (by
          filter_upwards [self_mem_nhdsWithin] with s hs
          exact (hw_Ioo s hs).symm)
      exact tendsto_nhds_unique ht1 ht2
    ext t
    have hwt := hw_Icc (t : ℝ) t.2
    dsimp only [w, xExt, zExt] at hwt
    rw [Set.projIcc_of_mem hT t.2] at hwt
    rw [integralReconstruction_apply, rlIntegralMap_apply]
    exact eq_add_of_sub_eq' (sub_eq_zero.mp hwt)

/-- Equivalence between the implicit Caputo fractional initial value problem and the associated
functional integral equation on $C([0, T], E)$ for $0 < \alpha < 1$ and $T \ge 0$. -/
theorem ivp_iff_integralEq [CompleteSpace E] {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 ≤ T)
    (f : Set.Icc (0 : ℝ) T → E → E → E) (x₀ : E) (x : C(Set.Icc (0 : ℝ) T, E)) :
    IsImplicitFDESol α hT f x₀ x ↔
      ∃ z : C(Set.Icc (0 : ℝ) T, E),
        IsFunctionalIntegralSol hα0 hT f x₀ z ∧ x = integralReconstruction hα0 hT x₀ z := by
  constructor
  · intro hx
    rw [isImplicitFDESol_iff] at hx
    obtain ⟨hx0, hdiff, z, hreg, hfz⟩ := hx
    have hx_eq : x = integralReconstruction hα0 hT x₀ z :=
      eq_integralReconstruction_of_regCaputoDeriv hα0 hα1 hT x₀ x z hx0 hdiff hreg
    refine ⟨z, ?_, hx_eq⟩
    rw [isFunctionalIntegralSol_iff]
    intro t
    have h := hfz t
    rwa [hx_eq, integralReconstruction_apply] at h
  · rintro ⟨z, hz, rfl⟩
    rw [isImplicitFDESol_iff]
    let xExt : ℝ → E := fun s ↦ integralReconstruction hα0 hT x₀ z (Set.projIcc 0 T hT s)
    let zExt : ℝ → E := fun s ↦ z (Set.projIcc 0 T hT s)
    have hzExt_cont : Continuous zExt := continuous_extendIcc hT z
    have hF_eq : ∀ u ∈ Set.Ioo 0 T,
        MeasureTheory.riemannLiouvilleIntegral (1 - α) 0 (fun s ↦ xExt s - x₀) u =
          ∫ s in (0 : ℝ)..u, zExt s := by
      intro u hu
      have hcongr :
          MeasureTheory.riemannLiouvilleIntegral (1 - α) 0 (fun s ↦ xExt s - x₀) u =
            MeasureTheory.riemannLiouvilleIntegral (1 - α) 0
              (MeasureTheory.riemannLiouvilleIntegral α 0 zExt) u := by
        refine MeasureTheory.riemannLiouvilleIntegral_congr fun s hs ↦ ?_
        have hs_mem : s ∈ Set.Icc 0 T := ⟨hs.1.le, hs.2.le.trans hu.2.le⟩
        dsimp only [xExt]
        rw [Set.projIcc_of_mem hT hs_mem, integralReconstruction_apply, add_sub_cancel_left,
          rlIntegralMap_apply]
      rw [hcongr]
      have hsemi := MeasureTheory.riemannLiouvilleIntegral_riemannLiouvilleIntegral
        (sub_pos.mpr hα1) hα0 hzExt_cont.continuousOn ⟨hu.1.le, hu.2.le⟩
      rw [sub_add_cancel, MeasureTheory.riemannLiouvilleIntegral_one] at hsemi
      rw [hsemi, intervalIntegral.integral_of_le hu.1.le, integral_Ioc_eq_integral_Ioo]
    have hhasDeriv : ∀ t ∈ Set.Ioo 0 T,
        HasDerivAt
          (MeasureTheory.riemannLiouvilleIntegral (1 - α) 0 (fun s ↦ xExt s - x₀))
          (zExt t) t := by
      intro t ht
      have hbase : HasDerivAt (fun u ↦ ∫ s in (0 : ℝ)..u, zExt s) (zExt t) t :=
        intervalIntegral.integral_hasDerivAt_right (hzExt_cont.intervalIntegrable 0 t)
          (hzExt_cont.stronglyMeasurableAtFilter _ _) hzExt_cont.continuousAt
      have hev :
          MeasureTheory.riemannLiouvilleIntegral (1 - α) 0 (fun s ↦ xExt s - x₀) =ᶠ[𝓝 t]
            fun u ↦ ∫ s in (0 : ℝ)..u, zExt s := by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
        exact hF_eq u hu
      exact hbase.congr_of_eventuallyEq hev
    refine ⟨integralReconstruction_zero hα0 hT x₀ z, ?_, z, ?_, ?_⟩
    · intro t ht
      exact (hhasDeriv t ht).differentiableAt.differentiableWithinAt
    · intro t ht0 htT
      rw [regCaputoDeriv_def, MeasureTheory.riemannLiouvilleDeriv_def]
      have hx0 : xExt 0 = x₀ := by
        dsimp only [xExt]
        rw [Set.projIcc_of_mem hT ⟨le_rfl, hT⟩, integralReconstruction_zero]
      have hfun : (fun s ↦ xExt s - xExt 0) = (fun s ↦ xExt s - x₀) := by rw [hx0]
      change deriv (MeasureTheory.riemannLiouvilleIntegral (1 - α) 0
        (fun s ↦ xExt s - xExt 0)) (t : ℝ) = z t
      rw [hfun, (hhasDeriv (t : ℝ) ⟨ht0, htT⟩).deriv]
      dsimp only [zExt]
      rw [Set.projIcc_of_mem hT t.2]
    · intro t
      rw [integralReconstruction_apply]
      exact (isFunctionalIntegralSol_iff hα0 hT f x₀ z).mp hz t

/-- Direct forward implication from a classical Caputo solution under minimal regularity on
$(0, T]$ to the integral reconstruction and functional integral equation on $[0, T]$. -/
theorem integralEq_of_caputoDeriv_sol [CompleteSpace E] {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hT : 0 < T) {f : Set.Icc (0 : ℝ) T → E → E → E}
    (hf_cont : Continuous (fun p : Set.Icc (0 : ℝ) T × E × E ↦ f p.1 p.2.1 p.2.2))
    {x₀ : E} {x : ℝ → E} {z : C(Set.Icc (0 : ℝ) T, E)}
    (hx_cont : ContinuousOn x (Set.Icc 0 T)) (hx0 : x 0 = x₀)
    (hx_diff : ∀ s ∈ Set.Ioc 0 T, DifferentiableAt ℝ x s)
    (hx_rl : ∀ s ∈ Set.Ioc 0 T, RiemannLiouvilleIntegrable (1 - α) 0 (deriv x) s)
    (hxz : ∀ (t : ℝ) (ht : t ∈ Set.Ioc 0 T),
      MeasureTheory.caputoDeriv α 0 x t = z ⟨t, ⟨ht.1.le, ht.2⟩⟩)
    (hode : ∀ (t : ℝ) (ht : t ∈ Set.Ioc 0 T),
      MeasureTheory.caputoDeriv α 0 x t =
        f ⟨t, ⟨ht.1.le, ht.2⟩⟩ (x t) (MeasureTheory.caputoDeriv α 0 x t)) :
    (∀ t : Set.Icc (0 : ℝ) T, x (t : ℝ) = integralReconstruction hα0 hT.le x₀ z t) ∧
      IsFunctionalIntegralSol hα0 hT.le f x₀ z := by
  have hx_eq : ∀ t : Set.Icc (0 : ℝ) T, x (t : ℝ) = integralReconstruction hα0 hT.le x₀ z t := by
    intro t
    have hinv := PaperLib.MeasureTheory.riemannLiouvilleIntegral_caputoDeriv_of_continuousOn_Icc
      hα0 hα1 hx_cont hx_diff hx_rl (t : ℝ) t.2
    rw [hx0] at hinv
    have hrl : rlIntegralMap α T hα0 hT.le z t =
        MeasureTheory.riemannLiouvilleIntegral α 0 (MeasureTheory.caputoDeriv α 0 x) (t : ℝ) := by
      refine rlIntegralMap_apply_eq_of_eqOn hα0 hT.le fun s hs ↦ ?_
      exact hxz s ⟨hs.1, hs.2.le.trans t.2.2⟩
    rw [integralReconstruction_apply, hrl, hinv, add_sub_cancel]
  refine ⟨hx_eq, ?_⟩
  rw [isFunctionalIntegralSol_iff]
  let rhs : C(Set.Icc (0 : ℝ) T, E) :=
    ⟨fun t ↦ f t (x₀ + rlIntegralMap α T hα0 hT.le z t) (z t),
      hf_cont.comp (continuous_id.prodMk
        ((continuous_const.add (rlIntegralMap α T hα0 hT.le z).continuous).prodMk z.continuous))⟩
  have hpos : ∀ t : Set.Icc (0 : ℝ) T, (0 : ℝ) < t → z t = rhs t := by
    intro t ht0
    have ht_ioc : (t : ℝ) ∈ Set.Ioc 0 T := ⟨ht0, t.2.2⟩
    have hz_eq : z t = MeasureTheory.caputoDeriv α 0 x (t : ℝ) := (hxz (t : ℝ) ht_ioc).symm
    have h1 := hode (t : ℝ) ht_ioc
    rw [hxz (t : ℝ) ht_ioc, hx_eq t, integralReconstruction_apply] at h1
    exact h1
  intro t
  rcases t.2.1.eq_or_lt with ht0 | ht0
  · have ht_zero : t = ⟨0, ⟨le_rfl, hT.le⟩⟩ := Subtype.ext ht0.symm
    subst ht_zero
    let S : Set (Set.Icc (0 : ℝ) T) := {s | (0 : ℝ) < s}
    have hmem : (⟨0, ⟨le_rfl, hT.le⟩⟩ : Set.Icc (0 : ℝ) T) ∈ closure S := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      let s₀ : ℝ := min (ε / 2) T
      have hs₀_pos : 0 < s₀ := lt_min (half_pos hε) hT
      have hs₀_le : s₀ ≤ T := min_le_right _ _
      refine ⟨⟨s₀, ⟨hs₀_pos.le, hs₀_le⟩⟩, hs₀_pos, ?_⟩
      change dist (0 : ℝ) s₀ < ε
      rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos hs₀_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hε)
    have : (𝓝[S] (⟨0, ⟨le_rfl, hT.le⟩⟩ : Set.Icc (0 : ℝ) T)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp hmem
    have ht1 : Tendsto z (𝓝[S] ⟨0, ⟨le_rfl, hT.le⟩⟩) (𝓝 (z ⟨0, ⟨le_rfl, hT.le⟩⟩)) :=
      z.continuous.continuousAt.continuousWithinAt
    have ht2 : Tendsto z (𝓝[S] ⟨0, ⟨le_rfl, hT.le⟩⟩) (𝓝 (rhs ⟨0, ⟨le_rfl, hT.le⟩⟩)) :=
      (rhs.continuous.continuousAt.continuousWithinAt).congr' (by
        filter_upwards [self_mem_nhdsWithin] with s hs
        exact (hpos s hs).symm)
    exact tendsto_nhds_unique ht1 ht2
  · exact hpos t ht0

end RegularizedCaputoAndEquiv

section PicardOperatorAndExistence

/-- Existence of a positive invariant radius $R > 0$ whenever the smallness condition
$M_2 T^\alpha / \Gamma(\alpha + 1) + M_3 < 1$ holds. -/
theorem exists_radius_of_cond34 {E : Type*} [NormedAddCommGroup E] {α T M₂ M₃ K : ℝ} (x₀ : E)
    (hcond : M₂ / Real.Gamma (α + 1) * T ^ α + M₃ < 1) :
    ∃ R : ℝ, 0 < R ∧
      (M₂ * ‖x₀‖ + K) / (1 - (M₂ / Real.Gamma (α + 1) * T ^ α + M₃)) ≤ R ∧
      (M₂ * ‖x₀‖ + K) + (M₂ / Real.Gamma (α + 1) * T ^ α + M₃) * R ≤ R := by
  let q : ℝ := M₂ / Real.Gamma (α + 1) * T ^ α + M₃
  have hq : 0 < 1 - q := sub_pos.mpr hcond
  refine ⟨max 1 ((M₂ * ‖x₀‖ + K) / (1 - q)), lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    le_max_right _ _, ?_⟩
  have hdiv : (M₂ * ‖x₀‖ + K) / (1 - q) ≤ max 1 ((M₂ * ‖x₀‖ + K) / (1 - q)) := le_max_right _ _
  have hmul : M₂ * ‖x₀‖ + K ≤ max 1 ((M₂ * ‖x₀‖ + K) / (1 - q)) * (1 - q) :=
    (div_le_iff₀ hq).mp hdiv
  dsimp only [q] at hmul ⊢
  linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Picard integral operator on $C([0, T], E)$ associated with the functional integral equation:
$(Tz)(t) = f(t, x_0 + (I_{0^+}^\alpha z)(t), z(t))$. -/
noncomputable def picardOperatorFun {α T : ℝ} (hα : 0 < α) (hT : 0 ≤ T)
    (f : Set.Icc (0 : ℝ) T → E → E → E)
    (hf_cont : Continuous (fun p : Set.Icc (0 : ℝ) T × E × E ↦ f p.1 p.2.1 p.2.2))
    (x₀ : E) (z : C(Set.Icc (0 : ℝ) T, E)) : C(Set.Icc (0 : ℝ) T, E) where
  toFun t := f t (x₀ + rlIntegralMap α T hα hT z t) (z t)
  continuous_toFun :=
    hf_cont.comp (continuous_id.prodMk
      ((continuous_const.add (rlIntegralMap α T hα hT z).continuous).prodMk z.continuous))

/-- Pointwise evaluation of `picardOperatorFun`. -/
@[simp]
theorem picardOperatorFun_apply {α T : ℝ} (hα : 0 < α) (hT : 0 ≤ T)
    (f : Set.Icc (0 : ℝ) T → E → E → E)
    (hf_cont : Continuous (fun p : Set.Icc (0 : ℝ) T × E × E ↦ f p.1 p.2.1 p.2.2))
    (x₀ : E) (z : C(Set.Icc (0 : ℝ) T, E)) (t : Set.Icc (0 : ℝ) T) :
    picardOperatorFun hα hT f hf_cont x₀ z t =
      f t (x₀ + rlIntegralMap α T hα hT z t) (z t) := by
  rfl

/-- Fixed points of `picardOperatorFun` are precisely the solutions of the functional integral
equation. -/
@[simp]
theorem isFixedPt_picardOperatorFun_iff {α T : ℝ} (hα : 0 < α) (hT : 0 ≤ T)
    (f : Set.Icc (0 : ℝ) T → E → E → E)
    (hf_cont : Continuous (fun p : Set.Icc (0 : ℝ) T × E × E ↦ f p.1 p.2.1 p.2.2))
    (x₀ : E) (z : C(Set.Icc (0 : ℝ) T, E)) :
    Function.IsFixedPt (picardOperatorFun hα hT f hf_cont x₀) z ↔
      IsFunctionalIntegralSol hα hT f x₀ z := by
  rw [Function.IsFixedPt, ContinuousMap.ext_iff, isFunctionalIntegralSol_iff]
  refine forall_congr' fun t ↦ ?_
  rw [picardOperatorFun_apply, eq_comm]

/-- Lift of `picardOperatorFun` to `BieleckiSpace α θ T hα hθ E`. -/
noncomputable def picardOperator {α θ T : ℝ} (hα : 0 < α) (hθ : 0 ≤ θ) (hT : 0 ≤ T)
    (f : Set.Icc (0 : ℝ) T → E → E → E)
    (hf_cont : Continuous (fun p : Set.Icc (0 : ℝ) T × E × E ↦ f p.1 p.2.1 p.2.2))
    (x₀ : E) : BieleckiSpace α θ T hα hθ E → BieleckiSpace α θ T hα hθ E :=
  fun z ↦ ⟨picardOperatorFun hα hT f hf_cont x₀ z.toFun⟩

/-- Definitional unfolding of `picardOperator`. -/
lemma picardOperator_def {α θ T : ℝ} (hα : 0 < α) (hθ : 0 ≤ θ) (hT : 0 ≤ T)
    (f : Set.Icc (0 : ℝ) T → E → E → E)
    (hf_cont : Continuous (fun p : Set.Icc (0 : ℝ) T × E × E ↦ f p.1 p.2.1 p.2.2))
    (x₀ : E) :
    picardOperator hα hθ hT f hf_cont x₀ =
      fun z ↦ ⟨picardOperatorFun hα hT f hf_cont x₀ z.toFun⟩ := by
  rfl

/-- Underlying continuous map of `picardOperator`. -/
@[simp]
theorem picardOperator_toFun {α θ T : ℝ} (hα : 0 < α) (hθ : 0 ≤ θ) (hT : 0 ≤ T)
    (f : Set.Icc (0 : ℝ) T → E → E → E)
    (hf_cont : Continuous (fun p : Set.Icc (0 : ℝ) T × E × E ↦ f p.1 p.2.1 p.2.2))
    (x₀ : E) (z : BieleckiSpace α θ T hα hθ E) :
    (picardOperator hα hθ hT f hf_cont x₀ z).toFun =
      picardOperatorFun hα hT f hf_cont x₀ z.toFun := by
  rfl

/-- Fixed points of `picardOperator` in `BieleckiSpace` correspond to functional integral
solutions. -/
@[simp]
theorem isFixedPt_picardOperator_iff {α θ T : ℝ} (hα : 0 < α) (hθ : 0 ≤ θ) (hT : 0 ≤ T)
    (f : Set.Icc (0 : ℝ) T → E → E → E)
    (hf_cont : Continuous (fun p : Set.Icc (0 : ℝ) T × E × E ↦ f p.1 p.2.1 p.2.2))
    (x₀ : E) (z : BieleckiSpace α θ T hα hθ E) :
    Function.IsFixedPt (picardOperator hα hθ hT f hf_cont x₀) z ↔
      IsFunctionalIntegralSol hα hT f x₀ z.toFun := by
  rw [Function.IsFixedPt, BieleckiSpace.ext_iff, picardOperator_toFun,
    ← Function.IsFixedPt, isFixedPt_picardOperatorFun_iff]

/-- Invariance of the closed ball $C(J, B_R)$ under `picardOperatorFun` when $f$ is Lipschitz in
its state and derivative arguments and $R$ satisfies the linear radius inequality. -/
theorem picardOperatorFun_mapsTo_closedBallSet {α T M₂ M₃ K R : ℝ} (hα : 0 < α) (hT : 0 ≤ T)
    (f : Set.Icc (0 : ℝ) T → E → E → E)
    (hf_cont : Continuous (fun p : Set.Icc (0 : ℝ) T × E × E ↦ f p.1 p.2.1 p.2.2))
    (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃)
    (hf_lip : ∀ (t : Set.Icc (0 : ℝ) T) (x₁ x₂ y₁ y₂ : E),
      ‖f t x₁ y₁ - f t x₂ y₂‖ ≤ M₂ * ‖x₁ - x₂‖ + M₃ * ‖y₁ - y₂‖)
    (hK : ∀ t : Set.Icc (0 : ℝ) T, ‖f t 0 0‖ ≤ K)
    (x₀ : E)
    (hR : (M₂ * ‖x₀‖ + K) + (M₂ / Real.Gamma (α + 1) * T ^ α + M₃) * R ≤ R) :
    Set.MapsTo (picardOperatorFun hα hT f hf_cont x₀)
      (closedBallSet T R E) (closedBallSet T R E) := by
  intro z hz
  rw [mem_closedBallSet_iff] at hz ⊢
  intro t
  have hR_nn : 0 ≤ R := (norm_nonneg (z t)).trans (hz t)
  have hG : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hpow : (t : ℝ) ^ α ≤ T ^ α := Real.rpow_le_rpow t.2.1 t.2.2 hα.le
  have hrl : ‖rlIntegralMap α T hα hT z t‖ ≤ R * T ^ α / Real.Gamma (α + 1) := by
    refine (norm_rlIntegralMap_le hα hT hz t).trans ?_
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hR_nn) hG.le
  rw [picardOperatorFun_apply]
  have htri :
      ‖f t (x₀ + rlIntegralMap α T hα hT z t) (z t)‖ ≤
        ‖f t (x₀ + rlIntegralMap α T hα hT z t) (z t) - f t 0 0‖ + ‖f t 0 0‖ := by
    simpa only [sub_add_cancel] using
      norm_add_le (f t (x₀ + rlIntegralMap α T hα hT z t) (z t) - f t 0 0) (f t 0 0)
  have hlip := hf_lip t (x₀ + rlIntegralMap α T hα hT z t) 0 (z t) 0
  simp only [sub_zero] at hlip
  have hnorm_add : ‖x₀ + rlIntegralMap α T hα hT z t‖ ≤ ‖x₀‖ + ‖rlIntegralMap α T hα hT z t‖ :=
    norm_add_le _ _
  calc ‖f t (x₀ + rlIntegralMap α T hα hT z t) (z t)‖
      ≤ M₂ * ‖x₀ + rlIntegralMap α T hα hT z t‖ + M₃ * ‖z t‖ + ‖f t 0 0‖ :=
        htri.trans (add_le_add_left hlip _)
    _ ≤ M₂ * (‖x₀‖ + R * T ^ α / Real.Gamma (α + 1)) + M₃ * R + K := by
        refine add_le_add (add_le_add ?_ ?_) (hK t)
        · exact mul_le_mul_of_nonneg_left (hnorm_add.trans (add_le_add_right hrl _)) hM₂
        · exact mul_le_mul_of_nonneg_left (hz t) hM₃
    _ = (M₂ * ‖x₀‖ + K) + (M₂ / Real.Gamma (α + 1) * T ^ α + M₃) * R := by ring
    _ ≤ R := hR

/-- Invariance of the $\alpha$-Hölder ball $C_L^\alpha(J, B_R)$ under `picardOperatorFun` for
$0 < \alpha < 1$, under full Lipschitz continuity of $f$ in $(t, x, y)$. -/
theorem picardOperatorFun_mapsTo_holderBallSet {α T M₁ M₂ M₃ K R L : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 ≤ T)
    (f : Set.Icc (0 : ℝ) T → E → E → E)
    (hf_cont : Continuous (fun p : Set.Icc (0 : ℝ) T × E × E ↦ f p.1 p.2.1 p.2.2))
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hM₃0 : 0 ≤ M₃) (hM₃1 : M₃ < 1)
    (hf_lip : ∀ (t₁ t₂ : Set.Icc (0 : ℝ) T) (x₁ x₂ y₁ y₂ : E),
      ‖f t₁ x₁ y₁ - f t₂ x₂ y₂‖ ≤
        M₁ * |(t₁ : ℝ) - t₂| + M₂ * ‖x₁ - x₂‖ + M₃ * ‖y₁ - y₂‖)
    (hK : ∀ t : Set.Icc (0 : ℝ) T, ‖f t 0 0‖ ≤ K)
    (x₀ : E)
    (hR : (M₂ * ‖x₀‖ + K) + (M₂ / Real.Gamma (α + 1) * T ^ α + M₃) * R ≤ R)
    (hL : (M₁ * T ^ (1 - α) + 2 * M₂ * R / Real.Gamma (α + 1)) / (1 - M₃) ≤ L) :
    Set.MapsTo (picardOperatorFun hα0 hT f hf_cont x₀)
      (holderBallSet α T L R E) (holderBallSet α T L R E) := by
  have hf_xy : ∀ (t : Set.Icc (0 : ℝ) T) (x₁ x₂ y₁ y₂ : E),
      ‖f t x₁ y₁ - f t x₂ y₂‖ ≤ M₂ * ‖x₁ - x₂‖ + M₃ * ‖y₁ - y₂‖ := by
    intro t x₁ x₂ y₁ y₂
    simpa only [sub_self, abs_zero, mul_zero, zero_add] using hf_lip t t x₁ x₂ y₁ y₂
  intro z hz
  rw [mem_holderBallSet_iff] at hz ⊢
  obtain ⟨hz_R, hz_L⟩ := hz
  refine ⟨mem_closedBallSet_iff.mp
    (picardOperatorFun_mapsTo_closedBallSet hα0 hT f hf_cont hM₂ hM₃0 hf_xy hK x₀ hR
      (mem_closedBallSet_iff.mpr hz_R)), fun t₁ t₂ ↦ ?_⟩
  let d : ℝ := |(t₁ : ℝ) - t₂|
  have hd_nn : 0 ≤ d := abs_nonneg _
  have hd_le_T : d ≤ T := abs_le.mpr ⟨by linarith [t₁.2.1, t₂.2.2], by linarith [t₁.2.2, t₂.2.1]⟩
  have hd_rpow : d ≤ T ^ (1 - α) * d ^ α := by
    rcases hd_nn.eq_or_lt with hd0 | hdpos
    · rw [← hd0, Real.zero_rpow hα0.ne', mul_zero]
    · have h1 : d ^ (1 - α) ≤ T ^ (1 - α) := Real.rpow_le_rpow hd_nn hd_le_T (by linarith)
      calc d = d ^ ((1 - α) + α) := by rw [sub_add_cancel, Real.rpow_one]
        _ = d ^ (1 - α) * d ^ α := Real.rpow_add hdpos (1 - α) α
        _ ≤ T ^ (1 - α) * d ^ α :=
            mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hd_nn α)
  have hrl_sub :
      ‖rlIntegralMap α T hα0 hT z t₁ - rlIntegralMap α T hα0 hT z t₂‖ ≤
        (2 * R / Real.Gamma (α + 1)) * d ^ α :=
    norm_rlIntegralMap_sub_le hα0 hα1 hT hz_R t₂ t₁
  have hL_mul : M₁ * T ^ (1 - α) + 2 * M₂ * R / Real.Gamma (α + 1) + M₃ * L ≤ L := by
    have h1 := (div_le_iff₀ (sub_pos.mpr hM₃1)).mp hL
    linarith
  rw [picardOperatorFun_apply, picardOperatorFun_apply]
  have hlip := hf_lip t₁ t₂ (x₀ + rlIntegralMap α T hα0 hT z t₁)
    (x₀ + rlIntegralMap α T hα0 hT z t₂) (z t₁) (z t₂)
  rw [add_sub_add_left_eq_sub] at hlip
  calc ‖f t₁ (x₀ + rlIntegralMap α T hα0 hT z t₁) (z t₁) -
          f t₂ (x₀ + rlIntegralMap α T hα0 hT z t₂) (z t₂)‖
      ≤ M₁ * d + M₂ * ‖rlIntegralMap α T hα0 hT z t₁ - rlIntegralMap α T hα0 hT z t₂‖ +
          M₃ * ‖z t₁ - z t₂‖ := hlip
    _ ≤ M₁ * (T ^ (1 - α) * d ^ α) +
          M₂ * ((2 * R / Real.Gamma (α + 1)) * d ^ α) + M₃ * (L * d ^ α) := by
        refine add_le_add (add_le_add ?_ ?_) ?_
        · exact mul_le_mul_of_nonneg_left hd_rpow hM₁
        · exact mul_le_mul_of_nonneg_left hrl_sub hM₂
        · exact mul_le_mul_of_nonneg_left (hz_L t₁ t₂) hM₃0
    _ = (M₁ * T ^ (1 - α) + 2 * M₂ * R / Real.Gamma (α + 1) + M₃ * L) * d ^ α := by ring
    _ ≤ L * d ^ α := mul_le_mul_of_nonneg_right hL_mul (Real.rpow_nonneg hd_nn α)

/-- Contraction property of `picardOperator` in the Mittag-Leffler–Bielecki norm for any weight
parameter $\theta > 0$ satisfying $M_2 / \theta + M_3 < 1$. -/
theorem picardOperator_contractingWith {α θ T M₂ M₃ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hθ : 0 < θ) (hT : 0 ≤ T) (f : Set.Icc (0 : ℝ) T → E → E → E)
    (hf_cont : Continuous (fun p : Set.Icc (0 : ℝ) T × E × E ↦ f p.1 p.2.1 p.2.2))
    (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃)
    (hf_lip : ∀ (t : Set.Icc (0 : ℝ) T) (x₁ x₂ y₁ y₂ : E),
      ‖f t x₁ y₁ - f t x₂ y₂‖ ≤ M₂ * ‖x₁ - x₂‖ + M₃ * ‖y₁ - y₂‖)
    (hθ_cond : M₂ / θ + M₃ < 1) (x₀ : E) :
    ContractingWith ⟨M₂ / θ + M₃, by positivity⟩
      (picardOperator hα0 hθ.le hT f hf_cont x₀) := by
  refine ⟨hθ_cond, LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_⟩
  change dist (picardOperator hα0 hθ.le hT f hf_cont x₀ z₁)
      (picardOperator hα0 hθ.le hT f hf_cont x₀ z₂) ≤
    (M₂ / θ + M₃) * dist z₁ z₂
  rw [BieleckiSpace.dist_eq_bieleckiNorm, BieleckiSpace.dist_eq_bieleckiNorm,
    picardOperator_toFun, picardOperator_toFun]
  have hK_nn : 0 ≤ M₂ / θ + M₃ := by positivity
  rw [bieleckiNorm_le_iff hα0 hθ.le (mul_nonneg hK_nn (bieleckiNorm_nonneg _ _ _ _ _ _))]
  intro t
  have hw : 0 < mittagLefflerWeight α θ (t : ℝ) := mittagLefflerWeight_pos hα0 hθ.le t.2.1
  rw [div_le_iff₀ hw]
  change ‖picardOperatorFun hα0 hT f hf_cont x₀ z₁.toFun t -
      picardOperatorFun hα0 hT f hf_cont x₀ z₂.toFun t‖ ≤
    (M₂ / θ + M₃) * bieleckiNorm α θ T hα0 hθ.le (z₁.toFun - z₂.toFun) *
      mittagLefflerWeight α θ (t : ℝ)
  rw [picardOperatorFun_apply, picardOperatorFun_apply]
  have hlip := hf_lip t (x₀ + rlIntegralMap α T hα0 hT z₁.toFun t)
    (x₀ + rlIntegralMap α T hα0 hT z₂.toFun t) (z₁.toFun t) (z₂.toFun t)
  rw [add_sub_add_left_eq_sub, ← rlIntegralMap_sub] at hlip
  have hrl := norm_rlIntegralMap_le_bieleckiNorm hα0 hα1 hθ hT (z₁.toFun - z₂.toFun) t
  have hz := norm_apply_le_bieleckiNorm_mul hα0 hθ.le (z₁.toFun - z₂.toFun) t
  calc ‖f t (x₀ + rlIntegralMap α T hα0 hT z₁.toFun t) (z₁.toFun t) -
          f t (x₀ + rlIntegralMap α T hα0 hT z₂.toFun t) (z₂.toFun t)‖
      ≤ M₂ * ‖rlIntegralMap α T hα0 hT (z₁.toFun - z₂.toFun) t‖ +
          M₃ * ‖(z₁.toFun - z₂.toFun) t‖ := hlip
    _ ≤ M₂ * (bieleckiNorm α θ T hα0 hθ.le (z₁.toFun - z₂.toFun) *
          (mittagLefflerWeight α θ (t : ℝ) / θ)) +
        M₃ * (bieleckiNorm α θ T hα0 hθ.le (z₁.toFun - z₂.toFun) *
          mittagLefflerWeight α θ (t : ℝ)) :=
        add_le_add (mul_le_mul_of_nonneg_left hrl hM₂) (mul_le_mul_of_nonneg_left hz hM₃)
    _ = (M₂ / θ + M₃) * bieleckiNorm α θ T hα0 hθ.le (z₁.toFun - z₂.toFun) *
          mittagLefflerWeight α θ (t : ℝ) := by ring

/-- When $E$ is a Banach space, `picardOperator` is a Picard operator on `BieleckiSpace` whenever
$M_2 / \theta + M_3 < 1$. -/
theorem picardOperator_isPicardOperator [CompleteSpace E] {α θ T M₂ M₃ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hθ : 0 < θ) (hT : 0 ≤ T)
    (f : Set.Icc (0 : ℝ) T → E → E → E)
    (hf_cont : Continuous (fun p : Set.Icc (0 : ℝ) T × E × E ↦ f p.1 p.2.1 p.2.2))
    (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃)
    (hf_lip : ∀ (t : Set.Icc (0 : ℝ) T) (x₁ x₂ y₁ y₂ : E),
      ‖f t x₁ y₁ - f t x₂ y₂‖ ≤ M₂ * ‖x₁ - x₂‖ + M₃ * ‖y₁ - y₂‖)
    (hθ_cond : M₂ / θ + M₃ < 1) (x₀ : E) :
    Metric.IsPicardOperator (picardOperator hα0 hθ.le hT f hf_cont x₀) :=
  Metric.isPicardOperator_of_contractingWith
    (picardOperator_contractingWith hα0 hα1 hθ hT f hf_cont hM₂ hM₃ hf_lip hθ_cond x₀)

/-- Helper: given $M_2 \ge 0$ and $M_3 < 1$, there exists $\theta > 0$ with
$M_2 / \theta + M_3 < 1$. -/
private lemma exists_weight_param {M₂ M₃ : ℝ} (hM₂ : 0 ≤ M₂) (hM₃1 : M₃ < 1) :
    ∃ θ : ℝ, 0 < θ ∧ M₂ / θ + M₃ < 1 := by
  have h1 : 0 < 1 - M₃ := sub_pos.mpr hM₃1
  have h2 : 0 < M₂ + 1 := by linarith
  refine ⟨(M₂ + 1) / (1 - M₃), div_pos h2 h1, ?_⟩
  rw [div_div_eq_mul_div]
  have hlt : M₂ * (1 - M₃) < (M₂ + 1) * (1 - M₃) := by nlinarith
  have hdiv : M₂ * (1 - M₃) / (M₂ + 1) < 1 - M₃ := (div_lt_iff₀ h2).mpr (by linarith)
  linarith

/-- Convergence of Picard iterates (both in `BieleckiSpace` and uniformly in $C([0, T], E)$) to
any solution of the functional integral equation. -/
theorem tendsto_picardOperator_iterate [CompleteSpace E] {α θ T M₂ M₃ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hθ : 0 < θ) (hT : 0 ≤ T)
    (f : Set.Icc (0 : ℝ) T → E → E → E)
    (hf_cont : Continuous (fun p : Set.Icc (0 : ℝ) T × E × E ↦ f p.1 p.2.1 p.2.2))
    (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃)
    (hf_lip : ∀ (t : Set.Icc (0 : ℝ) T) (x₁ x₂ y₁ y₂ : E),
      ‖f t x₁ y₁ - f t x₂ y₂‖ ≤ M₂ * ‖x₁ - x₂‖ + M₃ * ‖y₁ - y₂‖)
    (hθ_cond : M₂ / θ + M₃ < 1) (x₀ : E) {zStar : C(Set.Icc (0 : ℝ) T, E)}
    (hzStar : IsFunctionalIntegralSol hα0 hT f x₀ zStar)
    (z₀ : BieleckiSpace α θ T hα0 hθ.le E) :
    Tendsto (fun n ↦ (picardOperator hα0 hθ.le hT f hf_cont x₀)^[n] z₀) atTop (𝓝 ⟨zStar⟩) ∧
      Tendsto (fun n ↦ ((picardOperator hα0 hθ.le hT f hf_cont x₀)^[n] z₀).toFun)
        atTop (𝓝 zStar) := by
  have hpic := picardOperator_isPicardOperator hα0 hα1 hθ hT f hf_cont hM₂ hM₃ hf_lip hθ_cond x₀
  have hfix : Function.IsFixedPt (picardOperator hα0 hθ.le hT f hf_cont x₀) ⟨zStar⟩ :=
    (isFixedPt_picardOperator_iff hα0 hθ.le hT f hf_cont x₀ ⟨zStar⟩).mpr hzStar
  have heq : (⟨zStar⟩ : BieleckiSpace α θ T hα0 hθ.le E) = hpic.fixedPoint :=
    hpic.eq_fixedPoint_of_isFixedPt hfix
  have hconv : Tendsto (fun n ↦ (picardOperator hα0 hθ.le hT f hf_cont x₀)^[n] z₀)
      atTop (𝓝 ⟨zStar⟩) := by
    rw [heq]
    exact hpic.tendsto_iterate z₀
  refine ⟨hconv, ?_⟩
  have hcont := (BieleckiSpace.toContinuousMapEquiv (α := α) (θ := θ) (T := T)
    (hα := hα0) (hθ := hθ.le) (E := E)).continuous.tendsto ⟨zStar⟩
  rw [BieleckiSpace.toContinuousMapEquiv_apply] at hcont
  have heq_fn :
      (fun n ↦ ((picardOperator hα0 hθ.le hT f hf_cont x₀)^[n] z₀).toFun) =
        (BieleckiSpace.toContinuousMapEquiv (α := α) (θ := θ) (T := T)
          (hα := hα0) (hθ := hθ.le) (E := E)) ∘
          (fun n ↦ (picardOperator hα0 hθ.le hT f hf_cont x₀)^[n] z₀) :=
    funext fun n ↦ (BieleckiSpace.toContinuousMapEquiv_apply _).symm
  rw [heq_fn]
  exact hcont.comp hconv

/-- Global existence and uniqueness for the functional integral equation under continuity of $f$
and Lipschitz continuity in $(x, y)$ with $M_3 < 1$ (no time-Lipschitz bound or interval
smallness condition required). -/
theorem existsUnique_functionalIntegralSol [CompleteSpace E] {α T M₂ M₃ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 ≤ T)
    (f : Set.Icc (0 : ℝ) T → E → E → E)
    (hf_cont : Continuous (fun p : Set.Icc (0 : ℝ) T × E × E ↦ f p.1 p.2.1 p.2.2))
    (hM₂ : 0 ≤ M₂) (hM₃0 : 0 ≤ M₃) (hM₃1 : M₃ < 1)
    (hf_lip : ∀ (t : Set.Icc (0 : ℝ) T) (x₁ x₂ y₁ y₂ : E),
      ‖f t x₁ y₁ - f t x₂ y₂‖ ≤ M₂ * ‖x₁ - x₂‖ + M₃ * ‖y₁ - y₂‖)
    (x₀ : E) :
    ∃! z : C(Set.Icc (0 : ℝ) T, E), IsFunctionalIntegralSol hα0 hT f x₀ z := by
  obtain ⟨θ, hθ, hθ_cond⟩ := exists_weight_param hM₂ hM₃1
  have hpic := picardOperator_isPicardOperator hα0 hα1 hθ hT f hf_cont hM₂ hM₃0 hf_lip hθ_cond x₀
  refine ⟨hpic.fixedPoint.toFun,
    (isFixedPt_picardOperator_iff hα0 hθ.le hT f hf_cont x₀ hpic.fixedPoint).mp
      hpic.isFixedPt_fixedPoint, fun z hz ↦ ?_⟩
  have hfix : Function.IsFixedPt (picardOperator hα0 hθ.le hT f hf_cont x₀) ⟨z⟩ :=
    (isFixedPt_picardOperator_iff hα0 hθ.le hT f hf_cont x₀ ⟨z⟩).mpr hz
  exact congrArg BieleckiSpace.toFun (hpic.eq_fixedPoint_of_isFixedPt hfix)

/-- Global existence and uniqueness for the implicit Caputo fractional initial value problem under
continuity of $f$ and Lipschitz continuity in $(x, y)$ with $M_3 < 1$. -/
theorem existsUnique_implicitFDESol [CompleteSpace E] {α T M₂ M₃ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 ≤ T)
    (f : Set.Icc (0 : ℝ) T → E → E → E)
    (hf_cont : Continuous (fun p : Set.Icc (0 : ℝ) T × E × E ↦ f p.1 p.2.1 p.2.2))
    (hM₂ : 0 ≤ M₂) (hM₃0 : 0 ≤ M₃) (hM₃1 : M₃ < 1)
    (hf_lip : ∀ (t : Set.Icc (0 : ℝ) T) (x₁ x₂ y₁ y₂ : E),
      ‖f t x₁ y₁ - f t x₂ y₂‖ ≤ M₂ * ‖x₁ - x₂‖ + M₃ * ‖y₁ - y₂‖)
    (x₀ : E) :
    ∃! x : C(Set.Icc (0 : ℝ) T, E), IsImplicitFDESol α hT f x₀ x := by
  obtain ⟨zStar, hzStar, hzUniq⟩ :=
    existsUnique_functionalIntegralSol hα0 hα1 hT f hf_cont hM₂ hM₃0 hM₃1 hf_lip x₀
  refine ⟨integralReconstruction hα0 hT x₀ zStar,
    (ivp_iff_integralEq hα0 hα1 hT f x₀ _).mpr ⟨zStar, hzStar, rfl⟩, fun x hx ↦ ?_⟩
  obtain ⟨z, hz, rfl⟩ := (ivp_iff_integralEq hα0 hα1 hT f x₀ x).mp hx
  rw [hzUniq z hz]

/-- Existence, uniqueness, $\alpha$-Hölder ball invariance, and convergence of successive
approximations for the implicit Caputo fractional initial value problem under full Lipschitz
continuity of $f$ in $(t, x, y)$ and the smallness condition
$M_2 T^\alpha / \Gamma(\alpha + 1) + M_3 < 1$. -/
theorem theorem_3_2_existence_uniqueness [CompleteSpace E] {α T M₁ M₂ M₃ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T)
    (f : Set.Icc (0 : ℝ) T → E → E → E)
    (hf_cont : Continuous (fun p : Set.Icc (0 : ℝ) T × E × E ↦ f p.1 p.2.1 p.2.2))
    (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (hM₃0 : 0 < M₃) (hM₃1 : M₃ < 1)
    (hf_lip : ∀ (t₁ t₂ : Set.Icc (0 : ℝ) T) (x₁ x₂ y₁ y₂ : E),
      ‖f t₁ x₁ y₁ - f t₂ x₂ y₂‖ ≤
        M₁ * |(t₁ : ℝ) - t₂| + M₂ * ‖x₁ - x₂‖ + M₃ * ‖y₁ - y₂‖)
    (hcond : M₂ / Real.Gamma (α + 1) * T ^ α + M₃ < 1) (x₀ : E) :
    ∃ R L : ℝ, 0 < R ∧ 0 < L ∧
      ∃ zStar : C(Set.Icc (0 : ℝ) T, E),
        zStar ∈ holderBallSet α T L R E ∧
        IsFunctionalIntegralSol hα0 hT.le f x₀ zStar ∧
        (∀ z : C(Set.Icc (0 : ℝ) T, E), IsFunctionalIntegralSol hα0 hT.le f x₀ z → z = zStar) ∧
        (∀ (θ : ℝ) (hθ : 0 < θ), M₂ / θ + M₃ < 1 →
          ∀ z₀ : C(Set.Icc (0 : ℝ) T, E), z₀ ∈ holderBallSet α T L R E →
            (∀ n : ℕ,
              ((picardOperator hα0 hθ.le hT.le f hf_cont x₀)^[n] ⟨z₀⟩).toFun ∈
                holderBallSet α T L R E) ∧
            Tendsto (fun n ↦ (picardOperator hα0 hθ.le hT.le f hf_cont x₀)^[n] ⟨z₀⟩)
              atTop (𝓝 ⟨zStar⟩) ∧
            Tendsto (fun n ↦ ((picardOperator hα0 hθ.le hT.le f hf_cont x₀)^[n] ⟨z₀⟩).toFun)
              atTop (𝓝 zStar)) ∧
        IsImplicitFDESol α hT.le f x₀ (integralReconstruction hα0 hT.le x₀ zStar) ∧
        ∀ x : C(Set.Icc (0 : ℝ) T, E),
          IsImplicitFDESol α hT.le f x₀ x → x = integralReconstruction hα0 hT.le x₀ zStar := by
  let f₀ : C(Set.Icc (0 : ℝ) T, E) :=
    ⟨fun t ↦ f t 0 0,
      hf_cont.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))⟩
  have hK : ∀ t : Set.Icc (0 : ℝ) T, ‖f t 0 0‖ ≤ ‖f₀‖ := fun t ↦ f₀.norm_coe_le_norm t
  obtain ⟨R, hR_pos, -, hR_ineq⟩ := exists_radius_of_cond34 (K := ‖f₀‖) x₀ hcond
  let L : ℝ := max 1 ((M₁ * T ^ (1 - α) + 2 * M₂ * R / Real.Gamma (α + 1)) / (1 - M₃))
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hL_ineq : (M₁ * T ^ (1 - α) + 2 * M₂ * R / Real.Gamma (α + 1)) / (1 - M₃) ≤ L :=
    le_max_right _ _
  have hmaps := picardOperatorFun_mapsTo_holderBallSet hα0 hα1 hT.le f hf_cont
    hM₁.le hM₂.le hM₃0.le hM₃1 hf_lip hK x₀ hR_ineq hL_ineq
  have hf_xy : ∀ (t : Set.Icc (0 : ℝ) T) (x₁ x₂ y₁ y₂ : E),
      ‖f t x₁ y₁ - f t x₂ y₂‖ ≤ M₂ * ‖x₁ - x₂‖ + M₃ * ‖y₁ - y₂‖ := by
    intro t x₁ x₂ y₁ y₂
    simpa only [sub_self, abs_zero, mul_zero, zero_add] using hf_lip t t x₁ x₂ y₁ y₂
  obtain ⟨zStar, hzStar, hzUniq⟩ :=
    existsUnique_functionalIntegralSol hα0 hα1 hT.le f hf_cont hM₂.le hM₃0.le hM₃1 hf_xy x₀
  have hiter_mem : ∀ (θ : ℝ) (hθ : 0 < θ) (z₀ : C(Set.Icc (0 : ℝ) T, E)),
      z₀ ∈ holderBallSet α T L R E →
      ∀ n : ℕ, ((picardOperator hα0 hθ.le hT.le f hf_cont x₀)^[n] ⟨z₀⟩).toFun ∈
        holderBallSet α T L R E := by
    intro θ hθ z₀ hz₀ n
    induction n with
    | zero => exact hz₀
    | succ n ih =>
      rw [Function.iterate_succ_apply', picardOperator_toFun]
      exact hmaps ih
  have hzStar_mem : zStar ∈ holderBallSet α T L R E := by
    obtain ⟨θ₀, hθ₀, hθ₀_cond⟩ := exists_weight_param hM₂.le hM₃1
    have hconv := (tendsto_picardOperator_iterate hα0 hα1 hθ₀ hT.le f hf_cont
      hM₂.le hM₃0.le hf_xy hθ₀_cond x₀ hzStar ⟨0⟩).1
    have hclosed := isClosed_holderBallSet_bielecki (E := E) α α θ₀ T L R hα0 hθ₀.le
    exact hclosed.mem_of_tendsto hconv
      (Eventually.of_forall fun n ↦
        hiter_mem θ₀ hθ₀ 0 (zero_mem_holderBallSet hL_pos.le hR_pos.le) n)
  refine ⟨R, L, hR_pos, hL_pos, zStar, hzStar_mem, hzStar, hzUniq, ?_, ?_, ?_⟩
  · intro θ hθ hθ_cond z₀ hz₀
    have hconv := tendsto_picardOperator_iterate hα0 hα1 hθ hT.le f hf_cont
      hM₂.le hM₃0.le hf_xy hθ_cond x₀ hzStar ⟨z₀⟩
    exact ⟨hiter_mem θ hθ z₀ hz₀, hconv.1, hconv.2⟩
  · exact (ivp_iff_integralEq hα0 hα1 hT.le f x₀ _).mpr ⟨zStar, hzStar, rfl⟩
  · intro x hx
    obtain ⟨z, hz, rfl⟩ := (ivp_iff_integralEq hα0 hα1 hT.le f x₀ x).mp hx
    rw [hzUniq z hz]

end PicardOperatorAndExistence

section DataDependence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For a nonnegative continuous real-valued function on $[0, T]$, its supremum norm equals the
supremum of its values. -/
theorem norm_eq_iSup_of_nonneg {T : ℝ} {η : C(Set.Icc (0 : ℝ) T, ℝ)}
    (hη : ∀ t, 0 ≤ η t) :
    ‖η‖ = ⨆ t : Set.Icc (0 : ℝ) T, η t := by
  rw [ContinuousMap.norm_eq_iSup_norm]
  refine iSup_congr fun t ↦ ?_
  exact Real.norm_of_nonneg (hη t)

/-- Continuous dependence of solutions of implicit Caputo fractional initial value problems on both
the initial value and the right-hand side in the Mittag-Leffler–Bielecki norm:
$\|x^* - y^*\|_B \le \|x_0 - y_0\| + K_\eta / (\theta (1 - (M_2 / \theta + M_3)))$. -/
theorem theorem_3_3_data_dependence {α θ T M₂ M₃ Kη : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hθ : 0 < θ) (hT : 0 ≤ T)
    (hM₂ : 0 ≤ M₂) (hθ_cond : M₂ / θ + M₃ < 1)
    {f g : Set.Icc (0 : ℝ) T → E → E → E}
    (hf_lip : ∀ (t : Set.Icc (0 : ℝ) T) (x₁ x₂ y₁ y₂ : E),
      ‖f t x₁ y₁ - f t x₂ y₂‖ ≤ M₂ * ‖x₁ - x₂‖ + M₃ * ‖y₁ - y₂‖)
    (hfg : ∀ (t : Set.Icc (0 : ℝ) T) (x y : E), ‖f t x y - g t x y‖ ≤ Kη)
    {x₀ y₀ : E} {z_x z_y : C(Set.Icc (0 : ℝ) T, E)}
    (hzx : IsFunctionalIntegralSol hα0 hT f x₀ z_x)
    (hzy : IsFunctionalIntegralSol hα0 hT g y₀ z_y) :
    bieleckiNorm α θ T hα0 hθ.le
      (integralReconstruction hα0 hT x₀ z_x - integralReconstruction hα0 hT y₀ z_y) ≤
      ‖x₀ - y₀‖ + Kη / (θ * (1 - (M₂ / θ + M₃))) := by
  let xStar := integralReconstruction hα0 hT x₀ z_x
  let yStar := integralReconstruction hα0 hT y₀ z_y
  let c : ℝ := bieleckiNorm α θ T hα0 hθ.le (xStar - yStar)
  have hc_nn : 0 ≤ c := bieleckiNorm_nonneg _ _ _ _ _ _
  have hKη_nn : 0 ≤ Kη :=
    (norm_nonneg _).trans (hfg ⟨0, ⟨le_rfl, hT⟩⟩ 0 0)
  have h1M₃ : 0 < 1 - M₃ := by
    have hdiv_nn : 0 ≤ M₂ / θ := div_nonneg hM₂ hθ.le
    linarith
  have hz_bound : bieleckiNorm α θ T hα0 hθ.le (z_x - z_y) ≤ (M₂ * c + Kη) / (1 - M₃) := by
    have hC_nn : 0 ≤ (M₂ * c + Kη) / (1 - M₃) := by positivity
    rw [bieleckiNorm_le_iff hα0 hθ.le hC_nn]
    intro t
    have hw_pos : 0 < mittagLefflerWeight α θ (t : ℝ) := mittagLefflerWeight_pos hα0 hθ.le t.2.1
    have hw_one : 1 ≤ mittagLefflerWeight α θ (t : ℝ) := one_le_mittagLefflerWeight hα0 hθ.le t.2.1
    rw [div_le_iff₀ hw_pos]
    have hpt : ‖z_x t - z_y t‖ ≤ M₂ * ‖xStar t - yStar t‖ + M₃ * ‖z_x t - z_y t‖ + Kη := by
      have hx_eq : z_x t = f t (xStar t) (z_x t) :=
        (isFunctionalIntegralSol_iff hα0 hT f x₀ z_x).mp hzx t
      have hy_eq : z_y t = g t (yStar t) (z_y t) :=
        (isFunctionalIntegralSol_iff hα0 hT g y₀ z_y).mp hzy t
      calc ‖z_x t - z_y t‖
          = ‖f t (xStar t) (z_x t) - g t (yStar t) (z_y t)‖ := by
            conv_lhs => rw [hx_eq, hy_eq]
        _ = ‖(f t (xStar t) (z_x t) - f t (yStar t) (z_y t)) +
              (f t (yStar t) (z_y t) - g t (yStar t) (z_y t))‖ := by rw [sub_add_sub_cancel]
        _ ≤ ‖f t (xStar t) (z_x t) - f t (yStar t) (z_y t)‖ +
              ‖f t (yStar t) (z_y t) - g t (yStar t) (z_y t)‖ := norm_add_le _ _
        _ ≤ M₂ * ‖xStar t - yStar t‖ + M₃ * ‖z_x t - z_y t‖ + Kη :=
            add_le_add (hf_lip t (xStar t) (yStar t) (z_x t) (z_y t))
              (hfg t (yStar t) (z_y t))
    have hxy_t : ‖xStar t - yStar t‖ ≤ c * mittagLefflerWeight α θ (t : ℝ) :=
      norm_apply_le_bieleckiNorm_mul hα0 hθ.le (xStar - yStar) t
    have hlin : (1 - M₃) * ‖(z_x - z_y) t‖ ≤ (M₂ * c + Kη) * mittagLefflerWeight α θ (t : ℝ) := by
      have h1 : (1 - M₃) * ‖z_x t - z_y t‖ ≤ M₂ * ‖xStar t - yStar t‖ + Kη := by linarith
      have h2 : M₂ * ‖xStar t - yStar t‖ ≤ M₂ * (c * mittagLefflerWeight α θ (t : ℝ)) :=
        mul_le_mul_of_nonneg_left hxy_t hM₂
      have h3 : Kη ≤ Kη * mittagLefflerWeight α θ (t : ℝ) := by nlinarith
      change (1 - M₃) * ‖z_x t - z_y t‖ ≤ _
      linarith
    have hdiv := (le_div_iff₀' h1M₃).mpr hlin
    rwa [mul_div_right_comm] at hdiv
  obtain ⟨t₀, ht₀⟩ := exists_eq_bieleckiNorm hα0 hθ.le hT (xStar - yStar)
  let w₀ : ℝ := mittagLefflerWeight α θ (t₀ : ℝ)
  have hw₀_one : 1 ≤ w₀ := one_le_mittagLefflerWeight hα0 hθ.le t₀.2.1
  have hw₀_pos : 0 < w₀ := mittagLefflerWeight_pos hα0 hθ.le t₀.2.1
  have hcw₀ : c * w₀ = ‖(xStar - yStar) t₀‖ := by
    have h := (div_eq_iff hw₀_pos.ne').mp ht₀
    exact h.symm
  have hpt₀ : c * w₀ ≤ ‖x₀ - y₀‖ + ((M₂ * c + Kη) / (1 - M₃)) * ((w₀ - 1) / θ) := by
    rw [hcw₀]
    have hdiff : (xStar - yStar) t₀ =
        (x₀ - y₀) + rlIntegralMap α T hα0 hT (z_x - z_y) t₀ := by
      change xStar t₀ - yStar t₀ = _
      dsimp only [xStar, yStar]
      rw [integralReconstruction_apply, integralReconstruction_apply, rlIntegralMap_sub]
      abel
    rw [hdiff]
    have hrl := norm_rlIntegralMap_le_bieleckiNorm_sub_one hα0 hα1 hθ hT (z_x - z_y) t₀
    have hw_nn : 0 ≤ (w₀ - 1) / θ := div_nonneg (sub_nonneg.mpr hw₀_one) hθ.le
    calc ‖(x₀ - y₀) + rlIntegralMap α T hα0 hT (z_x - z_y) t₀‖
        ≤ ‖x₀ - y₀‖ + ‖rlIntegralMap α T hα0 hT (z_x - z_y) t₀‖ := norm_add_le _ _
      _ ≤ ‖x₀ - y₀‖ + bieleckiNorm α θ T hα0 hθ.le (z_x - z_y) * ((w₀ - 1) / θ) :=
          add_le_add_right hrl _
      _ ≤ ‖x₀ - y₀‖ + ((M₂ * c + Kη) / (1 - M₃)) * ((w₀ - 1) / θ) :=
          add_le_add_right (mul_le_mul_of_nonneg_right hz_bound hw_nn) _
  let D : ℝ := θ * (1 - (M₂ / θ + M₃))
  have hD_pos : 0 < D := mul_pos hθ (sub_pos.mpr hθ_cond)
  have hD_eq : D = θ * (1 - M₃) - M₂ := by
    dsimp only [D]
    field_simp [hθ.ne']
    ring
  have hscale_pos : 0 < θ * (1 - M₃) := mul_pos hθ h1M₃
  have hP_pos : 0 < θ * (1 - M₃) + (w₀ - 1) * D := by
    have h1 : 0 ≤ (w₀ - 1) * D := mul_nonneg (sub_nonneg.mpr hw₀_one) hD_pos.le
    linarith
  have hmul := mul_le_mul_of_nonneg_right hpt₀ hscale_pos.le
  have hclear :
      ((M₂ * c + Kη) / (1 - M₃)) * ((w₀ - 1) / θ) * (θ * (1 - M₃)) =
        (M₂ * c + Kη) * (w₀ - 1) := by
    field_simp [hθ.ne', h1M₃.ne']
  have hlin₁ :
      c * (θ * (1 - M₃) + (w₀ - 1) * D) ≤ ‖x₀ - y₀‖ * (θ * (1 - M₃)) + Kη * (w₀ - 1) := by
    rw [add_mul, hclear] at hmul
    rw [hD_eq]
    linarith
  have hlin₂ :
      ‖x₀ - y₀‖ * (θ * (1 - M₃)) + Kη * (w₀ - 1) ≤
        (‖x₀ - y₀‖ + Kη / D) * (θ * (1 - M₃) + (w₀ - 1) * D) := by
    have hK_cancel : Kη / D * ((w₀ - 1) * D) = Kη * (w₀ - 1) := by
      field_simp [hD_pos.ne']
    have hterm1 : 0 ≤ ‖x₀ - y₀‖ * ((w₀ - 1) * D) :=
      mul_nonneg (norm_nonneg _) (mul_nonneg (sub_nonneg.mpr hw₀_one) hD_pos.le)
    have hterm2 : 0 ≤ Kη / D * (θ * (1 - M₃)) :=
      mul_nonneg (div_nonneg hKη_nn hD_pos.le) hscale_pos.le
    nlinarith
  exact le_of_mul_le_mul_right (hlin₁.trans hlin₂) hP_pos

/-- Data dependence inequality expressed in terms of a nonnegative continuous dominating function
$\eta \in C([0, T], \mathbb{R}_+)$ with $K_\eta = \sup_{t \in [0, T]} \eta(t) = \|\eta\|$. -/
theorem theorem_3_3_picard_dependence {α θ T M₂ M₃ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hθ : 0 < θ) (hT : 0 ≤ T)
    (hM₂ : 0 ≤ M₂) (hθ_cond : M₂ / θ + M₃ < 1)
    {f g : Set.Icc (0 : ℝ) T → E → E → E}
    (hf_lip : ∀ (t : Set.Icc (0 : ℝ) T) (x₁ x₂ y₁ y₂ : E),
      ‖f t x₁ y₁ - f t x₂ y₂‖ ≤ M₂ * ‖x₁ - x₂‖ + M₃ * ‖y₁ - y₂‖)
    {η : C(Set.Icc (0 : ℝ) T, ℝ)} (hη_nn : ∀ t, 0 ≤ η t)
    (hfg : ∀ (t : Set.Icc (0 : ℝ) T) (x y : E), ‖f t x y - g t x y‖ ≤ η t)
    {x₀ y₀ : E} {z_x z_y : C(Set.Icc (0 : ℝ) T, E)}
    (hzx : IsFunctionalIntegralSol hα0 hT f x₀ z_x)
    (hzy : IsFunctionalIntegralSol hα0 hT g y₀ z_y) :
    bieleckiNorm α θ T hα0 hθ.le
      (integralReconstruction hα0 hT x₀ z_x - integralReconstruction hα0 hT y₀ z_y) ≤
      ‖x₀ - y₀‖ + (⨆ t : Set.Icc (0 : ℝ) T, η t) / (θ * (1 - (M₂ / θ + M₃))) := by
  rw [← norm_eq_iSup_of_nonneg hη_nn]
  refine theorem_3_3_data_dependence hα0 hα1 hθ hT hM₂ hθ_cond hf_lip (fun t x y ↦ ?_) hzx hzy
  refine (hfg t x y).trans ?_
  rw [← Real.norm_of_nonneg (hη_nn t)]
  exact η.norm_coe_le_norm t

/-- Direct Picard-operator contraction proof of right-hand-side dependence for a shared initial
value $x_0$, applying `Metric.dist_fixedPoint_le_of_contractingWith` to the two Picard operators
on `BieleckiSpace`. -/
theorem theorem_3_3_rhs_dependence_via_picard {α θ T M₂ M₃ Kη : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hθ : 0 < θ) (hT : 0 ≤ T)
    (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃) (hθ_cond : M₂ / θ + M₃ < 1)
    {f g : Set.Icc (0 : ℝ) T → E → E → E}
    (hf_cont : Continuous (fun p : Set.Icc (0 : ℝ) T × E × E ↦ f p.1 p.2.1 p.2.2))
    (hg_cont : Continuous (fun p : Set.Icc (0 : ℝ) T × E × E ↦ g p.1 p.2.1 p.2.2))
    (hf_lip : ∀ (t : Set.Icc (0 : ℝ) T) (x₁ x₂ y₁ y₂ : E),
      ‖f t x₁ y₁ - f t x₂ y₂‖ ≤ M₂ * ‖x₁ - x₂‖ + M₃ * ‖y₁ - y₂‖)
    (hfg : ∀ (t : Set.Icc (0 : ℝ) T) (x y : E), ‖f t x y - g t x y‖ ≤ Kη)
    {x₀ : E} {z_x z_y : C(Set.Icc (0 : ℝ) T, E)}
    (hzx : IsFunctionalIntegralSol hα0 hT f x₀ z_x)
    (hzy : IsFunctionalIntegralSol hα0 hT g x₀ z_y) :
    bieleckiNorm α θ T hα0 hθ.le
      (integralReconstruction hα0 hT x₀ z_x - integralReconstruction hα0 hT x₀ z_y) ≤
      Kη / (θ * (1 - (M₂ / θ + M₃))) := by
  have hKη_nn : 0 ≤ Kη := (norm_nonneg _).trans (hfg ⟨0, ⟨le_rfl, hT⟩⟩ 0 0)
  have hcontr := picardOperator_contractingWith hα0 hα1 hθ hT f hf_cont hM₂ hM₃ hf_lip hθ_cond x₀
  have hfix_x : Function.IsFixedPt (picardOperator hα0 hθ.le hT f hf_cont x₀) ⟨z_x⟩ :=
    (isFixedPt_picardOperator_iff hα0 hθ.le hT f hf_cont x₀ ⟨z_x⟩).mpr hzx
  have hfix_y : Function.IsFixedPt (picardOperator hα0 hθ.le hT g hg_cont x₀) ⟨z_y⟩ :=
    (isFixedPt_picardOperator_iff hα0 hθ.le hT g hg_cont x₀ ⟨z_y⟩).mpr hzy
  have hdist_op : ∀ z : BieleckiSpace α θ T hα0 hθ.le E,
      dist (picardOperator hα0 hθ.le hT f hf_cont x₀ z)
        (picardOperator hα0 hθ.le hT g hg_cont x₀ z) ≤ Kη := by
    intro z
    rw [BieleckiSpace.dist_eq_bieleckiNorm, picardOperator_toFun, picardOperator_toFun,
      bieleckiNorm_le_iff hα0 hθ.le hKη_nn]
    intro t
    have hw_one : 1 ≤ mittagLefflerWeight α θ (t : ℝ) := one_le_mittagLefflerWeight hα0 hθ.le t.2.1
    calc ‖picardOperatorFun hα0 hT f hf_cont x₀ z.toFun t -
            picardOperatorFun hα0 hT g hg_cont x₀ z.toFun t‖ /
            mittagLefflerWeight α θ (t : ℝ)
        ≤ ‖f t (x₀ + rlIntegralMap α T hα0 hT z.toFun t) (z.toFun t) -
            g t (x₀ + rlIntegralMap α T hα0 hT z.toFun t) (z.toFun t)‖ / 1 :=
          div_le_div_of_nonneg_left (norm_nonneg _) zero_lt_one hw_one
      _ ≤ Kη := by
          rw [div_one]
          exact hfg t _ _
  have hz_dist : bieleckiNorm α θ T hα0 hθ.le (z_x - z_y) ≤ Kη / (1 - (M₂ / θ + M₃)) := by
    have h := Metric.dist_fixedPoint_le_of_contractingWith hcontr hfix_x hfix_y hdist_op
    rw [BieleckiSpace.dist_eq_bieleckiNorm] at h
    exact h
  have hden : 0 < 1 - (M₂ / θ + M₃) := sub_pos.mpr hθ_cond
  have hbound_nn : 0 ≤ Kη / (θ * (1 - (M₂ / θ + M₃))) :=
    div_nonneg hKη_nn (mul_nonneg hθ.le hden.le)
  rw [bieleckiNorm_le_iff hα0 hθ.le hbound_nn]
  intro t
  have hw_pos : 0 < mittagLefflerWeight α θ (t : ℝ) := mittagLefflerWeight_pos hα0 hθ.le t.2.1
  rw [div_le_iff₀ hw_pos]
  change ‖integralReconstruction hα0 hT x₀ z_x t - integralReconstruction hα0 hT x₀ z_y t‖ ≤ _
  rw [integralReconstruction_apply, integralReconstruction_apply, add_sub_add_left_eq_sub,
    ← rlIntegralMap_sub]
  calc ‖rlIntegralMap α T hα0 hT (z_x - z_y) t‖
      ≤ bieleckiNorm α θ T hα0 hθ.le (z_x - z_y) * (mittagLefflerWeight α θ (t : ℝ) / θ) :=
        norm_rlIntegralMap_le_bieleckiNorm hα0 hα1 hθ hT (z_x - z_y) t
    _ ≤ (Kη / (1 - (M₂ / θ + M₃))) * (mittagLefflerWeight α θ (t : ℝ) / θ) :=
        mul_le_mul_of_nonneg_right hz_dist (div_nonneg hw_pos.le hθ.le)
    _ = Kη / (θ * (1 - (M₂ / θ + M₃))) * mittagLefflerWeight α θ (t : ℝ) := by
        field_simp [hθ.ne', hden.ne']

/-- Specialization to dependence on the initial condition when $f = g$ ($K_\eta = 0$). -/
theorem theorem_3_3_initial_dependence {α θ T M₂ M₃ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hθ : 0 < θ) (hT : 0 ≤ T)
    (hM₂ : 0 ≤ M₂) (hθ_cond : M₂ / θ + M₃ < 1)
    {f : Set.Icc (0 : ℝ) T → E → E → E}
    (hf_lip : ∀ (t : Set.Icc (0 : ℝ) T) (x₁ x₂ y₁ y₂ : E),
      ‖f t x₁ y₁ - f t x₂ y₂‖ ≤ M₂ * ‖x₁ - x₂‖ + M₃ * ‖y₁ - y₂‖)
    {x₀ y₀ : E} {z_x z_y : C(Set.Icc (0 : ℝ) T, E)}
    (hzx : IsFunctionalIntegralSol hα0 hT f x₀ z_x)
    (hzy : IsFunctionalIntegralSol hα0 hT f y₀ z_y) :
    bieleckiNorm α θ T hα0 hθ.le
      (integralReconstruction hα0 hT x₀ z_x - integralReconstruction hα0 hT y₀ z_y) ≤
      ‖x₀ - y₀‖ := by
  have h := theorem_3_3_data_dependence (Kη := 0) hα0 hα1 hθ hT hM₂ hθ_cond hf_lip
    (fun t x y ↦ by simp) hzx hzy
  simpa only [zero_div, add_zero] using h

/-- Specialization to dependence on the right-hand side when $x_0 = y_0$. -/
theorem theorem_3_3_rhs_dependence {α θ T M₂ M₃ Kη : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hθ : 0 < θ) (hT : 0 ≤ T)
    (hM₂ : 0 ≤ M₂) (hθ_cond : M₂ / θ + M₃ < 1)
    {f g : Set.Icc (0 : ℝ) T → E → E → E}
    (hf_lip : ∀ (t : Set.Icc (0 : ℝ) T) (x₁ x₂ y₁ y₂ : E),
      ‖f t x₁ y₁ - f t x₂ y₂‖ ≤ M₂ * ‖x₁ - x₂‖ + M₃ * ‖y₁ - y₂‖)
    (hfg : ∀ (t : Set.Icc (0 : ℝ) T) (x y : E), ‖f t x y - g t x y‖ ≤ Kη)
    {x₀ : E} {z_x z_y : C(Set.Icc (0 : ℝ) T, E)}
    (hzx : IsFunctionalIntegralSol hα0 hT f x₀ z_x)
    (hzy : IsFunctionalIntegralSol hα0 hT g x₀ z_y) :
    bieleckiNorm α θ T hα0 hθ.le
      (integralReconstruction hα0 hT x₀ z_x - integralReconstruction hα0 hT x₀ z_y) ≤
      Kη / (θ * (1 - (M₂ / θ + M₃))) := by
  have h := theorem_3_3_data_dependence hα0 hα1 hθ hT hM₂ hθ_cond hf_lip hfg hzx hzy
  simpa only [sub_self, norm_zero, zero_add] using h

/-- Specialization to uniqueness of the reconstructed solution when $x_0 = y_0$ and $f = g$. -/
theorem theorem_3_3_uniqueness {α θ T M₂ M₃ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hθ : 0 < θ) (hT : 0 ≤ T)
    (hM₂ : 0 ≤ M₂) (hθ_cond : M₂ / θ + M₃ < 1)
    {f : Set.Icc (0 : ℝ) T → E → E → E}
    (hf_lip : ∀ (t : Set.Icc (0 : ℝ) T) (x₁ x₂ y₁ y₂ : E),
      ‖f t x₁ y₁ - f t x₂ y₂‖ ≤ M₂ * ‖x₁ - x₂‖ + M₃ * ‖y₁ - y₂‖)
    {x₀ : E} {z_x z_y : C(Set.Icc (0 : ℝ) T, E)}
    (hzx : IsFunctionalIntegralSol hα0 hT f x₀ z_x)
    (hzy : IsFunctionalIntegralSol hα0 hT f x₀ z_y) :
    integralReconstruction hα0 hT x₀ z_x = integralReconstruction hα0 hT x₀ z_y := by
  have hle := theorem_3_3_initial_dependence hα0 hα1 hθ hT hM₂ hθ_cond hf_lip hzx hzy
  rw [sub_self, norm_zero] at hle
  have hzero : bieleckiNorm α θ T hα0 hθ.le
      (integralReconstruction hα0 hT x₀ z_x - integralReconstruction hα0 hT x₀ z_y) = 0 :=
    le_antisymm hle (bieleckiNorm_nonneg _ _ _ _ _ _)
  exact sub_eq_zero.mp ((bieleckiNorm_eq_zero_iff _ _ _ _ _ _).mp hzero)

end DataDependence

section NonvacuityWitness

/-- Intended-domain joint non-vacuity witness on $\mathbb{R}$ with $\alpha = 1 / 2$, $T = 1 / 4$,
$f(t, x, y) = t / 4 + x / 4 + |y| / 4$, $g(t, x, y) = f(t, x, y) + 1 / 10$, $x_0 = 1$, $y_0 = 0$,
$M_1 = M_2 = M_3 = 1 / 4$, and $\theta = 2$: both nonlinear implicit Caputo initial value problems
satisfy every hypothesis of the existence, uniqueness, and data-dependence theorems simultaneously,
and their unique solutions satisfy the quantitative Bielecki-norm bound. -/
theorem theorem_3_2_and_3_3_nonvacuity_witness :
    let α : ℝ := 1 / 2
    let T : ℝ := 1 / 4
    let θ : ℝ := 2
    let f : Set.Icc (0 : ℝ) T → ℝ → ℝ → ℝ := fun t x y ↦ (t : ℝ) / 4 + x / 4 + |y| / 4
    let g : Set.Icc (0 : ℝ) T → ℝ → ℝ → ℝ := fun t x y ↦ (t : ℝ) / 4 + x / 4 + |y| / 4 + 1 / 10
    ∃ (hα0 : 0 < α) (hθ : 0 ≤ θ) (hT : 0 ≤ T)
      (xStar yStar : C(Set.Icc (0 : ℝ) T, ℝ)),
      IsImplicitFDESol α hT f 1 xStar ∧
      IsImplicitFDESol α hT g 0 yStar ∧
      bieleckiNorm α θ T hα0 hθ (xStar - yStar) ≤ 27 / 25 := by
  intro α T θ f g
  have hα0 : 0 < α := by norm_num [α]
  have hα1 : α < 1 := by norm_num [α]
  have hT : 0 < T := by norm_num [T]
  have hθ : 0 < θ := by norm_num [θ]
  have hf_cont : Continuous (fun p : Set.Icc (0 : ℝ) T × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) := by
    dsimp only [f]
    fun_prop
  have hg_cont : Continuous (fun p : Set.Icc (0 : ℝ) T × ℝ × ℝ ↦ g p.1 p.2.1 p.2.2) := by
    dsimp only [g]
    fun_prop
  have hf_lip : ∀ (t₁ t₂ : Set.Icc (0 : ℝ) T) (x₁ x₂ y₁ y₂ : ℝ),
      ‖f t₁ x₁ y₁ - f t₂ x₂ y₂‖ ≤
        (1 / 4 : ℝ) * |(t₁ : ℝ) - t₂| + (1 / 4 : ℝ) * ‖x₁ - x₂‖ + (1 / 4 : ℝ) * ‖y₁ - y₂‖ := by
    intro t₁ t₂ x₁ x₂ y₁ y₂
    dsimp only [f]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
    have hsplit :
        ((t₁ : ℝ) / 4 + x₁ / 4 + |y₁| / 4) - ((t₂ : ℝ) / 4 + x₂ / 4 + |y₂| / 4) =
          (1 / 4) * ((t₁ : ℝ) - t₂) + (1 / 4) * (x₁ - x₂) + (1 / 4) * (|y₁| - |y₂|) := by ring
    rw [hsplit]
    have hy : abs (|y₁| - |y₂|) ≤ |y₁ - y₂| := abs_abs_sub_abs_le_abs_sub y₁ y₂
    calc |(1 / 4 : ℝ) * ((t₁ : ℝ) - t₂) + (1 / 4 : ℝ) * (x₁ - x₂) + (1 / 4) * (|y₁| - |y₂|)|
        ≤ |(1 / 4 : ℝ) * ((t₁ : ℝ) - t₂) + (1 / 4 : ℝ) * (x₁ - x₂)| +
            |(1 / 4 : ℝ) * (|y₁| - |y₂|)| := abs_add_le _ _
      _ ≤ |(1 / 4 : ℝ) * ((t₁ : ℝ) - t₂)| + |(1 / 4 : ℝ) * (x₁ - x₂)| +
            |(1 / 4 : ℝ) * (|y₁| - |y₂|)| :=
          add_le_add_left (abs_add_le _ _) _
      _ = (1 / 4 : ℝ) * |(t₁ : ℝ) - t₂| + (1 / 4 : ℝ) * |x₁ - x₂| +
            (1 / 4 : ℝ) * abs (|y₁| - |y₂|) := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      _ ≤ (1 / 4 : ℝ) * |(t₁ : ℝ) - t₂| + (1 / 4 : ℝ) * |x₁ - x₂| + (1 / 4 : ℝ) * |y₁ - y₂| := by
          linarith
  have hg_lip : ∀ (t₁ t₂ : Set.Icc (0 : ℝ) T) (x₁ x₂ y₁ y₂ : ℝ),
      ‖g t₁ x₁ y₁ - g t₂ x₂ y₂‖ ≤
        (1 / 4 : ℝ) * |(t₁ : ℝ) - t₂| + (1 / 4 : ℝ) * ‖x₁ - x₂‖ + (1 / 4 : ℝ) * ‖y₁ - y₂‖ := by
    intro t₁ t₂ x₁ x₂ y₁ y₂
    have heq : g t₁ x₁ y₁ - g t₂ x₂ y₂ = f t₁ x₁ y₁ - f t₂ x₂ y₂ := by
      dsimp only [f, g]
      ring
    rw [heq]
    exact hf_lip t₁ t₂ x₁ x₂ y₁ y₂
  have hcond : (1 / 4 : ℝ) / Real.Gamma (α + 1) * T ^ α + 1 / 4 < 1 := by
    have hpow : T ^ α = 1 / 2 := by
      dsimp only [T, α]
      rw [← Real.sqrt_eq_rpow]
      have h4 : √4 = 2 := by
        rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]
        norm_num
      norm_num [h4]
    have hgam : (1 / 2 : ℝ) < Real.Gamma (α + 1) := by
      dsimp only [α]
      rw [Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0), Real.Gamma_one_half_eq]
      have hsqrt : (1 : ℝ) < Real.sqrt Real.pi := by
        rw [Real.lt_sqrt (by norm_num)]
        linarith [Real.pi_gt_three]
      linarith
    have hdiv : (1 / 4 : ℝ) / Real.Gamma (α + 1) < (1 / 4 : ℝ) / (1 / 2) :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) hgam
    rw [hpow]
    linarith
  have hM : (0 : ℝ) < 1 / 4 := by norm_num
  have hM31 : (1 / 4 : ℝ) < 1 := by norm_num
  obtain ⟨_, _, _, _, z_x, _, hz_x, _, _, hx_sol, _⟩ :=
    theorem_3_2_existence_uniqueness hα0 hα1 hT f hf_cont hM hM hM hM31 hf_lip hcond 1
  obtain ⟨_, _, _, _, z_y, _, hz_y, _, _, hy_sol, _⟩ :=
    theorem_3_2_existence_uniqueness hα0 hα1 hT g hg_cont hM hM hM hM31 hg_lip hcond 0
  have hθ_cond : (1 / 4 : ℝ) / θ + 1 / 4 < 1 := by norm_num [θ]
  have hf_xy : ∀ (t : Set.Icc (0 : ℝ) T) (x₁ x₂ y₁ y₂ : ℝ),
      ‖f t x₁ y₁ - f t x₂ y₂‖ ≤ (1 / 4 : ℝ) * ‖x₁ - x₂‖ + (1 / 4 : ℝ) * ‖y₁ - y₂‖ := by
    intro t x₁ x₂ y₁ y₂
    simpa only [sub_self, abs_zero, mul_zero, zero_add] using hf_lip t t x₁ x₂ y₁ y₂
  let η : C(Set.Icc (0 : ℝ) T, ℝ) := ContinuousMap.const _ (1 / 10)
  have hη_nn : ∀ t, 0 ≤ η t := fun _ ↦ by norm_num [η]
  have hfg : ∀ (t : Set.Icc (0 : ℝ) T) (x y : ℝ), ‖f t x y - g t x y‖ ≤ η t := by
    intro t x y
    dsimp only [f, g, η, ContinuousMap.const_apply]
    have hsub : ((t : ℝ) / 4 + x / 4 + |y| / 4) - ((t : ℝ) / 4 + x / 4 + |y| / 4 + 1 / 10) =
        -(1 / 10 : ℝ) := by ring
    rw [hsub, Real.norm_eq_abs, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10)]
  have hdep := theorem_3_3_picard_dependence hα0 hα1 hθ hT.le hM.le hθ_cond hf_xy hη_nn hfg
    hz_x hz_y
  have hiSup : (⨆ t : Set.Icc (0 : ℝ) T, η t) = 1 / 10 := by
    have : Nonempty (Set.Icc (0 : ℝ) T) := ⟨⟨0, ⟨le_rfl, hT.le⟩⟩⟩
    exact ciSup_const
  rw [hiSup] at hdep
  refine ⟨hα0, hθ.le, hT.le, integralReconstruction hα0 hT.le 1 z_x,
    integralReconstruction hα0 hT.le 0 z_y, hx_sol, hy_sol, ?_⟩
  refine hdep.trans_eq ?_
  norm_num [θ]

end NonvacuityWitness

end Papers.arxiv_2007_09139
