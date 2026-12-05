module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vartika Singh, Veeraruna Kavitha,
   "Asymmetric Information Acquisition Games", arXiv:2009.02053v1,
   https://arxiv.org/abs/2009.02053. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Viscosity.HamiltonJacobi
public import Papers.arxiv_2009_02053.StageValueRegularity

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# HJB PDE, Viscosity Solution Property of the Value Function, and Comparison Barriers

This module formalizes the Hamilton–Jacobi–Bellman (HJB) PDE and the viscosity solution
existence property of the single-stage value function (`arXiv:2009.02053v1`).

## Main declarations

- **HJB Hamiltonian and viscosity solution predicates**:
  `hjbHamiltonian`, `hjbHamiltonian_eq_mul_max`, `lipschitz_hjbHamiltonian_p`,
  `IsStageHJBSubsolution`, `IsStageHJBSupersolution`, and `IsStageHJBSolution`.
- **Existence and time-PDE identity**:
  `extStageValue_pde_eq` and `isStageHJBSolution_stageValueFun`.

## Source correspondence

- `CDC_Partial_2M_Locks.tex` Section 3 (Eq. (12), `CDC_Partial_2M_Locks.tex:383-386`, and
  Theorem 3, `CDC_Partial_2M_Locks.tex:387-395`) and `kav_appendix.tex`: backward terminal-value
  HJB PDE and viscosity solution verification.
-/

@[expose] public section

open MeasureTheory Filter Set TauCeti.PDE
open scoped Topology Interval NNReal ENNReal

namespace Papers.arxiv_2009_02053

/-! ### HJB Hamiltonian and Viscosity Solution Predicates -/

/-- HJB Hamiltonian
$$H(s, x, p) = \sup_{a \in [0, \beta]} a \big( (h(s) - \nu x)e^{-x} + p \big)$$
for the single-stage backward HJB equation. -/
noncomputable def hjbHamiltonian (h : ℝ → ℝ) (ν β s x p : ℝ) : ℝ :=
  sSup { r : ℝ | ∃ a ∈ Set.Icc 0 β, r = a * ((h s - ν * x) * Real.exp (-x) + p) }

/-- Definitional unfolding of `hjbHamiltonian`. -/
theorem hjbHamiltonian_def (h : ℝ → ℝ) (ν β s x p : ℝ) :
    hjbHamiltonian h ν β s x p =
      sSup { r : ℝ | ∃ a ∈ Set.Icc 0 β, r = a * ((h s - ν * x) * Real.exp (-x) + p) } :=
  rfl

theorem hjbHamiltonian_eq_mul_max (h : ℝ → ℝ) (ν : ℝ) {β : ℝ} (hβ : 0 ≤ β) (s x p : ℝ) :
    hjbHamiltonian h ν β s x p = β * max ((h s - ν * x) * Real.exp (-x) + p) 0 := by
  set ξ := (h s - ν * x) * Real.exp (-x) + p
  let S : Set ℝ := { r : ℝ | ∃ a ∈ Set.Icc 0 β, r = a * ξ }
  have hS_ne : S.Nonempty := ⟨0, 0, ⟨le_rfl, hβ⟩, (zero_mul ξ).symm⟩
  apply le_antisymm
  · refine csSup_le hS_ne ?_
    rintro r ⟨a, ha, rfl⟩
    rcases le_total 0 ξ with hξ | hξ
    · rw [max_eq_left hξ]
      exact mul_le_mul_of_nonneg_right ha.2 hξ
    · rw [max_eq_right hξ, mul_zero]
      exact mul_nonpos_of_nonneg_of_nonpos ha.1 hξ
  · rcases le_total 0 ξ with hξ | hξ
    · rw [max_eq_left hξ]
      exact le_csSup ⟨β * max ξ 0, by
        rintro r ⟨a, ha, rfl⟩
        rw [max_eq_left hξ]
        exact mul_le_mul_of_nonneg_right ha.2 hξ⟩ ⟨β, ⟨hβ, le_rfl⟩, rfl⟩
    · rw [max_eq_right hξ, mul_zero]
      exact le_csSup ⟨0, by rintro r ⟨a, ha, rfl⟩; exact mul_nonpos_of_nonneg_of_nonpos ha.1 hξ⟩
        ⟨0, ⟨le_rfl, hβ⟩, (zero_mul ξ).symm⟩

theorem lipschitz_hjbHamiltonian_p (h : ℝ → ℝ) (ν : ℝ) {β : ℝ} (hβ : 0 ≤ β)
    (s x p₁ p₂ : ℝ) :
    |hjbHamiltonian h ν β s x p₁ - hjbHamiltonian h ν β s x p₂| ≤ β * |p₁ - p₂| := by
  rw [hjbHamiltonian_eq_mul_max h ν hβ s x p₁, hjbHamiltonian_eq_mul_max h ν hβ s x p₂,
    ← mul_sub, abs_mul, abs_of_nonneg hβ]
  refine mul_le_mul_of_nonneg_left ?_ hβ
  set c := (h s - ν * x) * Real.exp (-x)
  simpa [c, add_sub_add_left_eq_sub] using abs_max_sub_max_le_abs (c + p₁) (c + p₂) 0

theorem extStageValue_pde_eq {h : ℝ → ℝ} {ν β T : ℝ} (hT : 0 ≤ T) (hβ : 0 ≤ β)
    (hh : ContinuousOn h (Set.Icc 0 T)) (hanti : AntitoneOn h (Set.Icc 0 T))
    {s : ℝ} (hs : s ∈ Set.Ico 0 T) (x : ℝ) :
    deriv (fun t ↦ extStageValue h ν β T hT t x) s +
      hjbHamiltonian h ν β s x (deriv (extStageValue h ν β T hT s) x) = 0 := by
  have hs0T : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.le⟩
  have hw_deriv : HasDerivAt (extReduced h ν β T hT) (extReducedDeriv h ν β T hT s) s :=
    hasDerivAt_extReduced hT hh hs.2
  have hs_deriv : HasDerivAt (fun t ↦ extStageValue h ν β T hT t x)
      (Real.exp (-x) * extReducedDeriv h ν β T hT s) s := by
    have hd := (hw_deriv.sub_const (ν * x)).const_mul (Real.exp (-x))
    simpa [extStageValue_def] using hd
  have hx_deriv : HasDerivAt (extStageValue h ν β T hT s)
      (-Real.exp (-x) * (extReduced h ν β T hT s - ν * x) - ν * Real.exp (-x)) x := by
    have h1 : HasDerivAt (fun y : ℝ ↦ extReduced h ν β T hT s - ν * y) (-ν) x := by
      have hd := ((hasDerivAt_id x).const_mul ν).const_sub (extReduced h ν β T hT s)
      exact hd.congr_deriv (by ring)
    have h2 : HasDerivAt (fun y : ℝ ↦ Real.exp (-y)) (-Real.exp (-x)) x := by
      have hd := (hasDerivAt_id x).neg.exp
      exact hd.congr_deriv (by simp only [Pi.neg_apply, id_eq]; ring)
    exact (h2.mul h1).congr_deriv (by ring)
  rw [hs_deriv.deriv, hx_deriv.deriv, hjbHamiltonian_eq_mul_max h ν hβ]
  by_cases hlt : s < optimalStageThreshold h ν T
  · have hθ_pos : 0 < optimalStageThreshold h ν T := hs.1.trans_lt hlt
    have hθ0 : ¬ (optimalStageThreshold h ν T ≤ 0) := not_le.mpr hθ_pos
    have hd_eq : extReducedDeriv h ν β T hT s =
        β * extReduced h ν β T hT s - (hExt h T hT s - ν) * β := by
      rw [extReducedDeriv_def, ite_eq_right hθ0, ite_eq_left hlt]
    rw [hd_eq, hExt_eq_of_mem hT hs0T, extReduced_eq_closedFormReducedValue hT hs0T]
    have hle_sub : closedFormReducedValue h ν β T s ≤ h s - ν :=
      closedFormReducedValue_le_sub hs.1 hβ hanti hlt
        (optimalStageThreshold_mem_Icc (h := h) (ν := ν) hT).2
    have hxi_eq : (h s - ν * x) * Real.exp (-x) +
        (-Real.exp (-x) * (closedFormReducedValue h ν β T s - ν * x) - ν * Real.exp (-x)) =
        Real.exp (-x) * (h s - ν - closedFormReducedValue h ν β T s) := by
      ring
    have hxi_nn : 0 ≤ Real.exp (-x) * (h s - ν - closedFormReducedValue h ν β T s) :=
      mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr hle_sub)
    rw [hxi_eq, max_eq_left hxi_nn]
    ring
  · have hθs : optimalStageThreshold h ν T ≤ s := not_lt.mp hlt
    have hθ_lt : optimalStageThreshold h ν T < T := hθs.trans_lt hs.2
    have hhs : h s ≤ ν := le_of_optimalStageThreshold_le hT hh hanti hθ_lt hs0T hθs
    have hw_eq : extReduced h ν β T hT s = 0 := by
      rw [extReduced_eq_closedFormReducedValue hT hs0T, closedFormReducedValue_of_le hθs]
    have hd_eq : extReducedDeriv h ν β T hT s = 0 := by
      rw [extReducedDeriv_def]
      by_cases hθ0 : optimalStageThreshold h ν T ≤ 0
      · rw [ite_eq_left hθ0]
      · rw [ite_eq_right hθ0, ite_eq_right hlt]
    rw [hw_eq, hd_eq, mul_zero, zero_add]
    have hxi_eq : (h s - ν * x) * Real.exp (-x) +
        (-Real.exp (-x) * (0 - ν * x) - ν * Real.exp (-x)) =
        (h s - ν) * Real.exp (-x) := by
      ring
    have hxi_np : (h s - ν) * Real.exp (-x) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hhs) (Real.exp_pos _).le
    rw [hxi_eq, max_eq_right hxi_np, mul_zero]

/-- Viscosity subsolution predicate for the backward HJB equation:
$u$ is continuous on $[0, T] \times \mathbb{R}$, satisfies $u(T, x) \le -\nu x e^{-x}$, and
for every $(s_0, x_0) \in (0, T) \times \mathbb{R}$ and $C^1$ test function $\varphi$ touching $u$
from above at $(s_0, x_0)$ relative to $(0, T) \times \mathbb{R}$,
$$0 \le \partial_s \varphi(s_0, x_0) + H(s_0, x_0, \partial_x \varphi(s_0, x_0)).$$ -/
def IsStageHJBSubsolution (h : ℝ → ℝ) (ν β T : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry u) (Set.Icc 0 T ×ˢ Set.univ) ∧
    (∀ x : ℝ, u T x ≤ terminalCost ν x) ∧
    ∀ s₀ x₀ (φ : ℝ → ℝ → ℝ),
      ContDiffAt ℝ 1 (Function.uncurry φ) (s₀, x₀) →
      TouchesEvoFromAboveOn (Set.Ioo 0 T) Set.univ u φ s₀ x₀ →
      0 ≤ deriv (fun s ↦ φ s x₀) s₀ + hjbHamiltonian h ν β s₀ x₀ (deriv (φ s₀) x₀)

/-- Definitional unfolding of `IsStageHJBSubsolution`. -/
theorem isStageHJBSubsolution_def (h : ℝ → ℝ) (ν β T : ℝ) (u : ℝ → ℝ → ℝ) :
    IsStageHJBSubsolution h ν β T u =
      (ContinuousOn (Function.uncurry u) (Set.Icc 0 T ×ˢ Set.univ) ∧
        (∀ x : ℝ, u T x ≤ terminalCost ν x) ∧
        ∀ s₀ x₀ (φ : ℝ → ℝ → ℝ),
          ContDiffAt ℝ 1 (Function.uncurry φ) (s₀, x₀) →
          TouchesEvoFromAboveOn (Set.Ioo 0 T) Set.univ u φ s₀ x₀ →
          0 ≤ deriv (fun s ↦ φ s x₀) s₀ + hjbHamiltonian h ν β s₀ x₀ (deriv (φ s₀) x₀)) :=
  rfl

/-- Viscosity supersolution predicate for the backward HJB equation:
$u$ is continuous on $[0, T] \times \mathbb{R}$, satisfies $-\nu x e^{-x} \le u(T, x)$, and
for every $(s_0, x_0) \in (0, T) \times \mathbb{R}$ and $C^1$ test function $\varphi$ touching $u$
from below at $(s_0, x_0)$ relative to $(0, T) \times \mathbb{R}$,
$$\partial_s \varphi(s_0, x_0) + H(s_0, x_0, \partial_x \varphi(s_0, x_0)) \le 0.$$ -/
def IsStageHJBSupersolution (h : ℝ → ℝ) (ν β T : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry u) (Set.Icc 0 T ×ˢ Set.univ) ∧
    (∀ x : ℝ, terminalCost ν x ≤ u T x) ∧
    ∀ s₀ x₀ (φ : ℝ → ℝ → ℝ),
      ContDiffAt ℝ 1 (Function.uncurry φ) (s₀, x₀) →
      TouchesEvoFromBelowOn (Set.Ioo 0 T) Set.univ u φ s₀ x₀ →
      deriv (fun s ↦ φ s x₀) s₀ + hjbHamiltonian h ν β s₀ x₀ (deriv (φ s₀) x₀) ≤ 0

/-- Definitional unfolding of `IsStageHJBSupersolution`. -/
theorem isStageHJBSupersolution_def (h : ℝ → ℝ) (ν β T : ℝ) (u : ℝ → ℝ → ℝ) :
    IsStageHJBSupersolution h ν β T u =
      (ContinuousOn (Function.uncurry u) (Set.Icc 0 T ×ˢ Set.univ) ∧
        (∀ x : ℝ, terminalCost ν x ≤ u T x) ∧
        ∀ s₀ x₀ (φ : ℝ → ℝ → ℝ),
          ContDiffAt ℝ 1 (Function.uncurry φ) (s₀, x₀) →
          TouchesEvoFromBelowOn (Set.Ioo 0 T) Set.univ u φ s₀ x₀ →
          deriv (fun s ↦ φ s x₀) s₀ + hjbHamiltonian h ν β s₀ x₀ (deriv (φ s₀) x₀) ≤ 0) :=
  rfl

/-- Viscosity solution predicate for the backward HJB equation. -/
def IsStageHJBSolution (h : ℝ → ℝ) (ν β T : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  IsStageHJBSubsolution h ν β T u ∧ IsStageHJBSupersolution h ν β T u

/-- Definitional unfolding of `IsStageHJBSolution`. -/
theorem isStageHJBSolution_def (h : ℝ → ℝ) (ν β T : ℝ) (u : ℝ → ℝ → ℝ) :
    IsStageHJBSolution h ν β T u =
      (IsStageHJBSubsolution h ν β T u ∧ IsStageHJBSupersolution h ν β T u) :=
  rfl

private lemma deriv_eq_of_touchesEvoFromAboveOn {u φ : ℝ → ℝ → ℝ} {T s₀ x₀ : ℝ}
    (hu : ContDiffAt ℝ 1 (Function.uncurry u) (s₀, x₀))
    (hφ : ContDiffAt ℝ 1 (Function.uncurry φ) (s₀, x₀))
    (ht : TouchesEvoFromAboveOn (Set.Ioo 0 T) Set.univ u φ s₀ x₀) :
    deriv (fun s ↦ φ s x₀) s₀ = deriv (fun s ↦ u s x₀) s₀ ∧
      deriv (φ s₀) x₀ = deriv (u s₀) x₀ := by
  have hopen : IsOpen (Set.Ioo (0 : ℝ) T ×ˢ (Set.univ : Set ℝ)) := isOpen_Ioo.prod isOpen_univ
  have hmin : IsLocalMin (fun q : ℝ × ℝ ↦ φ q.1 q.2 - u q.1 q.2) (s₀, x₀) := by
    rw [touchesEvoFromAboveOn_iff] at ht
    have hnhd : ∀ᶠ q in 𝓝 (s₀, x₀), q ∈ Set.Ioo (0 : ℝ) T ×ˢ (Set.univ : Set ℝ) :=
      hopen.mem_nhds ⟨ht.1, ht.2.1⟩
    rw [IsLocalMin, IsMinFilter, eventually_iff_exists_mem]
    have hnhd_w : ∀ᶠ q in 𝓝 (s₀, x₀), q ∈ Set.Ioo (0 : ℝ) T ×ˢ (Set.univ : Set ℝ) →
        u q.1 q.2 ≤ φ q.1 q.2 :=
      eventually_nhdsWithin_iff.mp ht.2.2.2
    obtain ⟨U, hU_mem, hU_sub⟩ := eventually_iff_exists_mem.mp (hnhd.and hnhd_w)
    refine ⟨U, hU_mem, fun q hq ↦ ?_⟩
    have h1 := (hU_sub q hq).2 (hU_sub q hq).1
    simp only [ht.2.2.1, sub_self]
    exact sub_nonneg.mpr h1
  have hs_min : IsLocalMin (fun s : ℝ ↦ φ s x₀ - u s x₀) s₀ :=
    (Continuous.prodMk_left x₀).continuousAt.tendsto.eventually hmin
  have hx_min : IsLocalMin (fun x : ℝ ↦ φ s₀ x - u s₀ x) x₀ :=
    (Continuous.prodMk_right s₀).continuousAt.tendsto.eventually hmin
  have hφs : DifferentiableAt ℝ (fun s ↦ φ s x₀) s₀ := by
    change DifferentiableAt ℝ ((Function.uncurry φ) ∘ fun s ↦ (s, x₀)) s₀
    exact (hφ.differentiableAt one_ne_zero).comp s₀
      (differentiableAt_id.prodMk (differentiableAt_const x₀))
  have hus : DifferentiableAt ℝ (fun s ↦ u s x₀) s₀ := by
    change DifferentiableAt ℝ ((Function.uncurry u) ∘ fun s ↦ (s, x₀)) s₀
    exact (hu.differentiableAt one_ne_zero).comp s₀
      (differentiableAt_id.prodMk (differentiableAt_const x₀))
  have hφx : DifferentiableAt ℝ (φ s₀) x₀ := by
    change DifferentiableAt ℝ ((Function.uncurry φ) ∘ fun x ↦ (s₀, x)) x₀
    exact (hφ.differentiableAt one_ne_zero).comp x₀
      ((differentiableAt_const s₀).prodMk differentiableAt_id)
  have hux : DifferentiableAt ℝ (u s₀) x₀ := by
    change DifferentiableAt ℝ ((Function.uncurry u) ∘ fun x ↦ (s₀, x)) x₀
    exact (hu.differentiableAt one_ne_zero).comp x₀
      ((differentiableAt_const s₀).prodMk differentiableAt_id)
  constructor
  · have hds := hs_min.deriv_eq_zero
    have hdiff := (hφs.hasDerivAt.sub hus.hasDerivAt).deriv
    exact sub_eq_zero.mp (hdiff.symm.trans hds)
  · have hdx := hx_min.deriv_eq_zero
    have hdiff := (hφx.hasDerivAt.sub hux.hasDerivAt).deriv
    exact sub_eq_zero.mp (hdiff.symm.trans hdx)

private lemma deriv_eq_of_touchesEvoFromBelowOn {u φ : ℝ → ℝ → ℝ} {T s₀ x₀ : ℝ}
    (hu : ContDiffAt ℝ 1 (Function.uncurry u) (s₀, x₀))
    (hφ : ContDiffAt ℝ 1 (Function.uncurry φ) (s₀, x₀))
    (ht : TouchesEvoFromBelowOn (Set.Ioo 0 T) Set.univ u φ s₀ x₀) :
    deriv (fun s ↦ φ s x₀) s₀ = deriv (fun s ↦ u s x₀) s₀ ∧
      deriv (φ s₀) x₀ = deriv (u s₀) x₀ := by
  have h_above : TouchesEvoFromAboveOn (Set.Ioo 0 T) Set.univ
      (fun s x ↦ -u s x) (fun s x ↦ -φ s x) s₀ x₀ :=
    touchesEvoFromBelowOn_iff_neg.mp ht
  have hu_neg : ContDiffAt ℝ 1 (Function.uncurry (fun s x ↦ -u s x)) (s₀, x₀) := hu.neg
  have hφ_neg : ContDiffAt ℝ 1 (Function.uncurry (fun s x ↦ -φ s x)) (s₀, x₀) := hφ.neg
  have h := deriv_eq_of_touchesEvoFromAboveOn hu_neg hφ_neg h_above
  refine ⟨?_, ?_⟩
  · have h1 : deriv (fun s ↦ -φ s x₀) s₀ = -deriv (fun s ↦ φ s x₀) s₀ := deriv.neg
    have h2 : deriv (fun s ↦ -u s x₀) s₀ = -deriv (fun s ↦ u s x₀) s₀ := deriv.neg
    linarith [h.1]
  · have h1 : deriv (fun x ↦ -φ s₀ x) x₀ = -deriv (φ s₀) x₀ := deriv.neg
    have h2 : deriv (fun x ↦ -u s₀ x) x₀ = -deriv (u s₀) x₀ := deriv.neg
    linarith [h.2]

/-- Viscosity solution existence: for any $T \ge 0$, $\beta \ge 0$, and continuous antitone $h$
on $[0, T]$, the single-stage value function $(s, x) \mapsto u(s, x)$ is a viscosity solution of
the backward HJB PDE on $(0, T) \times \mathbb{R}$ with terminal value
$u(T, x) = -\nu x e^{-x}$. -/
theorem isStageHJBSolution_stageValueFun {h : ℝ → ℝ} {ν β T : ℝ}
    (hT : 0 ≤ T) (hβ : 0 ≤ β)
    (hh : ContinuousOn h (Set.Icc 0 T)) (hanti : AntitoneOn h (Set.Icc 0 T)) :
    IsStageHJBSolution h ν β T (fun s x ↦ stageValueFun h ν β s T x) := by
  let u : ℝ → ℝ → ℝ := fun s x ↦ stageValueFun h ν β s T x
  let w : ℝ → ℝ → ℝ := extStageValue h ν β T hT
  have hu_eq : ∀ q ∈ Set.Icc (0 : ℝ) T ×ˢ (Set.univ : Set ℝ), u q.1 q.2 = w q.1 q.2 := by
    rintro ⟨s, x⟩ ⟨hs, _⟩
    dsimp only [u, w]
    rw [stageValueFun_eq_closedFormValue hs.1 hs.2 hβ hh hanti x,
      extStageValue_eq_closedFormValue hT hs x]
  have hcont : ContinuousOn (Function.uncurry u) (Set.Icc 0 T ×ˢ Set.univ) :=
    (continuous_extStageValue hT hh).continuousOn.congr hu_eq
  have hterm : ∀ x : ℝ, u T x = terminalCost ν x := by
    intro x
    dsimp only [u]
    rw [stageValueFun_eq_closedFormValue hT le_rfl hβ hh hanti x,
      ← extStageValue_eq_closedFormValue hT (right_mem_Icc.mpr hT) x,
      extStageValue_terminal hT x]
  have hsub : IsStageHJBSubsolution h ν β T u := by
    refine ⟨hcont, fun x ↦ (hterm x).le, fun s₀ x₀ φ hφ ht ↦ ?_⟩
    have hs₀ : s₀ ∈ Set.Ioo 0 T := (touchesEvoFromAboveOn_iff.mp ht).1
    have hw_cd : ContDiffAt ℝ 1 (Function.uncurry w) (s₀, x₀) :=
      contDiffAt_extStageValue hT hh hs₀.2 x₀
    have ht_w : TouchesEvoFromAboveOn (Set.Ioo 0 T) Set.univ w φ s₀ x₀ := by
      rw [touchesEvoFromAboveOn_iff] at ht ⊢
      refine ⟨ht.1, ht.2.1, ?_, ?_⟩
      · rw [← hu_eq (s₀, x₀) ⟨⟨hs₀.1.le, hs₀.2.le⟩, trivial⟩, ht.2.2.1]
      · filter_upwards [ht.2.2.2, self_mem_nhdsWithin] with q hq hmem
        rw [← hu_eq q ⟨⟨hmem.1.1.le, hmem.1.2.le⟩, trivial⟩]
        exact hq
    obtain ⟨hds, hdx⟩ := deriv_eq_of_touchesEvoFromAboveOn hw_cd hφ ht_w
    rw [hds, hdx, extStageValue_pde_eq hT hβ hh hanti ⟨hs₀.1.le, hs₀.2⟩ x₀]
  have hsup : IsStageHJBSupersolution h ν β T u := by
    refine ⟨hcont, fun x ↦ (hterm x).ge, fun s₀ x₀ φ hφ ht ↦ ?_⟩
    have hs₀ : s₀ ∈ Set.Ioo 0 T := (touchesEvoFromBelowOn_iff.mp ht).1
    have hw_cd : ContDiffAt ℝ 1 (Function.uncurry w) (s₀, x₀) :=
      contDiffAt_extStageValue hT hh hs₀.2 x₀
    have ht_w : TouchesEvoFromBelowOn (Set.Ioo 0 T) Set.univ w φ s₀ x₀ := by
      rw [touchesEvoFromBelowOn_iff] at ht ⊢
      refine ⟨ht.1, ht.2.1, ?_, ?_⟩
      · rw [← hu_eq (s₀, x₀) ⟨⟨hs₀.1.le, hs₀.2.le⟩, trivial⟩, ht.2.2.1]
      · filter_upwards [ht.2.2.2, self_mem_nhdsWithin] with q hq hmem
        rw [← hu_eq q ⟨⟨hmem.1.1.le, hmem.1.2.le⟩, trivial⟩]
        exact hq
    obtain ⟨hds, hdx⟩ := deriv_eq_of_touchesEvoFromBelowOn hw_cd hφ ht_w
    rw [hds, hdx, extStageValue_pde_eq hT hβ hh hanti ⟨hs₀.1.le, hs₀.2⟩ x₀]
  exact ⟨hsub, hsup⟩

/-! ### Comparison Barrier Helpers -/

theorem polyBarrier_hasDerivAt (ε M R₁ : ℝ) (k : ℕ) (y : ℝ) :
    HasDerivAt (fun z : ℝ ↦ 2 * ε * z + M * (z / R₁) ^ k)
      (2 * ε + M * (k : ℝ) * (y / R₁) ^ (k - 1) * (1 / R₁)) y := by
  have h1 : HasDerivAt (fun z : ℝ ↦ 2 * ε * z) (2 * ε) y := by
    simpa using (hasDerivAt_id y).const_mul (2 * ε)
  have h2 : HasDerivAt (fun z : ℝ ↦ M * (z / R₁) ^ k)
      (M * ((k : ℝ) * (y / R₁) ^ (k - 1) * (1 / R₁))) y := by
    have hd : HasDerivAt (fun z : ℝ ↦ z / R₁) (1 / R₁) y := (hasDerivAt_id y).div_const R₁
    exact (hd.pow k).const_mul M
  convert h1.add h2 using 1
  ring

theorem coneWeight_contDiffAt (β T x₀ : ℝ) (s x : ℝ) :
    ContDiffAt ℝ 1 (fun q : ℝ × ℝ ↦ Real.sqrt (1 + (q.2 - x₀) ^ 2) + (β + 1) * (T - q.1))
      (s, x) := by
  have hin : ContDiff ℝ ⊤ (fun q : ℝ × ℝ ↦ 1 + (q.2 - x₀) ^ 2) :=
    contDiff_const.add ((contDiff_snd.sub contDiff_const).pow 2)
  have h1 : ContDiffAt ℝ 1 (fun q : ℝ × ℝ ↦ Real.sqrt (1 + (q.2 - x₀) ^ 2)) (s, x) :=
    (hin.sqrt fun q ↦ by positivity).contDiffAt.of_le le_top
  have h2 : ContDiffAt ℝ 1 (fun q : ℝ × ℝ ↦ (β + 1) * (T - q.1)) (s, x) :=
    (contDiff_const.mul (contDiff_const.sub contDiff_fst)).contDiffAt.of_le le_top
  exact h1.add h2

theorem coneWeight_deriv_s (β T x₀ s x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 + (x - x₀) ^ 2) + (β + 1) * (T - t)) (-(β + 1)) s := by
  have h : HasDerivAt (fun t : ℝ ↦ (β + 1) * (T - t)) ((β + 1) * (-1)) s :=
    ((hasDerivAt_id s).const_sub T).const_mul (β + 1)
  convert (hasDerivAt_const s (Real.sqrt (1 + (x - x₀) ^ 2))).add h using 1
  ring

theorem coneWeight_deriv_x (β T x₀ s x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.sqrt (1 + (y - x₀) ^ 2) + (β + 1) * (T - s))
      ((x - x₀) / Real.sqrt (1 + (x - x₀) ^ 2)) x := by
  have hpos : 0 < 1 + (x - x₀) ^ 2 := by positivity
  have hin : HasDerivAt (fun y : ℝ ↦ 1 + (y - x₀) ^ 2) (2 * (x - x₀)) x := by
    have hsub : HasDerivAt (fun y : ℝ ↦ y - x₀) 1 x := (hasDerivAt_id x).sub_const x₀
    have hsq := (hsub.pow 2).const_add (1 : ℝ)
    exact hsq.congr_deriv (by ring)
  have hsq : HasDerivAt (fun y : ℝ ↦ Real.sqrt (1 + (y - x₀) ^ 2))
      ((2 * (x - x₀)) / (2 * Real.sqrt (1 + (x - x₀) ^ 2))) x :=
    hin.sqrt hpos.ne'
  have hdiv : (2 * (x - x₀)) / (2 * Real.sqrt (1 + (x - x₀) ^ 2)) =
      (x - x₀) / Real.sqrt (1 + (x - x₀) ^ 2) := by
    have hsq_ne : Real.sqrt (1 + (x - x₀) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    field_simp
  rw [hdiv] at hsq
  exact hsq.add_const _

theorem abs_div_sqrt_one_add_sq_le_one (y : ℝ) :
    |y / Real.sqrt (1 + y ^ 2)| ≤ 1 := by
  have hpos : 0 < Real.sqrt (1 + y ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [abs_div, abs_of_pos hpos, div_le_one hpos]
  calc |y| = Real.sqrt (y ^ 2) := (Real.sqrt_sq_eq_abs y).symm
    _ ≤ Real.sqrt (1 + y ^ 2) := Real.sqrt_le_sqrt (by linarith)

end Papers.arxiv_2009_02053

end
