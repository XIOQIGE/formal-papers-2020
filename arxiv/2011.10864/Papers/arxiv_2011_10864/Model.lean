module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip J. Morrison, Yoshifumi Kimura, "A
   Hamiltonian description of finite-time singularity in Euler's fluid equations",
   arXiv:2011.10864 (v2), https://arxiv.org/abs/2011.10864. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Manifold.PoissonManifold.ThreeDimBracket
public import PaperLib.Analysis.SpecialFunctions.ErfKummer
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The Moffatt–Kimura Vortex-Ring Singularity Model and Hamiltonian Invariant

Formalization of the viscous and inviscid Moffatt–Kimura (MK) ordinary differential equation
systems, phase space domain, auxiliary threshold quantities, and conserved Hamiltonian invariant
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2011_10864.c₁`, `Papers.arxiv_2011_10864.c₁_def`,
  `Papers.arxiv_2011_10864.c₂`, `Papers.arxiv_2011_10864.c₂_def`,
  `Papers.arxiv_2011_10864.gaussianBeta₁`, `Papers.arxiv_2011_10864.gaussianBeta₁_def`:
  system constants and parameter identities.
* `Papers.arxiv_2011_10864.mkRatio`, `Papers.arxiv_2011_10864.mkLambda`,
  `Papers.arxiv_2011_10864.mkCriticalX`, `Papers.arxiv_2011_10864.mkAdmissible`,
  `Papers.arxiv_2011_10864.mkPhaseOpen`: auxiliary variables, admissibility domain, and phase
  space open set `{(δ, s, κ) ∈ ℝ³ | 0 < δ ∧ 0 < s}`.
* `Papers.arxiv_2011_10864.IsViscousMKSolution`, `Papers.arxiv_2011_10864.IsMKSolution`,
  `Papers.arxiv_2011_10864.isViscousMKSolution_zero_iff`,
  `Papers.arxiv_2011_10864.IsMKSolution.hasDerivWithinAt_ratio`,
  `Papers.arxiv_2011_10864.mkVectorField`: viscous and inviscid MK ODE systems and the smooth
  inviscid vector field on `mkPhaseOpen`.
* `Papers.arxiv_2011_10864.mkHamiltonian`, `Papers.arxiv_2011_10864.mkHamiltonianSmooth`,
  `Papers.arxiv_2011_10864.IsMKSolution.hasDerivWithinAt_mkHamiltonian`,
  `Papers.arxiv_2011_10864.IsMKSolution.mkHamiltonian_eq_const`,
  `Papers.arxiv_2011_10864.opensGrad_mkHamiltonianSmooth`: the MK Hamiltonian invariant and its
  coordinate gradient on `mkPhaseOpen`.
-/

public section

noncomputable section

namespace Papers.arxiv_2011_10864

open Filter Manifold Set TopologicalSpace
open scoped ContDiff Manifold Topology

/-! ### MK system constants -/

section Constants

/-- First Moffatt–Kimura geometric constant `c₁(α) = cos α * sin α / (4 * π)`. -/
def c₁ (α : ℝ) : ℝ := Real.cos α * Real.sin α / (4 * Real.pi)

/-- Definitional formula for `c₁`. -/
theorem c₁_def (α : ℝ) : c₁ α = Real.cos α * Real.sin α / (4 * Real.pi) := by rw [c₁]

/-- Second Moffatt–Kimura geometric constant `c₂(α) = cos α / (4 * π)`. -/
def c₂ (α : ℝ) : ℝ := Real.cos α / (4 * Real.pi)

/-- Definitional formula for `c₂`. -/
theorem c₂_def (α : ℝ) : c₂ α = Real.cos α / (4 * Real.pi) := by rw [c₂]

/-- Core profile constant `β₁ = 0.4417` for a Gaussian vortex core. -/
def gaussianBeta₁ : ℝ := 0.4417

/-- Definitional value of `gaussianBeta₁`. -/
theorem gaussianBeta₁_def : gaussianBeta₁ = 0.4417 := by rw [gaussianBeta₁]

/-- For pitch angle `0 < α < π / 2`, `0 < c₁ α`. -/
theorem c₁_pos {α : ℝ} (hα : 0 < α ∧ α < Real.pi / 2) : 0 < c₁ α := by
  rw [c₁_def]
  have hcos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith, hα.2⟩
  have hsin : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα.1 (by linarith [Real.pi_pos])
  positivity

/-- For pitch angle `0 < α < π / 2`, `0 < c₂ α`. -/
theorem c₂_pos {α : ℝ} (hα : 0 < α ∧ α < Real.pi / 2) : 0 < c₂ α := by
  rw [c₂_def]
  have hcos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith, hα.2⟩
  positivity

/-- Quotient identity `2 * c₁ α / c₂ α = 2 * Real.sin α` whenever `Real.cos α ≠ 0`. -/
theorem two_mul_c₁_div_c₂ {α : ℝ} (hcos : Real.cos α ≠ 0) :
    2 * c₁ α / c₂ α = 2 * Real.sin α := by
  rw [c₁_def, c₂_def]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hcos, hpi]

/-- Quotient identity `c₂ α ^ 2 / (2 * c₁ α) = Real.cos α / Real.sin α / (8 * Real.pi)`
whenever `Real.cos α ≠ 0` and `Real.sin α ≠ 0`. -/
theorem c₂_sq_div_two_mul_c₁ {α : ℝ} (hcos : Real.cos α ≠ 0) (hsin : Real.sin α ≠ 0) :
    c₂ α ^ 2 / (2 * c₁ α) = Real.cos α / Real.sin α / (8 * Real.pi) := by
  rw [c₁_def, c₂_def]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hcos, hsin, hpi]
  ring

end Constants

/-! ### Auxiliary variables, admissibility, phase open set, and threshold -/

section Auxiliary

/-- Aspect ratio `x = s / δ`. -/
def mkRatio (δ s : ℝ) : ℝ := s / δ

/-- Definitional formula for `mkRatio`. -/
theorem mkRatio_def (δ s : ℝ) : mkRatio δ s = s / δ := by rfl

/-- Auxiliary logarithmic variable `Λ = ln(s / δ) + β₁`. -/
def mkLambda (β₁ δ s : ℝ) : ℝ := Real.log (s / δ) + β₁

/-- Definitional formula for `mkLambda`. -/
theorem mkLambda_def (β₁ δ s : ℝ) : mkLambda β₁ δ s = Real.log (s / δ) + β₁ := by rfl

/-- Critical aspect ratio `x* = exp(1 / 2 - β₁)` where `Λ = 1 / 2`. -/
def mkCriticalX (β₁ : ℝ) : ℝ := Real.exp (1 / 2 - β₁)

/-- Definitional formula for `mkCriticalX`. -/
theorem mkCriticalX_def (β₁ : ℝ) : mkCriticalX β₁ = Real.exp (1 / 2 - β₁) := by rfl

/-- Positivity of `mkCriticalX β₁`. -/
theorem mkCriticalX_pos (β₁ : ℝ) : 0 < mkCriticalX β₁ := by
  rw [mkCriticalX_def]
  exact Real.exp_pos _

/-- Moffatt–Kimura model admissibility inequalities `0 < δ < s < 1 / κ` with `0 < κ`. -/
def mkAdmissible (δ s κ : ℝ) : Prop := 0 < δ ∧ δ < s ∧ 0 < κ ∧ s < 1 / κ

/-- Definitional expansion of `mkAdmissible`. -/
theorem mkAdmissible_def :
    mkAdmissible = fun δ s κ ↦ 0 < δ ∧ δ < s ∧ 0 < κ ∧ s < 1 / κ := by rfl

/-- Pointwise characterization of `mkAdmissible`. -/
@[simp, grind =]
theorem mkAdmissible_iff (δ s κ : ℝ) :
    mkAdmissible δ s κ ↔ 0 < δ ∧ δ < s ∧ 0 < κ ∧ s < 1 / κ := by rfl

private lemma isOpen_mkPhaseSet :
    IsOpen {z : EuclideanSpace ℝ (Fin 3) | 0 < z 0 ∧ 0 < z 1} := by
  have h0 : Continuous (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0) := by
    simpa only [EuclideanSpace.coe_proj] using
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous
  have h1 : Continuous (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 1) := by
    simpa only [EuclideanSpace.coe_proj] using
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous
  exact (isOpen_lt continuous_const h0).inter (isOpen_lt continuous_const h1)

/-- Phase open subset `{(δ, s, κ) ∈ ℝ³ | 0 < δ ∧ 0 < s}` for the inviscid MK system. -/
def mkPhaseOpen : Opens (EuclideanSpace ℝ (Fin 3)) :=
  ⟨{z : EuclideanSpace ℝ (Fin 3) | 0 < z 0 ∧ 0 < z 1}, isOpen_mkPhaseSet⟩

/-- Underlying set of `mkPhaseOpen`. -/
theorem mkPhaseOpen_def :
    (mkPhaseOpen : Set (EuclideanSpace ℝ (Fin 3))) = {z | 0 < z 0 ∧ 0 < z 1} := by rfl

/-- Membership characterization for `mkPhaseOpen`. -/
@[simp, grind =]
theorem mem_mkPhaseOpen_iff (z : EuclideanSpace ℝ (Fin 3)) :
    z ∈ mkPhaseOpen ↔ 0 < z 0 ∧ 0 < z 1 := by rfl

/-- Any admissible state `(δ, s, κ)` lies in `mkPhaseOpen`. -/
theorem mkAdmissible.mem_mkPhaseOpen {δ s κ : ℝ} (h : mkAdmissible δ s κ) :
    !₂[δ, s, κ] ∈ mkPhaseOpen := by
  rw [mem_mkPhaseOpen_iff]
  exact ⟨h.1, h.1.trans h.2.1⟩

/-- `mkPhaseOpen` is nonempty as a subtype. -/
theorem nonempty_mkPhaseOpen : Nonempty mkPhaseOpen := by
  refine ⟨⟨!₂[1, 1, 1], ?_⟩⟩
  rw [mem_mkPhaseOpen_iff]
  simp

/-- `mkPhaseOpen` is nonempty as a set in `EuclideanSpace ℝ (Fin 3)`. -/
theorem mkPhaseOpen_nonempty : (mkPhaseOpen : Set (EuclideanSpace ℝ (Fin 3))).Nonempty :=
  Opens.nonempty_coeSort.mp nonempty_mkPhaseOpen

/-- Difference-of-logarithms expansion of `mkLambda` for positive arguments. -/
theorem mkLambda_eq_log_sub_log {β₁ δ s : ℝ} (hδ : 0 < δ) (hs : 0 < s) :
    mkLambda β₁ δ s = Real.log s - Real.log δ + β₁ := by
  rw [mkLambda_def, Real.log_div hs.ne' hδ.ne']

/-- Positivity of `mkLambda` for `0 < δ < s` and `0 ≤ β₁`. -/
theorem mkLambda_pos_log {β₁ δ s : ℝ} (hβ : 0 ≤ β₁) (hδ : 0 < δ) (hδs : δ < s) :
    0 < mkLambda β₁ δ s := by
  rw [mkLambda_def]
  have hlog : 0 < Real.log (s / δ) := Real.log_pos ((one_lt_div hδ).mpr hδs)
  linarith

/-- Strict lower bound `β₁ < mkLambda β₁ δ s` for `0 < δ < s`. -/
theorem mkLambda_gt_of_lt {β₁ δ s : ℝ} (hδ : 0 < δ) (hδs : δ < s) :
    β₁ < mkLambda β₁ δ s := by
  rw [mkLambda_def]
  have hlog : 0 < Real.log (s / δ) := Real.log_pos ((one_lt_div hδ).mpr hδs)
  linarith

/-- Characterization of the threshold `Λ = 1 / 2` in terms of `s / δ = mkCriticalX β₁`. -/
theorem mkLambda_eq_half_iff {β₁ δ s : ℝ} (hδ : 0 < δ) (hs : 0 < s) :
    mkLambda β₁ δ s = 1 / 2 ↔ s / δ = mkCriticalX β₁ := by
  rw [mkLambda_def, mkCriticalX_def]
  have hsd : 0 < s / δ := div_pos hs hδ
  constructor
  · intro h
    have hlog : Real.log (s / δ) = 1 / 2 - β₁ := by linarith
    rw [← hlog, Real.exp_log hsd]
  · intro h
    rw [h, Real.log_exp]
    ring

/-- Numerical enclosure `1.059 < mkCriticalX gaussianBeta₁ < 1.061` for Gaussian cores. -/
theorem gaussianCriticalX_bounds :
    1.059 < mkCriticalX gaussianBeta₁ ∧ mkCriticalX gaussianBeta₁ < 1.061 := by
  rw [mkCriticalX_def, gaussianBeta₁_def]
  set x : ℝ := 1 / 2 - 0.4417
  have hx0 : 0 ≤ x := by norm_num [x]
  have hx1 : x ≤ 1 := by norm_num [x]
  have hlow : (∑ m ∈ Finset.range 3, x ^ m / m.factorial) ≤ Real.exp x :=
    Real.sum_le_exp_of_nonneg hx0 3
  have hup : Real.exp x ≤
      (∑ m ∈ Finset.range 3, x ^ m / m.factorial) + x ^ 3 * (3 + 1) / (Nat.factorial 3 * 3) := by
    simpa using Real.exp_bound' hx0 hx1 (n := 3) (by positivity)
  have hsum_low : (1.059 : ℝ) < ∑ m ∈ Finset.range 3, x ^ m / m.factorial := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial_zero, Nat.cast_one, Nat.factorial_one, Nat.factorial_two]
    norm_num [x]
  have hsum_up : (∑ m ∈ Finset.range 3, x ^ m / m.factorial) +
      x ^ 3 * (3 + 1) / (Nat.factorial 3 * 3) < 1.061 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial_zero, Nat.cast_one, Nat.factorial_one, Nat.factorial_two]
    norm_num [x, Nat.factorial]
  exact ⟨hsum_low.trans_le hlow, hup.trans_lt hsum_up⟩

end Auxiliary

/-! ### Viscous and inviscid Moffatt–Kimura ODE systems -/

section ODE

/-- Solution predicate for the viscous Moffatt–Kimura system with viscosity parameter `ε`
on an interval or set `I ⊆ ℝ`. -/
def IsViscousMKSolution (α β₁ ε : ℝ) (δ s κ : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ t ∈ I,
    0 < δ t ∧ 0 < s t ∧
    HasDerivWithinAt (fun u ↦ δ u ^ 2) (ε - c₂ α * (κ t * δ t ^ 2 / s t)) I t ∧
    HasDerivWithinAt s (-c₂ α * κ t * mkLambda β₁ (δ t) (s t)) I t ∧
    HasDerivWithinAt κ (c₁ α * (κ t / s t ^ 2)) I t

/-- Definitional expansion of `IsViscousMKSolution`. -/
theorem isViscousMKSolution_def :
    IsViscousMKSolution = fun α β₁ ε δ s κ I ↦ ∀ t ∈ I,
      0 < δ t ∧ 0 < s t ∧
      HasDerivWithinAt (fun u ↦ δ u ^ 2) (ε - c₂ α * (κ t * δ t ^ 2 / s t)) I t ∧
      HasDerivWithinAt s (-c₂ α * κ t * mkLambda β₁ (δ t) (s t)) I t ∧
      HasDerivWithinAt κ (c₁ α * (κ t / s t ^ 2)) I t := by rfl

/-- Pointwise characterization of `IsViscousMKSolution`. -/
theorem isViscousMKSolution_iff (α β₁ ε : ℝ) (δ s κ : ℝ → ℝ) (I : Set ℝ) :
    IsViscousMKSolution α β₁ ε δ s κ I ↔ ∀ t ∈ I,
      0 < δ t ∧ 0 < s t ∧
      HasDerivWithinAt (fun u ↦ δ u ^ 2) (ε - c₂ α * (κ t * δ t ^ 2 / s t)) I t ∧
      HasDerivWithinAt s (-c₂ α * κ t * mkLambda β₁ (δ t) (s t)) I t ∧
      HasDerivWithinAt κ (c₁ α * (κ t / s t ^ 2)) I t := by rfl

/-- Solution predicate for the inviscid Moffatt–Kimura system on `I ⊆ ℝ`. -/
def IsMKSolution (α β₁ : ℝ) (δ s κ : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ t ∈ I,
    0 < δ t ∧ 0 < s t ∧
    HasDerivWithinAt δ (-(c₂ α / 2) * (κ t * δ t / s t)) I t ∧
    HasDerivWithinAt s (-c₂ α * κ t * mkLambda β₁ (δ t) (s t)) I t ∧
    HasDerivWithinAt κ (c₁ α * (κ t / s t ^ 2)) I t

/-- Definitional expansion of `IsMKSolution`. -/
theorem isMKSolution_def :
    IsMKSolution = fun α β₁ δ s κ I ↦ ∀ t ∈ I,
      0 < δ t ∧ 0 < s t ∧
      HasDerivWithinAt δ (-(c₂ α / 2) * (κ t * δ t / s t)) I t ∧
      HasDerivWithinAt s (-c₂ α * κ t * mkLambda β₁ (δ t) (s t)) I t ∧
      HasDerivWithinAt κ (c₁ α * (κ t / s t ^ 2)) I t := by rfl

/-- Pointwise characterization of `IsMKSolution`. -/
theorem isMKSolution_iff (α β₁ : ℝ) (δ s κ : ℝ → ℝ) (I : Set ℝ) :
    IsMKSolution α β₁ δ s κ I ↔ ∀ t ∈ I,
      0 < δ t ∧ 0 < s t ∧
      HasDerivWithinAt δ (-(c₂ α / 2) * (κ t * δ t / s t)) I t ∧
      HasDerivWithinAt s (-c₂ α * κ t * mkLambda β₁ (δ t) (s t)) I t ∧
      HasDerivWithinAt κ (c₁ α * (κ t / s t ^ 2)) I t := by rfl

/-- Positivity of `δ t` along an inviscid MK solution. -/
theorem IsMKSolution.delta_pos {α β₁ : ℝ} {δ s κ : ℝ → ℝ} {I : Set ℝ}
    (hsol : IsMKSolution α β₁ δ s κ I) {t : ℝ} (ht : t ∈ I) : 0 < δ t :=
  ((isMKSolution_iff α β₁ δ s κ I).mp hsol t ht).1

/-- Positivity of `s t` along an inviscid MK solution. -/
theorem IsMKSolution.s_pos {α β₁ : ℝ} {δ s κ : ℝ → ℝ} {I : Set ℝ}
    (hsol : IsMKSolution α β₁ δ s κ I) {t : ℝ} (ht : t ∈ I) : 0 < s t :=
  ((isMKSolution_iff α β₁ δ s κ I).mp hsol t ht).2.1

/-- `δ` ODE equation along an inviscid MK solution. -/
theorem IsMKSolution.hasDerivWithinAt_delta {α β₁ : ℝ} {δ s κ : ℝ → ℝ} {I : Set ℝ}
    (hsol : IsMKSolution α β₁ δ s κ I) {t : ℝ} (ht : t ∈ I) :
    HasDerivWithinAt δ (-(c₂ α / 2) * (κ t * δ t / s t)) I t :=
  ((isMKSolution_iff α β₁ δ s κ I).mp hsol t ht).2.2.1

/-- `s` ODE equation along an inviscid MK solution. -/
theorem IsMKSolution.hasDerivWithinAt_s {α β₁ : ℝ} {δ s κ : ℝ → ℝ} {I : Set ℝ}
    (hsol : IsMKSolution α β₁ δ s κ I) {t : ℝ} (ht : t ∈ I) :
    HasDerivWithinAt s (-c₂ α * κ t * mkLambda β₁ (δ t) (s t)) I t :=
  ((isMKSolution_iff α β₁ δ s κ I).mp hsol t ht).2.2.2.1

/-- `κ` ODE equation along an inviscid MK solution. -/
theorem IsMKSolution.hasDerivWithinAt_kappa {α β₁ : ℝ} {δ s κ : ℝ → ℝ} {I : Set ℝ}
    (hsol : IsMKSolution α β₁ δ s κ I) {t : ℝ} (ht : t ∈ I) :
    HasDerivWithinAt κ (c₁ α * (κ t / s t ^ 2)) I t :=
  ((isMKSolution_iff α β₁ δ s κ I).mp hsol t ht).2.2.2.2

/-- The viscous MK system at `ε = 0` is equivalent to the inviscid MK system. -/
@[simp]
theorem isViscousMKSolution_zero_iff (α β₁ : ℝ) (δ s κ : ℝ → ℝ) (I : Set ℝ) :
    IsViscousMKSolution α β₁ 0 δ s κ I ↔ IsMKSolution α β₁ δ s κ I := by
  rw [isViscousMKSolution_iff, isMKSolution_iff]
  constructor
  · intro h t ht
    have hδ_pos : ∀ u ∈ I, 0 < δ u := fun u hu ↦ (h u hu).1
    obtain ⟨hδ, hs, hδ2, hs', hκ'⟩ := h t ht
    refine ⟨hδ, hs, ?_, hs', hκ'⟩
    have hsqrt : HasDerivWithinAt (fun u ↦ Real.sqrt (δ u ^ 2))
        ((1 / (2 * Real.sqrt (δ t ^ 2))) * (0 - c₂ α * (κ t * δ t ^ 2 / s t))) I t :=
      (Real.hasDerivAt_sqrt (sq_pos_of_pos hδ).ne').comp_hasDerivWithinAt t hδ2
    have hcongr := hsqrt.congr (fun u hu ↦ (Real.sqrt_sq (hδ_pos u hu).le).symm)
      (Real.sqrt_sq hδ.le).symm
    refine hcongr.congr_deriv ?_
    rw [Real.sqrt_sq hδ.le]
    have hδne : δ t ≠ 0 := hδ.ne'
    have hsne : s t ≠ 0 := hs.ne'
    field_simp [hδne, hsne]
    ring
  · intro h t ht
    obtain ⟨hδ, hs, hδ', hs', hκ'⟩ := h t ht
    refine ⟨hδ, hs, ?_, hs', hκ'⟩
    refine (hδ'.fun_pow 2).congr_deriv ?_
    have hsne : s t ≠ 0 := hs.ne'
    field_simp [hsne]
    ring

/-- Evolution equation for the aspect ratio `x = s / δ` along an inviscid MK solution. -/
theorem IsMKSolution.hasDerivWithinAt_ratio {α β₁ : ℝ} {δ s κ : ℝ → ℝ} {I : Set ℝ}
    (hsol : IsMKSolution α β₁ δ s κ I) {t : ℝ} (ht : t ∈ I) :
    HasDerivWithinAt (fun u ↦ s u / δ u)
      (-(c₂ α * κ t / δ t) * (mkLambda β₁ (δ t) (s t) - 1 / 2)) I t := by
  have hδ := hsol.delta_pos ht
  have hs := hsol.s_pos ht
  have hdiv := (hsol.hasDerivWithinAt_s ht).div (hsol.hasDerivWithinAt_delta ht) hδ.ne'
  refine hdiv.congr_deriv ?_
  have hδne : δ t ≠ 0 := hδ.ne'
  have hsne : s t ≠ 0 := hs.ne'
  field_simp [hδne, hsne]
  ring

private lemma contDiffAt_mkVectorField_raw (α β₁ : ℝ) (z₀ : mkPhaseOpen) :
    ContDiffAt ℝ ∞ (fun w : EuclideanSpace ℝ (Fin 3) ↦
      ![-(c₂ α / 2) * (w 2 * w 0 / w 1),
        -c₂ α * w 2 * mkLambda β₁ (w 0) (w 1),
        c₁ α * (w 2 / w 1 ^ 2)]) (z₀ : EuclideanSpace ℝ (Fin 3)) := by
  have hp0 : ContDiffAt ℝ ∞ (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 0)
      (z₀ : EuclideanSpace ℝ (Fin 3)) := by
    simpa only [EuclideanSpace.coe_proj] using
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff (n := ∞)).contDiffAt
        (x := (z₀ : EuclideanSpace ℝ (Fin 3)))
  have hp1 : ContDiffAt ℝ ∞ (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 1)
      (z₀ : EuclideanSpace ℝ (Fin 3)) := by
    simpa only [EuclideanSpace.coe_proj] using
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff (n := ∞)).contDiffAt
        (x := (z₀ : EuclideanSpace ℝ (Fin 3)))
  have hp2 : ContDiffAt ℝ ∞ (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 2)
      (z₀ : EuclideanSpace ℝ (Fin 3)) := by
    simpa only [EuclideanSpace.coe_proj] using
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff (n := ∞)).contDiffAt
        (x := (z₀ : EuclideanSpace ℝ (Fin 3)))
  have hz : 0 < (z₀ : EuclideanSpace ℝ (Fin 3)) 0 ∧ 0 < (z₀ : EuclideanSpace ℝ (Fin 3)) 1 :=
    (mem_mkPhaseOpen_iff _).mp z₀.2
  have h0ne : (z₀ : EuclideanSpace ℝ (Fin 3)) 0 ≠ 0 := hz.1.ne'
  have h1ne : (z₀ : EuclideanSpace ℝ (Fin 3)) 1 ≠ 0 := hz.2.ne'
  rw [contDiffAt_pi]
  intro i
  fin_cases i
  · exact contDiffAt_const.mul ((hp2.mul hp0).div hp1 h1ne)
  · have hlog : ContDiffAt ℝ ∞ (fun w : EuclideanSpace ℝ (Fin 3) ↦
        Real.log (w 1 / w 0)) (z₀ : EuclideanSpace ℝ (Fin 3)) :=
      (hp1.div hp0 h0ne).log (div_pos hz.2 hz.1).ne'
    have hlam : ContDiffAt ℝ ∞ (fun w : EuclideanSpace ℝ (Fin 3) ↦
        mkLambda β₁ (w 0) (w 1)) (z₀ : EuclideanSpace ℝ (Fin 3)) := by
      simpa only [mkLambda_def] using hlog.add contDiffAt_const
    exact (contDiffAt_const.mul hp2).mul hlam
  · exact contDiffAt_const.mul (hp2.div (hp1.pow 2) (sq_pos_of_pos hz.2).ne')

/-- Smooth inviscid Moffatt–Kimura vector field on `mkPhaseOpen ⊆ ℝ³`. -/
def mkVectorField (α β₁ : ℝ) :
    C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), mkPhaseOpen; 𝓘(ℝ, Fin 3 → ℝ), Fin 3 → ℝ⟯ :=
  ⟨fun z ↦
    ![-(c₂ α / 2) * ((z : EuclideanSpace ℝ (Fin 3)) 2 *
          (z : EuclideanSpace ℝ (Fin 3)) 0 / (z : EuclideanSpace ℝ (Fin 3)) 1),
      -c₂ α * (z : EuclideanSpace ℝ (Fin 3)) 2 *
        mkLambda β₁ ((z : EuclideanSpace ℝ (Fin 3)) 0) ((z : EuclideanSpace ℝ (Fin 3)) 1),
      c₁ α * ((z : EuclideanSpace ℝ (Fin 3)) 2 / (z : EuclideanSpace ℝ (Fin 3)) 1 ^ 2)],
  fun z₀ ↦ (contDiffAt_mkVectorField_raw α β₁ z₀).contMDiffAt.comp z₀
    contMDiff_subtype_val.contMDiffAt⟩

/-- Definitional formula for `mkVectorField`. -/
theorem mkVectorField_def (α β₁ : ℝ) :
    ⇑(mkVectorField α β₁) = fun z : mkPhaseOpen ↦
      ![-(c₂ α / 2) * ((z : EuclideanSpace ℝ (Fin 3)) 2 *
            (z : EuclideanSpace ℝ (Fin 3)) 0 / (z : EuclideanSpace ℝ (Fin 3)) 1),
        -c₂ α * (z : EuclideanSpace ℝ (Fin 3)) 2 *
          mkLambda β₁ ((z : EuclideanSpace ℝ (Fin 3)) 0) ((z : EuclideanSpace ℝ (Fin 3)) 1),
        c₁ α * ((z : EuclideanSpace ℝ (Fin 3)) 2 / (z : EuclideanSpace ℝ (Fin 3)) 1 ^ 2)] := by
  rfl

/-- Pointwise evaluation formula for `mkVectorField`. -/
@[simp, grind =]
theorem mkVectorField_apply (α β₁ : ℝ) (z : mkPhaseOpen) :
    mkVectorField α β₁ z =
      ![-(c₂ α / 2) * ((z : EuclideanSpace ℝ (Fin 3)) 2 *
            (z : EuclideanSpace ℝ (Fin 3)) 0 / (z : EuclideanSpace ℝ (Fin 3)) 1),
        -c₂ α * (z : EuclideanSpace ℝ (Fin 3)) 2 *
          mkLambda β₁ ((z : EuclideanSpace ℝ (Fin 3)) 0) ((z : EuclideanSpace ℝ (Fin 3)) 1),
        c₁ α * ((z : EuclideanSpace ℝ (Fin 3)) 2 / (z : EuclideanSpace ℝ (Fin 3)) 1 ^ 2)] := by
  rfl

end ODE

/-! ### The Moffatt–Kimura Hamiltonian invariant -/

section Hamiltonian

/-- The Moffatt–Kimura Hamiltonian `H(δ, s, κ) = (Λ(δ, s) - 1 / 2) / δ ^ 2`. -/
def mkHamiltonian (β₁ δ s : ℝ) : ℝ := (mkLambda β₁ δ s - 1 / 2) / δ ^ 2

/-- Definitional formula for `mkHamiltonian`. -/
theorem mkHamiltonian_def (β₁ δ s : ℝ) :
    mkHamiltonian β₁ δ s = (mkLambda β₁ δ s - 1 / 2) / δ ^ 2 := by rfl

private lemma contDiffAt_mkHamiltonian_raw (β₁ : ℝ) (z₀ : mkPhaseOpen) :
    ContDiffAt ℝ ∞ (fun w : EuclideanSpace ℝ (Fin 3) ↦
      mkHamiltonian β₁ (w 0) (w 1)) (z₀ : EuclideanSpace ℝ (Fin 3)) := by
  have hp0 : ContDiffAt ℝ ∞ (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 0)
      (z₀ : EuclideanSpace ℝ (Fin 3)) := by
    simpa only [EuclideanSpace.coe_proj] using
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff (n := ∞)).contDiffAt
        (x := (z₀ : EuclideanSpace ℝ (Fin 3)))
  have hp1 : ContDiffAt ℝ ∞ (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 1)
      (z₀ : EuclideanSpace ℝ (Fin 3)) := by
    simpa only [EuclideanSpace.coe_proj] using
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff (n := ∞)).contDiffAt
        (x := (z₀ : EuclideanSpace ℝ (Fin 3)))
  have hz : 0 < (z₀ : EuclideanSpace ℝ (Fin 3)) 0 ∧ 0 < (z₀ : EuclideanSpace ℝ (Fin 3)) 1 :=
    (mem_mkPhaseOpen_iff _).mp z₀.2
  have hlog : ContDiffAt ℝ ∞ (fun w : EuclideanSpace ℝ (Fin 3) ↦
      Real.log (w 1 / w 0)) (z₀ : EuclideanSpace ℝ (Fin 3)) :=
    (hp1.div hp0 hz.1.ne').log (div_pos hz.2 hz.1).ne'
  have hnum : ContDiffAt ℝ ∞ (fun w : EuclideanSpace ℝ (Fin 3) ↦
      Real.log (w 1 / w 0) + β₁ - 1 / 2) (z₀ : EuclideanSpace ℝ (Fin 3)) :=
    (hlog.add contDiffAt_const).sub contDiffAt_const
  simp only [mkHamiltonian_def, mkLambda_def]
  exact hnum.mul ((hp0.pow 2).inv (sq_pos_of_pos hz.1).ne')

/-- Smooth Hamiltonian function `H : mkPhaseOpen → ℝ` for the inviscid MK system. -/
def mkHamiltonianSmooth (β₁ : ℝ) :
    C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), mkPhaseOpen; ℝ⟯ :=
  ⟨fun z ↦ mkHamiltonian β₁ ((z : EuclideanSpace ℝ (Fin 3)) 0) ((z : EuclideanSpace ℝ (Fin 3)) 1),
    fun z₀ ↦ (contDiffAt_mkHamiltonian_raw β₁ z₀).contMDiffAt.comp z₀
      contMDiff_subtype_val.contMDiffAt⟩

/-- Definitional formula for `mkHamiltonianSmooth`. -/
theorem mkHamiltonianSmooth_def (β₁ : ℝ) :
    ⇑(mkHamiltonianSmooth β₁) = fun z : mkPhaseOpen ↦
      mkHamiltonian β₁ ((z : EuclideanSpace ℝ (Fin 3)) 0) ((z : EuclideanSpace ℝ (Fin 3)) 1) := by
  rfl

/-- Pointwise evaluation formula for `mkHamiltonianSmooth`. -/
@[simp, grind =]
theorem mkHamiltonianSmooth_apply (β₁ : ℝ) (z : mkPhaseOpen) :
    mkHamiltonianSmooth β₁ z =
      mkHamiltonian β₁ ((z : EuclideanSpace ℝ (Fin 3)) 0) ((z : EuclideanSpace ℝ (Fin 3)) 1) := by
  rfl

/-- Inversion of the Hamiltonian level-set relation `H = h` for `s` in terms of `δ` and `h`. -/
theorem mkHamiltonian_eq_iff {β₁ δ s h : ℝ} (hδ : 0 < δ) (hs : 0 < s) :
    mkHamiltonian β₁ δ s = h ↔ s = δ * Real.exp (δ ^ 2 * h - β₁ + 1 / 2) := by
  rw [mkHamiltonian_def, mkLambda_def]
  have hδ2 : δ ^ 2 ≠ 0 := (sq_pos_of_pos hδ).ne'
  have hsd : 0 < s / δ := div_pos hs hδ
  rw [div_eq_iff hδ2]
  constructor
  · intro heq
    have hlog : Real.log (s / δ) = δ ^ 2 * h - β₁ + 1 / 2 := by linarith
    have hexp := congrArg Real.exp hlog
    rw [Real.exp_log hsd] at hexp
    rw [mul_comm]
    exact (div_eq_iff hδ.ne').mp hexp
  · intro heq
    have hdiv : s / δ = Real.exp (δ ^ 2 * h - β₁ + 1 / 2) := by
      rw [heq, mul_div_cancel_left₀ _ hδ.ne']
    rw [hdiv, Real.log_exp]
    ring

/-- Threshold lower bound on the Hamiltonian under `0 < δ < s`. -/
theorem mkHamiltonian_gt_crit {β₁ δ s : ℝ} (hδ : 0 < δ) (hδs : δ < s) :
    (β₁ - 1 / 2) / δ ^ 2 < mkHamiltonian β₁ δ s := by
  rw [mkHamiltonian_def]
  exact div_lt_div_of_pos_right (by linarith [mkLambda_gt_of_lt (β₁ := β₁) hδ hδs])
    (sq_pos_of_pos hδ)

/-- Conservation of the MK Hamiltonian in differential form along an inviscid MK solution. -/
theorem IsMKSolution.hasDerivWithinAt_mkHamiltonian {α β₁ : ℝ} {δ s κ : ℝ → ℝ} {I : Set ℝ}
    (hsol : IsMKSolution α β₁ δ s κ I) {t : ℝ} (ht : t ∈ I) :
    HasDerivWithinAt (fun u ↦ mkHamiltonian β₁ (δ u) (s u)) 0 I t := by
  have hδ := hsol.delta_pos ht
  have hs := hsol.s_pos ht
  have hratio := hsol.hasDerivWithinAt_ratio ht
  have hlog : HasDerivWithinAt (fun u ↦ Real.log (s u / δ u))
      ((-(c₂ α * κ t / δ t) * (mkLambda β₁ (δ t) (s t) - 1 / 2)) / (s t / δ t)) I t :=
    hratio.log (div_pos hs hδ).ne'
  have hnum : HasDerivWithinAt (fun u ↦ mkLambda β₁ (δ u) (s u) - 1 / 2)
      ((-(c₂ α * κ t / δ t) * (mkLambda β₁ (δ t) (s t) - 1 / 2)) / (s t / δ t)) I t := by
    simpa only [mkLambda_def] using (hlog.add_const β₁).sub_const (1 / 2 : ℝ)
  have hden : HasDerivWithinAt (fun u ↦ δ u ^ 2)
      (2 * δ t * (-(c₂ α / 2) * (κ t * δ t / s t))) I t := by
    simpa only [Nat.cast_ofNat, pow_one] using
      ((hsol.hasDerivWithinAt_delta ht).fun_pow 2).congr_deriv (by ring)
  have hdiv := hnum.div hden (sq_pos_of_pos hδ).ne'
  refine hdiv.congr_deriv ?_
  have hδne : δ t ≠ 0 := hδ.ne'
  have hsne : s t ≠ 0 := hs.ne'
  field_simp [hδne, hsne]
  ring

/-- Constancy of the MK Hamiltonian along any inviscid MK solution on a convex set `I`. -/
theorem IsMKSolution.mkHamiltonian_eq_const {α β₁ : ℝ} {δ s κ : ℝ → ℝ} {I : Set ℝ}
    (hI : Convex ℝ I) (hsol : IsMKSolution α β₁ δ s κ I) {t₀ t : ℝ} (ht₀ : t₀ ∈ I)
    (ht : t ∈ I) :
    mkHamiltonian β₁ (δ t) (s t) = mkHamiltonian β₁ (δ t₀) (s t₀) := by
  have hnorm : ‖mkHamiltonian β₁ (δ t) (s t) - mkHamiltonian β₁ (δ t₀) (s t₀)‖ ≤
      0 * ‖t - t₀‖ :=
    hI.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u hu ↦ hsol.hasDerivWithinAt_mkHamiltonian hu) (fun _ _ ↦ by norm_num) ht₀ ht
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hnorm
  exact hnorm

/-- Coordinate gradient of `mkHamiltonianSmooth` on `mkPhaseOpen`. -/
theorem opensGrad_mkHamiltonianSmooth (β₁ : ℝ) (z : mkPhaseOpen) :
    EuclideanSpace.opensGrad mkPhaseOpen (mkHamiltonianSmooth β₁) z =
      let δ := (z : EuclideanSpace ℝ (Fin 3)) 0
      let s := (z : EuclideanSpace ℝ (Fin 3)) 1
      ![-2 * mkLambda β₁ δ s / δ ^ 3, 1 / (s * δ ^ 2), 0] := by
  let g : EuclideanSpace ℝ (Fin 3) → ℝ := fun w ↦ mkHamiltonian β₁ (w 0) (w 1)
  let p0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)
  let p1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)
  let w₀ : EuclideanSpace ℝ (Fin 3) := z
  have hz : 0 < w₀ 0 ∧ 0 < w₀ 1 := (mem_mkPhaseOpen_iff _).mp z.2
  have h0ne : w₀ 0 ≠ 0 := hz.1.ne'
  have h1ne : w₀ 1 ≠ 0 := hz.2.ne'
  let hinv0 := (hasDerivAt_inv (x := p0 w₀) h0ne).comp_hasFDerivAt w₀ (p0.hasFDerivAt (x := w₀))
  let hmul_w := (p1.hasFDerivAt (x := w₀)).mul hinv0
  let hlog := (Real.hasDerivAt_log (x := p1 w₀ * (p0 w₀)⁻¹)
    (div_pos hz.2 hz.1).ne').comp_hasFDerivAt w₀ hmul_w
  let hnum := (hlog.add_const β₁).sub_const (1 / 2 : ℝ)
  let hsq := (p0.hasFDerivAt (x := w₀)).pow 2
  let hinv_den := (hasDerivAt_inv (x := p0 w₀ ^ 2)
    (sq_pos_of_pos hz.1).ne').comp_hasFDerivAt w₀ hsq
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    (mkLambda β₁ (w₀ 0) (w₀ 1) - 1 / 2) • (-(p0 w₀ ^ 2 ^ 2)⁻¹ • ((2 • p0 w₀ ^ 1) • p0)) +
      (p0 w₀ ^ 2)⁻¹ • ((p1 w₀ * (p0 w₀)⁻¹)⁻¹ •
        (p1 w₀ • (-(p0 w₀ ^ 2)⁻¹ • p0) + (p0 w₀)⁻¹ • p1))
  have hg : HasFDerivAt g L w₀ := by
    have hmul := hnum.mul hinv_den
    refine (hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ ?_)).congr_fderiv ?_
    · simp only [g, mkHamiltonian_def, mkLambda_def, Pi.mul_apply, Function.comp_apply,
        p0, p1, EuclideanSpace.coe_proj, div_eq_mul_inv]
    · ext v
      simp only [L, mkLambda_def, add_apply, smul_apply, smul_eq_mul, nsmul_eq_mul,
        Pi.mul_apply, Function.comp_apply, p0, p1, EuclideanSpace.coe_proj,
        Nat.add_one_sub_one, div_eq_mul_inv]
      field_simp [h0ne, h1ne]
      ring
  have hev : ∀ᶠ y in 𝓝 (z : EuclideanSpace ℝ (Fin 3)),
      ∃ hy : y ∈ mkPhaseOpen, mkHamiltonianSmooth β₁ ⟨y, hy⟩ = g y := by
    filter_upwards [mkPhaseOpen.isOpen.mem_nhds z.2] with y hy
    exact ⟨hy, rfl⟩
  ext i
  rw [EuclideanSpace.opensGrad_apply, EuclideanSpace.opensPartialDeriv_apply,
    ← EuclideanSpace.opensLineDerivation_apply_apply,
    EuclideanSpace.opensLineDerivation_eq_fderiv _ hg.differentiableAt hev, hg.fderiv]
  have hz0 : (z : EuclideanSpace ℝ (Fin 3)) 0 ≠ 0 := hz.1.ne'
  have hz1 : (z : EuclideanSpace ℝ (Fin 3)) 1 ≠ 0 := hz.2.ne'
  fin_cases i
  · simp [L, p0, p1, w₀]
    field_simp [hz0, hz1]
    ring
  · simp [L, p0, p1, w₀]
    field_simp [hz0, hz1]
    simp
  · simp [L, p0, p1]

end Hamiltonian

end Papers.arxiv_2011_10864

end
