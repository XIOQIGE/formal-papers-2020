module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernd Kolar, Markus Schöberl, "Linearized
   Controllability Analysis of Semilinear Partial Differential Equations", arXiv:2005.12625
   (v1), https://arxiv.org/abs/2005.12625, DOI: https://doi.org/10.1016/j.ifacol.2021.06.093.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.SemilinearControl.LinearGramian
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz

import TauCeti.Analysis.Calculus.FDeriv.Remainder

/-!
# Definitions and Controllability Map API for Semilinear Evolution Systems

Core definitions and equational/logical APIs for Bernd Kolar and Markus Schöberl,
*Linearized Controllability Analysis of Semilinear Partial Differential Equations*
(`arXiv:2005.12625v1`), formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2005_12625.IsFrechetDifferentiableAt`,
  `Papers.arxiv_2005_12625.IsFrechetDifferentiable`,
  `Papers.arxiv_2005_12625.IsContFrechetDifferentiable`,
  `Papers.arxiv_2005_12625.IsFrechetDifferentiableOn`, and
  `Papers.arxiv_2005_12625.IsContFrechetDifferentiableOn`: Fréchet differentiability and
  continuous Fréchet differentiability between real normed spaces, together with equivalences to
  Mathlib's `HasFDerivAt`, `Differentiable`, and `ContDiff ℝ 1`.
* `Papers.arxiv_2005_12625.IsSemilinearCtrlMildSolution`: mild solutions on `[0, τ]` with
  zero initial state for autonomous semilinear control systems `x'(t) = A x(t) + f(x(t)) + B u(t)`.
* `Papers.arxiv_2005_12625.HasUniqueCtrlMildSolutionsOn`: standing local well-posedness
  assumption on an open neighborhood `U_set` of `0` in `L²(0, τ; U)`.
* `Papers.arxiv_2005_12625.controllabilityMap`: input-to-state map `S_t(u)` sending
  `u ∈ L²(0, τ; U)` to the mild solution state at time `t`.
* `Papers.arxiv_2005_12625.IsLocallyExactlyControllableOn` and
  `Papers.arxiv_2005_12625.IsLinearlyExactlyControllableOn`: local exact controllability of the
  semilinear system and exact controllability of its linearization at the origin.
* `Papers.arxiv_2005_12625.HasPowerRemainderBound` and
  `Papers.arxiv_2005_12625.HasLocallyLipschitzFDeriv`: regularity assumptions `(B1)` and `(B2)`
  on the nonlinearity `f`.

## Source correspondence

* `MTNS2020_sub.tex` (`arXiv:2005.12625v1`; compiled under `ifacconf.cls` shared `thm` counter):
  - Section 2 Definition 1 (`MTNS2020_sub.tex:155-166`, `eq:Condition_Frechet`) —
    `IsFrechetDifferentiableAt`, `IsFrechetDifferentiable`, `IsContFrechetDifferentiable`,
    `isFrechetDifferentiableAt_iff_hasFDerivAt`, `isFrechetDifferentiableAt_iff_tendsto_div_norm`,
    `isContFrechetDifferentiable_iff_contDiff`.
  - Section 3 (`eq:controllability problem`, `eq:S_tau`, `eq:Linearized_system`) —
    `IsSemilinearCtrlMildSolution`, `HasUniqueCtrlMildSolutionsOn`, `controllabilityMap`,
    `IsLocallyExactlyControllableOn`, `IsLinearlyExactlyControllableOn`.
  - Section 4 (`enu:assumption_square`, `enu:assumption_Frechet`) —
    `HasPowerRemainderBound`, `HasLocallyLipschitzFDeriv`.
-/

public section

noncomputable section

open Filter MeasureTheory Set TauCeti.Semigroups
open PaperLib
open scoped Topology

namespace Papers.arxiv_2005_12625

/-! ### Fréchet differentiability -/

section Frechet

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A map `f : X → Y` between real normed spaces is Fréchet differentiable at `x : X` if there
exists a bounded linear operator `Df : X →L[ℝ] Y` such that
`‖f (x + h) - f x - Df h‖ / ‖h‖ → 0` as `h → 0` (`h ≠ 0`). -/
@[expose] def IsFrechetDifferentiableAt (f : X → Y) (x : X) : Prop :=
  ∃ Df : X →L[ℝ] Y,
    Tendsto (fun h : X ↦ ‖f (x + h) - f x - Df h‖ / ‖h‖) (𝓝[≠] 0) (𝓝 0)

theorem isFrechetDifferentiableAt_def (f : X → Y) (x : X) :
    IsFrechetDifferentiableAt f x = (∃ Df : X →L[ℝ] Y,
      Tendsto (fun h : X ↦ ‖f (x + h) - f x - Df h‖ / ‖h‖) (𝓝[≠] 0) (𝓝 0)) := rfl

theorem isFrechetDifferentiableAt_iff_tendsto_div_norm {f : X → Y} {x : X} :
    IsFrechetDifferentiableAt f x ↔ ∃ Df : X →L[ℝ] Y,
      Tendsto (fun h : X ↦ ‖f (x + h) - f x - Df h‖ / ‖h‖) (𝓝[≠] 0) (𝓝 0) := Iff.rfl

@[simp, grind =]
theorem isFrechetDifferentiableAt_iff_hasFDerivAt {f : X → Y} {x : X} :
    IsFrechetDifferentiableAt f x ↔ ∃ Df : X →L[ℝ] Y, HasFDerivAt f Df x :=
  exists_congr fun _ ↦ TauCeti.hasFDerivAt_iff_tendsto_norm_div_nhdsNE.symm

theorem isFrechetDifferentiableAt_iff_differentiableAt {f : X → Y} {x : X} :
    IsFrechetDifferentiableAt f x ↔ DifferentiableAt ℝ f x :=
  isFrechetDifferentiableAt_iff_hasFDerivAt

/-- A map `f : X → Y` is Fréchet differentiable if it is Fréchet differentiable at every `x : X`. -/
@[expose] def IsFrechetDifferentiable (f : X → Y) : Prop :=
  ∀ x : X, IsFrechetDifferentiableAt f x

theorem isFrechetDifferentiable_def (f : X → Y) :
    IsFrechetDifferentiable f = (∀ x : X, IsFrechetDifferentiableAt f x) := rfl

@[simp, grind =]
theorem isFrechetDifferentiable_iff {f : X → Y} :
    IsFrechetDifferentiable f ↔ ∀ x : X, IsFrechetDifferentiableAt f x := Iff.rfl

theorem isFrechetDifferentiable_iff_differentiable {f : X → Y} :
    IsFrechetDifferentiable f ↔ Differentiable ℝ f :=
  forall_congr' fun _ ↦ isFrechetDifferentiableAt_iff_differentiableAt

/-- A map `f : X → Y` is continuously Fréchet differentiable if it is Fréchet differentiable
everywhere and `fderiv ℝ f` is continuous. -/
@[expose] def IsContFrechetDifferentiable (f : X → Y) : Prop :=
  IsFrechetDifferentiable f ∧ Continuous (fderiv ℝ f)

theorem isContFrechetDifferentiable_def (f : X → Y) :
    IsContFrechetDifferentiable f = (IsFrechetDifferentiable f ∧ Continuous (fderiv ℝ f)) := rfl

@[simp, grind =]
theorem isContFrechetDifferentiable_iff {f : X → Y} :
    IsContFrechetDifferentiable f ↔ IsFrechetDifferentiable f ∧ Continuous (fderiv ℝ f) := Iff.rfl

theorem isContFrechetDifferentiable_iff_contDiff {f : X → Y} :
    IsContFrechetDifferentiable f ↔ ContDiff ℝ 1 f := by
  rw [isContFrechetDifferentiable_iff, isFrechetDifferentiable_iff_differentiable,
    contDiff_one_iff_fderiv]

/-- A map `f : X → Y` is Fréchet differentiable on `s : Set X` if it is Fréchet differentiable at
every `x ∈ s`. -/
@[expose] def IsFrechetDifferentiableOn (f : X → Y) (s : Set X) : Prop :=
  ∀ x ∈ s, IsFrechetDifferentiableAt f x

theorem isFrechetDifferentiableOn_def (f : X → Y) (s : Set X) :
    IsFrechetDifferentiableOn f s = (∀ x ∈ s, IsFrechetDifferentiableAt f x) := rfl

@[simp, grind =]
theorem isFrechetDifferentiableOn_iff {f : X → Y} {s : Set X} :
    IsFrechetDifferentiableOn f s ↔ ∀ x ∈ s, IsFrechetDifferentiableAt f x := Iff.rfl

/-- A map `f : X → Y` is continuously Fréchet differentiable on `s : Set X` if it is Fréchet
differentiable at every `x ∈ s` and `fderiv ℝ f` is continuous on `s`. -/
@[expose] def IsContFrechetDifferentiableOn (f : X → Y) (s : Set X) : Prop :=
  IsFrechetDifferentiableOn f s ∧ ContinuousOn (fderiv ℝ f) s

theorem isContFrechetDifferentiableOn_def (f : X → Y) (s : Set X) :
    IsContFrechetDifferentiableOn f s =
      (IsFrechetDifferentiableOn f s ∧ ContinuousOn (fderiv ℝ f) s) := rfl

@[simp, grind =]
theorem isContFrechetDifferentiableOn_iff {f : X → Y} {s : Set X} :
    IsContFrechetDifferentiableOn f s ↔
      IsFrechetDifferentiableOn f s ∧ ContinuousOn (fderiv ℝ f) s := Iff.rfl

end Frechet

/-! ### Mild solutions, controllability map, and controllability definitions -/

section ControlDefs

variable {X U : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- A trajectory `x : ℝ → X` is a mild solution on `[0, τ]` of the autonomous semilinear control
system `x'(t) = A x(t) + f(x(t)) + B u(t)` with initial state `x(0) = 0` if `x` is continuous on
`[0, τ]` and satisfies `x(t) = ∫_0^t S(t - s)(f(x(s)) + B u(s)) ds` for all `t ∈ [0, τ]`. -/
@[expose] def IsSemilinearCtrlMildSolution (S : StronglyContinuousSemigroup X) (B : U →L[ℝ] X)
    (f : X → X) (τ : ℝ) (u : ℝ → U) (x : ℝ → X) : Prop :=
  SemilinearControl.IsSemilinearMildSolution S B (fun _ y _ ↦ f y) τ 0 u x

/-- Equational unfolding of `IsSemilinearCtrlMildSolution`. -/
theorem isSemilinearCtrlMildSolution_def (S : StronglyContinuousSemigroup X) (B : U →L[ℝ] X)
    (f : X → X) (τ : ℝ) (u : ℝ → U) (x : ℝ → X) :
    IsSemilinearCtrlMildSolution S B f τ u x =
      SemilinearControl.IsSemilinearMildSolution S B (fun _ y _ ↦ f y) τ 0 u x := rfl

/-- Logical characterization of `IsSemilinearCtrlMildSolution`. -/
@[simp, grind =]
theorem isSemilinearCtrlMildSolution_iff {S : StronglyContinuousSemigroup X} {B : U →L[ℝ] X}
    {f : X → X} {τ : ℝ} {u : ℝ → U} {x : ℝ → X} :
    IsSemilinearCtrlMildSolution S B f τ u x ↔ ContinuousOn x (Icc 0 τ) ∧ ∀ t ∈ Icc 0 τ,
      x t = ∫ s in (0 : ℝ)..t, S.realOperator (t - s) (f (x s) + B (u s)) := by
  rw [isSemilinearCtrlMildSolution_def, SemilinearControl.isSemilinearMildSolution_iff]
  simp only [map_zero, zero_add]
  refine and_congr_right fun _ ↦ forall₂_congr fun t _ ↦ ?_
  simp_rw [add_comm (B _)]

/-- Every mild solution of the controllability problem is continuous on `[0, τ]`. -/
theorem IsSemilinearCtrlMildSolution.continuousOn {S : StronglyContinuousSemigroup X}
    {B : U →L[ℝ] X} {f : X → X} {τ : ℝ} {u : ℝ → U} {x : ℝ → X}
    (hx : IsSemilinearCtrlMildSolution S B f τ u x) : ContinuousOn x (Icc 0 τ) :=
  (isSemilinearCtrlMildSolution_iff.mp hx).1

/-- Duhamel integral equation satisfied by a mild solution of the controllability problem. -/
theorem IsSemilinearCtrlMildSolution.eq_integral {S : StronglyContinuousSemigroup X}
    {B : U →L[ℝ] X} {f : X → X} {τ : ℝ} {u : ℝ → U} {x : ℝ → X}
    (hx : IsSemilinearCtrlMildSolution S B f τ u x) {t : ℝ} (ht : t ∈ Icc 0 τ) :
    x t = ∫ s in (0 : ℝ)..t, S.realOperator (t - s) (f (x s) + B (u s)) :=
  (isSemilinearCtrlMildSolution_iff.mp hx).2 t ht

/-- Any mild solution of the controllability problem on `[0, τ]` (`0 ≤ τ`) satisfies `x 0 = 0`. -/
theorem IsSemilinearCtrlMildSolution.apply_zero {S : StronglyContinuousSemigroup X}
    {B : U →L[ℝ] X} {f : X → X} {τ : ℝ} {u : ℝ → U} {x : ℝ → X}
    (hx : IsSemilinearCtrlMildSolution S B f τ u x) (hτ : 0 ≤ τ) : x 0 = 0 :=
  SemilinearControl.IsSemilinearMildSolution.apply_zero hx hτ

/-- Congruence of `IsSemilinearCtrlMildSolution` under agreement on `(0, τ]` and `[0, τ]`. -/
theorem IsSemilinearCtrlMildSolution.congr {S : StronglyContinuousSemigroup X}
    {B : U →L[ℝ] X} {f : X → X} {τ : ℝ} {u₁ u₂ : ℝ → U} {x₁ x₂ : ℝ → X}
    (hx : IsSemilinearCtrlMildSolution S B f τ u₁ x₁)
    (hu : EqOn u₁ u₂ (Ioc 0 τ)) (hxeq : EqOn x₁ x₂ (Icc 0 τ)) :
    IsSemilinearCtrlMildSolution S B f τ u₂ x₂ :=
  SemilinearControl.IsSemilinearMildSolution.congr hx hu hxeq

/-- Congruence of `IsSemilinearCtrlMildSolution` under a.e. agreement of controls on `(0, τ]`. -/
theorem IsSemilinearCtrlMildSolution.congr_ae {S : StronglyContinuousSemigroup X}
    {B : U →L[ℝ] X} {f : X → X} {τ : ℝ} {u₁ u₂ : ℝ → U} {x : ℝ → X}
    (hx : IsSemilinearCtrlMildSolution S B f τ u₁ x)
    (hu : u₁ =ᵐ[volume.restrict (Ioc 0 τ)] u₂) :
    IsSemilinearCtrlMildSolution S B f τ u₂ x := by
  refine isSemilinearCtrlMildSolution_iff.mpr ⟨hx.continuousOn, fun t ht ↦ ?_⟩
  rw [hx.eq_integral ht, intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
  have hu' : u₁ =ᵐ[volume.restrict (Ioc 0 t)] u₂ :=
    ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right ht.2) hu
  refine integral_congr_ae (hu'.mono fun s hs ↦ ?_)
  dsimp only
  rw [hs]

/-- Standing well-posedness assumption on `[0, τ]`: `U_set` is an open neighborhood of `0` in
`L²(0, τ; U)` on which every control `u ∈ U_set` admits a unique continuous mild solution on
`[0, τ]` starting from `0`. -/
@[expose] def HasUniqueCtrlMildSolutionsOn (S : StronglyContinuousSemigroup X) (B : U →L[ℝ] X)
    (f : X → X) (τ : ℝ) (U_set : Set (Lp U 2 (volume.restrict (Ioc 0 τ)))) : Prop :=
  IsOpen U_set ∧ (0 : Lp U 2 (volume.restrict (Ioc 0 τ))) ∈ U_set ∧
    ∀ u ∈ U_set, ∃ x, IsSemilinearCtrlMildSolution S B f τ u x ∧
      ∀ y, IsSemilinearCtrlMildSolution S B f τ u y → EqOn y x (Icc 0 τ)

/-- Equational unfolding of `HasUniqueCtrlMildSolutionsOn`. -/
theorem hasUniqueCtrlMildSolutionsOn_def (S : StronglyContinuousSemigroup X) (B : U →L[ℝ] X)
    (f : X → X) (τ : ℝ) (U_set : Set (Lp U 2 (volume.restrict (Ioc 0 τ)))) :
    HasUniqueCtrlMildSolutionsOn S B f τ U_set =
      (IsOpen U_set ∧ (0 : Lp U 2 (volume.restrict (Ioc 0 τ))) ∈ U_set ∧
        ∀ u ∈ U_set, ∃ x, IsSemilinearCtrlMildSolution S B f τ u x ∧
          ∀ y, IsSemilinearCtrlMildSolution S B f τ u y → EqOn y x (Icc 0 τ)) := rfl

/-- Logical characterization of `HasUniqueCtrlMildSolutionsOn`. -/
@[simp, grind =]
theorem hasUniqueCtrlMildSolutionsOn_iff {S : StronglyContinuousSemigroup X} {B : U →L[ℝ] X}
    {f : X → X} {τ : ℝ} {U_set : Set (Lp U 2 (volume.restrict (Ioc 0 τ)))} :
    HasUniqueCtrlMildSolutionsOn S B f τ U_set ↔
      IsOpen U_set ∧ (0 : Lp U 2 (volume.restrict (Ioc 0 τ))) ∈ U_set ∧
        ∀ u ∈ U_set, ∃ x, IsSemilinearCtrlMildSolution S B f τ u x ∧
          ∀ y, IsSemilinearCtrlMildSolution S B f τ u y → EqOn y x (Icc 0 τ) := Iff.rfl

/-- Openness of the admissible control neighborhood `U_set`. -/
theorem HasUniqueCtrlMildSolutionsOn.isOpen {S : StronglyContinuousSemigroup X} {B : U →L[ℝ] X}
    {f : X → X} {τ : ℝ} {U_set : Set (Lp U 2 (volume.restrict (Ioc 0 τ)))}
    (hU : HasUniqueCtrlMildSolutionsOn S B f τ U_set) : IsOpen U_set := hU.1

/-- Membership of the zero control in `U_set`. -/
theorem HasUniqueCtrlMildSolutionsOn.zero_mem {S : StronglyContinuousSemigroup X} {B : U →L[ℝ] X}
    {f : X → X} {τ : ℝ} {U_set : Set (Lp U 2 (volume.restrict (Ioc 0 τ)))}
    (hU : HasUniqueCtrlMildSolutionsOn S B f τ U_set) :
    (0 : Lp U 2 (volume.restrict (Ioc 0 τ))) ∈ U_set := hU.2.1

/-- Existence of a mild solution for any `u ∈ U_set`. -/
theorem HasUniqueCtrlMildSolutionsOn.exists_solution {S : StronglyContinuousSemigroup X}
    {B : U →L[ℝ] X} {f : X → X} {τ : ℝ} {U_set : Set (Lp U 2 (volume.restrict (Ioc 0 τ)))}
    (hU : HasUniqueCtrlMildSolutionsOn S B f τ U_set)
    {u : Lp U 2 (volume.restrict (Ioc 0 τ))} (hu : u ∈ U_set) :
    ∃ x, IsSemilinearCtrlMildSolution S B f τ u x :=
  let ⟨x, hx, _⟩ := hU.2.2 u hu; ⟨x, hx⟩

/-- Uniqueness on `[0, τ]` of mild solutions for any `u ∈ U_set`. -/
theorem HasUniqueCtrlMildSolutionsOn.eqOn_of_isSemilinearCtrlMildSolution
    {S : StronglyContinuousSemigroup X} {B : U →L[ℝ] X} {f : X → X} {τ : ℝ}
    {U_set : Set (Lp U 2 (volume.restrict (Ioc 0 τ)))}
    (hU : HasUniqueCtrlMildSolutionsOn S B f τ U_set)
    {u : Lp U 2 (volume.restrict (Ioc 0 τ))} (hu : u ∈ U_set) {x₁ x₂ : ℝ → X}
    (hx₁ : IsSemilinearCtrlMildSolution S B f τ u x₁)
    (hx₂ : IsSemilinearCtrlMildSolution S B f τ u x₂) : EqOn x₁ x₂ (Icc 0 τ) := by
  obtain ⟨_, _, huniq⟩ := hU.2.2 u hu
  exact (huniq x₁ hx₁).trans (huniq x₂ hx₂).symm

/-- The solution / controllability map `S_t(u)` evaluating the canonical mild solution on `[0, τ]`
at time `t` for control `u ∈ L²(0, τ; U)`. -/
@[expose] def controllabilityMap (S : StronglyContinuousSemigroup X) (B : U →L[ℝ] X) (f : X → X)
    (τ t : ℝ) (u : Lp U 2 (volume.restrict (Ioc 0 τ))) : X :=
  SemilinearControl.semilinearMildSolution S B (fun _ y _ ↦ f y) τ 0 u t

/-- Equational unfolding of `controllabilityMap`. -/
theorem controllabilityMap_def (S : StronglyContinuousSemigroup X) (B : U →L[ℝ] X) (f : X → X)
    (τ t : ℝ) (u : Lp U 2 (volume.restrict (Ioc 0 τ))) :
    controllabilityMap S B f τ t u =
      SemilinearControl.semilinearMildSolution S B (fun _ y _ ↦ f y) τ 0 u t := rfl

/-- When a mild solution exists for `u`, `t ↦ controllabilityMap S B f τ t u` is a mild solution. -/
theorem isSemilinearCtrlMildSolution_controllabilityMap_of_exists
    {S : StronglyContinuousSemigroup X} {B : U →L[ℝ] X} {f : X → X} {τ : ℝ}
    {u : Lp U 2 (volume.restrict (Ioc 0 τ))}
    (hex : ∃ x, IsSemilinearCtrlMildSolution S B f τ u x) :
    IsSemilinearCtrlMildSolution S B f τ u (fun t ↦ controllabilityMap S B f τ t u) := by
  have hex' : ∃ x, SemilinearControl.IsSemilinearMildSolution S B (fun _ y _ ↦ f y) τ 0 u x := hex
  have hfun : (fun t ↦ controllabilityMap S B f τ t u) =
      SemilinearControl.semilinearMildSolution S B (fun _ y _ ↦ f y) τ 0 u := rfl
  rw [hfun, SemilinearControl.semilinearMildSolution_def, dite_eq_left hex']
  exact hex'.choose_spec

/-- Under `HasUniqueCtrlMildSolutionsOn`, `t ↦ controllabilityMap S B f τ t u` is a mild solution
for every `u ∈ U_set`. -/
theorem isSemilinearCtrlMildSolution_controllabilityMap
    {S : StronglyContinuousSemigroup X} {B : U →L[ℝ] X} {f : X → X} {τ : ℝ}
    {U_set : Set (Lp U 2 (volume.restrict (Ioc 0 τ)))}
    (hU : HasUniqueCtrlMildSolutionsOn S B f τ U_set)
    {u : Lp U 2 (volume.restrict (Ioc 0 τ))} (hu : u ∈ U_set) :
    IsSemilinearCtrlMildSolution S B f τ u (fun t ↦ controllabilityMap S B f τ t u) :=
  isSemilinearCtrlMildSolution_controllabilityMap_of_exists (hU.exists_solution hu)

/-- Under `HasUniqueCtrlMildSolutionsOn`, any mild solution `x` agrees with `controllabilityMap`
on `[0, τ]`. -/
theorem controllabilityMap_eq_of_isSemilinearCtrlMildSolution
    {S : StronglyContinuousSemigroup X} {B : U →L[ℝ] X} {f : X → X} {τ : ℝ}
    {U_set : Set (Lp U 2 (volume.restrict (Ioc 0 τ)))}
    (hU : HasUniqueCtrlMildSolutionsOn S B f τ U_set)
    {u : Lp U 2 (volume.restrict (Ioc 0 τ))} (hu : u ∈ U_set) {x : ℝ → X}
    (hx : IsSemilinearCtrlMildSolution S B f τ u x) {t : ℝ} (ht : t ∈ Icc 0 τ) :
    controllabilityMap S B f τ t u = x t :=
  hU.eqOn_of_isSemilinearCtrlMildSolution hu
    (isSemilinearCtrlMildSolution_controllabilityMap hU hu) hx ht

/-- Duhamel integral equation satisfied by `controllabilityMap S B f τ · u` on `[0, τ]`. -/
theorem controllabilityMap_eq_integral
    {S : StronglyContinuousSemigroup X} {B : U →L[ℝ] X} {f : X → X} {τ : ℝ}
    {U_set : Set (Lp U 2 (volume.restrict (Ioc 0 τ)))}
    (hU : HasUniqueCtrlMildSolutionsOn S B f τ U_set)
    {u : Lp U 2 (volume.restrict (Ioc 0 τ))} (hu : u ∈ U_set) {t : ℝ} (ht : t ∈ Icc 0 τ) :
    controllabilityMap S B f τ t u =
      ∫ s in (0 : ℝ)..t, S.realOperator (t - s) (f (controllabilityMap S B f τ s u) + B (u s)) :=
  (isSemilinearCtrlMildSolution_controllabilityMap hU hu).eq_integral ht

/-- Continuity of `t ↦ controllabilityMap S B f τ t u` on `[0, τ]` for `u ∈ U_set`. -/
theorem continuousOn_controllabilityMap_time
    {S : StronglyContinuousSemigroup X} {B : U →L[ℝ] X} {f : X → X} {τ : ℝ}
    {U_set : Set (Lp U 2 (volume.restrict (Ioc 0 τ)))}
    (hU : HasUniqueCtrlMildSolutionsOn S B f τ U_set)
    {u : Lp U 2 (volume.restrict (Ioc 0 τ))} (hu : u ∈ U_set) :
    ContinuousOn (fun t ↦ controllabilityMap S B f τ t u) (Icc 0 τ) :=
  (isSemilinearCtrlMildSolution_controllabilityMap hU hu).continuousOn

/-- At `t = 0`, `controllabilityMap S B f τ 0 u = 0` for `u ∈ U_set` and `0 ≤ τ`. -/
theorem controllabilityMap_zero_time
    {S : StronglyContinuousSemigroup X} {B : U →L[ℝ] X} {f : X → X} {τ : ℝ}
    {U_set : Set (Lp U 2 (volume.restrict (Ioc 0 τ)))}
    (hU : HasUniqueCtrlMildSolutionsOn S B f τ U_set) (hτ : 0 ≤ τ)
    {u : Lp U 2 (volume.restrict (Ioc 0 τ))} (hu : u ∈ U_set) :
    controllabilityMap S B f τ 0 u = 0 :=
  (isSemilinearCtrlMildSolution_controllabilityMap hU hu).apply_zero hτ

/-- When `f 0 = 0`, the zero input produces the zero trajectory `controllabilityMap S B f τ t 0 = 0`
for all `t ∈ [0, τ]`. -/
theorem controllabilityMap_zero_input
    {S : StronglyContinuousSemigroup X} {B : U →L[ℝ] X} {f : X → X} {τ : ℝ}
    {U_set : Set (Lp U 2 (volume.restrict (Ioc 0 τ)))}
    (hU : HasUniqueCtrlMildSolutionsOn S B f τ U_set) (hf0 : f 0 = 0)
    {t : ℝ} (ht : t ∈ Icc 0 τ) :
    controllabilityMap S B f τ t 0 = 0 := by
  have hzero : IsSemilinearCtrlMildSolution S B f τ
      (0 : Lp U 2 (volume.restrict (Ioc 0 τ))) 0 := by
    refine isSemilinearCtrlMildSolution_iff.mpr ⟨continuousOn_const, fun r hr ↦ ?_⟩
    rw [Pi.zero_apply, intervalIntegral.integral_of_le hr.1]
    symm
    have h0ae : ((0 : Lp U 2 (volume.restrict (Ioc 0 τ))) : ℝ → U) =ᵐ[volume.restrict (Ioc 0 r)]
        0 :=
      ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right hr.2)
        (Lp.coeFn_zero U 2 (volume.restrict (Ioc 0 τ)))
    refine integral_eq_zero_of_ae ?_
    filter_upwards [h0ae] with s hs
    change S.realOperator (r - s)
      (f 0 + B (((0 : Lp U 2 (volume.restrict (Ioc 0 τ))) : ℝ → U) s)) = 0
    rw [hs, Pi.zero_apply, hf0, map_zero, add_zero, map_zero]
  exact controllabilityMap_eq_of_isSemilinearCtrlMildSolution hU hU.zero_mem hzero ht

/-- Local exact controllability on `[0, τ]` within `U_set`: there exist open neighborhoods
`V₁ ⊆ U_set` of `0` in `L²(0, τ; U)` and `W₁` of `0` in `X` such that
`controllabilityMap S B f τ τ '' V₁ = W₁`. -/
@[expose] def IsLocallyExactlyControllableOn (S : StronglyContinuousSemigroup X) (B : U →L[ℝ] X)
    (f : X → X) (τ : ℝ) (U_set : Set (Lp U 2 (volume.restrict (Ioc 0 τ)))) : Prop :=
  ∃ V₁ W₁, IsOpen V₁ ∧ (0 : Lp U 2 (volume.restrict (Ioc 0 τ))) ∈ V₁ ∧ V₁ ⊆ U_set ∧
    IsOpen W₁ ∧ (0 : X) ∈ W₁ ∧ controllabilityMap S B f τ τ '' V₁ = W₁

theorem isLocallyExactlyControllableOn_def (S : StronglyContinuousSemigroup X) (B : U →L[ℝ] X)
    (f : X → X) (τ : ℝ) (U_set : Set (Lp U 2 (volume.restrict (Ioc 0 τ)))) :
    IsLocallyExactlyControllableOn S B f τ U_set =
      (∃ V₁ W₁, IsOpen V₁ ∧ (0 : Lp U 2 (volume.restrict (Ioc 0 τ))) ∈ V₁ ∧ V₁ ⊆ U_set ∧
        IsOpen W₁ ∧ (0 : X) ∈ W₁ ∧ controllabilityMap S B f τ τ '' V₁ = W₁) := rfl

@[simp, grind =]
theorem isLocallyExactlyControllableOn_iff {S : StronglyContinuousSemigroup X} {B : U →L[ℝ] X}
    {f : X → X} {τ : ℝ} {U_set : Set (Lp U 2 (volume.restrict (Ioc 0 τ)))} :
    IsLocallyExactlyControllableOn S B f τ U_set ↔
      ∃ V₁ W₁, IsOpen V₁ ∧ (0 : Lp U 2 (volume.restrict (Ioc 0 τ))) ∈ V₁ ∧ V₁ ⊆ U_set ∧
        IsOpen W₁ ∧ (0 : X) ∈ W₁ ∧ controllabilityMap S B f τ τ '' V₁ = W₁ := Iff.rfl

/-- Local exact controllability implies every target state in an open neighborhood of `0` is
reachable by some control `u ∈ U_set`. -/
theorem IsLocallyExactlyControllableOn.exists_nhds_zero_steerable
    {S : StronglyContinuousSemigroup X} {B : U →L[ℝ] X} {f : X → X} {τ : ℝ}
    {U_set : Set (Lp U 2 (volume.restrict (Ioc 0 τ)))}
    (hctrl : IsLocallyExactlyControllableOn S B f τ U_set) :
    ∃ W₁, IsOpen W₁ ∧ (0 : X) ∈ W₁ ∧
      ∀ x₁ ∈ W₁, ∃ u ∈ U_set, controllabilityMap S B f τ τ u = x₁ := by
  obtain ⟨V₁, W₁, _, _, hV₁U, hW₁_open, hW₁_zero, himg⟩ := hctrl
  refine ⟨W₁, hW₁_open, hW₁_zero, fun x₁ hx₁ ↦ ?_⟩
  rw [← himg] at hx₁
  obtain ⟨u, huV, rfl⟩ := hx₁
  exact ⟨u, hV₁U huV, rfl⟩

end ControlDefs

/-! ### Linearized exact controllability -/

section LinearControllability

variable {X U : Type*}
variable [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
variable [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- Exact controllability on `[0, τ]` of the linearized system `Δx'(t) = A Δx(t) + B Δu(t)`:
the linear reachability map `u ↦ ∫_0^τ S(τ - s) B u(s) ds` from `L²(0, τ; U)` to `X` is
surjective. -/
@[expose] def IsLinearlyExactlyControllableOn (S : StronglyContinuousSemigroup X) (B : U →L[ℝ] X)
    (τ : ℝ) : Prop :=
  Function.Surjective (SemilinearControl.linearReachMap S B (ContinuousLinearMap.id ℝ X) τ)

theorem isLinearlyExactlyControllableOn_def (S : StronglyContinuousSemigroup X) (B : U →L[ℝ] X)
    (τ : ℝ) :
    IsLinearlyExactlyControllableOn S B τ = Function.Surjective
      (SemilinearControl.linearReachMap S B (ContinuousLinearMap.id ℝ X) τ) := rfl

@[simp, grind =]
theorem isLinearlyExactlyControllableOn_iff {S : StronglyContinuousSemigroup X} {B : U →L[ℝ] X}
    {τ : ℝ} :
    IsLinearlyExactlyControllableOn S B τ ↔ Function.Surjective
      (SemilinearControl.linearReachMap S B (ContinuousLinearMap.id ℝ X) τ) := Iff.rfl

/-- Evaluation formula for `SemilinearControl.linearReachMap` with `L = id` when `0 ≤ τ`. -/
theorem linearReachMap_id_apply (S : StronglyContinuousSemigroup X) (B : U →L[ℝ] X)
    {τ : ℝ} (hτ : 0 ≤ τ) (u : Lp U 2 (volume.restrict (Ioc 0 τ))) :
    SemilinearControl.linearReachMap S B (ContinuousLinearMap.id ℝ X) τ u =
      ∫ s in (0 : ℝ)..τ, S.realOperator (τ - s) (B (u s)) := by
  rw [SemilinearControl.linearReachMap_apply S B (ContinuousLinearMap.id ℝ X) hτ u,
    ContinuousLinearMap.id_apply]

/-- For `0 ≤ τ` on Hilbert spaces, `IsLinearlyExactlyControllableOn S B τ` coincides with
`SemilinearControl.IsLinearlyPartiallyExactlyControllable S B (ContinuousLinearMap.id ℝ X) τ`. -/
theorem isLinearlyExactlyControllableOn_iff_isLinearlyPartiallyExactlyControllable
    [CompleteSpace U] {S : StronglyContinuousSemigroup X} {B : U →L[ℝ] X}
    {τ : ℝ} (hτ : 0 ≤ τ) :
    IsLinearlyExactlyControllableOn S B τ ↔
      SemilinearControl.IsLinearlyPartiallyExactlyControllable S B
        (ContinuousLinearMap.id ℝ X) τ :=
  (SemilinearControl.isLinearlyPartiallyExactlyControllable_iff_surjective S B
    (ContinuousLinearMap.id ℝ X) hτ).symm

end LinearControllability

/-! ### Nonlinearity regularity conditions (B1) and (B2) -/

section NonlinearityConditions

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Condition `(B1)`: on every bounded subset `B_set ⊆ X`, the first-order Fréchet remainder of
`f` satisfies a superlinear power bound
`‖f x₁ - f x₂ - fderiv ℝ f x₂ (x₁ - x₂)‖ ≤ α * ‖x₁ - x₂‖ ^ (1 + γ)` with `α, γ > 0`. -/
@[expose] def HasPowerRemainderBound (f : X → Y) : Prop :=
  ∀ B_set : Set X, Bornology.IsBounded B_set →
    ∃ α γ : ℝ, 0 < α ∧ 0 < γ ∧ ∀ x₁ ∈ B_set, ∀ x₂ ∈ B_set,
      ‖f x₁ - f x₂ - fderiv ℝ f x₂ (x₁ - x₂)‖ ≤ α * ‖x₁ - x₂‖ ^ (1 + γ)

theorem hasPowerRemainderBound_def (f : X → Y) :
    HasPowerRemainderBound f = (∀ B_set : Set X, Bornology.IsBounded B_set →
      ∃ α γ : ℝ, 0 < α ∧ 0 < γ ∧ ∀ x₁ ∈ B_set, ∀ x₂ ∈ B_set,
        ‖f x₁ - f x₂ - fderiv ℝ f x₂ (x₁ - x₂)‖ ≤ α * ‖x₁ - x₂‖ ^ (1 + γ)) := rfl

@[simp, grind =]
theorem hasPowerRemainderBound_iff {f : X → Y} :
    HasPowerRemainderBound f ↔ ∀ B_set : Set X, Bornology.IsBounded B_set →
      ∃ α γ : ℝ, 0 < α ∧ 0 < γ ∧ ∀ x₁ ∈ B_set, ∀ x₂ ∈ B_set,
        ‖f x₁ - f x₂ - fderiv ℝ f x₂ (x₁ - x₂)‖ ≤ α * ‖x₁ - x₂‖ ^ (1 + γ) := Iff.rfl

/-- Specialization of `HasPowerRemainderBound` to a closed ball `Metric.closedBall x₀ R`. -/
theorem HasPowerRemainderBound.exists_bound_on_closedBall {f : X → Y}
    (hf : HasPowerRemainderBound f) (x₀ : X) (R : ℝ) :
    ∃ α γ : ℝ, 0 < α ∧ 0 < γ ∧
      ∀ x₁ ∈ Metric.closedBall x₀ R, ∀ x₂ ∈ Metric.closedBall x₀ R,
        ‖f x₁ - f x₂ - fderiv ℝ f x₂ (x₁ - x₂)‖ ≤ α * ‖x₁ - x₂‖ ^ (1 + γ) :=
  hf (Metric.closedBall x₀ R) Metric.isBounded_closedBall

/-- Condition `(B2)`: the Fréchet derivative `fderiv ℝ f` is locally Lipschitz continuous. -/
@[expose] def HasLocallyLipschitzFDeriv (f : X → Y) : Prop :=
  LocallyLipschitz (fderiv ℝ f)

theorem hasLocallyLipschitzFDeriv_def (f : X → Y) :
    HasLocallyLipschitzFDeriv f = LocallyLipschitz (fderiv ℝ f) := rfl

@[simp, grind =]
theorem hasLocallyLipschitzFDeriv_iff {f : X → Y} :
    HasLocallyLipschitzFDeriv f ↔ LocallyLipschitz (fderiv ℝ f) := Iff.rfl

/-- Condition `(B2)` implies continuity of `fderiv ℝ f`. -/
theorem HasLocallyLipschitzFDeriv.continuous_fderiv {f : X → Y}
    (hf : HasLocallyLipschitzFDeriv f) : Continuous (fderiv ℝ f) :=
  hf.continuous

/-- A Fréchet differentiable map satisfying `(B2)` is continuously Fréchet differentiable. -/
theorem HasLocallyLipschitzFDeriv.isContFrechetDifferentiable {f : X → Y}
    (hdiff : IsFrechetDifferentiable f) (hf : HasLocallyLipschitzFDeriv f) :
    IsContFrechetDifferentiable f :=
  ⟨hdiff, hf.continuous⟩

end NonlinearityConditions

end Papers.arxiv_2005_12625
