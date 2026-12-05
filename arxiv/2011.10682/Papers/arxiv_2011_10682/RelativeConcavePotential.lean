module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bolin Gao, Lacra Pavel, "Continuous-Time
   Convergence Rates in Potential and Monotone Games", arXiv:2011.10682v3,
   https://arxiv.org/abs/2011.10682, DOI: https://doi.org/10.1137/20m1381873. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_10682.RelativeMonotoneGame

import TauCeti.Analysis.Convex.Strong

/-!
# First-Order and Bregman-Relative Concavity of Potential Functions

This module formalizes the potential-concavity notions from Section 5 of Gao and Pavel
(`arXiv:2011.10682v3`):

1. First-order concavity, strong concavity, and weak concavity (`IsFirstOrderConcavePotentialOn`,
   `IsFirstOrderStronglyConcavePotentialOn`, `IsFirstOrderWeaklyConcavePotentialOn`) and their
   equivalences with `ConcaveOn` / `StrongConcaveOn`.
2. Bregman-relative strong and weak concavity (`IsRelStronglyConcavePotentialOn`,
   `IsRelWeaklyConcavePotentialOn`), their additive characterization (`P + η * h` concave),
   and transfer from Euclidean strong/weak concavity via `IsSmoothGradientOn` / `StrongConvexOn`.
3. Bridges to relative monotonicity of `gradient P` and stationary Bregman optimality gaps, plus
   nontrivial separation witnesses.

## Main declarations

- `Papers.arxiv_2011_10682.IsFirstOrderConcavePotentialOn`,
  `Papers.arxiv_2011_10682.IsFirstOrderStronglyConcavePotentialOn`,
  `Papers.arxiv_2011_10682.IsFirstOrderWeaklyConcavePotentialOn`,
  `Papers.arxiv_2011_10682.isFirstOrderConcavePotentialOn_self_iff_concaveOn`,
  `Papers.arxiv_2011_10682.isFirstOrderStronglyConcavePotentialOn_self_iff_strongConcaveOn`:
  first-order potential concavity predicates and equivalences.
- `Papers.arxiv_2011_10682.IsRelStronglyConcavePotentialOn`,
  `Papers.arxiv_2011_10682.IsRelWeaklyConcavePotentialOn`,
  `Papers.arxiv_2011_10682.isRelWeaklyConcavePotentialOn_iff_concaveOn_sub`,
  `Papers.arxiv_2011_10682.isRelStronglyConcavePotentialOn_iff_concaveOn_add`: Bregman-relative
  potential concavity and additive characterizations.
- `Papers.arxiv_2011_10682.IsSmoothGradientOn.bregmanDivergence_le`,
  `IsFirstOrderStronglyConcavePotentialOn.isRelStronglyConcavePotentialOn`,
  `IsFirstOrderWeaklyConcavePotentialOn.isRelWeaklyConcavePotentialOn`,
  `IsRelStronglyConcavePotentialOn.isRelStronglyMonotoneGameOn_gradient`,
  `IsRelWeaklyConcavePotentialOn.isRelHypoMonotoneGameOn_gradient`,
  `IsRelStronglyConcavePotentialOn.mul_bregmanDivergence_le_sub`:
  smoothness descent bound, relative concavity transfer, gradient monotonicity bridges, and
  stationary optimality gap.

## Source correspondence

Anchored to `Continuous_Time_Rates_In_Potential_Monotone_Game.tex`:

- Section 5, Definitions 5.1–5.2, Equation (5.1), and Remark 5.4:
  `IsFirstOrderConcavePotentialOn`,
  `IsFirstOrderStronglyConcavePotentialOn`, `IsFirstOrderWeaklyConcavePotentialOn`,
  `isFirstOrderConcavePotentialOn_self_iff_concaveOn`,
  `isFirstOrderStronglyConcavePotentialOn_self_iff_strongConcaveOn`,
  `IsRelStronglyConcavePotentialOn`, `IsRelWeaklyConcavePotentialOn`,
  `isRelStronglyConcavePotentialOn_iff_concaveOn_add`,
  `IsFirstOrderStronglyConcavePotentialOn.isRelStronglyConcavePotentialOn`,
  `IsFirstOrderWeaklyConcavePotentialOn.isRelWeaklyConcavePotentialOn`,
  `IsRelStronglyConcavePotentialOn.isRelStronglyMonotoneGameOn_gradient`,
  `IsRelWeaklyConcavePotentialOn.isRelHypoMonotoneGameOn_gradient`,
  `IsRelStronglyConcavePotentialOn.mul_bregmanDivergence_le_sub`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2011_10682

open Set

/-! ### Section 5.0: First-Order and Relatively Concave Potentials -/

section FirstOrderConcavePotentials

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- First-order concave potential predicate for `P : F → ℝ` across evaluation set `Ω` and gradient
anchor set `D`: `P x ≤ P y + inner ℝ (gradient P y) (x - y)` for all `x ∈ Ω` and `y ∈ D`. -/
def IsFirstOrderConcavePotentialOn (Ω D : Set F) (P : F → ℝ) : Prop :=
  ∀ x ∈ Ω, ∀ y ∈ D, P x ≤ P y + inner ℝ (gradient P y) (x - y)

/-- Definitional equality for `IsFirstOrderConcavePotentialOn`. -/
theorem isFirstOrderConcavePotentialOn_def (Ω D : Set F) (P : F → ℝ) :
    IsFirstOrderConcavePotentialOn Ω D P =
      (∀ x ∈ Ω, ∀ y ∈ D, P x ≤ P y + inner ℝ (gradient P y) (x - y)) := rfl

/-- Logical characterization of `IsFirstOrderConcavePotentialOn`. -/
@[simp, grind =]
theorem isFirstOrderConcavePotentialOn_iff {Ω D : Set F} {P : F → ℝ} :
    IsFirstOrderConcavePotentialOn Ω D P ↔
      ∀ x ∈ Ω, ∀ y ∈ D, P x ≤ P y + inner ℝ (gradient P y) (x - y) := Iff.rfl

/-- First-order `η`-strongly concave potential predicate across evaluation set `Ω` and gradient
anchor set `D`: `0 < η` and `P x ≤ P y + inner ℝ (gradient P y) (x - y) - (η / 2) * ‖x - y‖ ^ 2`
for all `x ∈ Ω, y ∈ D`. -/
def IsFirstOrderStronglyConcavePotentialOn (Ω D : Set F) (η : ℝ) (P : F → ℝ) : Prop :=
  0 < η ∧ ∀ x ∈ Ω, ∀ y ∈ D, P x ≤ P y + inner ℝ (gradient P y) (x - y) - (η / 2) * ‖x - y‖ ^ 2

/-- Definitional equality for `IsFirstOrderStronglyConcavePotentialOn`. -/
theorem isFirstOrderStronglyConcavePotentialOn_def (Ω D : Set F) (η : ℝ) (P : F → ℝ) :
    IsFirstOrderStronglyConcavePotentialOn Ω D η P =
      (0 < η ∧ ∀ x ∈ Ω, ∀ y ∈ D,
        P x ≤ P y + inner ℝ (gradient P y) (x - y) - (η / 2) * ‖x - y‖ ^ 2) := rfl

/-- Logical characterization of `IsFirstOrderStronglyConcavePotentialOn`. -/
@[simp, grind =]
theorem isFirstOrderStronglyConcavePotentialOn_iff {Ω D : Set F} {η : ℝ} {P : F → ℝ} :
    IsFirstOrderStronglyConcavePotentialOn Ω D η P ↔
      0 < η ∧ ∀ x ∈ Ω, ∀ y ∈ D,
        P x ≤ P y + inner ℝ (gradient P y) (x - y) - (η / 2) * ‖x - y‖ ^ 2 := Iff.rfl

/-- Every first-order strongly concave potential satisfies `IsFirstOrderConcavePotentialOn`. -/
theorem IsFirstOrderStronglyConcavePotentialOn.isFirstOrderConcavePotentialOn
    {Ω D : Set F} {η : ℝ} {P : F → ℝ} (hP : IsFirstOrderStronglyConcavePotentialOn Ω D η P) :
    IsFirstOrderConcavePotentialOn Ω D P := fun x hx y hy ↦ by
  have h1 := hP.2 x hx y hy
  have hnn : 0 ≤ (η / 2) * ‖x - y‖ ^ 2 := mul_nonneg (div_nonneg hP.1.le zero_le_two) (sq_nonneg _)
  linarith

/-- First-order `μ`-weakly concave potential predicate across evaluation set `Ω` and gradient
anchor set `D` (for arbitrary `μ : ℝ`):
`P x ≤ P y + inner ℝ (gradient P y) (x - y) + (μ / 2) * ‖x - y‖ ^ 2` for all `x ∈ Ω, y ∈ D`. -/
def IsFirstOrderWeaklyConcavePotentialOn (Ω D : Set F) (μ : ℝ) (P : F → ℝ) : Prop :=
  ∀ x ∈ Ω, ∀ y ∈ D, P x ≤ P y + inner ℝ (gradient P y) (x - y) + (μ / 2) * ‖x - y‖ ^ 2

/-- Definitional equality for `IsFirstOrderWeaklyConcavePotentialOn`. -/
theorem isFirstOrderWeaklyConcavePotentialOn_def (Ω D : Set F) (μ : ℝ) (P : F → ℝ) :
    IsFirstOrderWeaklyConcavePotentialOn Ω D μ P =
      (∀ x ∈ Ω, ∀ y ∈ D, P x ≤ P y + inner ℝ (gradient P y) (x - y) + (μ / 2) * ‖x - y‖ ^ 2) := rfl

/-- Logical characterization of `IsFirstOrderWeaklyConcavePotentialOn`. -/
@[simp, grind =]
theorem isFirstOrderWeaklyConcavePotentialOn_iff {Ω D : Set F} {μ : ℝ} {P : F → ℝ} :
    IsFirstOrderWeaklyConcavePotentialOn Ω D μ P ↔
      ∀ x ∈ Ω, ∀ y ∈ D, P x ≤ P y + inner ℝ (gradient P y) (x - y) + (μ / 2) * ‖x - y‖ ^ 2 :=
  Iff.rfl

/-- `0`-weak concavity coincides with `IsFirstOrderConcavePotentialOn`. -/
theorem isFirstOrderWeaklyConcavePotentialOn_zero_iff {Ω D : Set F} {P : F → ℝ} :
    IsFirstOrderWeaklyConcavePotentialOn Ω D 0 P ↔ IsFirstOrderConcavePotentialOn Ω D P := by
  simp [IsFirstOrderWeaklyConcavePotentialOn, IsFirstOrderConcavePotentialOn]

/-- `IsFirstOrderStronglyConcavePotentialOn Ω D η P` is equivalent to `0 < η` and `(-η)`-weak
concavity. -/
theorem isFirstOrderStronglyConcavePotentialOn_iff_isFirstOrderWeaklyConcavePotentialOn_neg
    {Ω D : Set F} {η : ℝ} {P : F → ℝ} :
    IsFirstOrderStronglyConcavePotentialOn Ω D η P ↔
      0 < η ∧ IsFirstOrderWeaklyConcavePotentialOn Ω D (-η) P := by
  rw [isFirstOrderStronglyConcavePotentialOn_iff, isFirstOrderWeaklyConcavePotentialOn_iff]
  refine and_congr_right fun _ ↦ forall₄_congr fun _ _ _ _ ↦ ?_; ring_nf

/-- Every `m`-strongly concave function `P` on `Ω` satisfies `(-m)`-weak first-order concavity
across `x ∈ Ω` and differentiable anchors `y ∈ D ⊆ Ω`. -/
theorem isFirstOrderWeaklyConcavePotentialOn_neg_of_strongConcaveOn
    {Ω D : Set F} {m : ℝ} {P : F → ℝ} (hP : StrongConcaveOn Ω m P) (hsub : D ⊆ Ω)
    (hdiff : ∀ y ∈ D, DifferentiableAt ℝ P y) :
    IsFirstOrderWeaklyConcavePotentialOn Ω D (-m) P := by
  have hconv : StrongConvexOn Ω m (-P) := hP.neg
  intro x hx y hy
  have hfP : HasFDerivAt P (InnerProductSpace.toDual ℝ F (gradient P y)) y :=
    (hdiff y hy).hasGradientAt.hasFDerivAt
  have htan := _root_.StrongConvexOn.add_add_le_of_hasFDerivWithinAt hconv (hsub hy) hx
    hfP.neg.hasFDerivWithinAt
  simp only [Pi.neg_apply, neg_apply, InnerProductSpace.toDual_apply_apply] at htan
  linarith

/-- Every concave function `P` on `Ω` satisfies `IsFirstOrderConcavePotentialOn Ω D P` on any
`D ⊆ Ω` where `P` is Fréchet differentiable. -/
theorem isFirstOrderConcavePotentialOn_of_concaveOn {Ω D : Set F} {P : F → ℝ}
    (hP : ConcaveOn ℝ Ω P) (hsub : D ⊆ Ω) (hdiff : ∀ y ∈ D, DifferentiableAt ℝ P y) :
    IsFirstOrderConcavePotentialOn Ω D P := by
  simpa using isFirstOrderWeaklyConcavePotentialOn_neg_of_strongConcaveOn
    (strongConcaveOn_zero.mpr hP) hsub hdiff

/-- Every `η`-strongly concave (`0 < η`) function `P` on `Ω` satisfies
`IsFirstOrderStronglyConcavePotentialOn Ω D η P` on any `D ⊆ Ω` where `P` is differentiable. -/
theorem isFirstOrderStronglyConcavePotentialOn_of_strongConcaveOn
    {Ω D : Set F} {η : ℝ} {P : F → ℝ} (hP : StrongConcaveOn Ω η P) (hη : 0 < η) (hsub : D ⊆ Ω)
    (hdiff : ∀ y ∈ D, DifferentiableAt ℝ P y) :
    IsFirstOrderStronglyConcavePotentialOn Ω D η P :=
  isFirstOrderStronglyConcavePotentialOn_iff_isFirstOrderWeaklyConcavePotentialOn_neg.mpr
    ⟨hη, isFirstOrderWeaklyConcavePotentialOn_neg_of_strongConcaveOn hP hsub hdiff⟩

/-- On a convex set `Ω` where `P` is Fréchet differentiable, `IsFirstOrderConcavePotentialOn Ω Ω P`
is equivalent to `ConcaveOn ℝ Ω P`. -/
theorem isFirstOrderConcavePotentialOn_self_iff_concaveOn {Ω : Set F} {P : F → ℝ}
    (hΩ : Convex ℝ Ω) (hdiff : ∀ y ∈ Ω, DifferentiableAt ℝ P y) :
    IsFirstOrderConcavePotentialOn Ω Ω P ↔ ConcaveOn ℝ Ω P := by
  refine ⟨fun hfirst ↦ ?_,
    fun hconc ↦ isFirstOrderConcavePotentialOn_of_concaveOn hconc Subset.rfl hdiff⟩
  have hneg_conv : ConvexOn ℝ Ω (-P) := by
    rw [convexOn_iff_tangent_le_of_hasFDerivWithinAt hΩ (fun y hy ↦ by
      have hf : HasFDerivAt P _ y := (hdiff y hy).hasGradientAt.hasFDerivAt
      exact hf.neg.hasFDerivWithinAt)]
    intro x hx y hy
    have h := hfirst x hx y hy
    simp only [Pi.neg_apply, neg_apply, InnerProductSpace.toDual_apply_apply]; linarith
  simpa using hneg_conv.neg

/-- On a convex set `Ω` where `P` is Fréchet differentiable,
`IsFirstOrderStronglyConcavePotentialOn Ω Ω η P` is equivalent to
`0 < η ∧ StrongConcaveOn Ω η P`. -/
theorem isFirstOrderStronglyConcavePotentialOn_self_iff_strongConcaveOn {Ω : Set F} {η : ℝ}
    {P : F → ℝ} (hΩ : Convex ℝ Ω) (hdiff : ∀ y ∈ Ω, DifferentiableAt ℝ P y) :
    IsFirstOrderStronglyConcavePotentialOn Ω Ω η P ↔ 0 < η ∧ StrongConcaveOn Ω η P := by
  refine ⟨fun ⟨hη, hfirst⟩ ↦ ⟨hη, ?_⟩, fun ⟨hη, hstr⟩ ↦
    isFirstOrderStronglyConcavePotentialOn_of_strongConcaveOn hstr hη Subset.rfl hdiff⟩
  have hneg_str : StrongConvexOn Ω η (-P) := by
    rw [strongConvexOn_iff_tangent_le_of_hasFDerivWithinAt hΩ (fun y hy ↦ by
      have hf : HasFDerivAt P _ y := (hdiff y hy).hasGradientAt.hasFDerivAt
      exact hf.neg.hasFDerivWithinAt)]
    intro x hx y hy
    have h := hfirst x hx y hy
    simp only [Pi.neg_apply, neg_apply, InnerProductSpace.toDual_apply_apply]; linarith
  have hconc : UniformConcaveOn Ω (fun r ↦ η / 2 * r ^ 2) (- -P) := hneg_str.neg
  simpa [StrongConcaveOn] using hconc

end FirstOrderConcavePotentials

section RelativeConcavePotentials

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- `η`-relatively strongly concave potential on `D` with respect to reference function `h`:
`0 < η` and `P x ≤ P y + inner ℝ (gradient P y) (x - y) - η * bregmanDivergence h x y` for all
`x, y ∈ D`. -/
def IsRelStronglyConcavePotentialOn (D : Set F) (η : ℝ) (h P : F → ℝ) : Prop :=
  0 < η ∧ ∀ x ∈ D, ∀ y ∈ D, P x ≤ P y + inner ℝ (gradient P y) (x - y) - η * bregmanDivergence h x y

/-- Definitional equality for `IsRelStronglyConcavePotentialOn`. -/
theorem isRelStronglyConcavePotentialOn_def (D : Set F) (η : ℝ) (h P : F → ℝ) :
    IsRelStronglyConcavePotentialOn D η h P = (0 < η ∧ ∀ x ∈ D, ∀ y ∈ D,
      P x ≤ P y + inner ℝ (gradient P y) (x - y) - η * bregmanDivergence h x y) := rfl

/-- Logical characterization of `IsRelStronglyConcavePotentialOn`. -/
@[simp, grind =]
theorem isRelStronglyConcavePotentialOn_iff {D : Set F} {η : ℝ} {h P : F → ℝ} :
    IsRelStronglyConcavePotentialOn D η h P ↔ 0 < η ∧ ∀ x ∈ D, ∀ y ∈ D,
      P x ≤ P y + inner ℝ (gradient P y) (x - y) - η * bregmanDivergence h x y := Iff.rfl

/-- `μ`-relatively weakly concave potential on `D` with respect to reference function `h`:
`P x ≤ P y + inner ℝ (gradient P y) (x - y) + μ * bregmanDivergence h x y` for all `x, y ∈ D`. -/
def IsRelWeaklyConcavePotentialOn (D : Set F) (μ : ℝ) (h P : F → ℝ) : Prop :=
  ∀ x ∈ D, ∀ y ∈ D, P x ≤ P y + inner ℝ (gradient P y) (x - y) + μ * bregmanDivergence h x y

/-- Definitional equality for `IsRelWeaklyConcavePotentialOn`. -/
theorem isRelWeaklyConcavePotentialOn_def (D : Set F) (μ : ℝ) (h P : F → ℝ) :
    IsRelWeaklyConcavePotentialOn D μ h P = (∀ x ∈ D, ∀ y ∈ D,
      P x ≤ P y + inner ℝ (gradient P y) (x - y) + μ * bregmanDivergence h x y) := rfl

/-- Logical characterization of `IsRelWeaklyConcavePotentialOn`. -/
@[simp, grind =]
theorem isRelWeaklyConcavePotentialOn_iff {D : Set F} {μ : ℝ} {h P : F → ℝ} :
    IsRelWeaklyConcavePotentialOn D μ h P ↔ ∀ x ∈ D, ∀ y ∈ D,
      P x ≤ P y + inner ℝ (gradient P y) (x - y) + μ * bregmanDivergence h x y := Iff.rfl

/-- `0`-relative weak concavity coincides with `IsFirstOrderConcavePotentialOn D D P`. -/
theorem isRelWeaklyConcavePotentialOn_zero_iff {D : Set F} {h P : F → ℝ} :
    IsRelWeaklyConcavePotentialOn D 0 h P ↔ IsFirstOrderConcavePotentialOn D D P := by
  simp [IsRelWeaklyConcavePotentialOn, IsFirstOrderConcavePotentialOn]

/-- `IsRelStronglyConcavePotentialOn D η h P` is equivalent to `0 < η` and `(-η)`-relative weak
concavity. -/
theorem isRelStronglyConcavePotentialOn_iff_isRelWeaklyConcavePotentialOn_neg
    {D : Set F} {η : ℝ} {h P : F → ℝ} :
    IsRelStronglyConcavePotentialOn D η h P ↔ 0 < η ∧ IsRelWeaklyConcavePotentialOn D (-η) h P := by
  rw [isRelStronglyConcavePotentialOn_iff, isRelWeaklyConcavePotentialOn_iff]
  refine and_congr_right fun _ ↦ forall₄_congr fun _ _ _ _ ↦ ?_; ring_nf

/-- Every `η`-relatively strongly concave potential is `(-η)`-relatively weakly concave. -/
theorem IsRelStronglyConcavePotentialOn.isRelWeaklyConcavePotentialOn_neg
    {D : Set F} {η : ℝ} {h P : F → ℝ} (hP : IsRelStronglyConcavePotentialOn D η h P) :
    IsRelWeaklyConcavePotentialOn D (-η) h P :=
  (isRelStronglyConcavePotentialOn_iff_isRelWeaklyConcavePotentialOn_neg.mp hP).2

/-- Additive concavity characterization of `IsRelWeaklyConcavePotentialOn`. -/
theorem isRelWeaklyConcavePotentialOn_iff_concaveOn_sub {D : Set F} {μ : ℝ} {h P : F → ℝ}
    (hD : Convex ℝ D) (hP : ∀ x ∈ D, DifferentiableAt ℝ P x)
    (hh : ∀ x ∈ D, DifferentiableAt ℝ h x) :
    IsRelWeaklyConcavePotentialOn D μ h P ↔ ConcaveOn ℝ D (fun x ↦ P x - μ * h x) := by
  have hgrad_sub : ∀ y ∈ D,
      HasGradientAt (fun x ↦ P x - μ * h x) (gradient P y - μ • gradient h y) y := fun y hy ↦ by
    have hfP : HasFDerivAt P _ y := (hP y hy).hasGradientAt.hasFDerivAt
    have hfh : HasFDerivAt h _ y := (hh y hy).hasGradientAt.hasFDerivAt
    rw [hasGradientAt_iff_hasFDerivAt, map_sub, map_smul]; exact hfP.sub (hfh.const_mul μ)
  rw [← isFirstOrderConcavePotentialOn_self_iff_concaveOn hD
      (fun y hy ↦ (hgrad_sub y hy).differentiableAt),
    isRelWeaklyConcavePotentialOn_iff, isFirstOrderConcavePotentialOn_iff]
  refine forall₄_congr fun x _ y hy ↦ ?_
  rw [(hgrad_sub y hy).gradient, bregmanDivergence_eq_inner_gradient (hh y hy) x,
    inner_sub_left, real_inner_smul_left]; constructor <;> intro hineq <;> linarith

/-- Additive concavity characterization of `IsRelStronglyConcavePotentialOn`. -/
theorem isRelStronglyConcavePotentialOn_iff_concaveOn_add {D : Set F} {η : ℝ} {h P : F → ℝ}
    (hD : Convex ℝ D) (hP : ∀ x ∈ D, DifferentiableAt ℝ P x)
    (hh : ∀ x ∈ D, DifferentiableAt ℝ h x) :
    IsRelStronglyConcavePotentialOn D η h P ↔ 0 < η ∧ ConcaveOn ℝ D (fun x ↦ P x + η * h x) := by
  rw [isRelStronglyConcavePotentialOn_iff_isRelWeaklyConcavePotentialOn_neg,
    isRelWeaklyConcavePotentialOn_iff_concaveOn_sub hD hP hh]
  have hfun : (fun x ↦ P x - -η * h x) = fun x ↦ P x + η * h x := by ext x; ring
  rw [hfun]

/-- Euclidean specialization of `IsRelStronglyConcavePotentialOn` for `x ↦ (1 / 2) * ‖x‖ ^ 2`. -/
theorem isRelStronglyConcavePotentialOn_half_norm_sq_iff {D : Set F} {η : ℝ} {P : F → ℝ} :
    IsRelStronglyConcavePotentialOn D η (fun x : F ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) P ↔
      IsFirstOrderStronglyConcavePotentialOn D D η P := by
  rw [isRelStronglyConcavePotentialOn_iff, isFirstOrderStronglyConcavePotentialOn_iff]
  refine and_congr_right fun _ ↦ forall₄_congr fun x _ y _ ↦ ?_
  rw [bregmanDivergence_half_norm_sq]; ring_nf

/-- Euclidean specialization of `IsRelWeaklyConcavePotentialOn` for `x ↦ (1 / 2) * ‖x‖ ^ 2`. -/
theorem isRelWeaklyConcavePotentialOn_half_norm_sq_iff {D : Set F} {μ : ℝ} {P : F → ℝ} :
    IsRelWeaklyConcavePotentialOn D μ (fun x : F ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) P ↔
      IsFirstOrderWeaklyConcavePotentialOn D D μ P := by
  rw [isRelWeaklyConcavePotentialOn_iff, isFirstOrderWeaklyConcavePotentialOn_iff]
  refine forall₄_congr fun x _ y _ ↦ ?_; rw [bregmanDivergence_half_norm_sq]; ring_nf

/-- Quadratic upper bound `bregmanDivergence h x y ≤ (ℓ / 2) * ‖x - y‖ ^ 2` under
`IsSmoothGradientOn D ℓ h`. -/
theorem IsSmoothGradientOn.bregmanDivergence_le {D : Set F} {ℓ : ℝ} {h : F → ℝ}
    (hsmooth : IsSmoothGradientOn D ℓ h) (hD : Convex ℝ D) (hℓ : 0 ≤ ℓ)
    (hh : ∀ z ∈ D, DifferentiableAt ℝ h z) {x y : F} (hx : x ∈ D) (hy : y ∈ D) :
    bregmanDivergence h x y ≤ (ℓ / 2) * ‖x - y‖ ^ 2 := by
  let f' : F → F →L[ℝ] ℝ := fun z ↦ InnerProductSpace.toDual ℝ F (gradient h z)
  have hf' : ∀ z ∈ D, HasFDerivWithinAt h (f' z) D z :=
    fun z hz ↦ (hh z hz).hasGradientAt.hasFDerivAt.hasFDerivWithinAt
  have hL : ∀ u ∈ D, ∀ v ∈ D, ‖f' u - f' v‖ ≤ ℓ * ‖u - v‖ := fun u hu v hv ↦
    ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hℓ (norm_nonneg _)) fun w ↦ by
      have hsub : (f' u - f' v) w = inner ℝ (gradient h u - gradient h v) w := by
        simp [f', inner_sub_left]
      rw [hsub, Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hsmooth u hu v hv) (norm_nonneg _))
  have hdesc := le_add_fderiv_add_div_two hD hf' hL hx hy
  rw [bregmanDivergence_eq_inner_gradient (hh y hy) x]
  simp only [f', InnerProductSpace.toDual_apply_apply] at hdesc; linarith

/-- Every first-order `η`-strongly concave potential `P` on convex `D` is `(η / ℓ)`-relatively
strongly concave with respect to any differentiable `ℓ`-smooth potential `h` (`0 < ℓ`). -/
theorem IsFirstOrderStronglyConcavePotentialOn.isRelStronglyConcavePotentialOn
    {D : Set F} {η ℓ : ℝ} {h P : F → ℝ}
    (hP : IsFirstOrderStronglyConcavePotentialOn D D η P) (hD : Convex ℝ D)
    (hh : ∀ z ∈ D, DifferentiableAt ℝ h z) (hℓ : 0 < ℓ) (hsmooth : IsSmoothGradientOn D ℓ h) :
    IsRelStronglyConcavePotentialOn D (η / ℓ) h P := by
  refine ⟨div_pos hP.1 hℓ, fun x hx y hy ↦ ?_⟩
  have hstr := hP.2 x hx y hy
  have hbreg := hsmooth.bregmanDivergence_le hD hℓ.le hh hx hy
  have hscale : (η / ℓ) * bregmanDivergence h x y ≤ (η / 2) * ‖x - y‖ ^ 2 := by
    calc (η / ℓ) * bregmanDivergence h x y
        ≤ (η / ℓ) * ((ℓ / 2) * ‖x - y‖ ^ 2) := mul_le_mul_of_nonneg_left hbreg (div_pos hP.1 hℓ).le
      _ = (η / 2) * ‖x - y‖ ^ 2 := by field_simp [hℓ.ne']
  linarith

/-- Every first-order `μ`-weakly concave potential `P` (`0 ≤ μ`) on `D ⊆ Ω` is `(μ / ρ)`-relatively
weakly concave with respect to any differentiable `ρ`-strongly convex potential `h` (`0 < ρ`). -/
theorem IsFirstOrderWeaklyConcavePotentialOn.isRelWeaklyConcavePotentialOn
    {Ω D : Set F} {μ ρ : ℝ} {h P : F → ℝ}
    (hP : IsFirstOrderWeaklyConcavePotentialOn D D μ P) (hμ : 0 ≤ μ) (hsub : D ⊆ Ω)
    (hρ : 0 < ρ) (hstrong : StrongConvexOn Ω ρ h) (hh : ∀ z ∈ D, DifferentiableAt ℝ h z) :
    IsRelWeaklyConcavePotentialOn D (μ / ρ) h P := fun x hx y hy ↦ by
  have hweak := hP x hx y hy
  have hbreg := half_mul_norm_sub_sq_le_bregmanDivergence_of_strongConvexOn hstrong
    (hsub hx) (hsub hy) (hh y hy)
  have hscale : (μ / 2) * ‖x - y‖ ^ 2 ≤ (μ / ρ) * bregmanDivergence h x y := by
    calc (μ / 2) * ‖x - y‖ ^ 2 = (μ / ρ) * ((ρ / 2) * ‖x - y‖ ^ 2) := by field_simp [hρ.ne']
      _ ≤ (μ / ρ) * bregmanDivergence h x y := mul_le_mul_of_nonneg_left hbreg (div_nonneg hμ hρ.le)
  linarith

/-- If `P` is `μ`-relatively weakly concave on `D` wrt `h`, then `gradient P` is `μ`-relatively
hypo-monotone on `D` wrt `h`. -/
theorem IsRelWeaklyConcavePotentialOn.isRelHypoMonotoneGameOn_gradient
    {D : Set F} {μ : ℝ} {h P : F → ℝ} (hP : IsRelWeaklyConcavePotentialOn D μ h P) :
    IsRelHypoMonotoneGameOn D μ h (gradient P) := fun x hx y hy ↦ by
  have h1 := hP x hx y hy; have h2 := hP y hy x hx
  have hyx : y - x = -(x - y) := by abel
  rw [hyx, inner_neg_right] at h2; rw [inner_sub_left]; linarith

/-- If `P` is `η`-relatively strongly concave on `D` wrt `h`, then `gradient P` is `η`-relatively
strongly monotone on `D` wrt `h`. -/
theorem IsRelStronglyConcavePotentialOn.isRelStronglyMonotoneGameOn_gradient
    {D : Set F} {η : ℝ} {h P : F → ℝ} (hP : IsRelStronglyConcavePotentialOn D η h P) :
    IsRelStronglyMonotoneGameOn D η h (gradient P) :=
  isRelStronglyMonotoneGameOn_iff_isRelHypoMonotoneGameOn_neg.mpr
    ⟨hP.1, hP.isRelWeaklyConcavePotentialOn_neg.isRelHypoMonotoneGameOn_gradient⟩

/-- Stationary-point Bregman optimality gap for `IsRelStronglyConcavePotentialOn`. -/
theorem IsRelStronglyConcavePotentialOn.mul_bregmanDivergence_le_sub
    {D : Set F} {η : ℝ} {h P : F → ℝ} (hP : IsRelStronglyConcavePotentialOn D η h P)
    {x xStar : F} (hx : x ∈ D) (hxStar : xStar ∈ D)
    (hopt : inner ℝ (gradient P xStar) (x - xStar) ≤ 0) :
    η * bregmanDivergence h x xStar ≤ P xStar - P x := by linarith [hP.2 x hx xStar hxStar]

private lemma hasGradientAt_neg_half_norm_sq (y : F) :
    HasGradientAt (fun z : F ↦ -(1 / 2 : ℝ) * ‖z‖ ^ 2) (-y) y := by
  have hfun : (fun z : F ↦ -(1 / 2 : ℝ) * ‖z‖ ^ 2) = fun z : F ↦ -((1 / 2 : ℝ) * ‖z‖ ^ 2) := by
    ext z; ring
  refine hasGradientAt_iff_hasFDerivAt.mpr (hfun ▸ ?_)
  convert (hasFDerivAt_half_norm_sq y).neg using 1; ext w; simp

/-- Nontrivial positive witness for `IsRelStronglyConcavePotentialOn`. -/
theorem exists_nontrivial_isRelStronglyConcavePotentialOn [Nontrivial F] :
    ∃ h P : F → ℝ,
      IsRelStronglyConcavePotentialOn (Set.univ : Set F) 1 h P ∧ ∃ v : F, P v < P 0 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : F)
  refine ⟨fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2, fun z ↦ -(1 / 2 : ℝ) * ‖z‖ ^ 2,
    ⟨one_pos, fun x _ y _ ↦ ?_⟩, v, ?_⟩
  · dsimp only; rw [(hasGradientAt_neg_half_norm_sq y).gradient, bregmanDivergence_half_norm_sq,
      inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm x y,
      norm_sub_sq_real]; linarith
  · dsimp only; simp only [norm_zero]; linarith [sq_pos_of_pos (norm_pos_iff.mpr hv)]

/-- Nontrivial negative witness for `IsRelStronglyConcavePotentialOn`. -/
theorem exists_nontrivial_not_isRelStronglyConcavePotentialOn [Nontrivial F] :
    ∃ h P : F → ℝ, ∀ η : ℝ, ¬ IsRelStronglyConcavePotentialOn (Set.univ : Set F) η h P := by
  refine ⟨fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2, 0, fun η hrel ↦ ?_⟩
  obtain ⟨v, hv⟩ := exists_bregmanDivergence_half_norm_sq_pos (H := F)
  have h := hrel.2 v (mem_univ v) 0 (mem_univ 0)
  have hgrad0 : gradient (0 : F → ℝ) 0 = 0 := (hasGradientAt_const (0 : F) (0 : ℝ)).gradient
  simp only [Pi.zero_apply, hgrad0, inner_zero_left, add_zero, zero_sub] at h; nlinarith [hrel.1]

/-- Nontrivial positive witness for `IsRelWeaklyConcavePotentialOn` separating it from concavity. -/
theorem exists_nontrivial_isRelWeaklyConcavePotentialOn [Nontrivial F] :
    ∃ h P : F → ℝ, IsRelWeaklyConcavePotentialOn (Set.univ : Set F) 1 h P ∧
      ¬ IsFirstOrderConcavePotentialOn (Set.univ : Set F) (Set.univ : Set F) P := by
  obtain ⟨v, hv⟩ := exists_ne (0 : F)
  have hg0 : gradient (fun z : F ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) 0 = 0 :=
    (hasGradientAt_iff_hasFDerivAt.mpr (hasFDerivAt_half_norm_sq (0 : F))).gradient
  refine ⟨fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2, fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2, fun x _ y _ ↦ ?_,
    fun hconc ↦ ?_⟩
  · dsimp only; rw [(hasGradientAt_iff_hasFDerivAt.mpr (hasFDerivAt_half_norm_sq y)).gradient,
      bregmanDivergence_half_norm_sq, one_mul, inner_sub_right, real_inner_self_eq_norm_sq,
      real_inner_comm x y, norm_sub_sq_real]; linarith
  · have h := hconc v (mem_univ v) 0 (mem_univ 0); dsimp only at h
    rw [hg0, inner_zero_left, add_zero, norm_zero] at h
    linarith [sq_pos_of_pos (norm_pos_iff.mpr hv)]

/-- Nontrivial negative witness for `IsRelWeaklyConcavePotentialOn`. -/
theorem exists_nontrivial_not_isRelWeaklyConcavePotentialOn [Nontrivial F] :
    ∃ h P : F → ℝ, ∀ μ : ℝ, ¬ IsRelWeaklyConcavePotentialOn (Set.univ : Set F) μ h P := by
  refine ⟨0, fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2, fun μ hrel ↦ ?_⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : F)
  have h := hrel v (mem_univ v) 0 (mem_univ 0); dsimp only at h
  have hg0 : gradient (fun z : F ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) 0 = 0 :=
    (hasGradientAt_iff_hasFDerivAt.mpr (hasFDerivAt_half_norm_sq (0 : F))).gradient
  have hb0 : bregmanDivergence (0 : F → ℝ) v 0 = 0 := by simp [bregmanDivergence_def]
  rw [hg0, hb0, inner_zero_left, mul_zero, add_zero, add_zero, norm_zero] at h
  linarith [sq_pos_of_pos (norm_pos_iff.mpr hv)]

end RelativeConcavePotentials

end Papers.arxiv_2011_10682

end
