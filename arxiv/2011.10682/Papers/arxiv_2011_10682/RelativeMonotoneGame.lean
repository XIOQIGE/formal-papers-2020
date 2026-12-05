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

public import PaperLib.Analysis.FormalizedPaper.BregmanDivergence
public import Papers.arxiv_2011_10682.ConcavePotentialGame

import TauCeti.Analysis.Convex.Strong

/-!
# Monotone and Relatively Monotone Games

This module formalizes Euclidean and Bregman-relative game monotonicity from Section 4 of
Gao and Pavel (`arXiv:2011.10682v3`):

1. Euclidean monotonicity classes (`IsNullMonotoneGameOn`, `IsMerelyMonotoneGameOn`,
   `IsStrictlyMonotoneGameOn`, `IsStronglyMonotoneGameOn`, `IsHypoMonotoneGameOn`) and Nash
   equilibrium uniqueness under strict monotonicity.
2. Symmetrized Bregman Riesz-gradient identity (`bregmanDivergence_add_symm_eq_inner_gradient`),
   Bregman-relative monotonicity (`IsRelStronglyMonotoneGameOn`, `IsRelHypoMonotoneGameOn`), and
   equilibrium uniqueness under relative strong monotonicity.
3. Smoothness and strong-convexity transfer (`IsSmoothGradientOn`,
   `IsStronglyMonotoneGameOn.isRelStronglyMonotoneGameOn`,
   `IsHypoMonotoneGameOn.isRelHypoMonotoneGameOn`), plus nontrivial separation witnesses.

## Main declarations

- `Papers.arxiv_2011_10682.IsNullMonotoneGameOn`,
  `Papers.arxiv_2011_10682.IsMerelyMonotoneGameOn`,
  `Papers.arxiv_2011_10682.IsStrictlyMonotoneGameOn`,
  `Papers.arxiv_2011_10682.IsStronglyMonotoneGameOn`,
  `Papers.arxiv_2011_10682.IsHypoMonotoneGameOn`: Euclidean game monotonicity hierarchy.
- `Papers.arxiv_2011_10682.eq_of_isNashEquilibriumOn_of_isStrictlyMonotoneGameOn`,
  `Papers.arxiv_2011_10682.existsUnique_isNashEquilibriumOn_of_isStrictlyMonotoneGameOn`:
  uniqueness and unique existence of pure Nash equilibria in strictly monotone games.
- `Papers.arxiv_2011_10682.bregmanDivergence_eq_inner_gradient`,
  `Papers.arxiv_2011_10682.bregmanDivergence_add_symm_eq_inner_gradient`,
  `Papers.arxiv_2011_10682.IsRelStronglyMonotoneGameOn`,
  `Papers.arxiv_2011_10682.IsRelHypoMonotoneGameOn`,
  `Papers.arxiv_2011_10682.eq_of_isVariationalInequalitySol_of_isRelStronglyMonotoneGameOn`:
  Bregman Riesz identities, relative monotonicity, and equilibrium uniqueness.
- `Papers.arxiv_2011_10682.IsSmoothGradientOn`,
  `Papers.arxiv_2011_10682.IsSmoothGradientOn.pos_of_strictConvexOn`,
  `Papers.arxiv_2011_10682.IsStronglyMonotoneGameOn.isRelStronglyMonotoneGameOn`,
  `Papers.arxiv_2011_10682.half_mul_norm_sub_sq_le_bregmanDivergence_of_strongConvexOn`,
  `Papers.arxiv_2011_10682.mul_norm_sub_sq_le_bregmanDivergence_add_symm_of_strongConvexOn`,
  `Papers.arxiv_2011_10682.IsHypoMonotoneGameOn.isRelHypoMonotoneGameOn`: smoothness and
  strong-convexity transfer lemmas.

## Source correspondence

Anchored to `Continuous_Time_Rates_In_Potential_Monotone_Game.tex`:

- Section 4, Definition 4.1: `IsNullMonotoneGameOn`,
  `IsMerelyMonotoneGameOn`, `IsStrictlyMonotoneGameOn`, `IsStronglyMonotoneGameOn`,
  `IsHypoMonotoneGameOn`, `eq_of_isNashEquilibriumOn_of_isStrictlyMonotoneGameOn`,
  `existsUnique_isNashEquilibriumOn_of_isStrictlyMonotoneGameOn`,
  `exists_nontrivial_monotoneGameOn_witnesses`.
- Definition 4.2, Lemma 8.2 (part `(iii)`), and Proposition 4.3:
  `bregmanDivergence_eq_inner_gradient`,
  `bregmanDivergence_add_symm_eq_inner_gradient`, `IsRelStronglyMonotoneGameOn`,
  `IsRelHypoMonotoneGameOn`, `IsSmoothGradientOn`, `IsSmoothGradientOn.pos_of_strictConvexOn`,
  `IsStronglyMonotoneGameOn.isRelStronglyMonotoneGameOn`,
  `IsHypoMonotoneGameOn.isRelHypoMonotoneGameOn`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2011_10682

open GameTheory Set

/-! ### Section 4.0: Monotone Games, Relative Monotonicity, and Smoothness Transfer -/

section MonotoneGames

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Null-monotone game operator on `Ω`: `inner ℝ (U x - U y) (x - y) = 0` for all `x, y ∈ Ω`. -/
def IsNullMonotoneGameOn (Ω : Set F) (U : F → F) : Prop :=
  ∀ x ∈ Ω, ∀ y ∈ Ω, inner ℝ (U x - U y) (x - y) = 0

/-- Definitional equality for `IsNullMonotoneGameOn`. -/
theorem isNullMonotoneGameOn_def (Ω : Set F) (U : F → F) :
    IsNullMonotoneGameOn Ω U = (∀ x ∈ Ω, ∀ y ∈ Ω, inner ℝ (U x - U y) (x - y) = 0) := rfl

/-- Logical characterization of `IsNullMonotoneGameOn`. -/
@[simp, grind =]
theorem isNullMonotoneGameOn_iff {Ω : Set F} {U : F → F} :
    IsNullMonotoneGameOn Ω U ↔ ∀ x ∈ Ω, ∀ y ∈ Ω, inner ℝ (U x - U y) (x - y) = 0 := Iff.rfl

/-- Merely monotone game operator on `Ω`: `inner ℝ (U x - U y) (x - y) ≤ 0` for all `x, y ∈ Ω`. -/
def IsMerelyMonotoneGameOn (Ω : Set F) (U : F → F) : Prop :=
  ∀ x ∈ Ω, ∀ y ∈ Ω, inner ℝ (U x - U y) (x - y) ≤ 0

/-- Definitional equality for `IsMerelyMonotoneGameOn`. -/
theorem isMerelyMonotoneGameOn_def (Ω : Set F) (U : F → F) :
    IsMerelyMonotoneGameOn Ω U = (∀ x ∈ Ω, ∀ y ∈ Ω, inner ℝ (U x - U y) (x - y) ≤ 0) := rfl

/-- Logical characterization of `IsMerelyMonotoneGameOn`. -/
@[simp, grind =]
theorem isMerelyMonotoneGameOn_iff {Ω : Set F} {U : F → F} :
    IsMerelyMonotoneGameOn Ω U ↔ ∀ x ∈ Ω, ∀ y ∈ Ω, inner ℝ (U x - U y) (x - y) ≤ 0 := Iff.rfl

/-- `IsMerelyMonotoneGameOn Ω U` holds if and only if `IsMonotoneOperatorOn Ω (-U)`. -/
theorem isMerelyMonotoneGameOn_iff_isMonotoneOperatorOn_neg {Ω : Set F} {U : F → F} :
    IsMerelyMonotoneGameOn Ω U ↔ IsMonotoneOperatorOn Ω (-U) := by
  rw [isMerelyMonotoneGameOn_iff, isMonotoneOperatorOn_iff]
  refine forall₄_congr fun x _ y _ ↦ ?_
  have hneg : (-U) x - (-U) y = -(U x - U y) := by simp [sub_eq_add_neg, add_comm]
  rw [hneg, inner_neg_left, neg_nonneg]

/-- Every null-monotone game operator is merely monotone. -/
theorem IsNullMonotoneGameOn.isMerelyMonotoneGameOn {Ω : Set F} {U : F → F}
    (h : IsNullMonotoneGameOn Ω U) : IsMerelyMonotoneGameOn Ω U :=
  fun x hx y hy ↦ (h x hx y hy).le

/-- Strictly monotone game operator on `Ω`: `inner ℝ (U x - U y) (x - y) < 0` for distinct
`x, y ∈ Ω`. -/
def IsStrictlyMonotoneGameOn (Ω : Set F) (U : F → F) : Prop :=
  ∀ x ∈ Ω, ∀ y ∈ Ω, x ≠ y → inner ℝ (U x - U y) (x - y) < 0

/-- Definitional equality for `IsStrictlyMonotoneGameOn`. -/
theorem isStrictlyMonotoneGameOn_def (Ω : Set F) (U : F → F) :
    IsStrictlyMonotoneGameOn Ω U = (∀ x ∈ Ω, ∀ y ∈ Ω, x ≠ y → inner ℝ (U x - U y) (x - y) < 0) :=
  rfl

/-- Logical characterization of `IsStrictlyMonotoneGameOn`. -/
@[simp, grind =]
theorem isStrictlyMonotoneGameOn_iff {Ω : Set F} {U : F → F} :
    IsStrictlyMonotoneGameOn Ω U ↔ ∀ x ∈ Ω, ∀ y ∈ Ω, x ≠ y → inner ℝ (U x - U y) (x - y) < 0 :=
  Iff.rfl

/-- `IsStrictlyMonotoneGameOn Ω U` holds if and only if `IsStrictlyMonotoneOperatorOn Ω (-U)`. -/
theorem isStrictlyMonotoneGameOn_iff_isStrictlyMonotoneOperatorOn_neg {Ω : Set F} {U : F → F} :
    IsStrictlyMonotoneGameOn Ω U ↔ IsStrictlyMonotoneOperatorOn Ω (-U) := by
  rw [isStrictlyMonotoneGameOn_iff, isStrictlyMonotoneOperatorOn_iff]
  refine forall₄_congr fun x _ y _ ↦ imp_congr_right fun _ ↦ ?_
  have hneg : (-U) x - (-U) y = -(U x - U y) := by simp [sub_eq_add_neg, add_comm]
  rw [hneg, inner_neg_left, neg_pos]

/-- Every strictly monotone game operator is merely monotone. -/
theorem IsStrictlyMonotoneGameOn.isMerelyMonotoneGameOn {Ω : Set F} {U : F → F}
    (h : IsStrictlyMonotoneGameOn Ω U) : IsMerelyMonotoneGameOn Ω U :=
  isMerelyMonotoneGameOn_iff_isMonotoneOperatorOn_neg.mpr
    (isStrictlyMonotoneGameOn_iff_isStrictlyMonotoneOperatorOn_neg.mp h).isMonotoneOperatorOn

/-- `η`-strongly monotone game operator on `Ω`: `0 < η` and
`inner ℝ (U x - U y) (x - y) ≤ -η * ‖x - y‖ ^ 2` for all `x, y ∈ Ω`. -/
def IsStronglyMonotoneGameOn (Ω : Set F) (η : ℝ) (U : F → F) : Prop :=
  0 < η ∧ ∀ x ∈ Ω, ∀ y ∈ Ω, inner ℝ (U x - U y) (x - y) ≤ -η * ‖x - y‖ ^ 2

/-- Definitional equality for `IsStronglyMonotoneGameOn`. -/
theorem isStronglyMonotoneGameOn_def (Ω : Set F) (η : ℝ) (U : F → F) :
    IsStronglyMonotoneGameOn Ω η U =
      (0 < η ∧ ∀ x ∈ Ω, ∀ y ∈ Ω, inner ℝ (U x - U y) (x - y) ≤ -η * ‖x - y‖ ^ 2) := rfl

/-- Logical characterization of `IsStronglyMonotoneGameOn`. -/
@[simp, grind =]
theorem isStronglyMonotoneGameOn_iff {Ω : Set F} {η : ℝ} {U : F → F} :
    IsStronglyMonotoneGameOn Ω η U ↔
      0 < η ∧ ∀ x ∈ Ω, ∀ y ∈ Ω, inner ℝ (U x - U y) (x - y) ≤ -η * ‖x - y‖ ^ 2 := Iff.rfl

/-- `IsStronglyMonotoneGameOn Ω η U` holds iff `0 < η ∧ IsStronglyMonotoneOperatorOn Ω η (-U)`. -/
theorem isStronglyMonotoneGameOn_iff_isStronglyMonotoneOperatorOn_neg
    {Ω : Set F} {η : ℝ} {U : F → F} :
    IsStronglyMonotoneGameOn Ω η U ↔ 0 < η ∧ IsStronglyMonotoneOperatorOn Ω η (-U) := by
  rw [isStronglyMonotoneGameOn_iff, isStronglyMonotoneOperatorOn_iff]
  refine and_congr_right fun _ ↦ forall₄_congr fun x _ y _ ↦ ?_
  have hneg : (-U) x - (-U) y = -(U x - U y) := by simp [sub_eq_add_neg, add_comm]
  rw [hneg, inner_neg_left]; constructor <;> intro h <;> linarith

/-- Every `η`-strongly monotone game operator is strictly monotone. -/
theorem IsStronglyMonotoneGameOn.isStrictlyMonotoneGameOn {Ω : Set F} {η : ℝ} {U : F → F}
    (h : IsStronglyMonotoneGameOn Ω η U) : IsStrictlyMonotoneGameOn Ω U := by
  rw [isStronglyMonotoneGameOn_iff_isStronglyMonotoneOperatorOn_neg] at h
  exact isStrictlyMonotoneGameOn_iff_isStrictlyMonotoneOperatorOn_neg.mpr
    (h.2.isStrictlyMonotoneOperatorOn h.1)

/-- Every `η`-strongly monotone game operator is merely monotone. -/
theorem IsStronglyMonotoneGameOn.isMerelyMonotoneGameOn {Ω : Set F} {η : ℝ} {U : F → F}
    (h : IsStronglyMonotoneGameOn Ω η U) : IsMerelyMonotoneGameOn Ω U :=
  h.isStrictlyMonotoneGameOn.isMerelyMonotoneGameOn

/-- `μ`-hypo-monotone game operator on `Ω`: `inner ℝ (U x - U y) (x - y) ≤ μ * ‖x - y‖ ^ 2`. -/
def IsHypoMonotoneGameOn (Ω : Set F) (μ : ℝ) (U : F → F) : Prop :=
  ∀ x ∈ Ω, ∀ y ∈ Ω, inner ℝ (U x - U y) (x - y) ≤ μ * ‖x - y‖ ^ 2

/-- Definitional equality for `IsHypoMonotoneGameOn`. -/
theorem isHypoMonotoneGameOn_def (Ω : Set F) (μ : ℝ) (U : F → F) :
    IsHypoMonotoneGameOn Ω μ U =
      (∀ x ∈ Ω, ∀ y ∈ Ω, inner ℝ (U x - U y) (x - y) ≤ μ * ‖x - y‖ ^ 2) := rfl

/-- Logical characterization of `IsHypoMonotoneGameOn`. -/
@[simp, grind =]
theorem isHypoMonotoneGameOn_iff {Ω : Set F} {μ : ℝ} {U : F → F} :
    IsHypoMonotoneGameOn Ω μ U ↔ ∀ x ∈ Ω, ∀ y ∈ Ω, inner ℝ (U x - U y) (x - y) ≤ μ * ‖x - y‖ ^ 2 :=
  Iff.rfl

/-- Modulus monotonicity for `IsHypoMonotoneGameOn`. -/
theorem IsHypoMonotoneGameOn.mono_modulus {Ω : Set F} {μ₁ μ₂ : ℝ} {U : F → F}
    (h : IsHypoMonotoneGameOn Ω μ₁ U) (hμ : μ₁ ≤ μ₂) : IsHypoMonotoneGameOn Ω μ₂ U :=
  fun x hx y hy ↦ (h x hx y hy).trans (mul_le_mul_of_nonneg_right hμ (sq_nonneg _))

/-- `0`-hypo-monotonicity coincides with `IsMerelyMonotoneGameOn`. -/
theorem isHypoMonotoneGameOn_zero_iff {Ω : Set F} {U : F → F} :
    IsHypoMonotoneGameOn Ω 0 U ↔ IsMerelyMonotoneGameOn Ω U := by
  simp [IsHypoMonotoneGameOn, IsMerelyMonotoneGameOn]

/-- `IsStronglyMonotoneGameOn Ω η U` is equivalent to `0 < η` and `(-η)`-hypo-monotonicity. -/
theorem isStronglyMonotoneGameOn_iff_isHypoMonotoneGameOn_neg {Ω : Set F} {η : ℝ} {U : F → F} :
    IsStronglyMonotoneGameOn Ω η U ↔ 0 < η ∧ IsHypoMonotoneGameOn Ω (-η) U := Iff.rfl

/-- Every `η`-strongly monotone game operator is `(-η)`-hypo-monotone. -/
theorem IsStronglyMonotoneGameOn.isHypoMonotoneGameOn_neg {Ω : Set F} {η : ℝ} {U : F → F}
    (h : IsStronglyMonotoneGameOn Ω η U) : IsHypoMonotoneGameOn Ω (-η) U := h.2

/-- Every merely monotone game operator is `μ`-hypo-monotone for `0 ≤ μ`. -/
theorem IsMerelyMonotoneGameOn.isHypoMonotoneGameOn {Ω : Set F} {μ : ℝ} {U : F → F}
    (h : IsMerelyMonotoneGameOn Ω U) (hμ : 0 ≤ μ) : IsHypoMonotoneGameOn Ω μ U :=
  (isHypoMonotoneGameOn_zero_iff.mpr h).mono_modulus hμ

/-- Every null-monotone game operator is `0`-hypo-monotone. -/
theorem IsNullMonotoneGameOn.isHypoMonotoneGameOn_zero {Ω : Set F} {U : F → F}
    (h : IsNullMonotoneGameOn Ω U) : IsHypoMonotoneGameOn Ω 0 U :=
  isHypoMonotoneGameOn_zero_iff.mpr h.isMerelyMonotoneGameOn

/-- Nontrivial witnesses separating the Euclidean game monotonicity classes on `F`. -/
theorem exists_nontrivial_monotoneGameOn_witnesses [Nontrivial F] :
    IsNullMonotoneGameOn (Set.univ : Set F) 0 ∧ ¬ IsStrictlyMonotoneGameOn (Set.univ : Set F) 0 ∧
      IsStronglyMonotoneGameOn (Set.univ : Set F) 1 (fun x : F ↦ -x) ∧
      ¬ IsNullMonotoneGameOn (Set.univ : Set F) (fun x : F ↦ -x) ∧
      IsHypoMonotoneGameOn (Set.univ : Set F) 1 id ∧
      ¬ IsMerelyMonotoneGameOn (Set.univ : Set F) id ∧
      (∀ μ : ℝ, ¬ IsHypoMonotoneGameOn (Set.univ : Set F) μ (fun x : F ↦ ‖x‖ • x)) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : F)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  refine ⟨fun _ _ _ _ ↦ by simp, fun hstrict ↦ ?_, ⟨one_pos, fun x _ y _ ↦ ?_⟩,
    fun hnull ↦ ?_, fun x _ y _ ↦ by simp, fun hmere ↦ ?_, fun μ hhypo ↦ ?_⟩
  · have h := hstrict v (mem_univ v) 0 (mem_univ 0) hv; simp at h
  · have hneg : -x - -y = -(x - y) := by abel
    rw [hneg, inner_neg_left, real_inner_self_eq_norm_sq]; linarith
  · have h := hnull v (mem_univ v) 0 (mem_univ 0)
    simp only [neg_zero, sub_zero, inner_neg_left, real_inner_self_eq_norm_sq, neg_eq_zero] at h
    exact hv_pos.ne' (sq_eq_zero_iff.mp h)
  · have h := hmere v (mem_univ v) 0 (mem_univ 0)
    simp only [id_eq, sub_zero, real_inner_self_eq_norm_sq] at h; nlinarith [sq_pos_of_pos hv_pos]
  · let R : ℝ := max 1 (μ + 1)
    have hR_pos : 0 < R := lt_of_lt_of_le one_pos (le_max_left 1 (μ + 1))
    have hR_gt : μ < R := lt_of_lt_of_le (by linarith) (le_max_right 1 (μ + 1))
    let w : F := (R / ‖v‖) • v
    have hw_norm : ‖w‖ = R := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR_pos.le hv_pos.le),
        div_mul_cancel₀ _ hv_pos.ne']
    have h := hhypo w (mem_univ w) 0 (mem_univ 0)
    simp only [norm_zero, zero_smul, sub_zero, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hw_norm] at h; nlinarith [sq_pos_of_pos hR_pos]

end MonotoneGames

section StrictlyMonotoneEquilibriumUniqueness

/-- Uniqueness of pure Nash equilibrium under strict game monotonicity: if unilateral payoff
sections are concave on `S i` and differentiable at own actions, and `gamePseudogradient u` is
strictly monotone on `piLpStrategySet S`, then any two pure Nash equilibria `x₁, x₂` are equal. -/
theorem eq_of_isNashEquilibriumOn_of_isStrictlyMonotoneGameOn
    {ι : Type*} [Fintype ι] [DecidableEq ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, CompleteSpace (E i)]
    {S : ∀ i, Set (E i)} {u : ι → (∀ j, E j) → ℝ}
    (hconc : ∀ i, ∀ x ∈ piLpStrategySet S,
      ConcaveOn ℝ (S i) (fun y ↦ u i (Function.update (WithLp.ofLp x) i y)))
    (hdiff : ∀ i, ∀ x ∈ piLpStrategySet S,
      DifferentiableAt ℝ (fun y ↦ u i (Function.update (WithLp.ofLp x) i y)) (x i))
    (hstrict : IsStrictlyMonotoneGameOn (piLpStrategySet S) (gamePseudogradient u))
    {x₁ x₂ : PiLp 2 E}
    (hx₁ : IsNashEquilibriumOn S u (WithLp.ofLp x₁))
    (hx₂ : IsNashEquilibriumOn S u (WithLp.ofLp x₂)) :
    x₁ = x₂ :=
  eq_of_isVariationalInequalitySol_of_isStrictlyMonotoneOperatorOn
    (isStrictlyMonotoneGameOn_iff_isStrictlyMonotoneOperatorOn_neg.mp hstrict)
    ((isNashEquilibriumOn_iff_isVariationalInequalitySol_neg_gamePseudogradient hconc hdiff).mp hx₁)
    ((isNashEquilibriumOn_iff_isVariationalInequalitySol_neg_gamePseudogradient hconc hdiff).mp hx₂)

/-- Unique pure Nash equilibrium existence for a finite-dimensional continuous concave game whose
pseudo-gradient is strictly monotone on `piLpStrategySet S`. -/
theorem existsUnique_isNashEquilibriumOn_of_isStrictlyMonotoneGameOn
    {ι : Type*} [Fintype ι] [DecidableEq ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)]
    {S : ∀ i, Set (E i)} {u : ι → (∀ j, E j) → ℝ}
    (hG : IsContinuousConcaveGameOn S u)
    (hstrict : IsStrictlyMonotoneGameOn (piLpStrategySet S) (gamePseudogradient u)) :
    ∃! xStar : PiLp 2 E, IsNashEquilibriumOn S u (WithLp.ofLp xStar) := by
  obtain ⟨xStar, hxStar⟩ := exists_isNashEquilibriumOn_of_isContinuousConcaveGameOn hG
  exact ⟨xStar, hxStar, fun y hy ↦ eq_of_isNashEquilibriumOn_of_isStrictlyMonotoneGameOn
    (fun i _ hx ↦ hG.concaveOn i hx) (fun i _ hx ↦ hG.differentiableAt i hx) hstrict hy hxStar⟩

end StrictlyMonotoneEquilibriumUniqueness

section RelativeMonotoneGames

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- On a complete real inner product space `F`, if `h` is Fréchet differentiable at `y`, then
`bregmanDivergence h x y = h x - h y - inner ℝ (gradient h y) (x - y)`. -/
theorem bregmanDivergence_eq_inner_gradient [CompleteSpace F] {h : F → ℝ} {y : F}
    (hy : DifferentiableAt ℝ h y) (x : F) :
    bregmanDivergence h x y = h x - h y - inner ℝ (gradient h y) (x - y) := by
  rw [hy.hasGradientAt.hasFDerivAt.bregmanDivergence_eq, InnerProductSpace.toDual_apply_apply]

/-- Symmetrized Bregman identity in Riesz gradient form: if `h` is Fréchet differentiable at `x`
and `y`, then `bregmanDivergence h x y + bregmanDivergence h y x =
inner ℝ (x - y) (gradient h x - gradient h y)`. -/
theorem bregmanDivergence_add_symm_eq_inner_gradient [CompleteSpace F] {h : F → ℝ} {x y : F}
    (hx : DifferentiableAt ℝ h x) (hy : DifferentiableAt ℝ h y) :
    bregmanDivergence h x y + bregmanDivergence h y x =
      inner ℝ (x - y) (gradient h x - gradient h y) := by
  rw [hx.hasGradientAt.hasFDerivAt.bregmanDivergence_add_symm hy.hasGradientAt.hasFDerivAt,
    sub_apply, InnerProductSpace.toDual_apply_apply,
    InnerProductSpace.toDual_apply_apply, ← inner_sub_left, real_inner_comm]

/-- `η`-relatively strongly monotone game operator on `D` with respect to reference function `h`:
`0 < η` and
`inner ℝ (U x - U y) (x - y) ≤ -η * (bregmanDivergence h x y + bregmanDivergence h y x)` for all
`x, y ∈ D`. -/
def IsRelStronglyMonotoneGameOn (D : Set F) (η : ℝ) (h : F → ℝ) (U : F → F) : Prop :=
  0 < η ∧ ∀ x ∈ D, ∀ y ∈ D,
    inner ℝ (U x - U y) (x - y) ≤ -η * (bregmanDivergence h x y + bregmanDivergence h y x)

/-- Definitional equality for `IsRelStronglyMonotoneGameOn`. -/
theorem isRelStronglyMonotoneGameOn_def (D : Set F) (η : ℝ) (h : F → ℝ) (U : F → F) :
    IsRelStronglyMonotoneGameOn D η h U = (0 < η ∧ ∀ x ∈ D, ∀ y ∈ D,
      inner ℝ (U x - U y) (x - y) ≤ -η * (bregmanDivergence h x y + bregmanDivergence h y x)) := rfl

/-- Logical characterization of `IsRelStronglyMonotoneGameOn`. -/
@[simp, grind =]
theorem isRelStronglyMonotoneGameOn_iff {D : Set F} {η : ℝ} {h : F → ℝ} {U : F → F} :
    IsRelStronglyMonotoneGameOn D η h U ↔ 0 < η ∧ ∀ x ∈ D, ∀ y ∈ D,
      inner ℝ (U x - U y) (x - y) ≤
        -η * (bregmanDivergence h x y + bregmanDivergence h y x) := Iff.rfl

/-- `μ`-relatively hypo-monotone game operator on `D` with respect to reference function `h`:
`inner ℝ (U x - U y) (x - y) ≤ μ * (bregmanDivergence h x y + bregmanDivergence h y x)` for all
`x, y ∈ D`. -/
def IsRelHypoMonotoneGameOn (D : Set F) (μ : ℝ) (h : F → ℝ) (U : F → F) : Prop :=
  ∀ x ∈ D, ∀ y ∈ D,
    inner ℝ (U x - U y) (x - y) ≤ μ * (bregmanDivergence h x y + bregmanDivergence h y x)

/-- Definitional equality for `IsRelHypoMonotoneGameOn`. -/
theorem isRelHypoMonotoneGameOn_def (D : Set F) (μ : ℝ) (h : F → ℝ) (U : F → F) :
    IsRelHypoMonotoneGameOn D μ h U = (∀ x ∈ D, ∀ y ∈ D,
      inner ℝ (U x - U y) (x - y) ≤ μ * (bregmanDivergence h x y + bregmanDivergence h y x)) := rfl

/-- Logical characterization of `IsRelHypoMonotoneGameOn`. -/
@[simp, grind =]
theorem isRelHypoMonotoneGameOn_iff {D : Set F} {μ : ℝ} {h : F → ℝ} {U : F → F} :
    IsRelHypoMonotoneGameOn D μ h U ↔ ∀ x ∈ D, ∀ y ∈ D,
      inner ℝ (U x - U y) (x - y) ≤
        μ * (bregmanDivergence h x y + bregmanDivergence h y x) := Iff.rfl

/-- `IsRelStronglyMonotoneGameOn D η h U` is equivalent to `0 < η` and `(-η)`-relative
hypo-monotonicity. -/
theorem isRelStronglyMonotoneGameOn_iff_isRelHypoMonotoneGameOn_neg
    {D : Set F} {η : ℝ} {h : F → ℝ} {U : F → F} :
    IsRelStronglyMonotoneGameOn D η h U ↔ 0 < η ∧ IsRelHypoMonotoneGameOn D (-η) h U := Iff.rfl

/-- Every `η`-relatively strongly monotone game operator is `(-η)`-relatively hypo-monotone. -/
theorem IsRelStronglyMonotoneGameOn.isRelHypoMonotoneGameOn_neg
    {D : Set F} {η : ℝ} {h : F → ℝ} {U : F → F}
    (hrel : IsRelStronglyMonotoneGameOn D η h U) : IsRelHypoMonotoneGameOn D (-η) h U := hrel.2

/-- `0`-relative hypo-monotonicity coincides with `IsMerelyMonotoneGameOn`. -/
theorem isRelHypoMonotoneGameOn_zero_iff {D : Set F} {h : F → ℝ} {U : F → F} :
    IsRelHypoMonotoneGameOn D 0 h U ↔ IsMerelyMonotoneGameOn D U := by
  simp [IsRelHypoMonotoneGameOn, IsMerelyMonotoneGameOn]

/-- Every merely monotone game operator is `0`-relatively hypo-monotone for any `h`. -/
theorem IsMerelyMonotoneGameOn.isRelHypoMonotoneGameOn_zero
    {D : Set F} {U : F → F} (hU : IsMerelyMonotoneGameOn D U) (h : F → ℝ) :
    IsRelHypoMonotoneGameOn D 0 h U := isRelHypoMonotoneGameOn_zero_iff.mpr hU

/-- Every null-monotone game operator is `0`-relatively hypo-monotone for any `h`. -/
theorem IsNullMonotoneGameOn.isRelHypoMonotoneGameOn_zero
    {D : Set F} {U : F → F} (hU : IsNullMonotoneGameOn D U) (h : F → ℝ) :
    IsRelHypoMonotoneGameOn D 0 h U := hU.isMerelyMonotoneGameOn.isRelHypoMonotoneGameOn_zero h

/-- Euclidean specialization of `IsRelStronglyMonotoneGameOn` for `x ↦ (1 / 2) * ‖x‖ ^ 2`. -/
theorem isRelStronglyMonotoneGameOn_half_norm_sq_iff {D : Set F} {η : ℝ} {U : F → F} :
    IsRelStronglyMonotoneGameOn D η (fun x : F ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) U ↔
      IsStronglyMonotoneGameOn D η U := by
  rw [isRelStronglyMonotoneGameOn_iff, isStronglyMonotoneGameOn_iff]
  refine and_congr_right fun _ ↦ forall₄_congr fun x _ y _ ↦ ?_
  rw [bregmanDivergence_half_norm_sq, bregmanDivergence_half_norm_sq, norm_sub_rev y x]; ring_nf

/-- Euclidean specialization of `IsRelHypoMonotoneGameOn` for `x ↦ (1 / 2) * ‖x‖ ^ 2`. -/
theorem isRelHypoMonotoneGameOn_half_norm_sq_iff {D : Set F} {μ : ℝ} {U : F → F} :
    IsRelHypoMonotoneGameOn D μ (fun x : F ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) U ↔
      IsHypoMonotoneGameOn D μ U := by
  rw [isRelHypoMonotoneGameOn_iff, isHypoMonotoneGameOn_iff]
  refine forall₄_congr fun x _ y _ ↦ ?_
  rw [bregmanDivergence_half_norm_sq, bregmanDivergence_half_norm_sq, norm_sub_rev y x]; ring_nf

/-- Nontrivial positive witness for `IsRelStronglyMonotoneGameOn`. -/
theorem exists_nontrivial_isRelStronglyMonotoneGameOn [Nontrivial F] :
    ∃ (h : F → ℝ) (U : F → F), IsRelStronglyMonotoneGameOn (Set.univ : Set F) 1 h U :=
  ⟨fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2, fun x ↦ -x, isRelStronglyMonotoneGameOn_half_norm_sq_iff.mpr
    exists_nontrivial_monotoneGameOn_witnesses.2.2.1⟩

/-- Nontrivial negative witness for `IsRelStronglyMonotoneGameOn`. -/
theorem exists_nontrivial_not_isRelStronglyMonotoneGameOn [Nontrivial F] :
    ∃ (h : F → ℝ) (U : F → F), ∀ η : ℝ, ¬ IsRelStronglyMonotoneGameOn (Set.univ : Set F) η h U :=
  ⟨fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2, 0, fun _ hrel ↦ exists_nontrivial_monotoneGameOn_witnesses.2.1
    (isRelStronglyMonotoneGameOn_half_norm_sq_iff.mp hrel).isStrictlyMonotoneGameOn⟩

/-- Nontrivial positive witness for `IsRelHypoMonotoneGameOn`. -/
theorem exists_nontrivial_isRelHypoMonotoneGameOn [Nontrivial F] :
    ∃ (h : F → ℝ) (U : F → F), IsRelHypoMonotoneGameOn (Set.univ : Set F) 1 h U :=
  ⟨fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2, id, isRelHypoMonotoneGameOn_half_norm_sq_iff.mpr
    exists_nontrivial_monotoneGameOn_witnesses.2.2.2.2.1⟩

/-- Nontrivial negative witness for `IsRelHypoMonotoneGameOn`. -/
theorem exists_nontrivial_not_isRelHypoMonotoneGameOn [Nontrivial F] :
    ∃ (h : F → ℝ) (U : F → F), ∀ μ : ℝ, ¬ IsRelHypoMonotoneGameOn (Set.univ : Set F) μ h U :=
  ⟨fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2, fun x ↦ ‖x‖ • x, fun μ hrel ↦
    exists_nontrivial_monotoneGameOn_witnesses.2.2.2.2.2.2 μ
      (isRelHypoMonotoneGameOn_half_norm_sq_iff.mp hrel)⟩

end RelativeMonotoneGames

section SmoothnessAndMonotonicityTransfer

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- A scalar potential `h : F → ℝ` has `ℓ`-Lipschitz Riesz gradient on `D : Set F` if
`‖gradient h x - gradient h y‖ ≤ ℓ * ‖x - y‖` for all `x, y ∈ D`. -/
def IsSmoothGradientOn (D : Set F) (ℓ : ℝ) (h : F → ℝ) : Prop :=
  ∀ x ∈ D, ∀ y ∈ D, ‖gradient h x - gradient h y‖ ≤ ℓ * ‖x - y‖

/-- Definitional equality for `IsSmoothGradientOn`. -/
theorem isSmoothGradientOn_def (D : Set F) (ℓ : ℝ) (h : F → ℝ) :
    IsSmoothGradientOn D ℓ h = (∀ x ∈ D, ∀ y ∈ D, ‖gradient h x - gradient h y‖ ≤ ℓ * ‖x - y‖) :=
  rfl

/-- Logical characterization of `IsSmoothGradientOn`. -/
@[simp, grind =]
theorem isSmoothGradientOn_iff {D : Set F} {ℓ : ℝ} {h : F → ℝ} :
    IsSmoothGradientOn D ℓ h ↔ ∀ x ∈ D, ∀ y ∈ D, ‖gradient h x - gradient h y‖ ≤ ℓ * ‖x - y‖ :=
  Iff.rfl

/-- Cauchy–Schwarz upper bound for `IsSmoothGradientOn`: for all `x, y ∈ D`,
`inner ℝ (x - y) (gradient h x - gradient h y) ≤ ℓ * ‖x - y‖ ^ 2`. -/
theorem IsSmoothGradientOn.inner_sub_gradient_le {D : Set F} {ℓ : ℝ} {h : F → ℝ}
    (hsmooth : IsSmoothGradientOn D ℓ h) {x y : F} (hx : x ∈ D) (hy : y ∈ D) :
    inner ℝ (x - y) (gradient h x - gradient h y) ≤ ℓ * ‖x - y‖ ^ 2 := by
  calc inner ℝ (x - y) (gradient h x - gradient h y)
      ≤ ‖x - y‖ * ‖gradient h x - gradient h y‖ := real_inner_le_norm _ _
    _ ≤ ‖x - y‖ * (ℓ * ‖x - y‖) := mul_le_mul_of_nonneg_left (hsmooth x hx y hy) (norm_nonneg _)
    _ = ℓ * ‖x - y‖ ^ 2 := by ring

/-- Automatic positivity of the smoothness constant `ℓ`: if `h` is strictly convex on `Ω`,
`D ⊆ Ω` contains two distinct points `x ≠ y` at which `h` is Fréchet differentiable, and
`IsSmoothGradientOn D ℓ h`, then `0 < ℓ`. -/
theorem IsSmoothGradientOn.pos_of_strictConvexOn {Ω D : Set F} {ℓ : ℝ} {h : F → ℝ}
    (hsmooth : IsSmoothGradientOn D ℓ h) (hstrict : StrictConvexOn ℝ Ω h) (hsub : D ⊆ Ω)
    {x y : F} (hx : x ∈ D) (hy : y ∈ D) (hxy : x ≠ y)
    (hx_diff : DifferentiableAt ℝ h x) (hy_diff : DifferentiableAt ℝ h y) :
    0 < ℓ := by
  have hconv0 : StrongConvexOn Ω 0 h := strongConvexOn_zero.mpr hstrict.convexOn
  set z := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hsum : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  have hz : z ∈ Ω := hstrict.1 (hsub hx) (hsub hy) hhalf.le hhalf.le hsum
  have hmid : h z < (1 / 2 : ℝ) * h x + (1 / 2 : ℝ) * h y := by
    simpa only [smul_eq_mul] using hstrict.2 (hsub hx) (hsub hy) hxy hhalf hhalf hsum
  have htan_x := _root_.StrongConvexOn.add_add_le_of_hasFDerivWithinAt hconv0 (hsub hx) hz
    hx_diff.hasGradientAt.hasFDerivAt.hasFDerivWithinAt
  have htan_y := _root_.StrongConvexOn.add_add_le_of_hasFDerivWithinAt hconv0 (hsub hy) hz
    hy_diff.hasGradientAt.hasFDerivAt.hasFDerivWithinAt
  have hzx : z - x = -(1 / 2 : ℝ) • (x - y) := by
    calc (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y - x
        = (1 / 2 : ℝ) • y - (1 - 1 / 2 : ℝ) • x := by rw [sub_smul, one_smul]; abel
      _ = -(1 / 2 : ℝ) • (x - y) := by norm_num [smul_sub]; abel
  have hzy : z - y = (1 / 2 : ℝ) • (x - y) := by
    calc (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y - y
        = (1 / 2 : ℝ) • x - (1 - 1 / 2 : ℝ) • y := by rw [sub_smul, one_smul]; abel
      _ = (1 / 2 : ℝ) • (x - y) := by norm_num [smul_sub]
  simp only [InnerProductSpace.toDual_apply_apply, hzx, hzy,
    real_inner_smul_right, zero_div, zero_mul, add_zero] at htan_x htan_y
  rw [real_inner_comm] at htan_x htan_y
  have hpos_inner : 0 < inner ℝ (x - y) (gradient h x - gradient h y) := by
    rw [inner_sub_right]; linarith
  exact pos_of_mul_pos_left (lt_of_lt_of_le hpos_inner (hsmooth.inner_sub_gradient_le hx hy))
    (sq_pos_of_pos (norm_sub_pos_iff.mpr hxy)).le

/-- Every `η`-strongly monotone game operator `U` on `Ω` is `(η / ℓ)`-relatively strongly monotone
on `D ⊆ Ω` with respect to any differentiable potential `h` on `D` with `ℓ`-Lipschitz gradient
(`0 < ℓ`). -/
theorem IsStronglyMonotoneGameOn.isRelStronglyMonotoneGameOn {Ω D : Set F} {η ℓ : ℝ}
    {h : F → ℝ} {U : F → F} (hU : IsStronglyMonotoneGameOn Ω η U) (hsub : D ⊆ Ω)
    (hdiff : ∀ x ∈ D, DifferentiableAt ℝ h x) (hℓ : 0 < ℓ)
    (hsmooth : IsSmoothGradientOn D ℓ h) :
    IsRelStronglyMonotoneGameOn D (η / ℓ) h U := by
  refine ⟨div_pos hU.1 hℓ, fun x hx y hy ↦ ?_⟩
  have hstr := hU.2 x (hsub hx) y (hsub hy)
  have hbreg : bregmanDivergence h x y + bregmanDivergence h y x ≤ ℓ * ‖x - y‖ ^ 2 := by
    rw [bregmanDivergence_add_symm_eq_inner_gradient (hdiff x hx) (hdiff y hy)]
    exact hsmooth.inner_sub_gradient_le hx hy
  have hscale :
      (η / ℓ) * (bregmanDivergence h x y + bregmanDivergence h y x) ≤ η * ‖x - y‖ ^ 2 := by
    calc (η / ℓ) * (bregmanDivergence h x y + bregmanDivergence h y x)
        ≤ (η / ℓ) * (ℓ * ‖x - y‖ ^ 2) := mul_le_mul_of_nonneg_left hbreg (div_pos hU.1 hℓ).le
      _ = η * ‖x - y‖ ^ 2 := by field_simp [hℓ.ne']
  linarith

end SmoothnessAndMonotonicityTransfer

section StrongConvexityMonotonicityTransfer

/-- Lower bound `(ρ / 2) * ‖x - y‖ ^ 2 ≤ bregmanDivergence h x y` for `ρ`-strongly convex `h`. -/
theorem half_mul_norm_sub_sq_le_bregmanDivergence_of_strongConvexOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Set E} {ρ : ℝ} {h : E → ℝ}
    (hstrong : StrongConvexOn Ω ρ h) {x y : E} (hx : x ∈ Ω) (hy : y ∈ Ω)
    (hy_diff : DifferentiableAt ℝ h y) :
    (ρ / 2) * ‖x - y‖ ^ 2 ≤ bregmanDivergence h x y := by
  have htan := _root_.StrongConvexOn.add_add_le_of_hasFDerivWithinAt hstrong hy hx
    hy_diff.hasFDerivAt.hasFDerivWithinAt
  rw [hy_diff.hasFDerivAt.bregmanDivergence_eq]; linarith

/-- Symmetzed Bregman lower bound `ρ * ‖x - y‖ ^ 2 ≤ bregmanDivergence h x y +
bregmanDivergence h y x` for `ρ`-strongly convex `h`. -/
theorem mul_norm_sub_sq_le_bregmanDivergence_add_symm_of_strongConvexOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Set E} {ρ : ℝ} {h : E → ℝ}
    (hstrong : StrongConvexOn Ω ρ h) {x y : E} (hx : x ∈ Ω) (hy : y ∈ Ω)
    (hx_diff : DifferentiableAt ℝ h x) (hy_diff : DifferentiableAt ℝ h y) :
    ρ * ‖x - y‖ ^ 2 ≤ bregmanDivergence h x y + bregmanDivergence h y x := by
  have h1 := half_mul_norm_sub_sq_le_bregmanDivergence_of_strongConvexOn hstrong hx hy hy_diff
  have h2 := half_mul_norm_sub_sq_le_bregmanDivergence_of_strongConvexOn hstrong hy hx hx_diff
  rw [norm_sub_rev y x] at h2; linarith

/-- Every `μ`-hypo-monotone game operator `U` on `Ω` with `0 ≤ μ` is `(μ / ρ)`-relatively
hypo-monotone on `D ⊆ Ω` with respect to any `ρ`-strongly convex (`0 < ρ`) potential `h` on `Ω`
that is Fréchet differentiable on `D`. -/
theorem IsHypoMonotoneGameOn.isRelHypoMonotoneGameOn
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {Ω D : Set F} {μ ρ : ℝ}
    {h : F → ℝ} {U : F → F} (hU : IsHypoMonotoneGameOn Ω μ U) (hμ : 0 ≤ μ) (hsub : D ⊆ Ω)
    (hρ : 0 < ρ) (hstrong : StrongConvexOn Ω ρ h) (hdiff : ∀ x ∈ D, DifferentiableAt ℝ h x) :
    IsRelHypoMonotoneGameOn D (μ / ρ) h U := fun x hx y hy ↦ by
  have hhypo := hU x (hsub hx) y (hsub hy)
  have hbreg := mul_norm_sub_sq_le_bregmanDivergence_add_symm_of_strongConvexOn hstrong
    (hsub hx) (hsub hy) (hdiff x hx) (hdiff y hy)
  have hscale : μ * ‖x - y‖ ^ 2 ≤
      (μ / ρ) * (bregmanDivergence h x y + bregmanDivergence h y x) := by
    calc μ * ‖x - y‖ ^ 2 = (μ / ρ) * (ρ * ‖x - y‖ ^ 2) := by field_simp [hρ.ne']
      _ ≤ (μ / ρ) * (bregmanDivergence h x y + bregmanDivergence h y x) :=
          mul_le_mul_of_nonneg_left hbreg (div_nonneg hμ hρ.le)
  exact hhypo.trans hscale

/-- Any `η`-relatively strongly monotone operator on `D ⊆ Ω` wrt a `ρ`-strongly convex (`0 < ρ`)
potential `h` differentiable on `D` is `(η * ρ)`-strongly monotone on `D`. -/
theorem IsRelStronglyMonotoneGameOn.isStronglyMonotoneGameOn
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Ω D : Set F} {η ρ : ℝ} {h : F → ℝ} {U : F → F}
    (hrel : IsRelStronglyMonotoneGameOn D η h U) (hsub : D ⊆ Ω)
    (hρ : 0 < ρ) (hstrong : StrongConvexOn Ω ρ h) (hdiff : ∀ x ∈ D, DifferentiableAt ℝ h x) :
    IsStronglyMonotoneGameOn D (η * ρ) U := by
  refine ⟨mul_pos hrel.1 hρ, fun x hx y hy ↦ ?_⟩
  have h1 := hrel.2 x hx y hy
  have h2 := mul_norm_sub_sq_le_bregmanDivergence_add_symm_of_strongConvexOn hstrong
    (hsub hx) (hsub hy) (hdiff x hx) (hdiff y hy)
  have h3 : η * (ρ * ‖x - y‖ ^ 2) ≤
      η * (bregmanDivergence h x y + bregmanDivergence h y x) :=
    mul_le_mul_of_nonneg_left h2 hrel.1.le
  linarith

/-- Any two variational-inequality solutions of `-U` lying in `D` coincide when `U` is
`η`-relatively strongly monotone on `D ⊆ Ω` wrt a `ρ`-strongly convex (`0 < ρ`) potential `h`
differentiable on `D`. -/
theorem eq_of_isVariationalInequalitySol_of_isRelStronglyMonotoneGameOn
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {S Ω D : Set F} {η ρ : ℝ} {h : F → ℝ} {U : F → F}
    (hrel : IsRelStronglyMonotoneGameOn D η h U) (hsub : D ⊆ Ω)
    (hρ : 0 < ρ) (hstrong : StrongConvexOn Ω ρ h) (hdiff : ∀ x ∈ D, DifferentiableAt ℝ h x)
    {x₁ x₂ : F} (hx₁_D : x₁ ∈ D) (hx₂_D : x₂ ∈ D)
    (hvi₁ : IsVariationalInequalitySol S (-U) x₁)
    (hvi₂ : IsVariationalInequalitySol S (-U) x₂) :
    x₁ = x₂ := by
  by_contra hne
  have hneg := (hrel.isStronglyMonotoneGameOn hsub hρ hstrong hdiff).isStrictlyMonotoneGameOn
    x₁ hx₁_D x₂ hx₂_D hne
  have h₁ := hvi₁.2 x₂ hvi₂.1
  have h₂ := hvi₂.2 x₁ hvi₁.1
  simp only [Pi.neg_apply, inner_neg_left, neg_nonneg] at h₁ h₂
  rw [show x₂ - x₁ = -(x₁ - x₂) by abel, inner_neg_right] at h₁
  rw [inner_sub_left] at hneg
  linarith

end StrongConvexityMonotonicityTransfer

end Papers.arxiv_2011_10682

end
