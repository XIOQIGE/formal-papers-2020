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

public import PaperLib.Optimization.GameTheory.ConcaveGame
public import PaperLib.Optimization.GameTheory.PotentialGame
public import Mathlib.Analysis.Convex.Intrinsic

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Continuous Concave Games, Interior Nash Equilibria, and Exact Potential Bridges

This module formalizes the foundational continuous concave game theory and variational geometry
from Section 2 of Gao and Pavel (`arXiv:2011.10682v3`):

1. Maximization-convention game pseudo-gradient `gamePseudogradient` on `PiLp 2 E`, linking it to
   `GameTheory.weightedNegPseudogradient`.
2. Continuous concave game predicate `IsContinuousConcaveGameOn`, Stampacchia variational inequality
   characterization of pure Nash equilibria, and Nash equilibrium existence.
3. Product relative-interior factorization `intrinsicInterior_piLpStrategySet` and stationarity of
   interior Nash equilibria (`IsInteriorNashEquilibriumOn`).
4. Exact potential game gradient identity (`gamePseudogradient_eq_gradient_of_isExactPotentialOn`)
   and global maximizer equilibrium theorem.

## Main declarations

- `Papers.arxiv_2011_10682.gamePseudogradient`,
  `Papers.arxiv_2011_10682.IsContinuousConcaveGameOn`,
  `Papers.arxiv_2011_10682.isNashEquilibriumOn_iff_inner_gamePseudogradient_nonpos`,
  `Papers.arxiv_2011_10682.exists_isNashEquilibriumOn_of_isContinuousConcaveGameOn`:
  maximization-convention pseudo-gradient, continuous concave game predicate, VI characterization,
  and NE existence.
- `Papers.arxiv_2011_10682.intrinsicInterior_piLpStrategySet`,
  `Papers.arxiv_2011_10682.IsInteriorNashEquilibriumOn`,
  `Papers.arxiv_2011_10682.inner_gamePseudogradient_eq_zero_of_isInteriorNashEquilibriumOn`,
  `Papers.arxiv_2011_10682.gamePseudogradient_eq_zero_of_mem_interior`: product relative interior
  factorization and stationarity of interior Nash equilibria.
- `Papers.arxiv_2011_10682.gamePseudogradient_eq_gradient_of_isExactPotentialOn`,
  `Papers.arxiv_2011_10682.gamePseudogradient_eq_gradient_of_isExactPotential`,
  `Papers.arxiv_2011_10682.isNashEquilibriumOn_of_isExactPotentialOn_isMaxOn`: gradient identity
  and maximizer equilibria for exact potential games on `PiLp 2 E`.

## Source correspondence

Anchored to `Continuous_Time_Rates_In_Potential_Monotone_Game.tex`:

- Section 2 and Assumption 1: `IsContinuousConcaveGameOn`,
  `exists_isNashEquilibriumOn_of_isContinuousConcaveGameOn`,
  `exists_nontrivial_isContinuousConcaveGameOn`,
  `exists_nontrivial_not_isContinuousConcaveGameOn`.
- Equations (2.2)–(2.3): `gamePseudogradient`,
  `gamePseudogradient_eq_neg_weightedNegPseudogradient`,
  `isNashEquilibriumOn_iff_isVariationalInequalitySol_neg_gamePseudogradient`,
  `isNashEquilibriumOn_iff_inner_gamePseudogradient_nonpos`,
  `intrinsicInterior_piLpStrategySet`, `IsInteriorNashEquilibriumOn`,
  `inner_gamePseudogradient_eq_zero_of_isInteriorNashEquilibriumOn`,
  `gamePseudogradient_eq_zero_of_mem_interior`.
- Definition 2.1: `gamePseudogradient_eq_gradient_of_isExactPotentialOn`,
  `gamePseudogradient_eq_gradient_of_isExactPotential`,
  `isNashEquilibriumOn_of_isExactPotentialOn_isMaxOn`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2011_10682

open GameTheory Set
open scoped Topology

/-! ### Section 2: Continuous Concave Games, Pseudo-Gradient, Interior NEs, and Potentials -/

section PseudogradientAndConcaveGame

variable {ι : Type*} {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, CompleteSpace (E i)]

/-- Maximization-convention game pseudo-gradient on `PiLp 2 E`, mapping `x` to the tuple of
own-action Riesz partial gradients
`gradient (fun y ↦ u i (Function.update (WithLp.ofLp x) i y)) (x i)`. -/
noncomputable def gamePseudogradient [DecidableEq ι] (u : ι → (∀ j, E j) → ℝ)
    (x : PiLp 2 E) : PiLp 2 E :=
  WithLp.toLp 2 (fun i ↦ gradient (fun y ↦ u i (Function.update (WithLp.ofLp x) i y)) (x i))

/-- Definitional equality for `gamePseudogradient`. -/
theorem gamePseudogradient_def [DecidableEq ι] (u : ι → (∀ j, E j) → ℝ) (x : PiLp 2 E) :
    gamePseudogradient u x =
      WithLp.toLp 2 (fun i ↦ gradient (fun y ↦ u i (Function.update (WithLp.ofLp x) i y)) (x i)) :=
  rfl

/-- Coordinatewise evaluation of `gamePseudogradient`. -/
@[simp, grind =]
theorem gamePseudogradient_apply [DecidableEq ι] (u : ι → (∀ j, E j) → ℝ)
    (x : PiLp 2 E) (i : ι) :
    gamePseudogradient u x i =
      gradient (fun y ↦ u i (Function.update (WithLp.ofLp x) i y)) (x i) := rfl

/-- `gamePseudogradient u x` is the negation of `weightedNegPseudogradient (fun _ ↦ 1) u x`. -/
theorem gamePseudogradient_eq_neg_weightedNegPseudogradient [DecidableEq ι]
    (u : ι → (∀ j, E j) → ℝ) (x : PiLp 2 E) :
    gamePseudogradient u x = -weightedNegPseudogradient (fun _ ↦ 1) u x := by
  ext i; simp

/-- Negating `gamePseudogradient u` yields `weightedNegPseudogradient (fun _ ↦ 1) u`. -/
theorem neg_gamePseudogradient [DecidableEq ι] (u : ι → (∀ j, E j) → ℝ) :
    -gamePseudogradient u = weightedNegPseudogradient (fun _ ↦ 1) u := by
  ext x i; simp

/-- Left inner product expansion of `gamePseudogradient u x` against `z : PiLp 2 E`. -/
theorem inner_gamePseudogradient_left [Fintype ι] [DecidableEq ι]
    (u : ι → (∀ j, E j) → ℝ) (x z : PiLp 2 E) :
    inner ℝ (gamePseudogradient u x) z =
      ∑ i, inner ℝ (gradient (fun y ↦ u i (Function.update (WithLp.ofLp x) i y)) (x i)) (z i) := by
  rw [PiLp.inner_apply]; rfl

/-- Right inner product expansion of `z : PiLp 2 E` against `gamePseudogradient u x`. -/
theorem inner_gamePseudogradient_right [Fintype ι] [DecidableEq ι]
    (u : ι → (∀ j, E j) → ℝ) (z x : PiLp 2 E) :
    inner ℝ z (gamePseudogradient u x) =
      ∑ i, inner ℝ (z i) (gradient (fun y ↦ u i (Function.update (WithLp.ofLp x) i y)) (x i)) := by
  rw [PiLp.inner_apply]; rfl

/-- Continuous concave game predicate on `piLpStrategySet S`: each `S i` is nonempty, compact, and
convex, each `u i` is jointly continuous on `piLpStrategySet S`, each unilateral section is concave
on `S i` and differentiable at `x i` for `x ∈ piLpStrategySet S`, and `gamePseudogradient u` is
continuous on `piLpStrategySet S`. -/
def IsContinuousConcaveGameOn [DecidableEq ι] (S : ∀ i, Set (E i))
    (u : ι → (∀ j, E j) → ℝ) : Prop :=
  (∀ i, (S i).Nonempty ∧ IsCompact (S i) ∧ Convex ℝ (S i)) ∧
    (∀ i, ContinuousOn (fun x : PiLp 2 E ↦ u i (WithLp.ofLp x)) (piLpStrategySet S)) ∧
    (∀ i, ∀ x ∈ piLpStrategySet S,
      ConcaveOn ℝ (S i) (fun y ↦ u i (Function.update (WithLp.ofLp x) i y))) ∧
    (∀ i, ∀ x ∈ piLpStrategySet S,
      DifferentiableAt ℝ (fun y ↦ u i (Function.update (WithLp.ofLp x) i y)) (x i)) ∧
    ContinuousOn (gamePseudogradient u) (piLpStrategySet S)

/-- Definitional equality for `IsContinuousConcaveGameOn`. -/
theorem isContinuousConcaveGameOn_def [DecidableEq ι] (S : ∀ i, Set (E i))
    (u : ι → (∀ j, E j) → ℝ) :
    IsContinuousConcaveGameOn S u =
      ((∀ i, (S i).Nonempty ∧ IsCompact (S i) ∧ Convex ℝ (S i)) ∧
        (∀ i, ContinuousOn (fun x : PiLp 2 E ↦ u i (WithLp.ofLp x)) (piLpStrategySet S)) ∧
        (∀ i, ∀ x ∈ piLpStrategySet S,
          ConcaveOn ℝ (S i) (fun y ↦ u i (Function.update (WithLp.ofLp x) i y))) ∧
        (∀ i, ∀ x ∈ piLpStrategySet S,
          DifferentiableAt ℝ (fun y ↦ u i (Function.update (WithLp.ofLp x) i y)) (x i)) ∧
        ContinuousOn (gamePseudogradient u) (piLpStrategySet S)) := rfl

/-- Logical characterization of `IsContinuousConcaveGameOn`. -/
@[simp, grind =]
theorem isContinuousConcaveGameOn_iff [DecidableEq ι] {S : ∀ i, Set (E i)}
    {u : ι → (∀ j, E j) → ℝ} :
    IsContinuousConcaveGameOn S u ↔
      (∀ i, (S i).Nonempty ∧ IsCompact (S i) ∧ Convex ℝ (S i)) ∧
        (∀ i, ContinuousOn (fun x : PiLp 2 E ↦ u i (WithLp.ofLp x)) (piLpStrategySet S)) ∧
        (∀ i, ∀ x ∈ piLpStrategySet S,
          ConcaveOn ℝ (S i) (fun y ↦ u i (Function.update (WithLp.ofLp x) i y))) ∧
        (∀ i, ∀ x ∈ piLpStrategySet S,
          DifferentiableAt ℝ (fun y ↦ u i (Function.update (WithLp.ofLp x) i y)) (x i)) ∧
        ContinuousOn (gamePseudogradient u) (piLpStrategySet S) := Iff.rfl

/-- Own-action concavity from `IsContinuousConcaveGameOn`. -/
theorem IsContinuousConcaveGameOn.concaveOn [DecidableEq ι] {S : ∀ i, Set (E i)}
    {u : ι → (∀ j, E j) → ℝ} (h : IsContinuousConcaveGameOn S u) (i : ι) {x : PiLp 2 E}
    (hx : x ∈ piLpStrategySet S) :
    ConcaveOn ℝ (S i) (fun y ↦ u i (Function.update (WithLp.ofLp x) i y)) := h.2.2.1 i x hx

/-- Own-action differentiability from `IsContinuousConcaveGameOn`. -/
theorem IsContinuousConcaveGameOn.differentiableAt [DecidableEq ι] {S : ∀ i, Set (E i)}
    {u : ι → (∀ j, E j) → ℝ} (h : IsContinuousConcaveGameOn S u) (i : ι) {x : PiLp 2 E}
    (hx : x ∈ piLpStrategySet S) :
    DifferentiableAt ℝ (fun y ↦ u i (Function.update (WithLp.ofLp x) i y)) (x i) :=
  h.2.2.2.1 i x hx

/-- Stampacchia variational inequality equivalence for smooth concave games in maximization
convention: `WithLp.ofLp xStar` is a pure Nash equilibrium on `S` if and only if `xStar` solves
`VI(piLpStrategySet S, -gamePseudogradient u)`. -/
theorem isNashEquilibriumOn_iff_isVariationalInequalitySol_neg_gamePseudogradient
    [Fintype ι] [DecidableEq ι] {S : ∀ i, Set (E i)} {u : ι → (∀ j, E j) → ℝ}
    (hconc : ∀ i, ∀ x ∈ piLpStrategySet S,
      ConcaveOn ℝ (S i) (fun y ↦ u i (Function.update (WithLp.ofLp x) i y)))
    (hdiff : ∀ i, ∀ x ∈ piLpStrategySet S,
      DifferentiableAt ℝ (fun y ↦ u i (Function.update (WithLp.ofLp x) i y)) (x i))
    {xStar : PiLp 2 E} :
    IsNashEquilibriumOn S u (WithLp.ofLp xStar) ↔
      IsVariationalInequalitySol (piLpStrategySet S) (-gamePseudogradient u) xStar := by
  rw [neg_gamePseudogradient]
  exact isNashEquilibriumOn_iff_isVariationalInequalitySol_pseudogradient (fun _ ↦ one_pos)
    (fun i x hx ↦ hconc i (WithLp.toLp 2 x) (mem_piLpStrategySet_iff.mpr fun j ↦ hx j trivial))
    (fun i x hx ↦ hdiff i (WithLp.toLp 2 x) (mem_piLpStrategySet_iff.mpr fun j ↦ hx j trivial))

/-- Pointwise variational inequality characterization of pure Nash equilibria: under unilateral
concavity and differentiability on `piLpStrategySet S`, `WithLp.ofLp xStar` is a pure Nash
equilibrium on `S` if and only if `xStar ∈ piLpStrategySet S` and
`inner ℝ (x - xStar) (gamePseudogradient u xStar) ≤ 0` for all `x ∈ piLpStrategySet S`. -/
theorem isNashEquilibriumOn_iff_inner_gamePseudogradient_nonpos_of_concaveOn
    [Fintype ι] [DecidableEq ι] {S : ∀ i, Set (E i)} {u : ι → (∀ j, E j) → ℝ}
    (hconc : ∀ i, ∀ x ∈ piLpStrategySet S,
      ConcaveOn ℝ (S i) (fun y ↦ u i (Function.update (WithLp.ofLp x) i y)))
    (hdiff : ∀ i, ∀ x ∈ piLpStrategySet S,
      DifferentiableAt ℝ (fun y ↦ u i (Function.update (WithLp.ofLp x) i y)) (x i))
    {xStar : PiLp 2 E} :
    IsNashEquilibriumOn S u (WithLp.ofLp xStar) ↔
      xStar ∈ piLpStrategySet S ∧
        ∀ x ∈ piLpStrategySet S, inner ℝ (x - xStar) (gamePseudogradient u xStar) ≤ 0 := by
  rw [isNashEquilibriumOn_iff_isVariationalInequalitySol_neg_gamePseudogradient hconc hdiff,
    isVariationalInequalitySol_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun x _ ↦ ?_
  rw [Pi.neg_apply, inner_neg_left, real_inner_comm, neg_nonneg]

/-- Variational inequality characterization of pure Nash equilibria under
`IsContinuousConcaveGameOn S u`. -/
theorem isNashEquilibriumOn_iff_inner_gamePseudogradient_nonpos [Fintype ι] [DecidableEq ι]
    {S : ∀ i, Set (E i)} {u : ι → (∀ j, E j) → ℝ} (hG : IsContinuousConcaveGameOn S u)
    {xStar : PiLp 2 E} :
    IsNashEquilibriumOn S u (WithLp.ofLp xStar) ↔
      xStar ∈ piLpStrategySet S ∧
        ∀ x ∈ piLpStrategySet S, inner ℝ (x - xStar) (gamePseudogradient u xStar) ≤ 0 :=
  isNashEquilibriumOn_iff_inner_gamePseudogradient_nonpos_of_concaveOn
    (fun i _ hx ↦ hG.concaveOn i hx) (fun i _ hx ↦ hG.differentiableAt i hx)

end PseudogradientAndConcaveGame

section FiniteDimensionalExistenceAndWitnesses

/-- Existence of a pure Nash equilibrium for any continuous concave game over finite-dimensional
real inner product strategy spaces. -/
theorem exists_isNashEquilibriumOn_of_isContinuousConcaveGameOn
    {ι : Type*} [Finite ι] [DecidableEq ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)]
    {S : ∀ i, Set (E i)} {u : ι → (∀ j, E j) → ℝ} (hG : IsContinuousConcaveGameOn S u) :
    ∃ xStar : PiLp 2 E, IsNashEquilibriumOn S u (WithLp.ofLp xStar) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  obtain ⟨xStar, hxStar⟩ := exists_isVariationalInequalitySol_of_compact_convex
    (nonempty_piLpStrategySet fun i ↦ (hG.1 i).1)
    (isCompact_piLpStrategySet fun i ↦ (hG.1 i).2.1)
    (convex_piLpStrategySet fun i ↦ (hG.1 i).2.2) hG.2.2.2.2.neg
  exact ⟨xStar, (isNashEquilibriumOn_iff_isVariationalInequalitySol_neg_gamePseudogradient
    (fun i _ hx ↦ hG.concaveOn i hx) (fun i _ hx ↦ hG.differentiableAt i hx)).mpr hxStar⟩

private lemma nontrivial_Icc_unit : Nontrivial ↥(Set.Icc (-1 : ℝ) 1) :=
  ⟨⟨0, by norm_num, zero_le_one⟩, ⟨1, by norm_num, le_rfl⟩,
    fun h ↦ by have hval := congrArg Subtype.val h; norm_num at hval⟩

/-- `skewQuadraticPayoff` on `[-1, 1]²` satisfies `IsContinuousConcaveGameOn`. -/
theorem isContinuousConcaveGameOn_Icc_skewQuadraticPayoff :
    IsContinuousConcaveGameOn (fun _ : Fin 2 ↦ Set.Icc (-1 : ℝ) 1) skewQuadraticPayoff := by
  refine ⟨fun _ ↦ ⟨Set.nonempty_Icc.mpr (by norm_num), isCompact_Icc, convex_Icc (-1) 1⟩,
    Fin.forall_fin_two.mpr ⟨?_, ?_⟩,
    fun i x _ ↦
      (strictConcaveOn_skewQuadraticPayoff i (WithLp.ofLp x) (convex_Icc (-1) 1)).concaveOn,
    fun i x _ ↦ differentiableAt_skewQuadraticPayoff i (WithLp.ofLp x) (x i), ?_⟩
  · have hcont : Continuous (fun x : PiLp 2 (fun _ : Fin 2 ↦ ℝ) ↦
        -(1 / 2) * (x 0) ^ 2 + (1 / 2) * (x 0 * x 1)) := by
      have h0 : Continuous fun x : PiLp 2 (fun _ : Fin 2 ↦ ℝ) ↦ x 0 := PiLp.continuous_apply 2 _ 0
      have h1 : Continuous fun x : PiLp 2 (fun _ : Fin 2 ↦ ℝ) ↦ x 1 := PiLp.continuous_apply 2 _ 1
      fun_prop
    exact hcont.continuousOn
  · have hcont : Continuous (fun x : PiLp 2 (fun _ : Fin 2 ↦ ℝ) ↦
        -(1 / 2) * (x 1) ^ 2 - (1 / 2) * (x 0 * x 1)) := by
      have h0 : Continuous fun x : PiLp 2 (fun _ : Fin 2 ↦ ℝ) ↦ x 0 := PiLp.continuous_apply 2 _ 0
      have h1 : Continuous fun x : PiLp 2 (fun _ : Fin 2 ↦ ℝ) ↦ x 1 := PiLp.continuous_apply 2 _ 1
      fun_prop
    exact hcont.continuousOn
  · rw [funext (gamePseudogradient_eq_neg_weightedNegPseudogradient skewQuadraticPayoff)]
    exact continuous_weightedNegPseudogradient_skewQuadraticPayoff.neg.continuousOn

/-- Nontrivial positive witness for `IsContinuousConcaveGameOn` on `[-1, 1]²`. -/
theorem exists_nontrivial_isContinuousConcaveGameOn :
    ∃ (n : ℕ) (S : Fin n → Set ℝ) (u : Fin n → (Fin n → ℝ) → ℝ),
      Nontrivial (Fin n) ∧ (∀ i, Nontrivial ↥(S i)) ∧ IsContinuousConcaveGameOn S u :=
  ⟨2, fun _ ↦ Set.Icc (-1 : ℝ) 1, skewQuadraticPayoff, inferInstance,
    fun _ ↦ nontrivial_Icc_unit, isContinuousConcaveGameOn_Icc_skewQuadraticPayoff⟩

/-- Nontrivial negative witness for `IsContinuousConcaveGameOn`: convex quadratic payoffs
`u i x = (x i) ^ 2` on `[-1, 1]²` fail own-action concavity. -/
theorem exists_nontrivial_not_isContinuousConcaveGameOn :
    ∃ (n : ℕ) (S : Fin n → Set ℝ) (u : Fin n → (Fin n → ℝ) → ℝ),
      Nontrivial (Fin n) ∧ (∀ i, Nontrivial ↥(S i)) ∧ ¬ IsContinuousConcaveGameOn S u := by
  refine ⟨2, fun _ ↦ Set.Icc (-1 : ℝ) 1, fun i x ↦ (x i) ^ 2, inferInstance,
    fun _ ↦ nontrivial_Icc_unit, fun hG ↦ ?_⟩
  have h0_mem : (0 : PiLp 2 (fun _ : Fin 2 ↦ ℝ)) ∈
      piLpStrategySet (fun _ : Fin 2 ↦ Set.Icc (-1 : ℝ) 1) :=
    mem_piLpStrategySet_iff.mpr fun _ ↦ ⟨by norm_num, zero_le_one⟩
  have hineq := (hG.concaveOn 0 h0_mem).2 (⟨le_rfl, by norm_num⟩ : (-1 : ℝ) ∈ Set.Icc (-1) 1)
    (⟨by norm_num, le_rfl⟩ : (1 : ℝ) ∈ Set.Icc (-1) 1)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  simp only [Function.update_self, smul_eq_mul] at hineq
  norm_num at hineq

end FiniteDimensionalExistenceAndWitnesses

private noncomputable def piLpSingleCLM {ι : Type*} [DecidableEq ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] (i : ι) : E i →L[ℝ] PiLp 2 E :=
  (PiLp.continuousLinearEquiv 2 ℝ E).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.single ℝ E i)

private lemma piLpUpdate_eq {ι : Type*} [DecidableEq ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    (x : PiLp 2 E) (i : ι) (y : E i) :
    (x - piLpSingleCLM i (x i)) + piLpSingleCLM i y =
      WithLp.toLp 2 (Function.update (WithLp.ofLp x) i y) := by
  ext j
  rcases eq_or_ne j i with rfl | hne
  · simp [piLpSingleCLM]
  · simp [piLpSingleCLM, Pi.single_eq_of_ne hne, Function.update_of_ne hne]

section RelativeInteriorAndInteriorNE

variable {ι : Type*} [Fintype ι] {E : ι → Type*}

private lemma mem_affineSpan_piLpStrategySet_iff
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    {S : ∀ i, Set (E i)} (hne : ∀ i, (S i).Nonempty) {x : PiLp 2 E} :
    x ∈ affineSpan ℝ (piLpStrategySet S) ↔ ∀ i, x i ∈ affineSpan ℝ (S i) := by
  classical
  constructor
  · intro hx i
    let projAff : PiLp 2 E →ᵃ[ℝ] E i := (PiLp.projₗ 2 E i).toAffineMap
    have hsub : projAff '' piLpStrategySet S ⊆ S i := by
      rintro _ ⟨y, hy, rfl⟩; exact mem_piLpStrategySet_iff.mp hy i
    have himg : projAff x ∈ projAff '' (affineSpan ℝ (piLpStrategySet S) : Set (PiLp 2 E)) :=
      ⟨x, hx, rfl⟩
    rw [← AffineSubspace.coe_map, AffineSubspace.map_span] at himg
    exact affineSpan_mono ℝ hsub himg
  · intro hx
    let p₀ : PiLp 2 E := WithLp.toLp 2 (fun i ↦ (hne i).some)
    have hp₀_S : p₀ ∈ piLpStrategySet S := mem_piLpStrategySet_iff.mpr fun i ↦ (hne i).some_mem
    have hp₀_span : p₀ ∈ affineSpan ℝ (piLpStrategySet S) := subset_affineSpan ℝ _ hp₀_S
    have hcoord : ∀ i, PiLp.single 2 i (x i - p₀ i) ∈ vectorSpan ℝ (piLpStrategySet S) := by
      intro i
      have hmem_dir : x i - p₀ i ∈ (affineSpan ℝ (S i)).direction :=
        AffineSubspace.vsub_mem_direction (hx i) (subset_affineSpan ℝ (S i) (hne i).some_mem)
      rw [direction_affineSpan,
        vectorSpan_eq_span_vsub_set_right ℝ (hne i).some_mem] at hmem_dir
      let L : E i →ₗ[ℝ] PiLp 2 E :=
        (WithLp.linearEquiv 2 ℝ (∀ j, E j)).symm.toLinearMap.comp (LinearMap.single ℝ E i)
      have hL_apply : ∀ v : E i, L v = PiLp.single 2 i v := fun _ ↦ rfl
      rw [← hL_apply]
      have hmap : Submodule.map L (Submodule.span ℝ ((fun y ↦ y -ᵥ (hne i).some) '' S i)) ≤
          vectorSpan ℝ (piLpStrategySet S) := by
        rw [Submodule.map_span, Submodule.span_le]
        rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        let q : PiLp 2 E := WithLp.toLp 2 (Function.update (WithLp.ofLp p₀) i y)
        have hq_S : q ∈ piLpStrategySet S := by
          rw [mem_piLpStrategySet_iff]; intro j
          rcases eq_or_ne j i with rfl | hne_ji
          · simpa only [q, PiLp.toLp_apply, Function.update_self] using hy
          · simpa only [q, PiLp.toLp_apply, Function.update_of_ne hne_ji] using (hne j).some_mem
        have hdiff_eq : L (y -ᵥ (hne i).some) = q -ᵥ p₀ := by
          ext j
          rcases eq_or_ne j i with rfl | hne_ji
          · simp [hL_apply, q, p₀, vsub_eq_sub]
          · simp [hL_apply, q, hne_ji, vsub_eq_sub]
        rw [hdiff_eq]
        exact vsub_mem_vectorSpan ℝ hq_S hp₀_S
      exact hmap (Submodule.mem_map_of_mem hmem_dir)
    have hsum_mem : ∑ i, PiLp.single 2 i (x i - p₀ i) ∈
        (affineSpan ℝ (piLpStrategySet S)).direction := by
      rw [direction_affineSpan]; exact Submodule.sum_mem _ fun i _ ↦ hcoord i
    have hsum_eq : (∑ i, PiLp.single 2 i (x i - p₀ i)) +ᵥ p₀ = x := by
      ext j
      change PiLp.projₗ (𝕜 := ℝ) 2 E j (∑ i, PiLp.single 2 i (x i - p₀ i)) + p₀ j = x j
      rw [map_sum, Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [Pi.single_eq_of_ne hkj.symm]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [← hsum_eq]
    exact AffineSubspace.vadd_mem_of_mem_direction hsum_mem hp₀_span

/-- The relative interior (`intrinsicInterior ℝ`) of a finite product strategy set
`piLpStrategySet S` in `PiLp 2 E` equals `piLpStrategySet (fun i ↦ intrinsicInterior ℝ (S i))`. -/
theorem intrinsicInterior_piLpStrategySet
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] (S : ∀ i, Set (E i)) :
    intrinsicInterior ℝ (piLpStrategySet S) =
      piLpStrategySet (fun i ↦ intrinsicInterior ℝ (S i)) := by
  classical
  by_cases hne : ∀ i, (S i).Nonempty
  · ext x
    rw [TauCeti.mem_intrinsicInterior_iff_eventually, mem_piLpStrategySet_iff]
    simp_rw [TauCeti.mem_intrinsicInterior_iff_eventually]
    rw [mem_affineSpan_piLpStrategySet_iff hne]
    refine ⟨fun ⟨hx_span, hev⟩ i ↦ ⟨hx_span i, ?_⟩, fun h ↦ ⟨fun i ↦ (h i).1, ?_⟩⟩
    · let φ : E i → PiLp 2 E := fun z ↦ (x - piLpSingleCLM i (x i)) + piLpSingleCLM i z
      have hφ_cont : Continuous φ := continuous_const.add (piLpSingleCLM i).continuous
      have hφ_ev : ∀ᶠ z in 𝓝 (x i),
          φ z ∈ affineSpan ℝ (piLpStrategySet S) → φ z ∈ piLpStrategySet S :=
        (hφ_cont.tendsto' (x i) x (by simp [φ])).eventually hev
      filter_upwards [hφ_ev] with z hz hz_span
      have hφ_span : φ z ∈ affineSpan ℝ (piLpStrategySet S) := by
        rw [mem_affineSpan_piLpStrategySet_iff hne]; intro j
        dsimp only [φ]
        rw [piLpUpdate_eq, PiLp.toLp_apply]
        rcases eq_or_ne j i with rfl | hne_ji
        · simpa using hz_span
        · simpa [Function.update_of_ne hne_ji] using hx_span j
      have hmem := mem_piLpStrategySet_iff.mp (hz hφ_span) i
      dsimp only [φ] at hmem
      rwa [piLpUpdate_eq, PiLp.toLp_apply, Function.update_self] at hmem
    · have hev_all : ∀ᶠ y in 𝓝 x, ∀ i, y i ∈ affineSpan ℝ (S i) → y i ∈ S i :=
        Filter.eventually_all.mpr fun i ↦
          (PiLp.continuous_apply 2 E i).continuousAt.eventually (h i).2
      filter_upwards [hev_all] with y hy hy_span
      rw [mem_affineSpan_piLpStrategySet_iff hne] at hy_span
      exact mem_piLpStrategySet_iff.mpr fun i ↦ hy i (hy_span i)
  · push Not at hne
    rcases hne with ⟨i₀, hi₀⟩
    have hprod_empty : piLpStrategySet S = ∅ := by
      ext x; simp only [mem_piLpStrategySet_iff, mem_empty_iff_false, iff_false]
      intro hx; have h := hx i₀; rwa [hi₀] at h
    have hrhs_empty : piLpStrategySet (fun i ↦ intrinsicInterior ℝ (S i)) = ∅ := by
      ext x; simp only [mem_piLpStrategySet_iff, mem_empty_iff_false, iff_false]
      intro hx; have h := hx i₀; rwa [hi₀, intrinsicInterior_empty] at h
    rw [hprod_empty, intrinsicInterior_empty, hrhs_empty]

end RelativeInteriorAndInteriorNE

section InteriorNashEquilibrium

variable {ι : Type*} {E : ι → Type*}

/-- A strategy profile `xStar : PiLp 2 E` is an interior Nash equilibrium on `S` if `xStar` belongs
to `intrinsicInterior ℝ (piLpStrategySet S)` and `WithLp.ofLp xStar` is a pure Nash equilibrium on
`S`. -/
def IsInteriorNashEquilibriumOn [DecidableEq ι]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    (S : ∀ i, Set (E i)) (u : ι → (∀ j, E j) → ℝ) (xStar : PiLp 2 E) : Prop :=
  xStar ∈ intrinsicInterior ℝ (piLpStrategySet S) ∧ IsNashEquilibriumOn S u (WithLp.ofLp xStar)

/-- Definitional equality for `IsInteriorNashEquilibriumOn`. -/
theorem isInteriorNashEquilibriumOn_def [DecidableEq ι]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    (S : ∀ i, Set (E i)) (u : ι → (∀ j, E j) → ℝ) (xStar : PiLp 2 E) :
    IsInteriorNashEquilibriumOn S u xStar =
      (xStar ∈ intrinsicInterior ℝ (piLpStrategySet S) ∧
        IsNashEquilibriumOn S u (WithLp.ofLp xStar)) := rfl

/-- Logical characterization of `IsInteriorNashEquilibriumOn`. -/
@[simp, grind =]
theorem isInteriorNashEquilibriumOn_iff [DecidableEq ι]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    {S : ∀ i, Set (E i)} {u : ι → (∀ j, E j) → ℝ} {xStar : PiLp 2 E} :
    IsInteriorNashEquilibriumOn S u xStar ↔
      xStar ∈ intrinsicInterior ℝ (piLpStrategySet S) ∧
        IsNashEquilibriumOn S u (WithLp.ofLp xStar) := Iff.rfl

/-- At an interior Nash equilibrium `xStar` of a smooth concave game on `S`, the pseudo-gradient
`gamePseudogradient u xStar` is orthogonal to every feasible displacement `x - xStar` for
`x ∈ piLpStrategySet S`. -/
theorem inner_gamePseudogradient_eq_zero_of_isInteriorNashEquilibriumOn [Fintype ι] [DecidableEq ι]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, CompleteSpace (E i)]
    {S : ∀ i, Set (E i)} {u : ι → (∀ j, E j) → ℝ} {xStar : PiLp 2 E}
    (hconc : ∀ i, ∀ x ∈ piLpStrategySet S,
      ConcaveOn ℝ (S i) (fun y ↦ u i (Function.update (WithLp.ofLp x) i y)))
    (hdiff : ∀ i, ∀ x ∈ piLpStrategySet S,
      DifferentiableAt ℝ (fun y ↦ u i (Function.update (WithLp.ofLp x) i y)) (x i))
    (hxStar : IsInteriorNashEquilibriumOn S u xStar) :
    ∀ x ∈ piLpStrategySet S, inner ℝ (x - xStar) (gamePseudogradient u xStar) = 0 := by
  have hvi := (isNashEquilibriumOn_iff_inner_gamePseudogradient_nonpos_of_concaveOn
    hconc hdiff).mp hxStar.2
  let l : PiLp 2 E →ₗ[ℝ] ℝ := (innerSL ℝ (-gamePseudogradient u xStar)).toLinearMap
  let g : PiLp 2 E →ᵃ[ℝ] ℝ := l.toAffineMap - AffineMap.const ℝ (PiLp 2 E) (l xStar)
  have hg_apply : ∀ y : PiLp 2 E, g y = -inner ℝ (y - xStar) (gamePseudogradient u xStar) := by
    intro y
    simp only [g, l, FunLike.coe_sub, Pi.sub_apply, LinearMap.coe_toAffineMap,
      ContinuousLinearMap.coe_coe, innerSL_apply_apply, AffineMap.const_apply]
    rw [inner_neg_left, inner_neg_left, real_inner_comm (x := gamePseudogradient u xStar),
      inner_sub_right]
    ring
  have hg_nonneg : ∀ y ∈ piLpStrategySet S, 0 ≤ g y := fun y hy ↦ by
    rw [hg_apply, neg_nonneg]; exact hvi.2 y hy
  intro x hx
  have hx0 := TauCeti.eq_zero_of_nonneg_of_mem_intrinsicInterior hg_nonneg hxStar.1
    (by simp [hg_apply]) hx
  rwa [hg_apply, neg_eq_zero] at hx0

/-- At a pure Nash equilibrium `xStar ∈ interior (piLpStrategySet S)`, if each player's unilateral
payoff section is Fréchet differentiable at `xStar i`, then `gamePseudogradient u xStar = 0`. -/
theorem gamePseudogradient_eq_zero_of_mem_interior [Finite ι] [DecidableEq ι]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, CompleteSpace (E i)]
    {S : ∀ i, Set (E i)} {u : ι → (∀ j, E j) → ℝ} {xStar : PiLp 2 E}
    (hx_int : xStar ∈ interior (piLpStrategySet S))
    (hx_ne : IsNashEquilibriumOn S u (WithLp.ofLp xStar))
    (hdiff : ∀ i,
      DifferentiableAt ℝ (fun y ↦ u i (Function.update (WithLp.ofLp xStar) i y)) (xStar i)) :
    gamePseudogradient u xStar = 0 := by
  let _ : Fintype ι := Fintype.ofFinite ι
  ext i
  rw [gamePseudogradient_apply, PiLp.zero_apply]
  let φ : E i → PiLp 2 E := fun y ↦ (xStar - piLpSingleCLM i (xStar i)) + piLpSingleCLM i y
  have hφ_cont : Continuous φ := continuous_const.add (piLpSingleCLM i).continuous
  have hnhds : φ ⁻¹' interior (piLpStrategySet S) ∈ 𝓝 (xStar i) :=
    hφ_cont.continuousAt.preimage_mem_nhds (by simpa [φ] using isOpen_interior.mem_nhds hx_int)
  have hmax : IsLocalMax (fun y ↦ u i (Function.update (WithLp.ofLp xStar) i y)) (xStar i) := by
    filter_upwards [hnhds] with y hy
    have hy_S : y ∈ S i := by
      have h := mem_piLpStrategySet_iff.mp (interior_subset hy) i
      dsimp only [φ] at h
      rwa [piLpUpdate_eq, PiLp.toLp_apply, Function.update_self] at h
    rw [Function.update_eq_self]
    exact (isNashEquilibriumOn_iff.mp hx_ne).2 i y hy_S
  exact (InnerProductSpace.toDual ℝ (E i)).map_eq_zero_iff.mp
    (hmax.hasFDerivAt_eq_zero (hdiff i).hasGradientAt.hasFDerivAt)

end InteriorNashEquilibrium

section ExactPotentialBridge

variable {ι : Type*} [DecidableEq ι] {E : ι → Type*}

/-- In an exact potential game on `S` with potential `P : PiLp 2 E → ℝ`, at any profile
`x ∈ interior (piLpStrategySet S)` where `P` is Fréchet differentiable,
`gamePseudogradient u x = gradient P x`. -/
theorem gamePseudogradient_eq_gradient_of_isExactPotentialOn [Fintype ι]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, CompleteSpace (E i)]
    {S : ∀ i, Set (E i)} {u : ι → (∀ j, E j) → ℝ} {P : PiLp 2 E → ℝ} {x : PiLp 2 E}
    (hpot : IsExactPotentialOn S u (fun z ↦ P (WithLp.toLp 2 z)))
    (hx : x ∈ interior (piLpStrategySet S)) (hP : DifferentiableAt ℝ P x) :
    gamePseudogradient u x = gradient P x := by
  have hx_pi : WithLp.ofLp x ∈ Set.pi Set.univ S :=
    fun j _ ↦ mem_piLpStrategySet_iff.mp (interior_subset hx) j
  ext i
  rw [gamePseudogradient_apply]
  let L : E i →L[ℝ] PiLp 2 E := piLpSingleCLM i
  let φ : E i → PiLp 2 E := fun y ↦ (x - L (x i)) + L y
  have hφ_self : φ (x i) = x := by simp [φ]
  have hφ_fderiv : HasFDerivAt φ L (x i) := L.hasFDerivAt.const_add (x - L (x i))
  have hP_comp : HasFDerivAt (fun y ↦ P (φ y))
      ((InnerProductSpace.toDual ℝ (PiLp 2 E) (gradient P x)).comp L) (x i) := by
    have hP_at : HasFDerivAt P (InnerProductSpace.toDual ℝ (PiLp 2 E) (gradient P x)) (φ (x i)) :=
      by rw [hφ_self]; exact hP.hasGradientAt.hasFDerivAt
    exact hP_at.comp (x i) hφ_fderiv
  have hdual_eq : (InnerProductSpace.toDual ℝ (PiLp 2 E) (gradient P x)).comp L =
      InnerProductSpace.toDual ℝ (E i) (gradient P x i) := by
    ext v
    simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply,
      PiLp.inner_apply]
    rw [Finset.sum_eq_single i]
    · simp [L, piLpSingleCLM]
    · intro j _ hne; simp [L, piLpSingleCLM, Pi.single_eq_of_ne hne]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hdual_eq] at hP_comp
  have hgrad_P : HasGradientAt (fun y ↦ P (φ y) + (u i (WithLp.ofLp x) - P x))
      (gradient P x i) (x i) :=
    (hasGradientAt_iff_hasFDerivAt.mpr hP_comp).add_const _
  have hnhds : φ ⁻¹' interior (piLpStrategySet S) ∈ 𝓝 (x i) :=
    hφ_fderiv.continuousAt.preimage_mem_nhds
      (by rw [hφ_self]; exact isOpen_interior.mem_nhds hx)
  have hev : (fun y ↦ P (φ y) + (u i (WithLp.ofLp x) - P x)) =ᶠ[𝓝 (x i)]
      (fun y ↦ u i (Function.update (WithLp.ofLp x) i y)) := by
    filter_upwards [hnhds] with y hy
    have hy_S : y ∈ S i := by
      have h := mem_piLpStrategySet_iff.mp (interior_subset hy) i
      dsimp only [φ, L] at h
      rwa [piLpUpdate_eq, PiLp.toLp_apply, Function.update_self] at h
    have hinc := hpot (WithLp.ofLp x) hx_pi i y hy_S
    dsimp only [φ, L] at hinc ⊢
    rw [← piLpUpdate_eq x i y, WithLp.toLp_ofLp] at hinc
    linarith
  exact (hgrad_P.congr_of_eventuallyEq hev.symm).gradient

/-- Unconstrained exact potential gradient identity: if `P` is an ambient exact potential for `u`
and `P` is Fréchet differentiable at `x`, then `gamePseudogradient u x = gradient P x`. -/
theorem gamePseudogradient_eq_gradient_of_isExactPotential [Fintype ι]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, CompleteSpace (E i)]
    {u : ι → (∀ j, E j) → ℝ} {P : PiLp 2 E → ℝ} {x : PiLp 2 E}
    (hpot : IsExactPotential u (fun z ↦ P (WithLp.toLp 2 z))) (hP : DifferentiableAt ℝ P x) :
    gamePseudogradient u x = gradient P x := by
  have huniv : piLpStrategySet (fun i : ι ↦ (Set.univ : Set (E i))) = Set.univ := by ext z; simp
  exact gamePseudogradient_eq_gradient_of_isExactPotentialOn
    (hpot.isExactPotentialOn (fun _ ↦ Set.univ))
    (by rw [huniv, interior_univ]; exact mem_univ x) hP

/-- Any global maximizer `xStar ∈ piLpStrategySet S` of an exact potential `P : PiLp 2 E → ℝ` on
`piLpStrategySet S` is a pure Nash equilibrium on `S`. -/
theorem isNashEquilibriumOn_of_isExactPotentialOn_isMaxOn
    {S : ∀ i, Set (E i)} {u : ι → (∀ j, E j) → ℝ} {P : PiLp 2 E → ℝ} {xStar : PiLp 2 E}
    (hpot : IsExactPotentialOn S u (fun z ↦ P (WithLp.toLp 2 z)))
    (hxStar : xStar ∈ piLpStrategySet S) (hmax : IsMaxOn P (piLpStrategySet S) xStar) :
    IsNashEquilibriumOn S u (WithLp.ofLp xStar) := by
  refine hpot.isNashEquilibriumOn_of_isMaxOn
    (fun i _ ↦ mem_piLpStrategySet_iff.mp hxStar i) (isMaxOn_iff.mpr fun y hy ↦ ?_)
  rw [WithLp.toLp_ofLp]
  exact isMaxOn_iff.mp hmax (WithLp.toLp 2 y) (mem_piLpStrategySet_iff.mpr fun i ↦ hy i trivial)

end ExactPotentialBridge

end Papers.arxiv_2011_10682

end
