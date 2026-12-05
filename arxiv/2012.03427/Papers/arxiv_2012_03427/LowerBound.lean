module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhou Lu, "A Note on John Simplex with
   Positive Dilation", arXiv:2012.03427, https://arxiv.org/abs/2012.03427. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Pointwise.Set.Scalar
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Compactness.Compact

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lower bound (`> 2`) for positive-dilation planar John simplices

This module formalizes the planar counterexample and proof from Section 4 ("Lower Bound >d
when d=2") of Zhou Lu, *A Note on John Simplex with Positive Dilation* (`arXiv:2012.03427`).
For any parameters `ε, δ ∈ (0, 1)` with `ε + δ < 1 / 2`, the five-point compact planar set
`X(ε, δ) = {A, B, C, D, E}` with
`A = (-1, 0)`, `B = (1, 0)`, `C = (-(ε + δ), 1)`, `D = (ε + δ, 1)`, `E = (0, ε - 1)`
cannot be covered by any translate `t +ᵥ (2 • T)` of the `2`-dilation of any triangle `T` whose
vertices lie in `X(ε, δ)`.

## Main declarations

- `Papers.arxiv_2012_03427.pt2`: constructor for points in `EuclideanSpace ℝ (Fin 2)` with
  `@[simp]` projections `pt2_zero` and `pt2_one`.
- `Papers.arxiv_2012_03427.pointA`, `pointB`, `pointC`, `pointD`, `pointE`,
  `counterexampleSet`: the five-point planar counterexample family `X(ε, δ)`, together with
  `isCompact_counterexampleSet` and `nonempty_counterexampleSet`.
- `Papers.arxiv_2012_03427.reflectX`: linear reflection `(x, y) ↦ (-x, y)` preserving
  `counterexampleSet ε δ`.
- `Papers.arxiv_2012_03427.mem_convexHull_triple_iff`,
  `mem_vadd_two_smul_convexHull_triple_iff`: barycentric characterizations of triangles and
  translates of their `2`-dilations.
- `Papers.arxiv_2012_03427.case6Intercept`, `case6_intercept_formula`,
  `case6_intercept_lt_two`: exact Case 6 horizontal intercept formula and `< 2` bound.
- `Papers.arxiv_2012_03427.counterexampleSet_not_covered_two_smul`,
  `exists_compact_not_covered_two_smul_triangle`: main impossibility theorem across all vertex
  triples and translates.

## Source correspondence

- Section 4, Theorem (`main.tex:125-183`): formalized by `counterexampleSet_not_covered_two_smul`
  and `exists_compact_not_covered_two_smul_triangle`, covering degenerate repeated-vertex
  triples via collinearity and the ten distinct 3-element subsets via the six canonical cases
  (`case1_not_covered` through `case6_not_covered`) and horizontal reflection `reflectX`.

## Formalization Notes

- In Case 6 (`main.tex:156`), extending `AD` by `2` from `A = (-1, 0)` through `D = (ε + δ, 1)`
  gives `D' = (1 + 2(ε + δ), 2)` rather than `(1 + 2(ε + δ), 1)`; the subsequent slope
  `(2 - ε) / (ε + δ)` in `main.tex:165` uses the true point `(1 + 2(ε + δ), 2)`.
- In Case 6 (`main.tex:175-177`), the horizontal intercept expression simplifies to
  `2 - 2ε(ε + δ) / (1 - ε)` (proved in `case6_intercept_formula`) rather than
  `2 - (ε + δ)(1 + 2ε - ε^2) / ((1 - ε)(2 - ε))`; the bound `< 2` still holds.
-/

@[expose] public section

open scoped Pointwise

noncomputable section

namespace Papers.arxiv_2012_03427

/-! ### Planar coordinates and the five-point family -/

/-- Construct a point in the Euclidean plane `ℝ²` from its Cartesian coordinates `(x, y)`. -/
def pt2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, y]

@[simp]
theorem pt2_zero (x y : ℝ) : pt2 x y 0 = x :=
  rfl

@[simp]
theorem pt2_one (x y : ℝ) : pt2 x y 1 = y :=
  rfl

/-- Coordinate evaluation of `pt2 x y` at `i : Fin 2`. -/
theorem pt2_apply (x y : ℝ) (i : Fin 2) : pt2 x y i = ![x, y] i :=
  rfl

/-- Two points in `EuclideanSpace ℝ (Fin 2)` are equal iff both coordinates match. -/
theorem eq_iff_coord_eq {p q : EuclideanSpace ℝ (Fin 2)} :
    p = q ↔ p 0 = q 0 ∧ p 1 = q 1 := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · rintro ⟨h0, h1⟩
    ext i
    fin_cases i
    · exact h0
    · exact h1

@[simp]
theorem pt2_inj {x₁ y₁ x₂ y₂ : ℝ} : pt2 x₁ y₁ = pt2 x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ := by
  simp [eq_iff_coord_eq]

/-- Coordinatewise formula for vector addition on `pt2`. -/
theorem pt2_add (x₁ y₁ x₂ y₂ : ℝ) : pt2 x₁ y₁ + pt2 x₂ y₂ = pt2 (x₁ + x₂) (y₁ + y₂) := by
  rw [eq_iff_coord_eq]
  simp

/-- Coordinatewise formula for vector subtraction on `pt2`. -/
theorem pt2_sub (x₁ y₁ x₂ y₂ : ℝ) : pt2 x₁ y₁ - pt2 x₂ y₂ = pt2 (x₁ - x₂) (y₁ - y₂) := by
  rw [eq_iff_coord_eq]
  simp

/-- Coordinatewise formula for scalar multiplication on `pt2`. -/
theorem pt2_smul (c x y : ℝ) : c • pt2 x y = pt2 (c * x) (c * y) := by
  rw [eq_iff_coord_eq]
  simp

/-- Base vertex `A = (-1, 0)` of the five-point planar counterexample. -/
def pointA : EuclideanSpace ℝ (Fin 2) := pt2 (-1) 0

/-- Base vertex `B = (1, 0)` of the five-point planar counterexample. -/
def pointB : EuclideanSpace ℝ (Fin 2) := pt2 1 0

/-- Upper-left vertex `C = (-(ε + δ), 1)` of the five-point planar counterexample. -/
def pointC (ε δ : ℝ) : EuclideanSpace ℝ (Fin 2) := pt2 (-(ε + δ)) 1

/-- Upper-right vertex `D = (ε + δ, 1)` of the five-point planar counterexample. -/
def pointD (ε δ : ℝ) : EuclideanSpace ℝ (Fin 2) := pt2 (ε + δ) 1

/-- Lower apex `E = (0, ε - 1)` of the five-point planar counterexample. -/
def pointE (ε : ℝ) : EuclideanSpace ℝ (Fin 2) := pt2 0 (ε - 1)

@[simp]
theorem pointA_zero : pointA 0 = -1 := rfl

@[simp]
theorem pointA_one : pointA 1 = 0 := rfl

@[simp]
theorem pointB_zero : pointB 0 = 1 := rfl

@[simp]
theorem pointB_one : pointB 1 = 0 := rfl

@[simp]
theorem pointC_zero (ε δ : ℝ) : pointC ε δ 0 = -(ε + δ) := rfl

@[simp]
theorem pointC_one (ε δ : ℝ) : pointC ε δ 1 = 1 := rfl

@[simp]
theorem pointD_zero (ε δ : ℝ) : pointD ε δ 0 = ε + δ := rfl

@[simp]
theorem pointD_one (ε δ : ℝ) : pointD ε δ 1 = 1 := rfl

@[simp]
theorem pointE_zero (ε : ℝ) : pointE ε 0 = 0 := rfl

@[simp]
theorem pointE_one (ε : ℝ) : pointE ε 1 = ε - 1 := rfl

/-- The five-point planar set `X(ε, δ) = {A, B, C, D, E}` refuting `2T`-covering in `ℝ²`. -/
def counterexampleSet (ε δ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {pointA, pointB, pointC ε δ, pointD ε δ, pointE ε}

/-- Unfolding lemma for `counterexampleSet`. -/
theorem counterexampleSet_def (ε δ : ℝ) :
    counterexampleSet ε δ = {pointA, pointB, pointC ε δ, pointD ε δ, pointE ε} :=
  rfl

/-- Membership characterization for `counterexampleSet`. -/
theorem mem_counterexampleSet_iff (ε δ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ counterexampleSet ε δ ↔
      p = pointA ∨ p = pointB ∨ p = pointC ε δ ∨ p = pointD ε δ ∨ p = pointE ε :=
  Iff.rfl

@[simp]
theorem pointA_mem_counterexampleSet (ε δ : ℝ) : pointA ∈ counterexampleSet ε δ := by
  simp [counterexampleSet]

@[simp]
theorem pointB_mem_counterexampleSet (ε δ : ℝ) : pointB ∈ counterexampleSet ε δ := by
  simp [counterexampleSet]

@[simp]
theorem pointC_mem_counterexampleSet (ε δ : ℝ) : pointC ε δ ∈ counterexampleSet ε δ := by
  simp [counterexampleSet]

@[simp]
theorem pointD_mem_counterexampleSet (ε δ : ℝ) : pointD ε δ ∈ counterexampleSet ε δ := by
  simp [counterexampleSet]

@[simp]
theorem pointE_mem_counterexampleSet (ε δ : ℝ) : pointE ε ∈ counterexampleSet ε δ := by
  simp [counterexampleSet]

/-- The five-point set `counterexampleSet ε δ` is finite. -/
theorem finite_counterexampleSet (ε δ : ℝ) : (counterexampleSet ε δ).Finite := by
  simp [counterexampleSet]

/-- The five-point set `counterexampleSet ε δ` is compact. -/
theorem isCompact_counterexampleSet (ε δ : ℝ) : IsCompact (counterexampleSet ε δ) :=
  (finite_counterexampleSet ε δ).isCompact

/-- The five-point set `counterexampleSet ε δ` is nonempty. -/
theorem nonempty_counterexampleSet (ε δ : ℝ) : (counterexampleSet ε δ).Nonempty :=
  ⟨pointA, pointA_mem_counterexampleSet ε δ⟩

/-! ### Reflection symmetry across the vertical axis -/

/-- Linear reflection `(x, y) ↦ (-x, y)` across the vertical axis in `ℝ²`. -/
def reflectX : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun p := pt2 (-p 0) (p 1)
  invFun p := pt2 (-p 0) (p 1)
  left_inv p := by
    rw [eq_iff_coord_eq]
    simp
  right_inv p := by
    rw [eq_iff_coord_eq]
    simp
  map_add' p q := by
    rw [eq_iff_coord_eq]
    simp [add_comm]
  map_smul' c p := by
    rw [eq_iff_coord_eq]
    simp [mul_neg]

/-- Coordinatewise formula for `reflectX`. -/
theorem reflectX_apply (p : EuclideanSpace ℝ (Fin 2)) :
    reflectX p = pt2 (-p 0) (p 1) :=
  rfl

@[simp]
theorem reflectX_pt2 (x y : ℝ) : reflectX (pt2 x y) = pt2 (-x) y := by
  simp [reflectX_apply]

@[simp]
theorem reflectX_symm : reflectX.symm = reflectX :=
  rfl

@[simp]
theorem reflectX_involutive (p : EuclideanSpace ℝ (Fin 2)) : reflectX (reflectX p) = p :=
  reflectX.left_inv p

@[simp]
theorem reflectX_pointA : reflectX pointA = pointB := by
  rw [eq_iff_coord_eq]
  simp [reflectX_apply]

@[simp]
theorem reflectX_pointB : reflectX pointB = pointA := by
  rw [eq_iff_coord_eq]
  simp [reflectX_apply]

@[simp]
theorem reflectX_pointC (ε δ : ℝ) : reflectX (pointC ε δ) = pointD ε δ := by
  rw [eq_iff_coord_eq]
  simp [reflectX_apply]

@[simp]
theorem reflectX_pointD (ε δ : ℝ) : reflectX (pointD ε δ) = pointC ε δ := by
  rw [eq_iff_coord_eq]
  simp [reflectX_apply]

@[simp]
theorem reflectX_pointE (ε : ℝ) : reflectX (pointE ε) = pointE ε := by
  rw [eq_iff_coord_eq]
  simp [reflectX_apply]

/-- Reflection `reflectX` preserves `counterexampleSet ε δ` as a set. -/
theorem reflectX_image_counterexampleSet (ε δ : ℝ) :
    reflectX '' counterexampleSet ε δ = counterexampleSet ε δ := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    rw [mem_counterexampleSet_iff] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · simp only [reflectX_pointA, pointB_mem_counterexampleSet]
    · simp only [reflectX_pointB, pointA_mem_counterexampleSet]
    · simp only [reflectX_pointC, pointD_mem_counterexampleSet]
    · simp only [reflectX_pointD, pointC_mem_counterexampleSet]
    · simp only [reflectX_pointE, pointE_mem_counterexampleSet]
  · intro hp
    refine ⟨reflectX p, ?_, reflectX_involutive p⟩
    rw [mem_counterexampleSet_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · simp only [reflectX_pointA, pointB_mem_counterexampleSet]
    · simp only [reflectX_pointB, pointA_mem_counterexampleSet]
    · simp only [reflectX_pointC, pointD_mem_counterexampleSet]
    · simp only [reflectX_pointD, pointC_mem_counterexampleSet]
    · simp only [reflectX_pointE, pointE_mem_counterexampleSet]

/-- Membership in `counterexampleSet ε δ` is invariant under `reflectX`. -/
theorem reflectX_mem_counterexampleSet_iff (ε δ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    reflectX p ∈ counterexampleSet ε δ ↔ p ∈ counterexampleSet ε δ := by
  conv_lhs => rw [← reflectX_image_counterexampleSet ε δ]
  exact reflectX.injective.mem_set_image

/-! ### Barycentric characterization, symmetry reduction, and collinearity -/

/-- Barycentric characterization of membership in the convex hull of three points. -/
theorem mem_convexHull_triple_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p q r z : E) :
    z ∈ convexHull ℝ ({p, q, r} : Set E) ↔
      ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
        z = α • p + β • q + γ • r := by
  constructor
  · intro hz
    let u : Fin 3 → E := ![p, q, r]
    have hrange : ({p, q, r} : Set E) = Set.range u := by
      ext x
      constructor
      · intro hx
        rcases hx with rfl | rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
      · rintro ⟨i, rfl⟩
        fin_cases i <;> simp [u]
    rw [hrange, convexHull_range_eq_exists_affineCombination] at hz
    rcases hz with ⟨s, w, hw0, hw1, haff⟩
    let w' : Fin 3 → ℝ := fun i => if i ∈ s then w i else 0
    have hw'0 : ∀ i, 0 ≤ w' i := by
      intro i
      by_cases hi : i ∈ s
      · simp [w', hi, hw0 i hi]
      · simp [w', hi]
    have hw'1 : ∑ i : Fin 3, w' i = 1 := by
      rw [← hw1, ← Finset.sum_subset (Finset.subset_univ s)]
      · refine Finset.sum_congr rfl fun i hi => ?_
        simp [w', hi]
      · intro i _ hi
        simp [w', hi]
    have hsum : ∑ i : Fin 3, w' i • u i = z := by
      rw [← haff, s.affineCombination_eq_linear_combination u w hw1,
        ← Finset.sum_subset (Finset.subset_univ s)]
      · refine Finset.sum_congr rfl fun i hi => ?_
        simp [w', hi]
      · intro i _ hi
        simp [w', hi]
    refine ⟨w' 0, w' 1, w' 2, hw'0 0, hw'0 1, hw'0 2, ?_, ?_⟩
    · simpa [Fin.sum_univ_three] using hw'1
    · rw [← hsum]
      simp [Fin.sum_univ_three, u, add_assoc]
  · rintro ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
    let w : Fin 3 → ℝ := ![α, β, γ]
    let u : Fin 3 → E := ![p, q, r]
    refine mem_convexHull_of_exists_fintype w u ?_ ?_ ?_ ?_
    · intro i
      fin_cases i <;> assumption
    · simpa [Fin.sum_univ_three, w] using hsum
    · intro i
      fin_cases i <;> simp [u]
    · simp [Fin.sum_univ_three, w, u, add_assoc]

/-- Characterization of a translate of a scaled triangle `t +ᵥ (c • convexHull ℝ {p, q, r})`. -/
theorem mem_vadd_smul_convexHull_triple_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    (t : E) (c : ℝ) (p q r z : E) :
    z ∈ t +ᵥ (c • convexHull ℝ ({p, q, r} : Set E)) ↔
      ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
        z = t + c • (α • p + β • q + γ • r) := by
  rw [Set.mem_vadd_set]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [Set.mem_smul_set] at hy
    rcases hy with ⟨x, hx, rfl⟩
    rw [mem_convexHull_triple_iff] at hx
    rcases hx with ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
    exact ⟨α, β, γ, hα, hβ, hγ, hsum, by simp [vadd_eq_add]⟩
  · rintro ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
    refine ⟨c • (α • p + β • q + γ • r), ?_, by simp [vadd_eq_add]⟩
    refine Set.smul_mem_smul_set ?_
    rw [mem_convexHull_triple_iff]
    exact ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩

/-- Characterization of a translate of a `2`-dilated triangle
`t +ᵥ ((2 : ℝ) • convexHull ℝ {p, q, r})`. -/
theorem mem_vadd_two_smul_convexHull_triple_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    (t : E) (p q r z : E) :
    z ∈ t +ᵥ ((2 : ℝ) • convexHull ℝ ({p, q, r} : Set E)) ↔
      ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
        z = t + (2 : ℝ) • (α • p + β • q + γ • r) :=
  mem_vadd_smul_convexHull_triple_iff t 2 p q r z

/-- Transport non-covering of `counterexampleSet ε δ` across vertical reflection `reflectX`. -/
theorem not_subset_two_smul_convexHull_reflectX {ε δ : ℝ}
    {s : Set (EuclideanSpace ℝ (Fin 2))}
    (h : ∀ t : EuclideanSpace ℝ (Fin 2),
      ¬ (counterexampleSet ε δ ⊆ t +ᵥ ((2 : ℝ) • convexHull ℝ s))) :
    ∀ t : EuclideanSpace ℝ (Fin 2),
      ¬ (counterexampleSet ε δ ⊆ t +ᵥ ((2 : ℝ) • convexHull ℝ (reflectX '' s))) := by
  intro t hsub
  refine h (reflectX t) ?_
  intro x hx
  have hrx : reflectX x ∈ t +ᵥ ((2 : ℝ) • convexHull ℝ (reflectX '' s)) :=
    hsub ((reflectX_mem_counterexampleSet_iff ε δ x).2 hx)
  rw [Set.mem_vadd_set] at hrx
  rcases hrx with ⟨w, hw, hw_eq⟩
  rw [Set.mem_smul_set] at hw
  rcases hw with ⟨y, hy, rfl⟩
  have him := (reflectX.toLinearMap).image_convexHull s
  simp only [LinearEquiv.coe_coe] at him
  rw [← him] at hy
  rcases hy with ⟨z, hz, rfl⟩
  have hxeq : x = reflectX t + (2 : ℝ) • z := by
    have h := congrArg reflectX hw_eq
    rw [vadd_eq_add, map_add, map_smul, reflectX_involutive, reflectX_involutive] at h
    exact h.symm
  rw [hxeq]
  exact Set.vadd_mem_vadd_set (Set.smul_mem_smul_set hz)

/-- Any three points in a translate of a `2`-dilated segment `convexHull ℝ {u, w}` are
collinear. -/
theorem collinear_two_smul_convexHull_pair (t u w z₁ z₂ z₃ : EuclideanSpace ℝ (Fin 2))
    (hz₁ : z₁ ∈ t +ᵥ ((2 : ℝ) • convexHull ℝ ({u, w} : Set (EuclideanSpace ℝ (Fin 2)))))
    (hz₂ : z₂ ∈ t +ᵥ ((2 : ℝ) • convexHull ℝ ({u, w} : Set (EuclideanSpace ℝ (Fin 2)))))
    (hz₃ : z₃ ∈ t +ᵥ ((2 : ℝ) • convexHull ℝ ({u, w} : Set (EuclideanSpace ℝ (Fin 2))))) :
    (z₃ 0 - z₁ 0) * (z₂ 1 - z₁ 1) - (z₃ 1 - z₁ 1) * (z₂ 0 - z₁ 0) = 0 := by
  have hpair : ({u, w} : Set (EuclideanSpace ℝ (Fin 2))) = {u, u, w} := by
    ext x
    simp
  rw [hpair, mem_vadd_two_smul_convexHull_triple_iff] at hz₁ hz₂ hz₃
  rcases hz₁ with ⟨α₁, β₁, γ₁, _, _, _, hsum₁, rfl⟩
  rcases hz₂ with ⟨α₂, β₂, γ₂, _, _, _, hsum₂, rfl⟩
  rcases hz₃ with ⟨α₃, β₃, γ₃, _, _, _, hsum₃, rfl⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hαβ₁ : α₁ + β₁ = 1 - γ₁ := by linarith
  have hαβ₂ : α₂ + β₂ = 1 - γ₂ := by linarith
  have hαβ₃ : α₃ + β₃ = 1 - γ₃ := by linarith
  have h01 : α₁ * u 0 + β₁ * u 0 + γ₁ * w 0 = u 0 + γ₁ * (w 0 - u 0) := by
    calc
      α₁ * u 0 + β₁ * u 0 + γ₁ * w 0 = (α₁ + β₁) * u 0 + γ₁ * w 0 := by ring
      _ = (1 - γ₁) * u 0 + γ₁ * w 0 := by rw [hαβ₁]
      _ = u 0 + γ₁ * (w 0 - u 0) := by ring
  have h02 : α₂ * u 0 + β₂ * u 0 + γ₂ * w 0 = u 0 + γ₂ * (w 0 - u 0) := by
    calc
      α₂ * u 0 + β₂ * u 0 + γ₂ * w 0 = (α₂ + β₂) * u 0 + γ₂ * w 0 := by ring
      _ = (1 - γ₂) * u 0 + γ₂ * w 0 := by rw [hαβ₂]
      _ = u 0 + γ₂ * (w 0 - u 0) := by ring
  have h03 : α₃ * u 0 + β₃ * u 0 + γ₃ * w 0 = u 0 + γ₃ * (w 0 - u 0) := by
    calc
      α₃ * u 0 + β₃ * u 0 + γ₃ * w 0 = (α₃ + β₃) * u 0 + γ₃ * w 0 := by ring
      _ = (1 - γ₃) * u 0 + γ₃ * w 0 := by rw [hαβ₃]
      _ = u 0 + γ₃ * (w 0 - u 0) := by ring
  have h11 : α₁ * u 1 + β₁ * u 1 + γ₁ * w 1 = u 1 + γ₁ * (w 1 - u 1) := by
    calc
      α₁ * u 1 + β₁ * u 1 + γ₁ * w 1 = (α₁ + β₁) * u 1 + γ₁ * w 1 := by ring
      _ = (1 - γ₁) * u 1 + γ₁ * w 1 := by rw [hαβ₁]
      _ = u 1 + γ₁ * (w 1 - u 1) := by ring
  have h12 : α₂ * u 1 + β₂ * u 1 + γ₂ * w 1 = u 1 + γ₂ * (w 1 - u 1) := by
    calc
      α₂ * u 1 + β₂ * u 1 + γ₂ * w 1 = (α₂ + β₂) * u 1 + γ₂ * w 1 := by ring
      _ = (1 - γ₂) * u 1 + γ₂ * w 1 := by rw [hαβ₂]
      _ = u 1 + γ₂ * (w 1 - u 1) := by ring
  have h13 : α₃ * u 1 + β₃ * u 1 + γ₃ * w 1 = u 1 + γ₃ * (w 1 - u 1) := by
    calc
      α₃ * u 1 + β₃ * u 1 + γ₃ * w 1 = (α₃ + β₃) * u 1 + γ₃ * w 1 := by ring
      _ = (1 - γ₃) * u 1 + γ₃ * w 1 := by rw [hαβ₃]
      _ = u 1 + γ₃ * (w 1 - u 1) := by ring
  rw [h01, h02, h03, h11, h12, h13]
  ring

/-- Any degenerate triple (`p = q ∨ p = r ∨ q = r`) cannot cover `counterexampleSet ε δ` under
`2`-dilation and translation, because `A`, `B`, `C` are non-collinear. -/
theorem not_covered_degenerate_triple (ε δ : ℝ) (p q r t : EuclideanSpace ℝ (Fin 2))
    (hdeg : p = q ∨ p = r ∨ q = r) :
    ¬ (counterexampleSet ε δ ⊆ t +ᵥ ((2 : ℝ) • convexHull ℝ ({p, q, r} :
      Set (EuclideanSpace ℝ (Fin 2))))) := by
  intro hsub
  have hA : pointA ∈ t +ᵥ ((2 : ℝ) • convexHull ℝ ({p, q, r} :
      Set (EuclideanSpace ℝ (Fin 2)))) := hsub (pointA_mem_counterexampleSet ε δ)
  have hB : pointB ∈ t +ᵥ ((2 : ℝ) • convexHull ℝ ({p, q, r} :
      Set (EuclideanSpace ℝ (Fin 2)))) := hsub (pointB_mem_counterexampleSet ε δ)
  have hC : pointC ε δ ∈ t +ᵥ ((2 : ℝ) • convexHull ℝ ({p, q, r} :
      Set (EuclideanSpace ℝ (Fin 2)))) := hsub (pointC_mem_counterexampleSet ε δ)
  have hcol : ∀ u w : EuclideanSpace ℝ (Fin 2),
      ({p, q, r} : Set (EuclideanSpace ℝ (Fin 2))) = {u, w} → False := by
    intro u w hset
    rw [hset] at hA hB hC
    have hdet := collinear_two_smul_convexHull_pair t u w pointA pointB (pointC ε δ) hA hB hC
    simp only [pointA_zero, pointA_one, pointB_zero, pointB_one, pointC_zero, pointC_one] at hdet
    norm_num at hdet
  rcases hdeg with rfl | rfl | rfl
  · exact hcol p r (by ext x; simp)
  · exact hcol p q (by ext x; simp [or_comm])
  · exact hcol p q (by ext x; simp)

/-! ### Case 1: `T = △ CDE` -/

/-- In Case 1 (`{C, D, E}`), any two points in `t +ᵥ (2 • conv {C, D, E})` have horizontal
separation at most `4(ε + δ)`. -/
theorem case1_width_bound {ε δ : ℝ} (hεδ0 : 0 < ε + δ)
    (t z₁ z₂ : EuclideanSpace ℝ (Fin 2))
    (hz₁ : z₁ ∈ t +ᵥ ((2 : ℝ) • convexHull ℝ ({pointC ε δ, pointD ε δ, pointE ε} :
      Set (EuclideanSpace ℝ (Fin 2)))))
    (hz₂ : z₂ ∈ t +ᵥ ((2 : ℝ) • convexHull ℝ ({pointC ε δ, pointD ε δ, pointE ε} :
      Set (EuclideanSpace ℝ (Fin 2))))) :
    z₂ 0 - z₁ 0 ≤ 4 * (ε + δ) := by
  rw [mem_vadd_two_smul_convexHull_triple_iff] at hz₁ hz₂
  rcases hz₁ with ⟨α₁, β₁, γ₁, hα₁, hβ₁, hγ₁, hsum₁, rfl⟩
  rcases hz₂ with ⟨α₂, β₂, γ₂, hα₂, hβ₂, hγ₂, hsum₂, rfl⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pointC_zero, pointD_zero,
    pointE_zero, mul_zero, add_zero]
  have hb₁ : -1 ≤ β₁ - α₁ ∧ β₁ - α₁ ≤ 1 := by constructor <;> linarith
  have hb₂ : -1 ≤ β₂ - α₂ ∧ β₂ - α₂ ≤ 1 := by constructor <;> linarith
  have hdiff : (β₂ - α₂) - (β₁ - α₁) ≤ 2 := by linarith [hb₁.1, hb₂.2]
  have hcoord :
      t 0 + 2 * (α₂ * -(ε + δ) + β₂ * (ε + δ)) -
        (t 0 + 2 * (α₁ * -(ε + δ) + β₁ * (ε + δ))) =
      2 * ((β₂ - α₂) - (β₁ - α₁)) * (ε + δ) := by
    ring
  rw [hcoord]
  nlinarith

/-- Case 1 (`{C, D, E}`): no translate of `2 • conv {C, D, E}` covers `counterexampleSet ε δ`. -/
theorem case1_not_covered {ε δ : ℝ} (hεδ0 : 0 < ε + δ) (hεδ : ε + δ < 1 / 2)
    (t : EuclideanSpace ℝ (Fin 2)) :
    ¬ (counterexampleSet ε δ ⊆ t +ᵥ ((2 : ℝ) • convexHull ℝ
      ({pointC ε δ, pointD ε δ, pointE ε} : Set (EuclideanSpace ℝ (Fin 2))))) := by
  intro hsub
  have hle := case1_width_bound hεδ0 t pointA pointB
    (hsub (pointA_mem_counterexampleSet ε δ)) (hsub (pointB_mem_counterexampleSet ε δ))
  simp only [pointB_zero, pointA_zero] at hle
  linarith

/-! ### Case 2: `T = △ ABE` -/

/-- In Case 2 (`{A, B, E}`), any two points in `t +ᵥ (2 • conv {A, B, E})` have vertical
separation at most `2 - 2ε`. -/
theorem case2_height_bound {ε : ℝ} (hε1 : ε < 1)
    (t z₁ z₂ : EuclideanSpace ℝ (Fin 2))
    (hz₁ : z₁ ∈ t +ᵥ ((2 : ℝ) • convexHull ℝ ({pointA, pointB, pointE ε} :
      Set (EuclideanSpace ℝ (Fin 2)))))
    (hz₂ : z₂ ∈ t +ᵥ ((2 : ℝ) • convexHull ℝ ({pointA, pointB, pointE ε} :
      Set (EuclideanSpace ℝ (Fin 2))))) :
    z₂ 1 - z₁ 1 ≤ 2 - 2 * ε := by
  rw [mem_vadd_two_smul_convexHull_triple_iff] at hz₁ hz₂
  rcases hz₁ with ⟨α₁, β₁, γ₁, hα₁, hβ₁, hγ₁, hsum₁, rfl⟩
  rcases hz₂ with ⟨α₂, β₂, γ₂, hα₂, hβ₂, hγ₂, hsum₂, rfl⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pointA_one, pointB_one,
    pointE_one, mul_zero, zero_add]
  have hγ₁_le : γ₁ ≤ 1 := by linarith
  have hγ₂_nonneg : 0 ≤ γ₂ := hγ₂
  have hcoord :
      t 1 + 2 * (γ₂ * (ε - 1)) - (t 1 + 2 * (γ₁ * (ε - 1))) =
      2 * (1 - ε) * (γ₁ - γ₂) := by
    ring
  rw [hcoord]
  nlinarith

/-- Case 2 (`{A, B, E}`): no translate of `2 • conv {A, B, E}` covers `counterexampleSet ε δ`. -/
theorem case2_not_covered {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (t : EuclideanSpace ℝ (Fin 2)) :
    ¬ (counterexampleSet ε δ ⊆ t +ᵥ ((2 : ℝ) • convexHull ℝ
      ({pointA, pointB, pointE ε} : Set (EuclideanSpace ℝ (Fin 2))))) := by
  intro hsub
  have hle := case2_height_bound hε1 t (pointE ε) (pointC ε δ)
    (hsub (pointE_mem_counterexampleSet ε δ)) (hsub (pointC_mem_counterexampleSet ε δ))
  simp only [pointC_one, pointE_one] at hle
  linarith

/-! ### Case 3: `T = △ ACD` -/

/-- In Case 3 (`{A, C, D}`), any two points at the same height in `t +ᵥ (2 • conv {A, C, D})`
have horizontal separation at most `4(ε + δ)`. -/
theorem case3_horizontal_slice_width_bound {ε δ : ℝ} (hεδ0 : 0 < ε + δ)
    (t z₁ z₂ : EuclideanSpace ℝ (Fin 2))
    (hz₁ : z₁ ∈ t +ᵥ ((2 : ℝ) • convexHull ℝ ({pointA, pointC ε δ, pointD ε δ} :
      Set (EuclideanSpace ℝ (Fin 2)))))
    (hz₂ : z₂ ∈ t +ᵥ ((2 : ℝ) • convexHull ℝ ({pointA, pointC ε δ, pointD ε δ} :
      Set (EuclideanSpace ℝ (Fin 2)))))
    (hy : z₁ 1 = z₂ 1) :
    z₂ 0 - z₁ 0 ≤ 4 * (ε + δ) := by
  rw [mem_vadd_two_smul_convexHull_triple_iff] at hz₁ hz₂
  rcases hz₁ with ⟨α₁, β₁, γ₁, hα₁, hβ₁, hγ₁, hsum₁, rfl⟩
  rcases hz₂ with ⟨α₂, β₂, γ₂, hα₂, hβ₂, hγ₂, hsum₂, rfl⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pointA_one, pointC_one,
    pointD_one, pointA_zero, pointC_zero, pointD_zero, mul_zero, zero_add, mul_one] at hy ⊢
  have hbc : β₁ + γ₁ = β₂ + γ₂ := by linarith
  have hα : α₁ = α₂ := by linarith
  have hb₁ : -1 ≤ γ₁ - β₁ ∧ γ₁ - β₁ ≤ 1 := by constructor <;> linarith
  have hb₂ : -1 ≤ γ₂ - β₂ ∧ γ₂ - β₂ ≤ 1 := by constructor <;> linarith
  have hdiff : (γ₂ - β₂) - (γ₁ - β₁) ≤ 2 := by linarith [hb₁.1, hb₂.2]
  have hcoord :
      t 0 + 2 * (α₂ * -1 + β₂ * -(ε + δ) + γ₂ * (ε + δ)) -
        (t 0 + 2 * (α₁ * -1 + β₁ * -(ε + δ) + γ₁ * (ε + δ))) =
      2 * ((γ₂ - β₂) - (γ₁ - β₁)) * (ε + δ) := by
    rw [hα]
    ring
  rw [hcoord]
  nlinarith

/-- Case 3 (`{A, C, D}`): no translate of `2 • conv {A, C, D}` covers `counterexampleSet ε δ`. -/
theorem case3_not_covered {ε δ : ℝ} (hεδ0 : 0 < ε + δ) (hεδ : ε + δ < 1 / 2)
    (t : EuclideanSpace ℝ (Fin 2)) :
    ¬ (counterexampleSet ε δ ⊆ t +ᵥ ((2 : ℝ) • convexHull ℝ
      ({pointA, pointC ε δ, pointD ε δ} : Set (EuclideanSpace ℝ (Fin 2))))) := by
  intro hsub
  have hle := case3_horizontal_slice_width_bound hεδ0 t pointA pointB
    (hsub (pointA_mem_counterexampleSet ε δ)) (hsub (pointB_mem_counterexampleSet ε δ))
    (by simp)
  simp only [pointB_zero, pointA_zero] at hle
  linarith

/-! ### Case 4: `T = △ ABC` -/

/-- In Case 4 (`{A, B, C}`), if `t +ᵥ (2 • conv {A, B, C})` contains a point at height
`≤ ε - 1`, then any two points in it at height `1` have horizontal separation at most `2ε`. -/
theorem case4_top_slice_width_bound (ε δ : ℝ)
    (t z₀ z₁ z₂ : EuclideanSpace ℝ (Fin 2))
    (hz₀ : z₀ ∈ t +ᵥ ((2 : ℝ) • convexHull ℝ ({pointA, pointB, pointC ε δ} :
      Set (EuclideanSpace ℝ (Fin 2)))))
    (hz₁ : z₁ ∈ t +ᵥ ((2 : ℝ) • convexHull ℝ ({pointA, pointB, pointC ε δ} :
      Set (EuclideanSpace ℝ (Fin 2)))))
    (hz₂ : z₂ ∈ t +ᵥ ((2 : ℝ) • convexHull ℝ ({pointA, pointB, pointC ε δ} :
      Set (EuclideanSpace ℝ (Fin 2)))))
    (hy₀ : z₀ 1 ≤ ε - 1) (hy₁ : z₁ 1 = 1) (hy₂ : z₂ 1 = 1) :
    z₂ 0 - z₁ 0 ≤ 2 * ε := by
  rw [mem_vadd_two_smul_convexHull_triple_iff] at hz₀ hz₁ hz₂
  rcases hz₀ with ⟨α₀, β₀, γ₀, hα₀, hβ₀, hγ₀, hsum₀, rfl⟩
  rcases hz₁ with ⟨α₁, β₁, γ₁, hα₁, hβ₁, hγ₁, hsum₁, rfl⟩
  rcases hz₂ with ⟨α₂, β₂, γ₂, hα₂, hβ₂, hγ₂, hsum₂, rfl⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pointA_one, pointB_one, pointC_one,
    pointA_zero, pointB_zero, pointC_zero, mul_zero, zero_add, mul_one] at hy₀ hy₁ hy₂ ⊢
  have ht₁ : t 1 ≤ ε - 1 := by linarith
  have hγ : γ₁ = γ₂ := by linarith
  have h12 : 2 * (α₁ + β₁) ≤ ε := by linarith
  have h22 : 2 * (α₂ + β₂) ≤ ε := by linarith
  have hcoord :
      t 0 + 2 * (α₂ * -1 + β₂ + γ₂ * -(ε + δ)) -
        (t 0 + 2 * (α₁ * -1 + β₁ + γ₁ * -(ε + δ))) =
      2 * ((β₂ - α₂) - (β₁ - α₁)) := by
    rw [hγ]
    ring
  rw [hcoord]
  linarith

/-- Case 4 (`{A, B, C}`): no translate of `2 • conv {A, B, C}` covers `counterexampleSet ε δ`. -/
theorem case4_not_covered {ε δ : ℝ} (hδ0 : 0 < δ) (t : EuclideanSpace ℝ (Fin 2)) :
    ¬ (counterexampleSet ε δ ⊆ t +ᵥ ((2 : ℝ) • convexHull ℝ
      ({pointA, pointB, pointC ε δ} : Set (EuclideanSpace ℝ (Fin 2))))) := by
  intro hsub
  have hle := case4_top_slice_width_bound ε δ t (pointE ε) (pointC ε δ) (pointD ε δ)
    (hsub (pointE_mem_counterexampleSet ε δ))
    (hsub (pointC_mem_counterexampleSet ε δ))
    (hsub (pointD_mem_counterexampleSet ε δ))
    (by simp) (by simp) (by simp)
  simp only [pointD_zero, pointC_zero] at hle
  linarith

/-! ### Case 5: `T = △ ACE` -/

/-- Right-edge inequality (`CE`) on `convexHull ℝ {A, C, E}`. -/
theorem case5_edge_CE {ε δ : ℝ} (hε1 : ε < 1) (hεδ : ε + δ < 1 / 2)
    {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ convexHull ℝ ({pointA, pointC ε δ, pointE ε} :
      Set (EuclideanSpace ℝ (Fin 2)))) :
    (2 - ε) * p 0 + (ε + δ) * (p 1 - (ε - 1)) ≤ 0 := by
  rw [mem_convexHull_triple_iff] at hp
  rcases hp with ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pointA_zero, pointC_zero,
    pointE_zero, pointA_one, pointC_one, pointE_one, mul_zero, add_zero, zero_add, mul_one]
  have hcoef : 0 < (2 - ε) - (ε + δ) * (1 - ε) := by nlinarith
  have hid :
      (2 - ε) * (α * -1 + β * -(ε + δ)) +
        (ε + δ) * (β + γ * (ε - 1) - (ε - 1)) =
      -((2 - ε) - (ε + δ) * (1 - ε)) * α +
        (ε + δ) * (ε - 1) * (α + β + γ - 1) := by
    ring
  rw [hid, hsum]
  nlinarith

/-- Upper-left edge inequality (`AC`) on `convexHull ℝ {A, C, E}`. -/
theorem case5_edge_AC {ε δ : ℝ} (hε1 : ε < 1) (hεδ : ε + δ < 1 / 2)
    {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ convexHull ℝ ({pointA, pointC ε δ, pointE ε} :
      Set (EuclideanSpace ℝ (Fin 2)))) :
    0 ≤ p 0 + 1 - (1 - ε - δ) * p 1 := by
  rw [mem_convexHull_triple_iff] at hp
  rcases hp with ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pointA_zero, pointC_zero,
    pointE_zero, pointA_one, pointC_one, pointE_one, mul_zero, add_zero, zero_add, mul_one]
  have hid :
      α * -1 + β * -(ε + δ) + 1 - (1 - ε - δ) * (β + γ * (ε - 1)) =
      (1 + (1 - ε - δ) * (1 - ε)) * γ - (α + β + γ - 1) := by
    ring
  have hprod : 0 ≤ 1 + (1 - ε - δ) * (1 - ε) := by nlinarith
  have hmul : 0 ≤ (1 + (1 - ε - δ) * (1 - ε)) * γ := mul_nonneg hprod hγ
  rw [hid, hsum]
  linarith

/-- Lower-left edge inequality (`AE`) on `convexHull ℝ {A, C, E}`. -/
theorem case5_edge_AE {ε δ : ℝ} (hε1 : ε < 1) (hεδ : ε + δ < 1 / 2)
    {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ convexHull ℝ ({pointA, pointC ε δ, pointE ε} :
      Set (EuclideanSpace ℝ (Fin 2)))) :
    0 ≤ (1 - ε) * (p 0 + 1) + p 1 := by
  rw [mem_convexHull_triple_iff] at hp
  rcases hp with ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pointA_zero, pointC_zero,
    pointE_zero, pointA_one, pointC_one, pointE_one, mul_zero, add_zero, zero_add, mul_one]
  have hid :
      (1 - ε) * (α * -1 + β * -(ε + δ) + 1) + (β + γ * (ε - 1)) =
      ((1 - ε) * (1 - ε - δ) + 1) * β - (1 - ε) * (α + β + γ - 1) := by
    ring
  have hprod : 0 ≤ (1 - ε) * (1 - ε - δ) + 1 := by nlinarith
  have hmul : 0 ≤ ((1 - ε) * (1 - ε - δ) + 1) * β := mul_nonneg hprod hβ
  rw [hid, hsum]
  linarith

/-- In Case 5 (`{A, C, E}`), any two points at the same height in `t +ᵥ (2 • conv {A, C, E})`
have horizontal separation at most `2 - 2(ε + δ)(1 - ε) / (2 - ε) < 2`. -/
theorem case5_slice_width_bound {ε δ : ℝ} (hε1 : ε < 1) (hεδ0 : 0 < ε + δ)
    (hεδ : ε + δ < 1 / 2) (t z₁ z₂ : EuclideanSpace ℝ (Fin 2))
    (hz₁ : z₁ ∈ t +ᵥ ((2 : ℝ) • convexHull ℝ ({pointA, pointC ε δ, pointE ε} :
      Set (EuclideanSpace ℝ (Fin 2)))))
    (hz₂ : z₂ ∈ t +ᵥ ((2 : ℝ) • convexHull ℝ ({pointA, pointC ε δ, pointE ε} :
      Set (EuclideanSpace ℝ (Fin 2)))))
    (hy : z₁ 1 = z₂ 1) :
    z₂ 0 - z₁ 0 ≤ 2 - 2 * ((ε + δ) * (1 - ε) / (2 - ε)) := by
  rw [Set.mem_vadd_set] at hz₁ hz₂
  rcases hz₁ with ⟨w₁, hw₁, rfl⟩
  rcases hz₂ with ⟨w₂, hw₂, rfl⟩
  rw [Set.mem_smul_set] at hw₁ hw₂
  rcases hw₁ with ⟨p₁, hp₁, rfl⟩
  rcases hw₂ with ⟨p₂, hp₂, rfl⟩
  simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hy ⊢
  have hpy : p₁ 1 = p₂ 1 := by linarith
  have hR : (2 - ε) * p₂ 0 + (ε + δ) * (p₂ 1 - (ε - 1)) ≤ 0 :=
    case5_edge_CE hε1 hεδ hp₂
  have hq : 0 < 2 - ε := by linarith
  have hp1_diff : (2 - ε) * (p₂ 0 - p₁ 0) ≤ (2 - ε) - (ε + δ) * (1 - ε) := by
    by_cases hy0 : 0 ≤ p₁ 1
    · have hL : 0 ≤ p₁ 0 + 1 - (1 - ε - δ) * p₁ 1 := case5_edge_AC hε1 hεδ hp₁
      have hcy : 0 < (2 - ε) * (1 - ε - δ) + (ε + δ) := by nlinarith
      nlinarith
    · have hL : 0 ≤ (1 - ε) * (p₁ 0 + 1) + p₁ 1 := case5_edge_AE hε1 hεδ hp₁
      have hcy : 0 < (2 - ε) - (1 - ε) * (ε + δ) := by nlinarith
      have hmul :
          (1 - ε) * ((2 - ε) * (p₂ 0 - p₁ 0)) ≤
            (1 - ε) * ((2 - ε) - (ε + δ) * (1 - ε)) := by
        nlinarith
      nlinarith
  have hdiv : p₂ 0 - p₁ 0 ≤ 1 - (ε + δ) * (1 - ε) / (2 - ε) := by
    have h2m : 2 - ε ≠ 0 := ne_of_gt hq
    have h1 : (p₂ 0 - p₁ 0 + (ε + δ) * (1 - ε) / (2 - ε)) * (2 - ε) ≤ 1 * (2 - ε) := by
      calc
        (p₂ 0 - p₁ 0 + (ε + δ) * (1 - ε) / (2 - ε)) * (2 - ε)
            = (p₂ 0 - p₁ 0) * (2 - ε) + (ε + δ) * (1 - ε) := by field_simp
        _ ≤ 1 * (2 - ε) := by linarith
    have h2 : p₂ 0 - p₁ 0 + (ε + δ) * (1 - ε) / (2 - ε) ≤ 1 :=
      le_of_mul_le_mul_right h1 hq
    linarith
  linarith

/-- Case 5 (`{A, C, E}`): no translate of `2 • conv {A, C, E}` covers `counterexampleSet ε δ`. -/
theorem case5_not_covered {ε δ : ℝ} (hε1 : ε < 1) (hεδ0 : 0 < ε + δ)
    (hεδ : ε + δ < 1 / 2) (t : EuclideanSpace ℝ (Fin 2)) :
    ¬ (counterexampleSet ε δ ⊆ t +ᵥ ((2 : ℝ) • convexHull ℝ
      ({pointA, pointC ε δ, pointE ε} : Set (EuclideanSpace ℝ (Fin 2))))) := by
  intro hsub
  have hle := case5_slice_width_bound hε1 hεδ0 hεδ t pointA pointB
    (hsub (pointA_mem_counterexampleSet ε δ))
    (hsub (pointB_mem_counterexampleSet ε δ))
    (by simp)
  simp only [pointB_zero, pointA_zero] at hle
  have hpos : 0 < (ε + δ) * (1 - ε) / (2 - ε) :=
    div_pos (mul_pos hεδ0 (by linarith)) (by linarith)
  linarith

/-! ### Case 6: `T = △ ADE` -/

/-- Upper-left edge inequality (`AD`) on `convexHull ℝ {A, D, E}`. -/
theorem case6_edge_AD {ε δ : ℝ} (hε1 : ε < 1) (hεδ0 : 0 < ε + δ)
    {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ convexHull ℝ ({pointA, pointD ε δ, pointE ε} :
      Set (EuclideanSpace ℝ (Fin 2)))) :
    0 ≤ p 0 + 1 - (1 + ε + δ) * p 1 := by
  rw [mem_convexHull_triple_iff] at hp
  rcases hp with ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pointA_zero, pointD_zero,
    pointE_zero, pointA_one, pointD_one, pointE_one, mul_zero, add_zero, zero_add, mul_one]
  have hid :
      α * -1 + β * (ε + δ) + 1 - (1 + ε + δ) * (β + γ * (ε - 1)) =
      (1 + (1 + ε + δ) * (1 - ε)) * γ - (α + β + γ - 1) := by
    ring
  have hprod : 0 ≤ 1 + (1 + ε + δ) * (1 - ε) := by nlinarith
  have hmul : 0 ≤ (1 + (1 + ε + δ) * (1 - ε)) * γ := mul_nonneg hprod hγ
  rw [hid, hsum]
  linarith

/-- Right edge inequality (`DE`) on `convexHull ℝ {A, D, E}`. -/
theorem case6_edge_DE {ε δ : ℝ} (hε1 : ε < 1) (hεδ0 : 0 < ε + δ)
    {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ convexHull ℝ ({pointA, pointD ε δ, pointE ε} :
      Set (EuclideanSpace ℝ (Fin 2)))) :
    (2 - ε) * p 0 - (ε + δ) * p 1 ≤ (ε + δ) * (1 - ε) := by
  rw [mem_convexHull_triple_iff] at hp
  rcases hp with ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pointA_zero, pointD_zero,
    pointE_zero, pointA_one, pointD_one, pointE_one, mul_zero, add_zero, zero_add, mul_one]
  have hid :
      (2 - ε) * (α * -1 + β * (ε + δ)) - (ε + δ) * (β + γ * (ε - 1)) -
        (ε + δ) * (1 - ε) =
      -((2 - ε) + (ε + δ) * (1 - ε)) * α + (ε + δ) * (1 - ε) * (α + β + γ - 1) := by
    ring
  have hprod : 0 ≤ (2 - ε) + (ε + δ) * (1 - ε) := by nlinarith
  have hmul : 0 ≤ ((2 - ε) + (ε + δ) * (1 - ε)) * α := mul_nonneg hprod hα
  have hle :
      (2 - ε) * (α * -1 + β * (ε + δ)) - (ε + δ) * (β + γ * (ε - 1)) -
        (ε + δ) * (1 - ε) ≤ 0 := by
    rw [hid, hsum]
    linarith
  linarith

/-- Lower-left edge inequality (`AE`) on `convexHull ℝ {A, D, E}`. -/
theorem case6_edge_AE {ε δ : ℝ} (hε1 : ε < 1) (hεδ0 : 0 < ε + δ)
    {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ convexHull ℝ ({pointA, pointD ε δ, pointE ε} :
      Set (EuclideanSpace ℝ (Fin 2)))) :
    0 ≤ (1 - ε) * (p 0 + 1) + p 1 := by
  rw [mem_convexHull_triple_iff] at hp
  rcases hp with ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pointA_zero, pointD_zero,
    pointE_zero, pointA_one, pointD_one, pointE_one, mul_zero, add_zero, zero_add, mul_one]
  have hid :
      (1 - ε) * (α * -1 + β * (ε + δ) + 1) + (β + γ * (ε - 1)) =
      ((1 - ε) * (1 + ε + δ) + 1) * β - (1 - ε) * (α + β + γ - 1) := by
    ring
  have hprod : 0 ≤ (1 - ε) * (1 + ε + δ) + 1 := by nlinarith
  have hmul : 0 ≤ ((1 - ε) * (1 + ε + δ) + 1) * β := mul_nonneg hprod hβ
  rw [hid, hsum]
  linarith

/-- Extremal `y`-coordinate bound arising from the intersection of the Case 6 boundary lines. -/
def case6UpperY (ε δ : ℝ) : ℝ :=
  -(2 : ℝ) / ((2 - ε) / (ε + δ) + 1 - ε)

/-- Horizontal intercept length of the `2`-dilated Case 6 triangle at height `case6UpperY ε δ`. -/
def case6Intercept (ε δ : ℝ) : ℝ :=
  (2 - 2 * ε - 2 / ((2 - ε) / (ε + δ) + 1 - ε)) *
    (1 + (ε + δ) * (1 - ε) / (2 - ε)) / (1 - ε)

/-- Exact simplified algebraic formula for `case6Intercept ε δ`. -/
theorem case6_intercept_formula {ε δ : ℝ} (hε1 : ε < 1) (hεδ0 : 0 < ε + δ) :
    case6Intercept ε δ = 2 - 2 * ε * (ε + δ) / (1 - ε) := by
  have h1 : 1 - ε ≠ 0 := by linarith
  have h2 : 2 - ε ≠ 0 := by linarith
  have h3 : ε + δ ≠ 0 := ne_of_gt hεδ0
  have h5 : (2 - ε) + (1 - ε) * (ε + δ) ≠ 0 := ne_of_gt (by nlinarith)
  have hid :
      (2 - ε) / (ε + δ) + 1 - ε = ((2 - ε) + (1 - ε) * (ε + δ)) / (ε + δ) := by
    field_simp
    ring
  unfold case6Intercept
  rw [hid]
  field_simp
  ring

/-- The Case 6 horizontal intercept `case6Intercept ε δ` is strictly less than `2`. -/
theorem case6_intercept_lt_two {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) :
    case6Intercept ε δ < 2 := by
  have hεδ0 : 0 < ε + δ := by linarith
  rw [case6_intercept_formula hε1 hεδ0]
  have hpos : 0 < 2 * ε * (ε + δ) / (1 - ε) :=
    div_pos (mul_pos (mul_pos two_pos hε0) hεδ0) (by linarith)
  linarith

/-- In the Case 6 shifted coordinates `qB = A + 2 • (pB - A)`, the containment of `B` and `C`
forces the two line bounds and extremal `y`-coordinate bound `qB 1 ≤ case6UpperY ε δ`. -/
theorem case6_shifted_y_le_upperY {ε δ : ℝ} (hε1 : ε < 1) (hεδ0 : 0 < ε + δ)
    {pB pC : EuclideanSpace ℝ (Fin 2)}
    (hpB : pB ∈ convexHull ℝ ({pointA, pointD ε δ, pointE ε} :
      Set (EuclideanSpace ℝ (Fin 2))))
    (hpC : pC ∈ convexHull ℝ ({pointA, pointD ε δ, pointE ε} :
      Set (EuclideanSpace ℝ (Fin 2))))
    (hBC0 : pC 0 - pB 0 = -(1 + ε + δ) / 2)
    (hBC1 : pC 1 - pB 1 = 1 / 2) :
    let qB := pointA + (2 : ℝ) • (pB - pointA)
    qB 1 ≤ (qB 0 - (ε + δ)) / (1 + ε + δ) - 1 ∧
      ((2 - ε) / (ε + δ)) * (qB 0 - 1 - 2 * (ε + δ) * (1 - ε) / (2 - ε)) ≤ qB 1 ∧
      qB 1 ≤ case6UpperY ε δ := by
  intro qB
  have hAD := case6_edge_AD hε1 hεδ0 hpC
  have hDE := case6_edge_DE hε1 hεδ0 hpB
  have hC0 : pC 0 = pB 0 - (1 + ε + δ) / 2 := by linarith
  have hC1 : pC 1 = pB 1 + 1 / 2 := by linarith
  have hq0 : qB 0 = 2 * pB 0 + 1 := by
    simp [qB, PiLp.add_apply, PiLp.smul_apply]
    ring
  have hq1 : qB 1 = 2 * pB 1 := by
    simp [qB, PiLp.add_apply, PiLp.smul_apply]
  have h1 : (1 + ε + δ) * (qB 1 + 1) ≤ qB 0 - (ε + δ) := by
    rw [hq0, hq1]
    rw [hC0, hC1] at hAD
    linarith
  have h1' : qB 1 ≤ (qB 0 - (ε + δ)) / (1 + ε + δ) - 1 := by
    rw [le_sub_iff_add_le, le_div_iff₀ (by linarith)]
    linarith
  have h2 : (2 - ε) * (qB 0 - 1 - 2 * (ε + δ) * (1 - ε) / (2 - ε)) ≤
      (ε + δ) * qB 1 := by
    rw [hq0, hq1]
    have h2m : 2 - ε ≠ 0 := by linarith
    calc
      (2 - ε) * (2 * pB 0 + 1 - 1 - 2 * (ε + δ) * (1 - ε) / (2 - ε))
          = 2 * ((2 - ε) * pB 0 - (ε + δ) * (1 - ε)) := by field_simp; ring
      _ ≤ 2 * ((ε + δ) * pB 1) := by linarith
      _ = (ε + δ) * (2 * pB 1) := by ring
  have h2' : ((2 - ε) / (ε + δ)) * (qB 0 - 1 - 2 * (ε + δ) * (1 - ε) / (2 - ε)) ≤
      qB 1 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hεδ0]
    linarith
  have hden : 0 < (2 - ε) / (ε + δ) + 1 - ε := by
    have := div_pos (by linarith : 0 < 2 - ε) hεδ0
    linarith
  have hcomb : ((2 - ε) / (ε + δ) + 1 - ε) * qB 1 ≤ -2 := by
    have he1 : (1 + ε + δ) * qB 1 - qB 0 ≤ -1 - 2 * (ε + δ) := by linarith
    have he2 : (2 - ε) * qB 0 - (ε + δ) * qB 1 ≤ (2 - ε) + 2 * (ε + δ) * (1 - ε) := by
      have h2m : 2 - ε ≠ 0 := by linarith
      have hmul :
          (2 - ε) * (qB 0 - 1 - 2 * (ε + δ) * (1 - ε) / (2 - ε)) =
            (2 - ε) * qB 0 - (2 - ε) - 2 * (ε + δ) * (1 - ε) := by
        field_simp
      linarith
    have hmul1 : (2 - ε) * ((1 + ε + δ) * qB 1 - qB 0) ≤ (2 - ε) * (-1 - 2 * (ε + δ)) :=
      mul_le_mul_of_nonneg_left he1 (by linarith)
    have hscaled : ((2 - ε) + (1 - ε) * (ε + δ)) * qB 1 ≤ -2 * (ε + δ) := by linarith
    have hid :
        ((2 - ε) / (ε + δ) + 1 - ε) * qB 1 =
          (((2 - ε) + (1 - ε) * (ε + δ)) * qB 1) / (ε + δ) := by
      have hne : ε + δ ≠ 0 := ne_of_gt hεδ0
      field_simp
      ring
    rw [hid, div_le_iff₀ hεδ0]
    linarith
  have h3 : qB 1 ≤ case6UpperY ε δ := by
    unfold case6UpperY
    rw [le_div_iff₀ hden]
    linarith
  exact ⟨h1', h2', h3⟩

/-- Case 6 (`{A, D, E}`): no translate of `2 • conv {A, D, E}` covers `counterexampleSet ε δ`. -/
theorem case6_not_covered {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hεδ0 : 0 < ε + δ)
    (t : EuclideanSpace ℝ (Fin 2)) :
    ¬ (counterexampleSet ε δ ⊆ t +ᵥ ((2 : ℝ) • convexHull ℝ
      ({pointA, pointD ε δ, pointE ε} : Set (EuclideanSpace ℝ (Fin 2))))) := by
  intro hsub
  have hA := hsub (pointA_mem_counterexampleSet ε δ)
  have hB := hsub (pointB_mem_counterexampleSet ε δ)
  have hC := hsub (pointC_mem_counterexampleSet ε δ)
  rw [Set.mem_vadd_set] at hA hB hC
  rcases hA with ⟨wA, hwA, hwA_eq⟩
  rcases hB with ⟨wB, hwB, hwB_eq⟩
  rcases hC with ⟨wC, hwC, hwC_eq⟩
  rw [Set.mem_smul_set] at hwA hwB hwC
  rcases hwA with ⟨pA, hpA, rfl⟩
  rcases hwB with ⟨pB, hpB, rfl⟩
  rcases hwC with ⟨pC, hpC, rfl⟩
  simp only [vadd_eq_add] at hwA_eq hwB_eq hwC_eq
  have hBA0 : pB 0 - pA 0 = 1 := by
    have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0)
      (congrArg₂ (· - ·) hwB_eq.symm hwA_eq.symm)
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      pointB_zero, pointA_zero] at this
    linarith
  have hBA1 : pB 1 - pA 1 = 0 := by
    have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1)
      (congrArg₂ (· - ·) hwB_eq.symm hwA_eq.symm)
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      pointB_one, pointA_one] at this
    linarith
  have hBC0 : pC 0 - pB 0 = -(1 + ε + δ) / 2 := by
    have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0)
      (congrArg₂ (· - ·) hwC_eq.symm hwB_eq.symm)
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      pointC_zero, pointB_zero] at this
    linarith
  have hBC1 : pC 1 - pB 1 = 1 / 2 := by
    have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1)
      (congrArg₂ (· - ·) hwC_eq.symm hwB_eq.symm)
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      pointC_one, pointB_one] at this
    linarith
  have hA0 : pA 0 = pB 0 - 1 := by linarith
  have hA1 : pA 1 = pB 1 := by linarith
  have hC0 : pC 0 = pB 0 - (1 + ε + δ) / 2 := by linarith
  have hC1 : pC 1 = pB 1 + 1 / 2 := by linarith
  have hAD := case6_edge_AD hε1 hεδ0 hpC
  have hDE := case6_edge_DE hε1 hεδ0 hpB
  have hAE := case6_edge_AE hε1 hεδ0 hpA
  rw [hC0, hC1] at hAD
  rw [hA0, hA1] at hAE
  have hAD' : (1 + ε + δ) * pB 1 - pB 0 ≤ -(ε + δ) := by linarith
  have hAE' : -(1 - ε) * pB 0 - pB 1 ≤ 0 := by linarith
  have h1 : (2 - ε) * ((1 + ε + δ) * pB 1 - pB 0) ≤ (2 - ε) * -(ε + δ) :=
    mul_le_mul_of_nonneg_left hAD' (by linarith)
  have h2 : (1 - ε) * ((2 - ε) * pB 0 - (ε + δ) * pB 1) ≤ (1 - ε) * ((ε + δ) * (1 - ε)) :=
    mul_le_mul_of_nonneg_left hDE (by linarith)
  have h3 : (2 - ε) * (-(1 - ε) * pB 0 - pB 1) ≤ 0 := by
    have hmul : (2 - ε) * (-(1 - ε) * pB 0 - pB 1) ≤ (2 - ε) * 0 :=
      mul_le_mul_of_nonneg_left hAE' (by linarith)
    linarith
  have hcontra : 0 ≤ -(ε * (2 - ε) * (ε + δ)) := by nlinarith
  have hpos : 0 < ε * (2 - ε) * (ε + δ) :=
    mul_pos (mul_pos hε0 (by linarith)) hεδ0
  linarith

/-! ### Synthesis across all vertex triples and main theorem -/

/-- Any triple `v : Fin 3 → α` taking values in a 5-element set either has a repeated entry or
has range contained in one of the ten 3-element subsets. -/
theorem range_triple_cases {α : Type*} {A B C D E : α} (v : Fin 3 → α)
    (hv : ∀ i, v i ∈ ({A, B, C, D, E} : Set α)) :
    (v 0 = v 1 ∨ v 0 = v 2 ∨ v 1 = v 2) ∨
      Set.range v ⊆ ({C, D, E} : Set α) ∨
      Set.range v ⊆ ({A, B, E} : Set α) ∨
      Set.range v ⊆ ({A, C, D} : Set α) ∨
      Set.range v ⊆ ({B, C, D} : Set α) ∨
      Set.range v ⊆ ({A, B, C} : Set α) ∨
      Set.range v ⊆ ({A, B, D} : Set α) ∨
      Set.range v ⊆ ({A, C, E} : Set α) ∨
      Set.range v ⊆ ({B, D, E} : Set α) ∨
      Set.range v ⊆ ({A, D, E} : Set α) ∨
      Set.range v ⊆ ({B, C, E} : Set α) := by
  by_cases h01 : v 0 = v 1
  · exact Or.inl (Or.inl h01)
  by_cases h02 : v 0 = v 2
  · exact Or.inl (Or.inr (Or.inl h02))
  by_cases h12 : v 1 = v 2
  · exact Or.inl (Or.inr (Or.inr h12))
  refine Or.inr ?_
  have h0 := hv 0
  have h1 := hv 1
  have h2 := hv 2
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h0 h1 h2
  rcases h0 with h0 | h0 | h0 | h0 | h0 <;>
    rcases h1 with h1 | h1 | h1 | h1 | h1 <;>
    try (exact absurd (h0.trans h1.symm) h01)
  all_goals
    rcases h2 with h2 | h2 | h2 | h2 | h2
    all_goals
      first
      | exact absurd (h0.trans h2.symm) h02
      | exact absurd (h1.trans h2.symm) h12
      | repeat
          first
          | (refine Or.inl ?_; rintro _ ⟨i, rfl⟩; fin_cases i <;> (simp [h0, h1, h2]; done))
          | (rintro _ ⟨i, rfl⟩; fin_cases i <;> simp [h0, h1, h2])
          | refine Or.inr ?_

/-- For any `ε ∈ (0, 1)` and `δ > 0` with `ε + δ < 1 / 2` (which automatically implies `δ < 1`),
any triangle with vertices in `counterexampleSet ε δ`, and any translation vector `t`, the
translate `t +ᵥ (2 • T)` fails to cover `counterexampleSet ε δ`. -/
theorem counterexampleSet_not_covered_two_smul {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hεδ : ε + δ < 1 / 2)
    (v : Fin 3 → EuclideanSpace ℝ (Fin 2)) (hv : ∀ i, v i ∈ counterexampleSet ε δ)
    (t : EuclideanSpace ℝ (Fin 2)) :
    ¬ (counterexampleSet ε δ ⊆ t +ᵥ ((2 : ℝ) • convexHull ℝ (Set.range v))) := by
  have hεδ0 : 0 < ε + δ := by linarith
  have hmono : ∀ {s : Set (EuclideanSpace ℝ (Fin 2))},
      Set.range v ⊆ s →
      (∀ t' : EuclideanSpace ℝ (Fin 2),
        ¬ (counterexampleSet ε δ ⊆ t' +ᵥ ((2 : ℝ) • convexHull ℝ s))) →
      ¬ (counterexampleSet ε δ ⊆ t +ᵥ ((2 : ℝ) • convexHull ℝ (Set.range v))) := by
    intro s hrs hnot hsub
    refine hnot t (hsub.trans ?_)
    exact Set.vadd_set_mono (Set.smul_set_mono (convexHull_mono hrs))
  rcases range_triple_cases v hv with hdeg | h1 | h2 | h3 | h3r | h4 | h4r | h5 | h5r | h6 | h6r
  · have hsub_rng : Set.range v ⊆ ({v 0, v 1, v 2} : Set (EuclideanSpace ℝ (Fin 2))) := by
      rintro _ ⟨i, rfl⟩
      fin_cases i <;> simp
    exact hmono hsub_rng (fun t' => not_covered_degenerate_triple ε δ (v 0) (v 1) (v 2) t' hdeg)
  · exact hmono h1 (case1_not_covered hεδ0 hεδ)
  · exact hmono h2 (case2_not_covered hε0 hε1)
  · exact hmono h3 (case3_not_covered hεδ0 hεδ)
  · have him : reflectX '' ({pointA, pointC ε δ, pointD ε δ} :
        Set (EuclideanSpace ℝ (Fin 2))) = {pointB, pointC ε δ, pointD ε δ} := by
      simp only [Set.image_insert_eq, Set.image_singleton, reflectX_pointA,
        reflectX_pointC, reflectX_pointD]
      rw [Set.pair_comm (pointD ε δ) (pointC ε δ)]
    refine hmono h3r ?_
    rw [← him]
    exact not_subset_two_smul_convexHull_reflectX (case3_not_covered hεδ0 hεδ)
  · exact hmono h4 (case4_not_covered hδ0)
  · have him : reflectX '' ({pointA, pointB, pointC ε δ} :
        Set (EuclideanSpace ℝ (Fin 2))) = {pointA, pointB, pointD ε δ} := by
      simp only [Set.image_insert_eq, Set.image_singleton, reflectX_pointA,
        reflectX_pointB, reflectX_pointC]
      rw [Set.insert_comm pointB pointA]
    refine hmono h4r ?_
    rw [← him]
    exact not_subset_two_smul_convexHull_reflectX (case4_not_covered hδ0)
  · exact hmono h5 (case5_not_covered hε1 hεδ0 hεδ)
  · have him : reflectX '' ({pointA, pointC ε δ, pointE ε} :
        Set (EuclideanSpace ℝ (Fin 2))) = {pointB, pointD ε δ, pointE ε} := by
      simp only [Set.image_insert_eq, Set.image_singleton, reflectX_pointA,
        reflectX_pointC, reflectX_pointE]
    refine hmono h5r ?_
    rw [← him]
    exact not_subset_two_smul_convexHull_reflectX (case5_not_covered hε1 hεδ0 hεδ)
  · exact hmono h6 (case6_not_covered hε0 hε1 hεδ0)
  · have him : reflectX '' ({pointA, pointD ε δ, pointE ε} :
        Set (EuclideanSpace ℝ (Fin 2))) = {pointB, pointC ε δ, pointE ε} := by
      simp only [Set.image_insert_eq, Set.image_singleton, reflectX_pointA,
        reflectX_pointD, reflectX_pointE]
    refine hmono h6r ?_
    rw [← him]
    exact not_subset_two_smul_convexHull_reflectX (case6_not_covered hε0 hε1 hεδ0)

/-- There exists a nonempty compact subset `X` of `ℝ²` such that for every triangle `T` with
vertices in `X` and every translation `t`, `X` is not contained in `t +ᵥ (2 • T)`. -/
theorem exists_compact_not_covered_two_smul_triangle :
    ∃ X : Set (EuclideanSpace ℝ (Fin 2)), IsCompact X ∧ X.Nonempty ∧
      ∀ v : Fin 3 → EuclideanSpace ℝ (Fin 2), (∀ i, v i ∈ X) →
        ∀ t : EuclideanSpace ℝ (Fin 2), ¬ (X ⊆ t +ᵥ ((2 : ℝ) • convexHull ℝ (Set.range v))) :=
  ⟨counterexampleSet (1 / 8) (1 / 8),
    isCompact_counterexampleSet (1 / 8) (1 / 8),
    nonempty_counterexampleSet (1 / 8) (1 / 8),
    fun v hv t => counterexampleSet_not_covered_two_smul
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) v hv t⟩

end Papers.arxiv_2012_03427
