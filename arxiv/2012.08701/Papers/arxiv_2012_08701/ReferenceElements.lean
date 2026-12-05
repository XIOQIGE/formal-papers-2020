module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Cory V. Frontin, Gage S. Walters, Freddie D. Witherden, Carl W. Lee, David M. Williams, and
David L. Darmofal, "Foundations of Space-Time Finite Element Methods: Polytopes, Interpolation,
and Integration", arXiv:2012.08701, https://arxiv.org/abs/2012.08701. Original paper copyright
(c) 2020 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical definitions, constructions, and theorems translated and formalized in
Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_08701.JacobiAndTaylor
public import Papers.arxiv_2012_08701.PolytopeSequences
public import TauCeti.MeasureTheory.Function.Jacobian

import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Space-Time Reference Elements, Volumes, Collapsed Pullbacks, and Barycentric Maps
(`arXiv:2012.08701`, Section 3)

Formalization of the canonical engineering reference elements on `EuclideanSpace ℝ (Fin 4)` from
Section 3 of Frontin, Walters, Witherden, Lee, Williams, and Darmofal,
*Foundations of Space-Time Finite Element Methods: Polytopes, Interpolation, and Integration*
(`main.tex`):

1. **Domains & Affine Equivalences**:
   - Engineering reference tesseract `[-1, 1]^4` (`refTesseract`, volume `16`).
   - Engineering reference tetrahedral prism (`refTetPrism`, volume `8 / 3`).
   - Engineering reference pentatope (`refPentatope`, volume `2 / 3`).
   Each domain is shown to be an invertible continuous affine image of its unit-cube/simplex
   counterpart from Section 2 (`unitCube 4`, `polytopePrism (stdSimplex 3)`, `stdSimplex 4`),
   compact, convex, Borel-measurable, and full-dimensional.
2. **Iterated Integrals & Exact Volumes**:
   - Iterated Fubini set-integral formulas (`setIntegral_refTesseract_eq_iterated`,
     `setIntegral_refTetPrism_eq_iterated`, `setIntegral_refPentatope_eq_iterated`) and exact
     Lebesgue volume computations (`16`, `8 / 3`, and `2 / 3`).
3. **Collapsed-Coordinate Pullbacks**:
   - Duffy/collapsed maps `tetPrismCollapsedMap` and `pentatopeCollapsedMap` from `[-1, 1]^4` onto
     `refTetPrism` and `refPentatope`, with exact Jacobian pullback integral identities
     (`setIntegral_refTetPrism_eq_collapsed`, `setIntegral_refPentatope_eq_collapsed`).
4. **Barycentric-to-Cartesian Maps**:
   - `tetPrismBaryToCart` (`λ ↦ M_prism λ`) and `pentatopeBaryToCart` (`λ ↦ M_pent λ`),
     inverse maps `tetPrismCartToBary` and `pentatopeCartToBary`, and barycentric domain
     characterizations.

The orthonormal PKDO polynomial bases on these three elements (and the Section 3.5 prefactor
discrepancy counterexample) are developed in `Papers/arxiv-2012.08701/OrthonormalBases.lean`.

## Main declarations

* `Papers.«arxiv-2012.08701».refTesseract`, `Papers.«arxiv-2012.08701».refTetPrism`,
`Papers.«arxiv-2012.08701».refPentatope`.
* `Papers.«arxiv-2012.08701».unitToEngAffine`, `Papers.«arxiv-2012.08701».engToUnitAffine`,
  `Papers.«arxiv-2012.08701».image_unitToEngAffine_unitCube`,
  `Papers.«arxiv-2012.08701».image_unitToEngAffine_tetPrism`,
  `Papers.«arxiv-2012.08701».image_unitToEngAffine_pentatope`.
* `Papers.«arxiv-2012.08701».isCompact_refTesseract`,
`Papers.«arxiv-2012.08701».isCompact_refTetPrism`,
  `Papers.«arxiv-2012.08701».isCompact_refPentatope`,
  `Papers.«arxiv-2012.08701».convex_refTesseract`,
  `Papers.«arxiv-2012.08701».convex_refTetPrism`, `Papers.«arxiv-2012.08701».convex_refPentatope`,
  `Papers.«arxiv-2012.08701».isFullDimensional_refTesseract`,
  `Papers.«arxiv-2012.08701».isFullDimensional_refTetPrism`,
  `Papers.«arxiv-2012.08701».isFullDimensional_refPentatope`.
* `Papers.«arxiv-2012.08701».setIntegral_refTesseract_eq_iterated`,
  `Papers.«arxiv-2012.08701».setIntegral_refTetPrism_eq_iterated`,
  `Papers.«arxiv-2012.08701».setIntegral_refPentatope_eq_iterated`.
* `Papers.«arxiv-2012.08701».volume_refTesseract`, `Papers.«arxiv-2012.08701».volume_refTetPrism`,
  `Papers.«arxiv-2012.08701».volume_refPentatope`.
* `Papers.«arxiv-2012.08701».tetPrismCollapsedMap`,
`Papers.«arxiv-2012.08701».pentatopeCollapsedMap`,
  `Papers.«arxiv-2012.08701».setIntegral_refTetPrism_eq_collapsed`,
  `Papers.«arxiv-2012.08701».setIntegral_refPentatope_eq_collapsed`.
* `Papers.«arxiv-2012.08701».tetPrismBaryToCart`, `Papers.«arxiv-2012.08701».tetPrismCartToBary`,
  `Papers.«arxiv-2012.08701».pentatopeBaryToCart`, `Papers.«arxiv-2012.08701».pentatopeCartToBary`.

## Source correspondence

* `main.tex`, Section 3:
  - Subsection "Tesseract" (lines 416–420): `refTesseract`, `setIntegral_refTesseract_eq_iterated`,
    `volume_refTesseract`.
  - Subsection "Tetrahedral Prism" (lines 470–500): `refTetPrism`,
    `setIntegral_refTetPrism_eq_iterated`, `volume_refTetPrism`, `tetPrismCollapsedMap`,
    `setIntegral_refTetPrism_eq_collapsed`, `tetPrismBaryToCart`, `tetPrismCartToBary`.
  - Subsection "Pentatope" (lines 541–571): `refPentatope`,
    `setIntegral_refPentatope_eq_iterated`, `volume_refPentatope`, `pentatopeCollapsedMap`,
    `setIntegral_refPentatope_eq_collapsed`, `pentatopeBaryToCart`, `pentatopeCartToBary`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Finset
open scoped Polynomial Topology

namespace Papers.arxiv_2012_08701

/-! ### 1. Engineering Reference Domains and Affine Equivalences -/

section EngineeringDomains

/-- The engineering reference tesseract `[-1, 1]^4` in `EuclideanSpace ℝ (Fin 4)`. -/
def refTesseract : Set (EuclideanSpace ℝ (Fin 4)) :=
  {x | ∀ i : Fin 4, x i ∈ Set.Icc (-1 : ℝ) 1}

theorem refTesseract_def :
    refTesseract = {x : EuclideanSpace ℝ (Fin 4) | ∀ i : Fin 4, x i ∈ Set.Icc (-1 : ℝ) 1} := rfl

@[simp, grind =]
theorem mem_refTesseract_iff {x : EuclideanSpace ℝ (Fin 4)} :
    x ∈ refTesseract ↔ ∀ i : Fin 4, -1 ≤ x i ∧ x i ≤ 1 := Iff.rfl

/-- The engineering reference tetrahedral prism in `EuclideanSpace ℝ (Fin 4)`:
`-1 ≤ x₄ ≤ 1`, `-1 ≤ x₃ ≤ 1`, `-1 ≤ x₂ ≤ -x₃`, `-1 ≤ x₁ ≤ -1 - x₂ - x₃`
(0-indexed coordinates `0, 1, 2, 3`). -/
def refTetPrism : Set (EuclideanSpace ℝ (Fin 4)) :=
  {x | -1 ≤ x 3 ∧ x 3 ≤ 1 ∧ -1 ≤ x 2 ∧ -1 ≤ x 1 ∧ -1 ≤ x 0 ∧ x 0 + x 1 + x 2 ≤ -1}

theorem refTetPrism_def :
    refTetPrism = {x : EuclideanSpace ℝ (Fin 4) |
      -1 ≤ x 3 ∧ x 3 ≤ 1 ∧ -1 ≤ x 2 ∧ -1 ≤ x 1 ∧ -1 ≤ x 0 ∧ x 0 + x 1 + x 2 ≤ -1} := rfl

@[simp, grind =]
theorem mem_refTetPrism_iff {x : EuclideanSpace ℝ (Fin 4)} :
    x ∈ refTetPrism ↔
      -1 ≤ x 3 ∧ x 3 ≤ 1 ∧ -1 ≤ x 2 ∧ -1 ≤ x 1 ∧ -1 ≤ x 0 ∧ x 0 + x 1 + x 2 ≤ -1 := Iff.rfl

/-- Equivalent iterated-bounds characterization of `refTetPrism` matching `main.tex` line 473. -/
theorem mem_refTetPrism_iterated_iff {x : EuclideanSpace ℝ (Fin 4)} :
    x ∈ refTetPrism ↔
      x 3 ∈ Set.Icc (-1 : ℝ) 1 ∧ x 2 ∈ Set.Icc (-1 : ℝ) 1 ∧
        x 1 ∈ Set.Icc (-1 : ℝ) (-x 2) ∧ x 0 ∈ Set.Icc (-1 : ℝ) (-1 - x 1 - x 2) := by
  rw [mem_refTetPrism_iff]
  constructor
  · rintro ⟨hx3l, hx3u, hx2l, hx1l, hx0l, hsum⟩
    exact ⟨⟨hx3l, hx3u⟩, ⟨hx2l, by linarith⟩, ⟨hx1l, by linarith⟩, ⟨hx0l, by linarith⟩⟩
  · rintro ⟨⟨hx3l, hx3u⟩, ⟨hx2l, _⟩, ⟨hx1l, _⟩, ⟨hx0l, h0u⟩⟩
    exact ⟨hx3l, hx3u, hx2l, hx1l, hx0l, by linarith⟩

/-- The engineering reference pentatope in `EuclideanSpace ℝ (Fin 4)`:
`-1 ≤ x₁, x₂, x₃, x₄` and `x₁ + x₂ + x₃ + x₄ ≤ -2` (matching `main.tex` line 543). -/
def refPentatope : Set (EuclideanSpace ℝ (Fin 4)) :=
  {x | (∀ i : Fin 4, -1 ≤ x i) ∧ x 0 + x 1 + x 2 + x 3 ≤ -2}

theorem refPentatope_def :
    refPentatope = {x : EuclideanSpace ℝ (Fin 4) |
      (∀ i : Fin 4, -1 ≤ x i) ∧ x 0 + x 1 + x 2 + x 3 ≤ -2} := rfl

@[simp, grind =]
theorem mem_refPentatope_iff {x : EuclideanSpace ℝ (Fin 4)} :
    x ∈ refPentatope ↔ (∀ i : Fin 4, -1 ≤ x i) ∧ x 0 + x 1 + x 2 + x 3 ≤ -2 := Iff.rfl

/-- Equivalent iterated-bounds characterization of `refPentatope` matching `main.tex` line 543. -/
theorem mem_refPentatope_iterated_iff {x : EuclideanSpace ℝ (Fin 4)} :
    x ∈ refPentatope ↔
      x 3 ∈ Set.Icc (-1 : ℝ) 1 ∧ x 2 ∈ Set.Icc (-1 : ℝ) (-x 3) ∧
        x 1 ∈ Set.Icc (-1 : ℝ) (-1 - x 2 - x 3) ∧
        x 0 ∈ Set.Icc (-1 : ℝ) (-2 - x 1 - x 2 - x 3) := by
  rw [mem_refPentatope_iff]
  constructor
  · rintro ⟨hl, hsum⟩
    have h0 := hl 0; have h1 := hl 1; have h2 := hl 2; have h3 := hl 3
    exact ⟨⟨h3, by linarith⟩, ⟨h2, by linarith⟩, ⟨h1, by linarith⟩, ⟨h0, by linarith⟩⟩
  · rintro ⟨⟨h3l, _⟩, ⟨h2l, _⟩, ⟨h1l, _⟩, ⟨h0l, h0u⟩⟩
    refine ⟨fun i ↦ ?_, by linarith⟩
    fin_cases i <;> assumption

/-- Continuous affine bijection mapping `[0, 1]^d` onto `[-1, 1]^d` via `u ↦ 2 u - 1`. -/
def unitToEngAffine (d : ℕ) :
    EuclideanSpace ℝ (Fin d) →ᴬ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun u := toLp2 fun i ↦ 2 * u i - 1
  linear :=
    { toFun := fun u ↦ (2 : ℝ) • u
      map_add' := fun _ _ ↦ smul_add 2 _ _
      map_smul' := fun c u ↦ smul_comm 2 c u }
  map_vadd' v p := by
    ext i
    simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, LinearMap.coe_mk,
      AddHom.coe_mk, toLp2_apply]
    ring
  cont := (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun i ↦
    ((continuous_const.mul ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _))).sub
      continuous_const)

/-- Inverse continuous affine map from `[-1, 1]^d` back to `[0, 1]^d`: `x ↦ (x + 1) / 2`. -/
def engToUnitAffine (d : ℕ) :
    EuclideanSpace ℝ (Fin d) →ᴬ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun x := toLp2 fun i ↦ (x i + 1) / 2
  linear :=
    { toFun := fun x ↦ ((1 / 2 : ℝ)) • x
      map_add' := fun _ _ ↦ smul_add (1 / 2) _ _
      map_smul' := fun c x ↦ smul_comm (1 / 2) c x }
  map_vadd' v p := by
    ext i
    simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, LinearMap.coe_mk,
      AddHom.coe_mk, toLp2_apply]
    ring
  cont := (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun i ↦
    ((((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).add continuous_const).div_const 2)

@[simp, grind =]
theorem unitToEngAffine_apply {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    unitToEngAffine d u i = 2 * u i - 1 := rfl

@[simp, grind =]
theorem engToUnitAffine_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    engToUnitAffine d x i = (x i + 1) / 2 := rfl

@[simp]
theorem unitToEngAffine_comp_engToUnitAffine (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    unitToEngAffine d (engToUnitAffine d x) = x := by
  ext i; simp; ring

@[simp]
theorem engToUnitAffine_comp_unitToEngAffine (d : ℕ) (u : EuclideanSpace ℝ (Fin d)) :
    engToUnitAffine d (unitToEngAffine d u) = u := by
  ext i; simp

/-- `Papers.«arxiv-2012.08701».unitToEngAffine` is bijective on `EuclideanSpace ℝ (Fin d)`. -/
theorem unitToEngAffine_bijective (d : ℕ) : Function.Bijective (unitToEngAffine d) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨engToUnitAffine d, engToUnitAffine_comp_unitToEngAffine d,
      unitToEngAffine_comp_engToUnitAffine d⟩

/-- `unitToEngAffine 4` maps `unitCube 4` bijectively onto `refTesseract`. -/
theorem image_unitToEngAffine_unitCube :
    unitToEngAffine 4 '' unitCube 4 = refTesseract := by
  ext x
  refine ⟨?_, fun hx ↦
    ⟨engToUnitAffine 4 x, fun i ↦ ?_, unitToEngAffine_comp_engToUnitAffine 4 x⟩⟩
  · rintro ⟨u, hu, rfl⟩ i
    have hui := hu i
    simp only [unitToEngAffine_apply]
    exact ⟨by linarith [hui.1], by linarith [hui.2]⟩
  · have hxi := hx i
    simp only [Set.mem_Icc, engToUnitAffine_apply]
    exact ⟨by linarith [hxi.1], by linarith [hxi.2]⟩

/-- `unitToEngAffine 4` maps the Section 2 tetrahedral prism `polytopePrism (stdSimplex 3)`
bijectively onto `refTetPrism`. -/
theorem image_unitToEngAffine_tetPrism :
    unitToEngAffine 4 '' polytopePrism (stdSimplex 3) = refTetPrism := by
  ext x
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [mem_polytopePrism_iff, mem_stdSimplex_iff] at hu
    have h0 : 0 ≤ u 0 := by simpa [Fin.init] using hu.1.1 0
    have h1 : 0 ≤ u 1 := by simpa [Fin.init] using hu.1.1 1
    have h2 : 0 ≤ u 2 := by simpa [Fin.init] using hu.1.1 2
    have h3l : 0 ≤ u 3 := hu.2.1
    have h3u : u 3 ≤ 1 := hu.2.2
    have hsum : u 0 + u 1 + u 2 ≤ 1 := by
      have hs := hu.1.2
      rw [Fin.sum_univ_three] at hs
      simpa [Fin.init] using hs
    rw [mem_refTetPrism_iff]
    simp only [unitToEngAffine_apply]
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · intro hx
    rw [mem_refTetPrism_iff] at hx
    refine ⟨engToUnitAffine 4 x, ?_, unitToEngAffine_comp_engToUnitAffine 4 x⟩
    rw [mem_polytopePrism_iff, mem_stdSimplex_iff]
    refine ⟨⟨fun i ↦ ?_, ?_⟩, ?_⟩
    · fin_cases i
      · change 0 ≤ (x 0 + 1) / 2; linarith [hx.2.2.2.2.1]
      · change 0 ≤ (x 1 + 1) / 2; linarith [hx.2.2.2.1]
      · change 0 ≤ (x 2 + 1) / 2; linarith [hx.2.2.1]
    · rw [Fin.sum_univ_three]
      change (x 0 + 1) / 2 + (x 1 + 1) / 2 + (x 2 + 1) / 2 ≤ 1
      linarith [hx.2.2.2.2.2]
    · change 0 ≤ (x 3 + 1) / 2 ∧ (x 3 + 1) / 2 ≤ 1
      exact ⟨by linarith [hx.1], by linarith [hx.2.1]⟩

/-- `unitToEngAffine 4` maps the Section 2 standard pentatope `stdSimplex 4` bijectively onto
`refPentatope`. -/
theorem image_unitToEngAffine_pentatope :
    unitToEngAffine 4 '' stdSimplex 4 = refPentatope := by
  ext x
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [mem_stdSimplex_iff, Fin.sum_univ_four] at hu
    refine ⟨fun i ↦ by simp only [unitToEngAffine_apply]; linarith [hu.1 i], ?_⟩
    simp only [unitToEngAffine_apply]; linarith [hu.2]
  · intro hx
    rw [mem_refPentatope_iff] at hx
    refine ⟨engToUnitAffine 4 x, ?_, unitToEngAffine_comp_engToUnitAffine 4 x⟩
    rw [mem_stdSimplex_iff, Fin.sum_univ_four]
    exact ⟨fun i ↦ by simp only [engToUnitAffine_apply]; linarith [hx.1 i],
      by simp only [engToUnitAffine_apply]; linarith [hx.2]⟩

/-- `Papers.«arxiv-2012.08701».refTesseract` is compact. -/
theorem isCompact_refTesseract : IsCompact refTesseract := by
  have h : IsCompact (unitCube 4) := by
    rw [← convexHull_unitCubeVerts 4]
    exact (unitCubeVerts 4).finite_toSet.isCompact_convexHull ℝ
  rw [← image_unitToEngAffine_unitCube]
  exact h.image (unitToEngAffine 4).continuous

/-- `Papers.«arxiv-2012.08701».refTetPrism` is compact. -/
theorem isCompact_refTetPrism : IsCompact refTetPrism := by
  have h : IsCompact (polytopePrism (stdSimplex 3)) := by
    rw [← degenPoly_four_eight, degenPoly_def]
    exact (degenPolyVerts 4 8).finite_toSet.isCompact_convexHull ℝ
  rw [← image_unitToEngAffine_tetPrism]
  exact h.image (unitToEngAffine 4).continuous

/-- `Papers.«arxiv-2012.08701».refPentatope` is compact. -/
theorem isCompact_refPentatope : IsCompact refPentatope := by
  have h : IsCompact (stdSimplex 4) := by
    rw [stdSimplex_def]
    exact (stdSimplexVerts 4).finite_toSet.isCompact_convexHull ℝ
  rw [← image_unitToEngAffine_pentatope]
  exact h.image (unitToEngAffine 4).continuous

/-- `Papers.«arxiv-2012.08701».refTesseract` is convex. -/
theorem convex_refTesseract : Convex ℝ refTesseract := by
  rw [← image_unitToEngAffine_unitCube]
  exact (convex_unitCube 4).affine_image (unitToEngAffine 4).toAffineMap

/-- `Papers.«arxiv-2012.08701».refTetPrism` is convex. -/
theorem convex_refTetPrism : Convex ℝ refTetPrism := by
  have hconv : Convex ℝ (polytopePrism (stdSimplex 3)) := by
    rw [← degenPoly_four_eight, degenPoly_def]
    exact convex_convexHull ℝ _
  rw [← image_unitToEngAffine_tetPrism]
  exact hconv.affine_image (unitToEngAffine 4).toAffineMap

/-- `Papers.«arxiv-2012.08701».refPentatope` is convex. -/
theorem convex_refPentatope : Convex ℝ refPentatope := by
  have hconv : Convex ℝ (stdSimplex 4) := by
    rw [stdSimplex_def]
    exact convex_convexHull ℝ _
  rw [← image_unitToEngAffine_pentatope]
  exact hconv.affine_image (unitToEngAffine 4).toAffineMap

/-- `Papers.«arxiv-2012.08701».refTesseract` is Borel-measurable. -/
theorem measurableSet_refTesseract : MeasurableSet refTesseract :=
  isCompact_refTesseract.isClosed.measurableSet

/-- `Papers.«arxiv-2012.08701».refTetPrism` is Borel-measurable. -/
theorem measurableSet_refTetPrism : MeasurableSet refTetPrism :=
  isCompact_refTetPrism.isClosed.measurableSet

/-- `Papers.«arxiv-2012.08701».refPentatope` is Borel-measurable. -/
theorem measurableSet_refPentatope : MeasurableSet refPentatope :=
  isCompact_refPentatope.isClosed.measurableSet

private lemma isFullDimensional_image_unitToEngAffine {S : Set (EuclideanSpace ℝ (Fin 4))}
    (hS : Convex.IsFullDimensional S) :
    Convex.IsFullDimensional (unitToEngAffine 4 '' S) := by
  rw [Convex.isFullDimensional_iff, eq_top_iff] at hS ⊢
  intro x _
  have hmem := hS (Set.mem_univ (engToUnitAffine 4 x))
  have himg := AffineSubspace.mem_map.mpr
    ⟨engToUnitAffine 4 x, hmem, unitToEngAffine_comp_engToUnitAffine 4 x⟩
  have hmap : AffineSubspace.map (unitToEngAffine 4).toAffineMap (affineSpan ℝ S) =
      affineSpan ℝ (unitToEngAffine 4 '' S) := AffineSubspace.map_span _ _
  rwa [hmap] at himg

/-- `Papers.«arxiv-2012.08701».refTesseract` is full-dimensional in `EuclideanSpace ℝ (Fin 4)`. -/
theorem isFullDimensional_refTesseract : Convex.IsFullDimensional refTesseract := by
  rw [← image_unitToEngAffine_unitCube, ← degenPoly_zero 4]
  exact isFullDimensional_image_unitToEngAffine (degenPoly_isFullDimensional 4 0)

/-- `Papers.«arxiv-2012.08701».refTetPrism` is full-dimensional in `EuclideanSpace ℝ (Fin 4)`. -/
theorem isFullDimensional_refTetPrism : Convex.IsFullDimensional refTetPrism := by
  rw [← image_unitToEngAffine_tetPrism, ← degenPoly_four_eight]
  exact isFullDimensional_image_unitToEngAffine (degenPoly_isFullDimensional 4 8)

/-- `Papers.«arxiv-2012.08701».refPentatope` is full-dimensional in `EuclideanSpace ℝ (Fin 4)`. -/
theorem isFullDimensional_refPentatope : Convex.IsFullDimensional refPentatope := by
  rw [← image_unitToEngAffine_pentatope]
  exact isFullDimensional_image_unitToEngAffine (isFullDimensional_stdSimplex 4)

end EngineeringDomains

/-! ### 2. Iterated Integrals and Exact Volumes -/

section IntegralsAndVolumes

private lemma setIntegral_piFin4_eq_iterated {S : Set (Fin 4 → ℝ)}
    (hS : MeasurableSet S) {f : (Fin 4 → ℝ) → ℝ} (hf : IntegrableOn f S)
    {a b : ℝ} {c1 d1 : ℝ → ℝ} {c2 d2 : ℝ → ℝ → ℝ} {c3 d3 : ℝ → ℝ → ℝ → ℝ}
    (hmem : ∀ z : Fin 4 → ℝ,
      z ∈ S ↔
        z 3 ∈ Set.Icc a b ∧ z 2 ∈ Set.Icc (c1 (z 3)) (d1 (z 3)) ∧
          z 1 ∈ Set.Icc (c2 (z 3) (z 2)) (d2 (z 3) (z 2)) ∧
          z 0 ∈ Set.Icc (c3 (z 3) (z 2) (z 1)) (d3 (z 3) (z 2) (z 1)))
    (hle0 : ∀ z3 z2 z1, z3 ∈ Set.Icc a b → z2 ∈ Set.Icc (c1 z3) (d1 z3) →
      z1 ∈ Set.Icc (c2 z3 z2) (d2 z3 z2) → c3 z3 z2 z1 ≤ d3 z3 z2 z1)
    (hle1 : ∀ z3 z2, z3 ∈ Set.Icc a b → z2 ∈ Set.Icc (c1 z3) (d1 z3) → c2 z3 z2 ≤ d2 z3 z2)
    (hle2 : ∀ z3, z3 ∈ Set.Icc a b → c1 z3 ≤ d1 z3)
    (hab : a ≤ b) :
    ∫ z : Fin 4 → ℝ in S, f z =
      ∫ x₄ in a..b, ∫ x₃ in (c1 x₄)..(d1 x₄),
        ∫ x₂ in (c2 x₄ x₃)..(d2 x₄ x₃),
          ∫ x₁ in (c3 x₄ x₃ x₂)..(d3 x₄ x₃ x₂), f ![x₁, x₂, x₃, x₄] := by
  let g : (Fin 4 → ℝ) → ℝ := S.indicator f
  have hg : Integrable g (volume : Measure (Fin 4 → ℝ)) := (integrable_indicator_iff hS).mpr hf
  rw [← integral_indicator hS]
  change ∫ z : Fin 4 → ℝ, g z = _
  let e3 := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 ↦ ℝ) 3).symm
  have he3 : MeasurePreserving e3 (volume.prod (volume : Measure (Fin 3 → ℝ))) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin 4 ↦ ℝ) 3).symm
  have hg3 : Integrable (fun p : ℝ × (Fin 3 → ℝ) ↦ g (e3 p)) :=
    he3.integrable_comp_of_integrable hg
  rw [← he3.integral_comp', integral_prod _ hg3]
  let e2 := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 2).symm
  have he2 : MeasurePreserving e2 (volume.prod (volume : Measure (Fin 2 → ℝ))) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 2).symm
  let e1 := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 ↦ ℝ) 1).symm
  have he1 : MeasurePreserving e1 (volume.prod (volume : Measure (Fin 1 → ℝ))) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin 2 ↦ ℝ) 1).symm
  let e0 := (MeasurableEquiv.funUnique (Fin 1) ℝ).symm
  have he0 : MeasurePreserving e0 (volume : Measure ℝ) (volume : Measure (Fin 1 → ℝ)) :=
    (volume_preserving_funUnique (Fin 1) ℝ).symm
  have he3_eq : ∀ (x₄ : ℝ) (y : Fin 3 → ℝ),
      e3 (x₄, y) = ![y 0, y 1, y 2, x₄] := fun x₄ y ↦ by
    ext i; fin_cases i <;> rfl
  have he2_eq : ∀ (x₃ : ℝ) (y : Fin 2 → ℝ),
      e2 (x₃, y) = ![y 0, y 1, x₃] := fun x₃ y ↦ by
    ext i; fin_cases i <;> rfl
  have he1_eq : ∀ (x₂ : ℝ) (y : Fin 1 → ℝ),
      e1 (x₂, y) = ![y 0, x₂] := fun x₂ y ↦ by
    ext i; fin_cases i <;> rfl
  have he0_eq : ∀ (x₁ : ℝ), e0 x₁ = ![x₁] := fun x₁ ↦ by
    ext i; fin_cases i; rfl
  have houter : (fun x₄ : ℝ ↦ ∫ y : Fin 3 → ℝ, g (e3 (x₄, y))) =ᵐ[volume]
      (Set.Icc a b).indicator (fun x₄ ↦
        ∫ x₃ in (c1 x₄)..(d1 x₄), ∫ x₂ in (c2 x₄ x₃)..(d2 x₄ x₃),
          ∫ x₁ in (c3 x₄ x₃ x₂)..(d3 x₄ x₃ x₂), f ![x₁, x₂, x₃, x₄]) := by
    filter_upwards [hg3.prod_right_ae] with x₄ hx₄
    by_cases hx₄mem : x₄ ∈ Set.Icc a b
    · rw [Set.indicator_of_mem hx₄mem]
      have hx₃int : Integrable (fun p : ℝ × (Fin 2 → ℝ) ↦ g (e3 (x₄, e2 p))) :=
        he2.integrable_comp_of_integrable hx₄
      rw [← he2.integral_comp', integral_prod _ hx₃int]
      have hslice3 : (fun x₃ : ℝ ↦ ∫ y₂ : Fin 2 → ℝ, g (e3 (x₄, e2 (x₃, y₂)))) =ᵐ[volume]
          (Set.Icc (c1 x₄) (d1 x₄)).indicator (fun x₃ ↦
            ∫ x₂ in (c2 x₄ x₃)..(d2 x₄ x₃),
              ∫ x₁ in (c3 x₄ x₃ x₂)..(d3 x₄ x₃ x₂), f ![x₁, x₂, x₃, x₄]) := by
        filter_upwards [hx₃int.prod_right_ae] with x₃ hx₃
        by_cases hx₃mem : x₃ ∈ Set.Icc (c1 x₄) (d1 x₄)
        · rw [Set.indicator_of_mem hx₃mem]
          have hx₂int : Integrable (fun p : ℝ × (Fin 1 → ℝ) ↦ g (e3 (x₄, e2 (x₃, e1 p)))) :=
            he1.integrable_comp_of_integrable hx₃
          rw [← he1.integral_comp', integral_prod _ hx₂int]
          have hslice2 :
              (fun x₂ : ℝ ↦ ∫ y₁ : Fin 1 → ℝ, g (e3 (x₄, e2 (x₃, e1 (x₂, y₁))))) =ᵐ[volume]
              (Set.Icc (c2 x₄ x₃) (d2 x₄ x₃)).indicator (fun x₂ ↦
                ∫ x₁ in (c3 x₄ x₃ x₂)..(d3 x₄ x₃ x₂), f ![x₁, x₂, x₃, x₄]) := by
            filter_upwards [hx₂int.prod_right_ae] with x₂ hx₂
            by_cases hx₂mem : x₂ ∈ Set.Icc (c2 x₄ x₃) (d2 x₄ x₃)
            · rw [Set.indicator_of_mem hx₂mem]
              rw [← he0.integral_comp']
              have hfun1 : (fun x₁ : ℝ ↦ g (e3 (x₄, e2 (x₃, e1 (x₂, e0 x₁))))) =
                  (Set.Icc (c3 x₄ x₃ x₂) (d3 x₄ x₃ x₂)).indicator
                    (fun x₁ ↦ f ![x₁, x₂, x₃, x₄]) := by
                ext x₁
                have hz : e3 (x₄, e2 (x₃, e1 (x₂, e0 x₁))) = ![x₁, x₂, x₃, x₄] := by
                  rw [he0_eq, he1_eq, he2_eq, he3_eq]; rfl
                change g (e3 (x₄, e2 (x₃, e1 (x₂, e0 x₁)))) = _
                rw [hz]
                by_cases hx₁mem : x₁ ∈ Set.Icc (c3 x₄ x₃ x₂) (d3 x₄ x₃ x₂)
                · have hm : (![x₁, x₂, x₃, x₄] : Fin 4 → ℝ) ∈ S :=
                    (hmem _).mpr ⟨hx₄mem, hx₃mem, hx₂mem, hx₁mem⟩
                  rw [Set.indicator_of_mem hx₁mem]; exact Set.indicator_of_mem hm f
                · have hm : (![x₁, x₂, x₃, x₄] : Fin 4 → ℝ) ∉ S :=
                    fun h ↦ hx₁mem ((hmem _).mp h).2.2.2
                  rw [Set.indicator_of_notMem hx₁mem]; exact Set.indicator_of_notMem hm f
              rw [hfun1, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
                intervalIntegral.integral_of_le (hle0 x₄ x₃ x₂ hx₄mem hx₃mem hx₂mem)]
            · rw [Set.indicator_of_notMem hx₂mem]
              refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y₁ ↦ ?_)
              have hz : e3 (x₄, e2 (x₃, e1 (x₂, y₁))) = ![y₁ 0, x₂, x₃, x₄] := by
                rw [he1_eq, he2_eq, he3_eq]; rfl
              change g (e3 (x₄, e2 (x₃, e1 (x₂, y₁)))) = 0
              rw [hz]
              refine Set.indicator_of_notMem (fun hm ↦ hx₂mem ?_) _
              exact ((hmem _).mp hm).2.2.1
          rw [integral_congr_ae hslice2, integral_indicator measurableSet_Icc,
            integral_Icc_eq_integral_Ioc,
            intervalIntegral.integral_of_le (hle1 x₄ x₃ hx₄mem hx₃mem)]
        · rw [Set.indicator_of_notMem hx₃mem]
          refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y₂ ↦ ?_)
          have hz : e3 (x₄, e2 (x₃, y₂)) = ![y₂ 0, y₂ 1, x₃, x₄] := by
            rw [he2_eq, he3_eq]; rfl
          change g (e3 (x₄, e2 (x₃, y₂))) = 0
          rw [hz]
          refine Set.indicator_of_notMem (fun hm ↦ hx₃mem ?_) _
          exact ((hmem _).mp hm).2.1
      rw [integral_congr_ae hslice3, integral_indicator measurableSet_Icc,
        integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (hle2 x₄ hx₄mem)]
    · rw [Set.indicator_of_notMem hx₄mem]
      refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y₃ ↦ ?_)
      have hz : e3 (x₄, y₃) = ![y₃ 0, y₃ 1, y₃ 2, x₄] := he3_eq x₄ y₃
      change g (e3 (x₄, y₃)) = 0
      rw [hz]
      refine Set.indicator_of_notMem (fun hm ↦ hx₄mem ?_) _
      exact ((hmem _).mp hm).1
  rw [integral_congr_ae houter, integral_indicator measurableSet_Icc,
    integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hab]

private lemma setIntegral_euclideanFin4_eq_iterated {S : Set (EuclideanSpace ℝ (Fin 4))}
    (hS : MeasurableSet S) {f : EuclideanSpace ℝ (Fin 4) → ℝ} (hf : IntegrableOn f S)
    {a b : ℝ} {c1 d1 : ℝ → ℝ} {c2 d2 : ℝ → ℝ → ℝ} {c3 d3 : ℝ → ℝ → ℝ → ℝ}
    (hmem : ∀ z : Fin 4 → ℝ,
      toLp2 z ∈ S ↔
        z 3 ∈ Set.Icc a b ∧ z 2 ∈ Set.Icc (c1 (z 3)) (d1 (z 3)) ∧
          z 1 ∈ Set.Icc (c2 (z 3) (z 2)) (d2 (z 3) (z 2)) ∧
          z 0 ∈ Set.Icc (c3 (z 3) (z 2) (z 1)) (d3 (z 3) (z 2) (z 1)))
    (hle0 : ∀ z3 z2 z1, z3 ∈ Set.Icc a b → z2 ∈ Set.Icc (c1 z3) (d1 z3) →
      z1 ∈ Set.Icc (c2 z3 z2) (d2 z3 z2) → c3 z3 z2 z1 ≤ d3 z3 z2 z1)
    (hle1 : ∀ z3 z2, z3 ∈ Set.Icc a b → z2 ∈ Set.Icc (c1 z3) (d1 z3) → c2 z3 z2 ≤ d2 z3 z2)
    (hle2 : ∀ z3, z3 ∈ Set.Icc a b → c1 z3 ≤ d1 z3)
    (hab : a ≤ b) :
    ∫ x in S, f x =
      ∫ x₄ in a..b, ∫ x₃ in (c1 x₄)..(d1 x₄),
        ∫ x₂ in (c2 x₄ x₃)..(d2 x₄ x₃),
          ∫ x₁ in (c3 x₄ x₃ x₂)..(d3 x₄ x₃ x₂), f (toLp2 ![x₁, x₂, x₃, x₄]) := by
  let Γ := MeasurableEquiv.toLp 2 (Fin 4 → ℝ)
  have hΓ : MeasurePreserving Γ := PiLp.volume_preserving_toLp (Fin 4)
  have hS_pi : MeasurableSet (Γ ⁻¹' S) := hS.preimage Γ.measurable
  have hf_pi : IntegrableOn (fun z ↦ f (Γ z)) (Γ ⁻¹' S) :=
    (hΓ.integrableOn_comp_preimage Γ.measurableEmbedding).2 hf
  rw [← hΓ.setIntegral_preimage_emb Γ.measurableEmbedding f S]
  exact setIntegral_piFin4_eq_iterated hS_pi hf_pi hmem hle0 hle1 hle2 hab

/-- Iterated Fubini integral representation over `refTesseract = [-1, 1]^4`. -/
theorem setIntegral_refTesseract_eq_iterated {f : EuclideanSpace ℝ (Fin 4) → ℝ}
    (hf : IntegrableOn f refTesseract) :
    ∫ x in refTesseract, f x =
      ∫ x₄ in (-1 : ℝ)..1, ∫ x₃ in (-1 : ℝ)..1,
        ∫ x₂ in (-1 : ℝ)..1, ∫ x₁ in (-1 : ℝ)..1, f (toLp2 ![x₁, x₂, x₃, x₄]) := by
  refine setIntegral_euclideanFin4_eq_iterated measurableSet_refTesseract hf ?_ ?_ ?_ ?_
    (by norm_num)
  · intro z
    rw [mem_refTesseract_iff]
    exact ⟨fun hz ↦ ⟨hz 3, hz 2, hz 1, hz 0⟩, fun ⟨h3, h2, h1, h0⟩ i ↦ by
      fin_cases i <;> assumption⟩
  · intros; norm_num
  · intros; norm_num
  · intros; norm_num

/-- Iterated Fubini integral representation over `refTetPrism`. -/
theorem setIntegral_refTetPrism_eq_iterated {f : EuclideanSpace ℝ (Fin 4) → ℝ}
    (hf : IntegrableOn f refTetPrism) :
    ∫ x in refTetPrism, f x =
      ∫ x₄ in (-1 : ℝ)..1, ∫ x₃ in (-1 : ℝ)..1,
        ∫ x₂ in (-1 : ℝ)..(-x₃), ∫ x₁ in (-1 : ℝ)..(-1 - x₂ - x₃),
          f (toLp2 ![x₁, x₂, x₃, x₄]) := by
  refine setIntegral_euclideanFin4_eq_iterated measurableSet_refTetPrism hf ?_ ?_ ?_ ?_
    (by norm_num)
  · intro z
    simpa [toLp2_apply] using (mem_refTetPrism_iterated_iff (x := toLp2 z))
  · intro z3 z2 z1 _ hz2 hz1
    linarith [hz2.1, hz2.2, hz1.1, hz1.2]
  · intro z3 z2 _ hz2
    linarith [hz2.1, hz2.2]
  · intros; norm_num

/-- Iterated Fubini integral representation over `refPentatope`. -/
theorem setIntegral_refPentatope_eq_iterated {f : EuclideanSpace ℝ (Fin 4) → ℝ}
    (hf : IntegrableOn f refPentatope) :
    ∫ x in refPentatope, f x =
      ∫ x₄ in (-1 : ℝ)..1, ∫ x₃ in (-1 : ℝ)..(-x₄),
        ∫ x₂ in (-1 : ℝ)..(-1 - x₃ - x₄), ∫ x₁ in (-1 : ℝ)..(-2 - x₂ - x₃ - x₄),
          f (toLp2 ![x₁, x₂, x₃, x₄]) := by
  refine setIntegral_euclideanFin4_eq_iterated measurableSet_refPentatope hf ?_ ?_ ?_ ?_
    (by norm_num)
  · intro z
    simpa [toLp2_apply] using (mem_refPentatope_iterated_iff (x := toLp2 z))
  · intro z3 z2 z1 _ hz2 hz1
    linarith [hz2.1, hz1.1, hz1.2]
  · intro z3 z2 hz3 hz2
    linarith [hz3.1, hz2.1, hz2.2]
  · intro z3 hz3
    linarith [hz3.1, hz3.2]

private lemma integrableOn_const_of_isCompact {S : Set (EuclideanSpace ℝ (Fin 4))}
    (hS : IsCompact S) (c : ℝ) : IntegrableOn (fun _ ↦ c) S :=
  continuousOn_const.integrableOn_compact hS

/-- Exact volume of the engineering reference tesseract `[-1, 1]^4` (`16`). -/
theorem volume_refTesseract : volume.real refTesseract = 16 := by
  rw [← setIntegral_one_eq_measureReal,
    setIntegral_refTesseract_eq_iterated (integrableOn_const_of_isCompact isCompact_refTesseract 1)]
  norm_num

/-- Exact volume of the engineering reference tetrahedral prism (`8 / 3`). -/
theorem volume_refTetPrism : volume.real refTetPrism = 8 / 3 := by
  rw [← setIntegral_one_eq_measureReal,
    setIntegral_refTetPrism_eq_iterated (integrableOn_const_of_isCompact isCompact_refTetPrism 1)]
  have h1 : ∀ x₃ x₂ : ℝ, ∫ _x₁ in (-1 : ℝ)..(-1 - x₂ - x₃), (1 : ℝ) = -(x₂ + x₃) := fun x₃ x₂ ↦ by
    norm_num; ring
  have h2 : ∀ x₃ : ℝ, ∫ x₂ in (-1 : ℝ)..(-x₃), -(x₂ + x₃) = (1 - x₃) ^ 2 / 2 := fun x₃ ↦ by
    have hfun : (fun x₂ : ℝ ↦ -(x₂ + x₃)) = fun x₂ ↦ -x₂ + (-x₃) := funext fun x₂ ↦ by ring
    have hid : IntervalIntegrable (fun x₂ : ℝ ↦ -x₂) volume (-1) (-x₃) :=
      continuous_neg.intervalIntegrable _ _
    rw [hfun, intervalIntegral.integral_add hid intervalIntegrable_const,
      intervalIntegral.integral_neg, integral_id, intervalIntegral.integral_const, smul_eq_mul]
    ring
  have h3 : ∫ x₃ in (-1 : ℝ)..1, (1 - x₃) ^ 2 / 2 = 4 / 3 := by
    have hfun : (fun x₃ : ℝ ↦ (1 - x₃) ^ 2 / 2) = fun x₃ ↦ (1 / 2 : ℝ) * (1 - x₃) ^ 2 := by
      ext x₃; ring
    rw [hfun, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_left (fun t : ℝ ↦ t ^ 2) 1, integral_pow]
    norm_num
  simp_rw [h1, h2, h3]
  norm_num

/-- Exact volume of the engineering reference pentatope (`2 / 3`). -/
theorem volume_refPentatope : volume.real refPentatope = 2 / 3 := by
  rw [← setIntegral_one_eq_measureReal,
    setIntegral_refPentatope_eq_iterated
      (integrableOn_const_of_isCompact isCompact_refPentatope 1)]
  have h1 : ∀ x₄ x₃ x₂ : ℝ,
      ∫ _x₁ in (-1 : ℝ)..(-2 - x₂ - x₃ - x₄), (1 : ℝ) = -(x₂ + x₃ + x₄ + 1) :=
    fun x₄ x₃ x₂ ↦ by norm_num; ring
  have h2 : ∀ x₄ x₃ : ℝ,
      ∫ x₂ in (-1 : ℝ)..(-1 - x₃ - x₄), -(x₂ + x₃ + x₄ + 1) = (x₃ + x₄) ^ 2 / 2 :=
    fun x₄ x₃ ↦ by
      have hfun : (fun x₂ : ℝ ↦ -(x₂ + x₃ + x₄ + 1)) =
          fun x₂ ↦ -x₂ + (-(x₃ + x₄ + 1)) := funext fun x₂ ↦ by ring
      rw [hfun, intervalIntegral.integral_add (continuous_neg.intervalIntegrable _ _)
        intervalIntegrable_const, intervalIntegral.integral_neg, integral_id,
        intervalIntegral.integral_const, smul_eq_mul]
      ring
  have h3 : ∀ x₄ : ℝ,
      ∫ x₃ in (-1 : ℝ)..(-x₄), (x₃ + x₄) ^ 2 / 2 = (1 - x₄) ^ 3 / 6 := fun x₄ ↦ by
    have hfun : (fun x₃ : ℝ ↦ (x₃ + x₄) ^ 2 / 2) = fun x₃ ↦ (1 / 2 : ℝ) * (x₃ + x₄) ^ 2 := by
      ext x₃; ring
    rw [hfun, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_add_right (fun t : ℝ ↦ t ^ 2) x₄, integral_pow]
    ring
  have h4 : ∫ x₄ in (-1 : ℝ)..1, (1 - x₄) ^ 3 / 6 = 2 / 3 := by
    have hfun : (fun x₄ : ℝ ↦ (1 - x₄) ^ 3 / 6) = fun x₄ ↦ (1 / 6 : ℝ) * (1 - x₄) ^ 3 := by
      ext x₄; ring
    rw [hfun, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_left (fun t : ℝ ↦ t ^ 3) 1, integral_pow]
    norm_num
  simp_rw [h1, h2, h3]
  exact h4

end IntegralsAndVolumes

/-! ### 3. Collapsed-Coordinate Maps and Integral Pullbacks -/

section CollapsedMaps

private lemma intervalIntegral_affine_neg_one (f : ℝ → ℝ) (c : ℝ) :
    ∫ x in (-1 : ℝ)..(2 * c - 1), f x = ∫ u in (-1 : ℝ)..1, c * f ((u + 1) * c - 1) := by
  have h := intervalIntegral.smul_integral_comp_mul_add f c (c - 1) (a := (-1 : ℝ)) (b := 1)
  have hlo : c * (-1) + (c - 1) = -1 := by ring
  have hhi : c * 1 + (c - 1) = 2 * c - 1 := by ring
  have harg : (fun u : ℝ ↦ f (c * u + (c - 1))) = fun u ↦ f ((u + 1) * c - 1) := by
    ext u; ring_nf
  rw [hlo, hhi, smul_eq_mul, harg, ← intervalIntegral.integral_const_mul] at h
  exact h.symm

/-- Collapsed-coordinate map from `[-1, 1]^4` onto `refTetPrism`:
`x₁ = (a + 1)(1 - b)(1 - c)/4 - 1`, `x₂ = (b + 1)(1 - c)/2 - 1`, `x₃ = c`, `x₄ = d`. -/
def tetPrismCollapsedMap (u : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  toLp2 ![(u 0 + 1) * (1 - u 1) * (1 - u 2) / 4 - 1, (u 1 + 1) * (1 - u 2) / 2 - 1, u 2, u 3]

@[simp, grind =]
theorem tetPrismCollapsedMap_zero (u : EuclideanSpace ℝ (Fin 4)) :
    tetPrismCollapsedMap u 0 = (u 0 + 1) * (1 - u 1) * (1 - u 2) / 4 - 1 := rfl
@[simp, grind =]
theorem tetPrismCollapsedMap_one (u : EuclideanSpace ℝ (Fin 4)) :
    tetPrismCollapsedMap u 1 = (u 1 + 1) * (1 - u 2) / 2 - 1 := rfl
@[simp, grind =]
theorem tetPrismCollapsedMap_two (u : EuclideanSpace ℝ (Fin 4)) :
    tetPrismCollapsedMap u 2 = u 2 := rfl
@[simp, grind =]
theorem tetPrismCollapsedMap_three (u : EuclideanSpace ℝ (Fin 4)) :
    tetPrismCollapsedMap u 3 = u 3 := rfl

/-- `Papers.«arxiv-2012.08701».tetPrismCollapsedMap` maps `refTesseract` into `refTetPrism`. -/
theorem tetPrismCollapsedMap_mapsTo :
    Set.MapsTo tetPrismCollapsedMap refTesseract refTetPrism := by
  intro u hu
  rw [mem_refTesseract_iff] at hu
  have h0 := hu 0; have h1 := hu 1; have h2 := hu 2; have h3 := hu 3
  have ha : 0 ≤ u 0 + 1 := by linarith
  have hb : 0 ≤ u 1 + 1 := by linarith
  have h1b : 0 ≤ 1 - u 1 := by linarith
  have h1c : 0 ≤ 1 - u 2 := by linarith
  rw [mem_refTetPrism_iff]
  refine ⟨h3.1, h3.2, h2.1, ?_, ?_, ?_⟩
  · simp only [tetPrismCollapsedMap_one]
    have : 0 ≤ (u 1 + 1) * (1 - u 2) / 2 := by positivity
    linarith
  · simp only [tetPrismCollapsedMap_zero]
    have : 0 ≤ (u 0 + 1) * (1 - u 1) * (1 - u 2) / 4 := by positivity
    linarith
  · simp only [tetPrismCollapsedMap_zero, tetPrismCollapsedMap_one, tetPrismCollapsedMap_two]
    have hsum : ((u 0 + 1) * (1 - u 1) * (1 - u 2) / 4 - 1) +
        ((u 1 + 1) * (1 - u 2) / 2 - 1) + u 2 + 1 =
        -((1 - u 0) * (1 - u 1) * (1 - u 2) / 4) := by ring
    have hnn : 0 ≤ (1 - u 0) * (1 - u 1) * (1 - u 2) / 4 := by
      have h1a : 0 ≤ 1 - u 0 := by linarith
      positivity
    linarith

/-- Exact Fubini integration under `tetPrismCollapsedMap` for continuous integrands on
`refTetPrism`. -/
theorem setIntegral_refTetPrism_eq_collapsed {f : EuclideanSpace ℝ (Fin 4) → ℝ}
    (hf : ContinuousOn f refTetPrism) :
    ∫ x in refTetPrism, f x =
      ∫ d in (-1 : ℝ)..1, ∫ c in (-1 : ℝ)..1, ∫ b in (-1 : ℝ)..1, ∫ a in (-1 : ℝ)..1,
        ((1 - b) * (1 - c) ^ 2 / 8) * f (tetPrismCollapsedMap (toLp2 ![a, b, c, d])) := by
  have hint : IntegrableOn f refTetPrism := hf.integrableOn_compact isCompact_refTetPrism
  rw [setIntegral_refTetPrism_eq_iterated hint]
  refine intervalIntegral.integral_congr fun d _ ↦ ?_
  refine intervalIntegral.integral_congr fun c _ ↦ ?_
  have hsub2 : ∀ b : ℝ, -1 - ((b + 1) * ((1 - c) / 2) - 1) - c =
      2 * ((1 - b) * (1 - c) / 4) - 1 := fun b ↦ by ring
  have hstep2 : (∫ x₂ in (-1 : ℝ)..(-c),
        ∫ x₁ in (-1 : ℝ)..(-1 - x₂ - c), f (toLp2 ![x₁, x₂, c, d])) =
      ∫ b in (-1 : ℝ)..1, ((1 - c) / 2) *
        (∫ x₁ in (-1 : ℝ)..(-1 - ((b + 1) * ((1 - c) / 2) - 1) - c),
          f (toLp2 ![x₁, (b + 1) * ((1 - c) / 2) - 1, c, d])) := by
    have hhi : -c = 2 * ((1 - c) / 2) - 1 := by ring
    nth_rw 1 [hhi]
    exact intervalIntegral_affine_neg_one
      (fun x₂ ↦ ∫ x₁ in (-1 : ℝ)..(-1 - x₂ - c), f (toLp2 ![x₁, x₂, c, d])) ((1 - c) / 2)
  rw [hstep2]
  refine intervalIntegral.integral_congr fun b _ ↦ ?_
  have hinner := intervalIntegral_affine_neg_one
    (fun x₁ ↦ f (toLp2 ![x₁, (b + 1) * ((1 - c) / 2) - 1, c, d])) ((1 - b) * (1 - c) / 4)
  rw [← hsub2 b] at hinner
  rw [hinner, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun a _ ↦ ?_
  have hvec : toLp2 ![(a + 1) * ((1 - b) * (1 - c) / 4) - 1,
        (b + 1) * ((1 - c) / 2) - 1, c, d] =
      tetPrismCollapsedMap (toLp2 ![a, b, c, d]) := by
    ext i; fin_cases i <;> simp [tetPrismCollapsedMap] <;> ring
  rw [hvec]
  ring

/-- Collapsed-coordinate map from `[-1, 1]^4` onto `refPentatope`:
`x₁ = (a + 1)(1 - b)(1 - c)(1 - d)/8 - 1`, `x₂ = (b + 1)(1 - c)(1 - d)/4 - 1`,
`x₃ = (c + 1)(1 - d)/2 - 1`, `x₄ = d`. -/
def pentatopeCollapsedMap (u : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  toLp2 ![(u 0 + 1) * (1 - u 1) * (1 - u 2) * (1 - u 3) / 8 - 1,
    (u 1 + 1) * (1 - u 2) * (1 - u 3) / 4 - 1, (u 2 + 1) * (1 - u 3) / 2 - 1, u 3]

@[simp, grind =]
theorem pentatopeCollapsedMap_zero (u : EuclideanSpace ℝ (Fin 4)) :
    pentatopeCollapsedMap u 0 =
      (u 0 + 1) * (1 - u 1) * (1 - u 2) * (1 - u 3) / 8 - 1 := rfl
@[simp, grind =]
theorem pentatopeCollapsedMap_one (u : EuclideanSpace ℝ (Fin 4)) :
    pentatopeCollapsedMap u 1 = (u 1 + 1) * (1 - u 2) * (1 - u 3) / 4 - 1 := rfl
@[simp, grind =]
theorem pentatopeCollapsedMap_two (u : EuclideanSpace ℝ (Fin 4)) :
    pentatopeCollapsedMap u 2 = (u 2 + 1) * (1 - u 3) / 2 - 1 := rfl
@[simp, grind =]
theorem pentatopeCollapsedMap_three (u : EuclideanSpace ℝ (Fin 4)) :
    pentatopeCollapsedMap u 3 = u 3 := rfl

/-- `Papers.«arxiv-2012.08701».pentatopeCollapsedMap` maps `refTesseract` into `refPentatope`. -/
theorem pentatopeCollapsedMap_mapsTo :
    Set.MapsTo pentatopeCollapsedMap refTesseract refPentatope := by
  intro u hu
  rw [mem_refTesseract_iff] at hu
  have h0 := hu 0; have h1 := hu 1; have h2 := hu 2; have h3 := hu 3
  have ha : 0 ≤ u 0 + 1 := by linarith
  have hb : 0 ≤ u 1 + 1 := by linarith
  have hc : 0 ≤ u 2 + 1 := by linarith
  have h1a : 0 ≤ 1 - u 0 := by linarith
  have h1b : 0 ≤ 1 - u 1 := by linarith
  have h1c : 0 ≤ 1 - u 2 := by linarith
  have h1d : 0 ≤ 1 - u 3 := by linarith
  rw [mem_refPentatope_iff]
  refine ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i
    · change -1 ≤ pentatopeCollapsedMap u 0; rw [pentatopeCollapsedMap_zero]
      have : 0 ≤ (u 0 + 1) * (1 - u 1) * (1 - u 2) * (1 - u 3) / 8 := by positivity
      linarith
    · change -1 ≤ pentatopeCollapsedMap u 1; rw [pentatopeCollapsedMap_one]
      have : 0 ≤ (u 1 + 1) * (1 - u 2) * (1 - u 3) / 4 := by positivity
      linarith
    · change -1 ≤ pentatopeCollapsedMap u 2; rw [pentatopeCollapsedMap_two]
      have : 0 ≤ (u 2 + 1) * (1 - u 3) / 2 := by positivity
      linarith
    · change -1 ≤ pentatopeCollapsedMap u 3; rw [pentatopeCollapsedMap_three]
      exact h3.1
  · simp only [pentatopeCollapsedMap_zero, pentatopeCollapsedMap_one,
      pentatopeCollapsedMap_two, pentatopeCollapsedMap_three]
    have hsum : ((u 0 + 1) * (1 - u 1) * (1 - u 2) * (1 - u 3) / 8 - 1) +
        ((u 1 + 1) * (1 - u 2) * (1 - u 3) / 4 - 1) +
        ((u 2 + 1) * (1 - u 3) / 2 - 1) + u 3 + 2 =
        -((1 - u 0) * (1 - u 1) * (1 - u 2) * (1 - u 3) / 8) := by ring
    have hnn : 0 ≤ (1 - u 0) * (1 - u 1) * (1 - u 2) * (1 - u 3) / 8 := by positivity
    linarith

/-- Exact Fubini integration under `pentatopeCollapsedMap` for continuous integrands on
`refPentatope`. -/
theorem setIntegral_refPentatope_eq_collapsed {f : EuclideanSpace ℝ (Fin 4) → ℝ}
    (hf : ContinuousOn f refPentatope) :
    ∫ x in refPentatope, f x =
      ∫ d in (-1 : ℝ)..1, ∫ c in (-1 : ℝ)..1, ∫ b in (-1 : ℝ)..1, ∫ a in (-1 : ℝ)..1,
        ((1 - b) * (1 - c) ^ 2 * (1 - d) ^ 3 / 64) *
          f (pentatopeCollapsedMap (toLp2 ![a, b, c, d])) := by
  have hint : IntegrableOn f refPentatope := hf.integrableOn_compact isCompact_refPentatope
  rw [setIntegral_refPentatope_eq_iterated hint]
  refine intervalIntegral.integral_congr fun d _ ↦ ?_
  have hstep3 : (∫ x₃ in (-1 : ℝ)..(-d), ∫ x₂ in (-1 : ℝ)..(-1 - x₃ - d),
        ∫ x₁ in (-1 : ℝ)..(-2 - x₂ - x₃ - d), f (toLp2 ![x₁, x₂, x₃, d])) =
      ∫ c in (-1 : ℝ)..1, ((1 - d) / 2) *
        (∫ x₂ in (-1 : ℝ)..(-1 - ((c + 1) * ((1 - d) / 2) - 1) - d),
          ∫ x₁ in (-1 : ℝ)..(-2 - x₂ - ((c + 1) * ((1 - d) / 2) - 1) - d),
            f (toLp2 ![x₁, x₂, (c + 1) * ((1 - d) / 2) - 1, d])) := by
    have hhi : -d = 2 * ((1 - d) / 2) - 1 := by ring
    nth_rw 1 [hhi]
    exact intervalIntegral_affine_neg_one
      (fun x₃ ↦ ∫ x₂ in (-1 : ℝ)..(-1 - x₃ - d),
        ∫ x₁ in (-1 : ℝ)..(-2 - x₂ - x₃ - d), f (toLp2 ![x₁, x₂, x₃, d])) ((1 - d) / 2)
  rw [hstep3]
  refine intervalIntegral.integral_congr fun c _ ↦ ?_
  have hsub2 : -1 - ((c + 1) * ((1 - d) / 2) - 1) - d = 2 * ((1 - c) * (1 - d) / 4) - 1 := by ring
  have hstep2 := intervalIntegral_affine_neg_one
    (fun x₂ ↦ ∫ x₁ in (-1 : ℝ)..(-2 - x₂ - ((c + 1) * ((1 - d) / 2) - 1) - d),
      f (toLp2 ![x₁, x₂, (c + 1) * ((1 - d) / 2) - 1, d])) ((1 - c) * (1 - d) / 4)
  rw [← hsub2] at hstep2
  rw [hstep2, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun b _ ↦ ?_
  have hsub1 : -2 - ((b + 1) * ((1 - c) * (1 - d) / 4) - 1) -
      ((c + 1) * ((1 - d) / 2) - 1) - d = 2 * ((1 - b) * (1 - c) * (1 - d) / 8) - 1 := by ring
  have hstep1 := intervalIntegral_affine_neg_one
    (fun x₁ ↦ f (toLp2 ![x₁, (b + 1) * ((1 - c) * (1 - d) / 4) - 1,
      (c + 1) * ((1 - d) / 2) - 1, d])) ((1 - b) * (1 - c) * (1 - d) / 8)
  rw [← hsub1] at hstep1
  rw [hstep1, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun a _ ↦ ?_
  have hvec : toLp2 ![(a + 1) * ((1 - b) * (1 - c) * (1 - d) / 8) - 1,
        (b + 1) * ((1 - c) * (1 - d) / 4) - 1, (c + 1) * ((1 - d) / 2) - 1, d] =
      pentatopeCollapsedMap (toLp2 ![a, b, c, d]) := by
    ext i; fin_cases i <;> simp [pentatopeCollapsedMap] <;> ring
  rw [hvec]
  ring

/-- `Papers.«arxiv-2012.08701».tetPrismCollapsedMap` is continuous on `EuclideanSpace ℝ (Fin 4)`. -/
theorem continuous_tetPrismCollapsedMap : Continuous tetPrismCollapsedMap :=
  (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun idx ↦ by
    have h_ap : ∀ m : Fin 4, Continuous (fun u : EuclideanSpace ℝ (Fin 4) ↦ u m) :=
      fun m ↦ (continuous_apply m).comp (PiLp.continuous_ofLp 2 _)
    fin_cases idx
    · change Continuous fun u : EuclideanSpace ℝ (Fin 4) ↦
        (u 0 + 1) * (1 - u 1) * (1 - u 2) / 4 - 1
      have := h_ap 0; have := h_ap 1; have := h_ap 2; fun_prop
    · change Continuous fun u : EuclideanSpace ℝ (Fin 4) ↦ (u 1 + 1) * (1 - u 2) / 2 - 1
      have := h_ap 1; have := h_ap 2; fun_prop
    · exact h_ap 2
    · exact h_ap 3

/-- `Papers.«arxiv-2012.08701».pentatopeCollapsedMap` is continuous on
`EuclideanSpace ℝ (Fin 4)`. -/
theorem continuous_pentatopeCollapsedMap : Continuous pentatopeCollapsedMap :=
  (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun idx ↦ by
    have h_ap : ∀ m : Fin 4, Continuous (fun u : EuclideanSpace ℝ (Fin 4) ↦ u m) :=
      fun m ↦ (continuous_apply m).comp (PiLp.continuous_ofLp 2 _)
    fin_cases idx
    · change Continuous fun u : EuclideanSpace ℝ (Fin 4) ↦
        (u 0 + 1) * (1 - u 1) * (1 - u 2) * (1 - u 3) / 8 - 1
      have := h_ap 0; have := h_ap 1; have := h_ap 2; have := h_ap 3; fun_prop
    · change Continuous fun u : EuclideanSpace ℝ (Fin 4) ↦
        (u 1 + 1) * (1 - u 2) * (1 - u 3) / 4 - 1
      have := h_ap 1; have := h_ap 2; have := h_ap 3; fun_prop
    · change Continuous fun u : EuclideanSpace ℝ (Fin 4) ↦ (u 2 + 1) * (1 - u 3) / 2 - 1
      have := h_ap 2; have := h_ap 3; fun_prop
    · exact h_ap 3

end CollapsedMaps

/-! ### 4. Barycentric-to-Cartesian Maps -/

section BarycentricMaps

/-- Tetrahedral prism barycentric-to-Cartesian matrix map (`main.tex` lines 493–499):
maps `(λ₁, λ₂, λ₃, λ₄) : Fin 4 → ℝ` and `x₄ : ℝ` to
`(-λ₁ + λ₂ - λ₃ - λ₄, -λ₁ - λ₂ + λ₃ - λ₄, -λ₁ - λ₂ - λ₃ + λ₄, x₄)`. -/
def tetPrismBaryToCart (lam : Fin 4 → ℝ) (x4 : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  toLp2 ![-lam 0 + lam 1 - lam 2 - lam 3, -lam 0 - lam 1 + lam 2 - lam 3,
    -lam 0 - lam 1 - lam 2 + lam 3, x4]

theorem tetPrismBaryToCart_def (lam : Fin 4 → ℝ) (x4 : ℝ) :
    tetPrismBaryToCart lam x4 =
      toLp2 ![-lam 0 + lam 1 - lam 2 - lam 3, -lam 0 - lam 1 + lam 2 - lam 3,
        -lam 0 - lam 1 - lam 2 + lam 3, x4] := rfl

/-- Simplified barycentric formula when `∑ i, lam i = 1`: `x_k = 2 * lam (k + 1) - 1` for
`k : Fin 3`, `x 3 = x4`. -/
theorem tetPrismBaryToCart_eq_of_sum_eq_one {lam : Fin 4 → ℝ} (hsum : ∑ i : Fin 4, lam i = 1)
    (x4 : ℝ) :
    tetPrismBaryToCart lam x4 =
      toLp2 ![2 * lam 1 - 1, 2 * lam 2 - 1, 2 * lam 3 - 1, x4] := by
  rw [Fin.sum_univ_four] at hsum
  ext i; fin_cases i <;> simp [tetPrismBaryToCart_def] <;> linarith

/-- Inverse Cartesian-to-barycentric map on the tetrahedral prism. -/
def tetPrismCartToBary (x : EuclideanSpace ℝ (Fin 4)) : Fin 4 → ℝ :=
  ![-(1 + x 0 + x 1 + x 2) / 2, (1 + x 0) / 2, (1 + x 1) / 2, (1 + x 2) / 2]

/-- The tetrahedral-prism barycentric coordinates sum to `1`. -/
theorem sum_tetPrismCartToBary (x : EuclideanSpace ℝ (Fin 4)) :
    ∑ i : Fin 4, tetPrismCartToBary x i = 1 := by
  rw [Fin.sum_univ_four]
  simp only [tetPrismCartToBary, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

@[simp]
theorem tetPrismBaryToCart_cartToBary (x : EuclideanSpace ℝ (Fin 4)) :
    tetPrismBaryToCart (tetPrismCartToBary x) (x 3) = x := by
  rw [tetPrismBaryToCart_eq_of_sum_eq_one (sum_tetPrismCartToBary x)]
  ext i; fin_cases i <;> simp [tetPrismCartToBary] <;> ring

@[simp]
theorem tetPrismCartToBary_baryToCart {lam : Fin 4 → ℝ} (hsum : ∑ i : Fin 4, lam i = 1)
    (x4 : ℝ) :
    tetPrismCartToBary (tetPrismBaryToCart lam x4) = lam := by
  rw [tetPrismBaryToCart_eq_of_sum_eq_one hsum]
  rw [Fin.sum_univ_four] at hsum
  ext i
  fin_cases i
  · simp [tetPrismCartToBary]; linarith
  · simp [tetPrismCartToBary]
  · simp [tetPrismCartToBary]
  · simp [tetPrismCartToBary]

/-- Barycentric membership criterion for `refTetPrism`: `0 ≤ λ_i` (`∑ λ_i = 1`) and `-1 ≤ x₄ ≤ 1`.
-/
theorem tetPrismBaryToCart_mem_refTetPrism_iff {lam : Fin 4 → ℝ}
    (hsum : ∑ i : Fin 4, lam i = 1) (x4 : ℝ) :
    tetPrismBaryToCart lam x4 ∈ refTetPrism ↔
      (∀ i : Fin 4, 0 ≤ lam i) ∧ x4 ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [tetPrismBaryToCart_eq_of_sum_eq_one hsum, mem_refTetPrism_iff]
  rw [Fin.sum_univ_four] at hsum
  simp only [toLp2_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  constructor
  · rintro ⟨hx3l, hx3u, hx2l, hx1l, hx0l, hle⟩
    refine ⟨fun i ↦ ?_, ⟨hx3l, hx3u⟩⟩
    fin_cases i
    · change 0 ≤ lam 0; linarith
    · change 0 ≤ lam 1; linarith
    · change 0 ≤ lam 2; linarith
    · change 0 ≤ lam 3; linarith
  · rintro ⟨hnn, hx4l, hx4u⟩
    have h0 := hnn 0; have h1 := hnn 1; have h2 := hnn 2; have h3 := hnn 3
    exact ⟨hx4l, hx4u, by linarith, by linarith, by linarith, by linarith⟩

/-- Pentatope barycentric-to-Cartesian matrix map (`main.tex` lines 563–568):
maps `λ : Fin 5 → ℝ` to `(-λ₁ + λ₂ - λ₃ - λ₄ - λ₅, -λ₁ - λ₂ + λ₃ - λ₄ - λ₅,
-λ₁ - λ₂ - λ₃ + λ₄ - λ₅, -λ₁ - λ₂ - λ₃ - λ₄ + λ₅)`. -/
def pentatopeBaryToCart (lam : Fin 5 → ℝ) : EuclideanSpace ℝ (Fin 4) :=
  toLp2 ![-lam 0 + lam 1 - lam 2 - lam 3 - lam 4,
    -lam 0 - lam 1 + lam 2 - lam 3 - lam 4,
    -lam 0 - lam 1 - lam 2 + lam 3 - lam 4,
    -lam 0 - lam 1 - lam 2 - lam 3 + lam 4]

theorem pentatopeBaryToCart_def (lam : Fin 5 → ℝ) :
    pentatopeBaryToCart lam =
      toLp2 ![-lam 0 + lam 1 - lam 2 - lam 3 - lam 4,
        -lam 0 - lam 1 + lam 2 - lam 3 - lam 4,
        -lam 0 - lam 1 - lam 2 + lam 3 - lam 4,
        -lam 0 - lam 1 - lam 2 - lam 3 + lam 4] := rfl

/-- Simplified barycentric formula when `∑ i, lam i = 1`: `x_k = 2 * lam (k + 1) - 1` for
`k : Fin 4`. -/
theorem pentatopeBaryToCart_eq_of_sum_eq_one {lam : Fin 5 → ℝ} (hsum : ∑ i : Fin 5, lam i = 1) :
    pentatopeBaryToCart lam = toLp2 fun k : Fin 4 ↦ 2 * lam k.succ - 1 := by
  rw [Fin.sum_univ_five] at hsum
  ext i; fin_cases i <;> simp [pentatopeBaryToCart_def] <;> linarith

/-- Inverse Cartesian-to-barycentric map on the pentatope. -/
def pentatopeCartToBary (x : EuclideanSpace ℝ (Fin 4)) : Fin 5 → ℝ :=
  ![-(2 + x 0 + x 1 + x 2 + x 3) / 2, (1 + x 0) / 2, (1 + x 1) / 2, (1 + x 2) / 2,
    (1 + x 3) / 2]

/-- The pentatope barycentric coordinates sum to `1`. -/
theorem sum_pentatopeCartToBary (x : EuclideanSpace ℝ (Fin 4)) :
    ∑ i : Fin 5, pentatopeCartToBary x i = 1 := by
  rw [Fin.sum_univ_five]
  simp only [pentatopeCartToBary, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

@[simp]
theorem pentatopeBaryToCart_cartToBary (x : EuclideanSpace ℝ (Fin 4)) :
    pentatopeBaryToCart (pentatopeCartToBary x) = x := by
  rw [pentatopeBaryToCart_eq_of_sum_eq_one (sum_pentatopeCartToBary x)]
  ext i; fin_cases i <;> simp [pentatopeCartToBary] <;> ring

@[simp]
theorem pentatopeCartToBary_baryToCart {lam : Fin 5 → ℝ} (hsum : ∑ i : Fin 5, lam i = 1) :
    pentatopeCartToBary (pentatopeBaryToCart lam) = lam := by
  rw [pentatopeBaryToCart_eq_of_sum_eq_one hsum]
  rw [Fin.sum_univ_five] at hsum
  ext i
  fin_cases i
  · simp [pentatopeCartToBary]; linarith
  · simp [pentatopeCartToBary]
  · simp [pentatopeCartToBary]
  · simp [pentatopeCartToBary]
  · simp [pentatopeCartToBary]

/-- Barycentric membership criterion for `refPentatope`: `0 ≤ λ_i` for all `i : Fin 5` when
`∑ i, λ_i = 1`. -/
theorem pentatopeBaryToCart_mem_refPentatope_iff {lam : Fin 5 → ℝ}
    (hsum : ∑ i : Fin 5, lam i = 1) :
    pentatopeBaryToCart lam ∈ refPentatope ↔ ∀ i : Fin 5, 0 ≤ lam i := by
  rw [pentatopeBaryToCart_eq_of_sum_eq_one hsum, mem_refPentatope_iff]
  rw [Fin.sum_univ_five] at hsum
  simp only [toLp2_apply]
  constructor
  · rintro ⟨hl, hle⟩
    have h0 : -1 ≤ 2 * lam 1 - 1 := hl 0
    have h1 : -1 ≤ 2 * lam 2 - 1 := hl 1
    have h2 : -1 ≤ 2 * lam 3 - 1 := hl 2
    have h3 : -1 ≤ 2 * lam 4 - 1 := hl 3
    have hle' : (2 * lam 1 - 1) + (2 * lam 2 - 1) + (2 * lam 3 - 1) + (2 * lam 4 - 1) ≤ -2 := hle
    intro i
    fin_cases i
    · change 0 ≤ lam 0; linarith
    · change 0 ≤ lam 1; linarith
    · change 0 ≤ lam 2; linarith
    · change 0 ≤ lam 3; linarith
    · change 0 ≤ lam 4; linarith
  · intro hnn
    have h0 := hnn 0; have h1 := hnn 1; have h2 := hnn 2; have h3 := hnn 3; have h4 := hnn 4
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i
      · change -1 ≤ 2 * lam 1 - 1; linarith
      · change -1 ≤ 2 * lam 2 - 1; linarith
      · change -1 ≤ 2 * lam 3 - 1; linarith
      · change -1 ≤ 2 * lam 4 - 1; linarith
    · change (2 * lam 1 - 1) + (2 * lam 2 - 1) + (2 * lam 3 - 1) + (2 * lam 4 - 1) ≤ -2
      linarith

end BarycentricMaps

end Papers.arxiv_2012_08701
