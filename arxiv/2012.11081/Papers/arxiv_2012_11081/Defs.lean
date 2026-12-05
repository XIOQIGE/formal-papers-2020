module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mizan R. Khan, Riaz R. Khan, "To count
   clean triangles we count on $imph(n)$", arXiv:2012.11081, https://arxiv.org/abs/2012.11081.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Polygon.LatticeTriangle
public import PaperLib.Geometry.Polygon.SimplePick
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.NumberTheory.ArithmeticFunction.Defs

import Mathlib.Analysis.Normed.Lp.WithLp

/-!
# Core Definitions, Pick's Theorem, and Burnside's Lemma for Clean Triangles

This module formalizes the foundational definitions and introductory results from Sections 1 and 3
of Mizan R. Khan and Riaz R. Khan, *"To count clean triangles we count on $imph(n)$"*
(`arXiv:2012.11081`):

1. **Clean and empty lattice triangles**: `IsCleanLatticeTriangle`, `IsCleanTriangle`,
   `IsEmptyLatticeTriangle`, and `IsEmptyTriangle`, together with boundary-GCD, frontier-count,
   and primitive-edge characterizations.
2. **Affine unimodular maps and equivalence**: `affineUnimodularMap`, `IsAffineUnimodularMap`,
   `UnimodularEquivPolygon`, and `UnimodularEquivTriangle`, bridged to
   `(Fin 2 → ℤ) ≃ᵃ[ℤ] (Fin 2 → ℤ)` via `Polygon.intAffineEquivToEuclidean`.
3. **Pick's theorem, area characterizations, and Burnside's lemma**: `pick_theorem`,
   `empty_iff_area_eq_half`, `clean_area_half_odd`, `burnside_lemma`, and `burnside_lemma_nat`.
4. **The `imph` function and clean triangle count**: `ipFinset`, `imph`, `imphFn`,
   `canonTriangle`, `CleanTriangleOfArea`, `cleanTriangleSetoid`, and `cleanTriangleCount`.

## Source correspondence

* `main.tex` (`arXiv:2012.11081`):
  - Definition (`main.tex:55-57`): `IsCleanLatticeTriangle`, `IsCleanTriangle`,
    `IsEmptyLatticeTriangle`, `IsEmptyTriangle`.
  - Definition (`main.tex:61-65`): `affineUnimodularMap`, `IsAffineUnimodularMap`.
  - Definition (`main.tex:69-71`): `UnimodularEquivPolygon`, `UnimodularEquivTriangle`.
  - Theorem (Pick, `main.tex:75-82`): `pick_theorem`.
  - Remarks (`main.tex:59, 84`): `empty_iff_area_eq_half`, `clean_area_half_odd`.
  - Theorem (Burnside's lemma, `main.tex:86-90`): `burnside_lemma`, `burnside_lemma_nat`.
  - Definition (`main.tex:260-265`): `ipFinset`, `imph`, `imphFn`.
  - Triangle $T_m$ (`main.tex:252-253, 302`): `canonTriangle`.
  - Definition (`main.tex:318-319`): `CleanTriangleOfArea`, `cleanTriangleSetoid`,
    `cleanTriangleCount`.

## Formalization Notes

None for the declarations in this module (Section 3.3–3.4 indexing errata are recorded in
`README.md#formalization-notes`).
-/

public section

open Set MeasureTheory EuclideanGeometry AlgebraicGeometry Polygon
open scoped EuclideanGeometry Matrix

namespace Papers.arxiv_2012_11081

/-! ### Clean and Empty Lattice Triangles (`main.tex:55-57`) -/

section CleanAndEmpty

/-- A triple of integer lattice points `a b c : Fin 2 → ℤ` forms a **clean lattice triangle**
if it is nondegenerate (`intDet2 (b - a) (c - a) ≠ 0`) and the only lattice points on its
boundary `frontier (latticeTriangle a b c)` are its vertices `a`, `b`, `c`. -/
def IsCleanLatticeTriangle (a b c : Fin 2 → ℤ) : Prop :=
  intDet2 (b - a) (c - a) ≠ 0 ∧
    ∀ z : Fin 2 → ℤ, intToEuclidean 2 z ∈ frontier (latticeTriangle a b c) →
      z = a ∨ z = b ∨ z = c

/-- Definitional unfolding of `IsCleanLatticeTriangle`. -/
theorem isCleanLatticeTriangle_def (a b c : Fin 2 → ℤ) :
    IsCleanLatticeTriangle a b c =
      (intDet2 (b - a) (c - a) ≠ 0 ∧
        ∀ z : Fin 2 → ℤ, intToEuclidean 2 z ∈ frontier (latticeTriangle a b c) →
          z = a ∨ z = b ∨ z = c) := by
  rfl

/-- Characterization of `IsCleanLatticeTriangle`. -/
@[grind =]
theorem isCleanLatticeTriangle_iff {a b c : Fin 2 → ℤ} :
    IsCleanLatticeTriangle a b c ↔
      intDet2 (b - a) (c - a) ≠ 0 ∧
        ∀ z : Fin 2 → ℤ, intToEuclidean 2 z ∈ frontier (latticeTriangle a b c) →
          z = a ∨ z = b ∨ z = c :=
  Iff.rfl

private lemma vertices_subset_latticePoints_frontier {a b c : Fin 2 → ℤ}
    (hdet : intDet2 (b - a) (c - a) ≠ 0) :
    ({a, b, c} : Set (Fin 2 → ℤ)) ⊆ latticePoints (frontier (latticeTriangle a b c)) := by
  intro z hz
  rw [mem_latticePoints, frontier_latticeTriangle_eq_segments hdet]
  rcases hz with rfl | rfl | rfl
  · exact Or.inl (Or.inl (left_mem_segment _ _ _))
  · exact Or.inl (Or.inl (right_mem_segment _ _ _))
  · exact Or.inl (Or.inr (right_mem_segment _ _ _))

private lemma vertices_ne_of_intDet2_ne_zero {a b c : Fin 2 → ℤ}
    (hdet : intDet2 (b - a) (c - a) ≠ 0) :
    a ≠ b ∧ b ≠ c ∧ c ≠ a := by
  refine ⟨fun h ↦ hdet (by subst h; simp [intDet2_def]),
    fun h ↦ hdet (by subst h; simp), fun h ↦ hdet (by subst h; simp [intDet2_def])⟩

private lemma one_le_gcd_of_ne_pair {u v : Fin 2 → ℤ} (h : u ≠ v) :
    1 ≤ Int.gcd (v 0 - u 0) (v 1 - u 1) := by
  by_contra hlt
  have h0 : Int.gcd (v 0 - u 0) (v 1 - u 1) = 0 := by omega
  have hzero := Int.gcd_eq_zero_iff.mp h0
  refine h (funext fun i ↦ ?_)
  fin_cases i
  · exact (sub_eq_zero.mp hzero.1).symm
  · exact (sub_eq_zero.mp hzero.2).symm

private lemma isCompact_latticeTriangle (a b c : Fin 2 → ℤ) :
    IsCompact (latticeTriangle a b c) := by
  rw [latticeTriangle_def]
  exact (Set.toFinite {intToEuclidean 2 a, intToEuclidean 2 b,
    intToEuclidean 2 c}).isCompact_convexHull ℝ

/-- A nondegenerate lattice triangle is clean if and only if its boundary contains exactly `3`
lattice points. -/
theorem isCleanLatticeTriangle_iff_ncard_frontier {a b c : Fin 2 → ℤ} :
    IsCleanLatticeTriangle a b c ↔
      intDet2 (b - a) (c - a) ≠ 0 ∧
        (latticePoints (frontier (latticeTriangle a b c))).ncard = 3 := by
  refine ⟨fun ⟨hdet, hclean⟩ ↦ ⟨hdet, ?_⟩, fun ⟨hdet, hcard⟩ ↦ ⟨hdet, ?_⟩⟩
  · have hset : latticePoints (frontier (latticeTriangle a b c)) = {a, b, c} :=
      Set.Subset.antisymm (fun z hz ↦ hclean z (mem_latticePoints.mp hz))
        (vertices_subset_latticePoints_frontier hdet)
    have ⟨hab, hbc, hca⟩ := vertices_ne_of_intDet2_ne_zero hdet
    rw [hset, Set.ncard_insert_of_notMem (by simp [hab, hca.symm]), Set.ncard_pair hbc]
  · have ⟨hab, hbc, hca⟩ := vertices_ne_of_intDet2_ne_zero hdet
    have hcomp := isCompact_latticeTriangle a b c
    have hfin : (latticePoints (frontier (latticeTriangle a b c))).Finite :=
      finite_latticePoints_of_isBounded
        (hcomp.isBounded.subset hcomp.isClosed.frontier_subset)
    have hsub := vertices_subset_latticePoints_frontier hdet
    have hvert_card : ({a, b, c} : Set (Fin 2 → ℤ)).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem (by simp [hab, hca.symm]), Set.ncard_pair hbc]
    have heq := Set.eq_of_subset_of_ncard_le hsub (by rw [hcard, hvert_card]) hfin
    intro z hz
    have hz' : z ∈ ({a, b, c} : Set (Fin 2 → ℤ)) := heq ▸ (mem_latticePoints.mpr hz)
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hz'

/-- A nondegenerate lattice triangle is clean if and only if all three edge vectors have
coordinate GCD `1`. -/
theorem isCleanLatticeTriangle_iff_gcd {a b c : Fin 2 → ℤ} :
    IsCleanLatticeTriangle a b c ↔
      intDet2 (b - a) (c - a) ≠ 0 ∧
        Int.gcd (b 0 - a 0) (b 1 - a 1) = 1 ∧
        Int.gcd (c 0 - b 0) (c 1 - b 1) = 1 ∧
        Int.gcd (a 0 - c 0) (a 1 - c 1) = 1 := by
  rw [isCleanLatticeTriangle_iff_ncard_frontier]
  refine ⟨fun ⟨hdet, hcard⟩ ↦ ?_, fun ⟨hdet, g1, g2, g3⟩ ↦ ⟨hdet, ?_⟩⟩
  · have ⟨hab, hbc, hca⟩ := vertices_ne_of_intDet2_ne_zero hdet
    rw [ncard_latticePoints_frontier_latticeTriangle_eq_gcd hdet] at hcard
    have h1 := one_le_gcd_of_ne_pair hab
    have h2 := one_le_gcd_of_ne_pair hbc
    have h3 := one_le_gcd_of_ne_pair hca
    exact ⟨hdet, by omega, by omega, by omega⟩
  · rw [ncard_latticePoints_frontier_latticeTriangle_eq_gcd hdet, g1, g2, g3]

/-- A nondegenerate lattice triangle is clean if and only if all three edge vectors are primitive
lattice vectors (`ZLattice.IsPrimitiveVec`). -/
theorem isCleanLatticeTriangle_iff_primitive {a b c : Fin 2 → ℤ} :
    IsCleanLatticeTriangle a b c ↔
      intDet2 (b - a) (c - a) ≠ 0 ∧
        ZLattice.IsPrimitiveVec (b - a) ∧
        ZLattice.IsPrimitiveVec (c - b) ∧
        ZLattice.IsPrimitiveVec (a - c) := by
  simp only [isCleanLatticeTriangle_iff_gcd, ZLattice.isPrimitiveVec_iff, Pi.sub_apply]

/-- An `Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))` is **clean** if it is a lattice polygon
and the only lattice points on its boundary `frontier T.closedInterior` are its vertices. -/
def IsCleanTriangle (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) : Prop :=
  T.toPolygon.IsLatticePolygon ∧
    ∀ z : Fin 2 → ℤ, intToEuclidean 2 z ∈ frontier T.closedInterior →
      intToEuclidean 2 z ∈ Set.range T.points

/-- Definitional unfolding of `IsCleanTriangle`. -/
theorem isCleanTriangle_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    IsCleanTriangle T =
      (T.toPolygon.IsLatticePolygon ∧
        ∀ z : Fin 2 → ℤ, intToEuclidean 2 z ∈ frontier T.closedInterior →
          intToEuclidean 2 z ∈ Set.range T.points) := by
  rfl

/-- Characterization of `IsCleanTriangle`. -/
@[grind =]
theorem isCleanTriangle_iff {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} :
    IsCleanTriangle T ↔
      T.toPolygon.IsLatticePolygon ∧
        ∀ z : Fin 2 → ℤ, intToEuclidean 2 z ∈ frontier T.closedInterior →
          intToEuclidean 2 z ∈ Set.range T.points :=
  Iff.rfl

/-- `IsCleanTriangle` for `Polygon.mkLatticeTriangle a b c hdet` agrees with
`IsCleanLatticeTriangle a b c`. -/
@[simp]
theorem isCleanTriangle_mkLatticeTriangle_iff {a b c : Fin 2 → ℤ}
    (hdet : intDet2 (b - a) (c - a) ≠ 0) :
    IsCleanTriangle (mkLatticeTriangle a b c hdet) ↔ IsCleanLatticeTriangle a b c := by
  rw [isCleanTriangle_iff, isCleanLatticeTriangle_iff]
  refine ⟨fun ⟨_, h⟩ ↦ ⟨hdet, fun z hz ↦ ?_⟩,
    fun ⟨_, h⟩ ↦ ⟨mkLatticeTriangle_isLatticePolygon a b c hdet, fun z hz ↦ ?_⟩⟩
  · rw [← mkLatticeTriangle_closedInterior a b c hdet] at hz
    obtain ⟨i, hi⟩ := h z hz
    fin_cases i
    · exact Or.inl (intToEuclidean_injective 2 hi.symm)
    · exact Or.inr (Or.inl (intToEuclidean_injective 2 hi.symm))
    · exact Or.inr (Or.inr (intToEuclidean_injective 2 hi.symm))
  · rw [mkLatticeTriangle_closedInterior a b c hdet] at hz
    rcases h z hz with hza | hzb | hzc
    · rw [hza]; exact ⟨0, mkLatticeTriangle_points_zero a b c hdet⟩
    · rw [hzb]; exact ⟨1, mkLatticeTriangle_points_one a b c hdet⟩
    · rw [hzc]; exact ⟨2, mkLatticeTriangle_points_two a b c hdet⟩

/-- A triple of lattice points `a b c : Fin 2 → ℤ` forms an **empty lattice triangle** if it is
clean and contains no lattice points in its interior. -/
def IsEmptyLatticeTriangle (a b c : Fin 2 → ℤ) : Prop :=
  IsCleanLatticeTriangle a b c ∧ latticePoints (interior (latticeTriangle a b c)) = ∅

/-- Definitional unfolding of `IsEmptyLatticeTriangle`. -/
theorem isEmptyLatticeTriangle_def (a b c : Fin 2 → ℤ) :
    IsEmptyLatticeTriangle a b c =
      (IsCleanLatticeTriangle a b c ∧ latticePoints (interior (latticeTriangle a b c)) = ∅) := by
  rfl

/-- Characterization of `IsEmptyLatticeTriangle`. -/
@[grind =]
theorem isEmptyLatticeTriangle_iff {a b c : Fin 2 → ℤ} :
    IsEmptyLatticeTriangle a b c ↔
      IsCleanLatticeTriangle a b c ∧ latticePoints (interior (latticeTriangle a b c)) = ∅ :=
  Iff.rfl

/-- A lattice triangle `T` is **empty** if it is clean and has no interior lattice points. -/
def IsEmptyTriangle (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) : Prop :=
  IsCleanTriangle T ∧ latticePoints (interior T.closedInterior) = ∅

/-- Definitional unfolding of `IsEmptyTriangle`. -/
theorem isEmptyTriangle_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    IsEmptyTriangle T =
      (IsCleanTriangle T ∧ latticePoints (interior T.closedInterior) = ∅) := by
  rfl

/-- Characterization of `IsEmptyTriangle`. -/
@[grind =]
theorem isEmptyTriangle_iff {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} :
    IsEmptyTriangle T ↔ IsCleanTriangle T ∧ latticePoints (interior T.closedInterior) = ∅ :=
  Iff.rfl

/-- `IsEmptyTriangle` for `Polygon.mkLatticeTriangle a b c hdet` agrees with
`IsEmptyLatticeTriangle a b c`. -/
@[simp]
theorem isEmptyTriangle_mkLatticeTriangle_iff {a b c : Fin 2 → ℤ}
    (hdet : intDet2 (b - a) (c - a) ≠ 0) :
    IsEmptyTriangle (mkLatticeTriangle a b c hdet) ↔ IsEmptyLatticeTriangle a b c := by
  rw [isEmptyTriangle_iff, isEmptyLatticeTriangle_iff, isCleanTriangle_mkLatticeTriangle_iff,
    mkLatticeTriangle_closedInterior]

end CleanAndEmpty

/-! ### Affine Unimodular Maps and Equivalence (`main.tex:61-71`) -/

section UnimodularMaps

private lemma matrix_map_intCast_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℤ) :
    (A * B).map (Int.cast : ℤ → ℝ) = A.map Int.cast * B.map Int.cast := by
  ext i j
  simp [Matrix.mul_apply]

private lemma matrix_map_intCast_one {n : ℕ} :
    (1 : Matrix (Fin n) (Fin n) ℤ).map (Int.cast : ℤ → ℝ) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

private lemma gl_inv_mul_val {n : ℕ} (M : GL (Fin n) ℤ) :
    (↑M⁻¹ : Matrix (Fin n) (Fin n) ℤ) * (M : Matrix (Fin n) (Fin n) ℤ) = 1 := by
  simp

private lemma gl_mul_inv_val {n : ℕ} (M : GL (Fin n) ℤ) :
    (M : Matrix (Fin n) (Fin n) ℤ) * (↑M⁻¹ : Matrix (Fin n) (Fin n) ℤ) = 1 := by
  simp

private noncomputable def glIntToEuclideanLinearEquiv {n : ℕ} (M : GL (Fin n) ℤ) :
    EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun x := WithLp.toLp 2 (((M : Matrix (Fin n) (Fin n) ℤ).map Int.cast) *ᵥ WithLp.ofLp x)
  invFun x :=
    WithLp.toLp 2 (((↑M⁻¹ : Matrix (Fin n) (Fin n) ℤ).map Int.cast) *ᵥ WithLp.ofLp x)
  map_add' x y := by
    ext i
    simp [Matrix.mulVec_add]
  map_smul' c x := by
    ext i
    simp [Matrix.mulVec_smul]
  left_inv x := by
    ext i
    have hvec : (((↑M⁻¹ : Matrix (Fin n) (Fin n) ℤ).map (Int.cast : ℤ → ℝ)) *ᵥ
        (((M : Matrix (Fin n) (Fin n) ℤ).map Int.cast) *ᵥ WithLp.ofLp x)) = WithLp.ofLp x := by
      rw [Matrix.mulVec_mulVec, ← matrix_map_intCast_mul, gl_inv_mul_val M,
        matrix_map_intCast_one, Matrix.one_mulVec]
    exact congr_fun hvec i
  right_inv x := by
    ext i
    have hvec : (((M : Matrix (Fin n) (Fin n) ℤ).map (Int.cast : ℤ → ℝ)) *ᵥ
        (((↑M⁻¹ : Matrix (Fin n) (Fin n) ℤ).map Int.cast) *ᵥ WithLp.ofLp x)) = WithLp.ofLp x := by
      rw [Matrix.mulVec_mulVec, ← matrix_map_intCast_mul, gl_mul_inv_val M,
        matrix_map_intCast_one, Matrix.one_mulVec]
    exact congr_fun hvec i

/-- The affine unimodular automorphism `x ↦ M *ᵥ x + u` on `EuclideanSpace ℝ (Fin n)` determined
by `M ∈ GL_n(ℤ)` and translation `u ∈ ℤ^n`. -/
noncomputable def affineUnimodularMap {n : ℕ} (M : GL (Fin n) ℤ) (u : Fin n → ℤ) :
    EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n) :=
  (glIntToEuclideanLinearEquiv M).toAffineEquiv.trans
    (AffineEquiv.vaddConst ℝ (intToEuclidean n u))

/-- Evaluation of `affineUnimodularMap M u` at `x : EuclideanSpace ℝ (Fin n)`. -/
theorem affineUnimodularMap_apply {n : ℕ} (M : GL (Fin n) ℤ) (u : Fin n → ℤ)
    (x : EuclideanSpace ℝ (Fin n)) :
    affineUnimodularMap M u x =
      WithLp.toLp 2 (((M : Matrix (Fin n) (Fin n) ℤ).map Int.cast) *ᵥ WithLp.ofLp x) +
        intToEuclidean n u := by
  rfl

/-- Evaluation of `affineUnimodularMap M u` on an integer lattice vector `intToEuclidean n z`. -/
@[simp]
theorem affineUnimodularMap_intToEuclidean {n : ℕ} (M : GL (Fin n) ℤ) (u z : Fin n → ℤ) :
    affineUnimodularMap M u (intToEuclidean n z) =
      intToEuclidean n ((M : Matrix (Fin n) (Fin n) ℤ) *ᵥ z + u) := by
  ext i
  simp only [affineUnimodularMap_apply, PiLp.add_apply, intToEuclidean_apply,
    Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.add_apply, Int.cast_add, Int.cast_sum,
    Int.cast_mul]

/-- A real affine map `L : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] EuclideanSpace ℝ (Fin n)` is an
**affine unimodular map** if it is of the form `x ↦ M x + u` with `M : GL (Fin n) ℤ` and
`u : Fin n → ℤ`. -/
def IsAffineUnimodularMap {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ (M : GL (Fin n) ℤ) (u : Fin n → ℤ), L = (affineUnimodularMap M u).toAffineMap

/-- Definitional unfolding of `IsAffineUnimodularMap`. -/
theorem isAffineUnimodularMap_def {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] EuclideanSpace ℝ (Fin n)) :
    IsAffineUnimodularMap L =
      (∃ (M : GL (Fin n) ℤ) (u : Fin n → ℤ), L = (affineUnimodularMap M u).toAffineMap) := by
  rfl

/-- Characterization of `IsAffineUnimodularMap`. -/
@[grind =]
theorem isAffineUnimodularMap_iff {n : ℕ}
    {L : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] EuclideanSpace ℝ (Fin n)} :
    IsAffineUnimodularMap L ↔
      ∃ (M : GL (Fin n) ℤ) (u : Fin n → ℤ), L = (affineUnimodularMap M u).toAffineMap :=
  Iff.rfl

/-- Every `affineUnimodularMap M u` is an affine unimodular map. -/
theorem isAffineUnimodularMap_affineUnimodularMap {n : ℕ} (M : GL (Fin n) ℤ) (u : Fin n → ℤ) :
    IsAffineUnimodularMap (affineUnimodularMap M u).toAffineMap :=
  ⟨M, u, rfl⟩

/-- The identity map is an affine unimodular map. -/
theorem isAffineUnimodularMap_id (n : ℕ) :
    IsAffineUnimodularMap (AffineMap.id ℝ (EuclideanSpace ℝ (Fin n))) := by
  refine ⟨1, 0, ?_⟩
  ext x i
  simp [affineUnimodularMap_apply]

/-- The inverse of `affineUnimodularMap M u` is also an affine unimodular map. -/
theorem affineUnimodularMap_symm {n : ℕ} (M : GL (Fin n) ℤ) (u : Fin n → ℤ) :
    (affineUnimodularMap M u).symm =
      affineUnimodularMap M⁻¹ (-((↑M⁻¹ : Matrix (Fin n) (Fin n) ℤ) *ᵥ u)) := by
  ext x i
  refine congrArg (fun p : EuclideanSpace ℝ (Fin n) ↦ p i) ?_
  apply (affineUnimodularMap M u).injective
  rw [(affineUnimodularMap M u).apply_symm_apply]
  have hvec1 : (((M : Matrix (Fin n) (Fin n) ℤ).map (Int.cast : ℤ → ℝ)) *ᵥ
      (((↑M⁻¹ : Matrix (Fin n) (Fin n) ℤ).map Int.cast) *ᵥ WithLp.ofLp x)) = WithLp.ofLp x := by
    rw [Matrix.mulVec_mulVec, ← matrix_map_intCast_mul, gl_mul_inv_val M,
      matrix_map_intCast_one, Matrix.one_mulVec]
  have hvec2 : (((M : Matrix (Fin n) (Fin n) ℤ).map (Int.cast : ℤ → ℝ)) *ᵥ
      (((↑M⁻¹ : Matrix (Fin n) (Fin n) ℤ).map Int.cast) *ᵥ fun k ↦ (u k : ℝ))) =
      fun k ↦ (u k : ℝ) := by
    rw [Matrix.mulVec_mulVec, ← matrix_map_intCast_mul, gl_mul_inv_val M,
      matrix_map_intCast_one, Matrix.one_mulVec]
  have hsub : WithLp.ofLp (affineUnimodularMap M⁻¹ (-((↑M⁻¹ : Matrix (Fin n) (Fin n) ℤ) *ᵥ u)) x) =
      (((↑M⁻¹ : Matrix (Fin n) (Fin n) ℤ).map (Int.cast : ℤ → ℝ)) *ᵥ WithLp.ofLp x) +
        -(((↑M⁻¹ : Matrix (Fin n) (Fin n) ℤ).map Int.cast) *ᵥ fun k ↦ (u k : ℝ)) := by
    ext k
    simp [affineUnimodularMap_apply, Matrix.mulVec, dotProduct]
  have htot : ((M : Matrix (Fin n) (Fin n) ℤ).map (Int.cast : ℤ → ℝ)) *ᵥ
      WithLp.ofLp (affineUnimodularMap M⁻¹ (-((↑M⁻¹ : Matrix (Fin n) (Fin n) ℤ) *ᵥ u)) x) +
      WithLp.ofLp (intToEuclidean n u) = WithLp.ofLp x := by
    rw [hsub, Matrix.mulVec_add, Matrix.mulVec_neg, hvec1, hvec2]
    ext k
    simp
  ext j
  simpa [affineUnimodularMap_apply] using (congr_fun htot j).symm

/-- The composition of two affine unimodular maps is an affine unimodular map. -/
theorem isAffineUnimodularMap_comp {n : ℕ}
    {L₁ L₂ : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] EuclideanSpace ℝ (Fin n)}
    (h₁ : IsAffineUnimodularMap L₁) (h₂ : IsAffineUnimodularMap L₂) :
    IsAffineUnimodularMap (L₂.comp L₁) := by
  rcases h₁ with ⟨M₁, u₁, rfl⟩
  rcases h₂ with ⟨M₂, u₂, rfl⟩
  refine ⟨M₂ * M₁, (M₂ : Matrix (Fin n) (Fin n) ℤ) *ᵥ u₁ + u₂, ?_⟩
  ext x i
  have h1 : (((M₂ : Matrix (Fin n) (Fin n) ℤ).map (Int.cast : ℤ → ℝ)) *ᵥ
      (((M₁ : Matrix (Fin n) (Fin n) ℤ).map Int.cast) *ᵥ WithLp.ofLp x +
        fun j ↦ (u₁ j : ℝ))) =
      (((M₂ * M₁ : GL (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ).map (Int.cast : ℤ → ℝ)) *ᵥ
        WithLp.ofLp x +
        ((M₂ : Matrix (Fin n) (Fin n) ℤ).map Int.cast) *ᵥ fun j ↦ (u₁ j : ℝ) := by
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, ← matrix_map_intCast_mul]
    rfl
  have hu : (((M₂ : Matrix (Fin n) (Fin n) ℤ).map (Int.cast : ℤ → ℝ)) *ᵥ
      fun j ↦ (u₁ j : ℝ)) i = (((M₂ : Matrix (Fin n) (Fin n) ℤ) *ᵥ u₁) i : ℝ) := by
    simp [Matrix.mulVec, dotProduct]
  have h1i := congr_fun h1 i
  simp only [AffineMap.comp_apply, AffineEquiv.coe_toAffineMap, affineUnimodularMap_apply,
    PiLp.add_apply, intToEuclidean_apply, Pi.add_apply, Int.cast_add]
  change ((M₂ : Matrix (Fin n) (Fin n) ℤ).map (Int.cast : ℤ → ℝ) *ᵥ
      (((M₁ : Matrix (Fin n) (Fin n) ℤ).map Int.cast) *ᵥ WithLp.ofLp x +
        fun j ↦ (u₁ j : ℝ))) i + (u₂ i : ℝ) = _
  rw [h1i, Pi.add_apply, hu]
  ring

/-- Every `Polygon.intAffineEquivToEuclidean f` is an affine unimodular map on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem isAffineUnimodularMap_intAffineEquivToEuclidean (f : (Fin 2 → ℤ) ≃ᵃ[ℤ] (Fin 2 → ℤ)) :
    IsAffineUnimodularMap (intAffineEquivToEuclidean f).toAffineMap := by
  let M : GL (Fin 2) ℤ :=
    Matrix.GeneralLinearGroup.toLin.symm (LinearMap.GeneralLinearGroup.ofLinearEquiv f.linear)
  refine ⟨M, f 0, ?_⟩
  ext x i
  have hcol : ∀ j : Fin 2, (M : Matrix (Fin 2) (Fin 2) ℤ) i j = f.linear (Pi.single j 1) i := by
    intro j
    have hM : (Matrix.GeneralLinearGroup.toLin M : (Fin 2 → ℤ) →ₗ[ℤ] (Fin 2 → ℤ))
        (Pi.single j 1) i = f.linear (Pi.single j 1) i := by
      have hM' := Matrix.GeneralLinearGroup.toLin.apply_symm_apply
        (LinearMap.GeneralLinearGroup.ofLinearEquiv f.linear)
      exact congr_fun (LinearMap.congr_fun (congrArg Units.val hM') (Pi.single j 1)) i
    simpa [Matrix.toLin'_apply', Matrix.mulVec_single] using hM
  change intAffineEquivToEuclidean f x i = affineUnimodularMap M (f 0) x i
  rw [intAffineEquivToEuclidean_def, affineUnimodularMap_apply]
  simp only [PiLp.add_apply, intToEuclidean_apply, Matrix.mulVec, dotProduct, Matrix.map_apply]
  rw [add_right_cancel_iff]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hcol j]

/-- In dimension `2`, an affine map is unimodular if and only if it equals
`Polygon.intAffineEquivToEuclidean f` for some `f : (Fin 2 → ℤ) ≃ᵃ[ℤ] (Fin 2 → ℤ)`. -/
theorem isAffineUnimodularMap_iff_exists_intAffineEquiv
    (L : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    IsAffineUnimodularMap L ↔
      ∃ f : (Fin 2 → ℤ) ≃ᵃ[ℤ] (Fin 2 → ℤ), L = (intAffineEquivToEuclidean f).toAffineMap := by
  refine ⟨fun ⟨M, u, hL⟩ ↦ ?_,
    fun ⟨f, hL⟩ ↦ hL ▸ isAffineUnimodularMap_intAffineEquivToEuclidean f⟩
  let e : (Fin 2 → ℤ) ≃ₗ[ℤ] (Fin 2 → ℤ) := (Matrix.GeneralLinearGroup.toLin M).toLinearEquiv
  let f : (Fin 2 → ℤ) ≃ᵃ[ℤ] (Fin 2 → ℤ) := e.toAffineEquiv.trans (AffineEquiv.vaddConst ℤ u)
  refine ⟨f, ?_⟩
  rw [hL]
  ext x i
  change affineUnimodularMap M u x i = intAffineEquivToEuclidean f x i
  rw [intAffineEquivToEuclidean_def, affineUnimodularMap_apply]
  have hf0 : f 0 = u := by simp [f]
  have hcol : ∀ j : Fin 2, f.linear (Pi.single j 1) i = (M : Matrix (Fin 2) (Fin 2) ℤ) i j := by
    intro j
    have hfl : f.linear = e := rfl
    rw [hfl]
    simp [e, Matrix.mulVec_single]
  simp only [PiLp.add_apply, intToEuclidean_apply, Matrix.mulVec, dotProduct, Matrix.map_apply, hf0]
  rw [add_right_cancel_iff]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hcol j]

/-- Two lattice polygons `P₁` and `P₂` in `ℝ²` are **unimodularly equivalent** if there is an
affine unimodular map `L` carrying `P₁.enclosedRegion` onto `P₂.enclosedRegion`. -/
def UnimodularEquivPolygon {m₁ m₂ : ℕ}
    (P₁ : Polygon (EuclideanSpace ℝ (Fin 2)) m₁)
    (P₂ : Polygon (EuclideanSpace ℝ (Fin 2)) m₂) : Prop :=
  P₁.IsLatticePolygon ∧ P₂.IsLatticePolygon ∧
    ∃ L : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2),
      IsAffineUnimodularMap L ∧ L '' P₁.enclosedRegion = P₂.enclosedRegion

/-- Definitional unfolding of `UnimodularEquivPolygon`. -/
theorem unimodularEquivPolygon_def {m₁ m₂ : ℕ}
    (P₁ : Polygon (EuclideanSpace ℝ (Fin 2)) m₁)
    (P₂ : Polygon (EuclideanSpace ℝ (Fin 2)) m₂) :
    UnimodularEquivPolygon P₁ P₂ =
      (P₁.IsLatticePolygon ∧ P₂.IsLatticePolygon ∧
        ∃ L : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2),
          IsAffineUnimodularMap L ∧ L '' P₁.enclosedRegion = P₂.enclosedRegion) := by
  rfl

/-- Characterization of `UnimodularEquivPolygon`. -/
@[grind =]
theorem unimodularEquivPolygon_iff {m₁ m₂ : ℕ}
    {P₁ : Polygon (EuclideanSpace ℝ (Fin 2)) m₁}
    {P₂ : Polygon (EuclideanSpace ℝ (Fin 2)) m₂} :
    UnimodularEquivPolygon P₁ P₂ ↔
      P₁.IsLatticePolygon ∧ P₂.IsLatticePolygon ∧
        ∃ L : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2),
          IsAffineUnimodularMap L ∧ L '' P₁.enclosedRegion = P₂.enclosedRegion :=
  Iff.rfl

/-- Unimodular equivalence of lattice polygons is reflexive. -/
theorem UnimodularEquivPolygon.refl {m : ℕ} {P : Polygon (EuclideanSpace ℝ (Fin 2)) m}
    (hP : P.IsLatticePolygon) : UnimodularEquivPolygon P P :=
  ⟨hP, hP, AffineMap.id ℝ _, isAffineUnimodularMap_id 2, Set.image_id _⟩

/-- Unimodular equivalence of lattice polygons is symmetric. -/
theorem UnimodularEquivPolygon.symm {m₁ m₂ : ℕ}
    {P₁ : Polygon (EuclideanSpace ℝ (Fin 2)) m₁}
    {P₂ : Polygon (EuclideanSpace ℝ (Fin 2)) m₂}
    (h : UnimodularEquivPolygon P₁ P₂) : UnimodularEquivPolygon P₂ P₁ := by
  rcases h with ⟨h₁, h₂, L, ⟨M, u, rfl⟩, himg⟩
  refine ⟨h₂, h₁, (affineUnimodularMap M u).symm.toAffineMap, ?_, ?_⟩
  · rw [affineUnimodularMap_symm]
    exact isAffineUnimodularMap_affineUnimodularMap _ _
  · rw [← himg, Set.image_image]
    simp_rw [AffineEquiv.coe_toAffineMap, (affineUnimodularMap M u).symm_apply_apply]
    exact Set.image_id _

/-- Unimodular equivalence of lattice polygons is transitive. -/
theorem UnimodularEquivPolygon.trans {m₁ m₂ m₃ : ℕ}
    {P₁ : Polygon (EuclideanSpace ℝ (Fin 2)) m₁}
    {P₂ : Polygon (EuclideanSpace ℝ (Fin 2)) m₂}
    {P₃ : Polygon (EuclideanSpace ℝ (Fin 2)) m₃}
    (h₁₂ : UnimodularEquivPolygon P₁ P₂) (h₂₃ : UnimodularEquivPolygon P₂ P₃) :
    UnimodularEquivPolygon P₁ P₃ := by
  rcases h₁₂ with ⟨hp₁, _, L₁, hL₁, himg₁⟩
  rcases h₂₃ with ⟨_, hp₃, L₂, hL₂, himg₂⟩
  exact ⟨hp₁, hp₃, L₂.comp L₁, isAffineUnimodularMap_comp hL₁ hL₂,
    by rw [AffineMap.coe_comp, Set.image_comp, himg₁, himg₂]⟩

/-- Two lattice triangles `T₁` and `T₂` in `ℝ²` are **unimodularly equivalent** if there is an
affine unimodular map `L` mapping `T₁.closedInterior` onto `T₂.closedInterior`. -/
def UnimodularEquivTriangle (T₁ T₂ : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) : Prop :=
  T₁.toPolygon.IsLatticePolygon ∧ T₂.toPolygon.IsLatticePolygon ∧
    ∃ L : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2),
      IsAffineUnimodularMap L ∧ L '' T₁.closedInterior = T₂.closedInterior

/-- Definitional unfolding of `UnimodularEquivTriangle`. -/
theorem unimodularEquivTriangle_def
    (T₁ T₂ : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    UnimodularEquivTriangle T₁ T₂ =
      (T₁.toPolygon.IsLatticePolygon ∧ T₂.toPolygon.IsLatticePolygon ∧
        ∃ L : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2),
          IsAffineUnimodularMap L ∧ L '' T₁.closedInterior = T₂.closedInterior) := by
  rfl

/-- Characterization of `UnimodularEquivTriangle`. -/
@[grind =]
theorem unimodularEquivTriangle_iff
    {T₁ T₂ : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} :
    UnimodularEquivTriangle T₁ T₂ ↔
      T₁.toPolygon.IsLatticePolygon ∧ T₂.toPolygon.IsLatticePolygon ∧
        ∃ L : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2),
          IsAffineUnimodularMap L ∧ L '' T₁.closedInterior = T₂.closedInterior :=
  Iff.rfl

private lemma triangle_enclosedRegion_eq_closedInterior
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    T.toPolygon.enclosedRegion = T.closedInterior := by
  rcases (T.signedArea_toPolygon_ne_zero stdPlaneOrientation).lt_or_gt with hneg | hpos
  · have hind : AffineIndependent ℝ ![T.points 0, T.points 2, T.points 1] := by
      rw [← stdPlaneOrientation.areaForm_ne_zero_iff_affineIndependent,
        stdPlaneOrientation.areaForm_swap, neg_ne_zero]
      rw [Polygon.signedArea_three] at hneg
      exact right_ne_zero_of_mul hneg.ne
    let T' : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
      ⟨![T.points 0, T.points 2, T.points 1], hind⟩
    have hEq : T'.toPolygon = T.toPolygon.reverse := by
      apply Polygon.ext; intro i; rw [Polygon.reverse_apply]; fin_cases i <;> rfl
    have hconv' : T'.toPolygon.IsStrictlyPosConvex stdPlaneOrientation :=
      (T'.toPolygon_isStrictlyPosConvex_iff stdPlaneOrientation).mpr
        (by rw [hEq, Polygon.signedArea_reverse]; linarith)
    rw [← T.toPolygon_hull_eq_closedInterior, ← Polygon.hull_reverse, ← hEq,
      ← hconv'.enclosedRegion_eq_hull, hEq, Polygon.enclosedRegion_reverse]
  · have hconv : T.toPolygon.IsStrictlyPosConvex stdPlaneOrientation :=
      (T.toPolygon_isStrictlyPosConvex_iff stdPlaneOrientation).mpr hpos
    rw [hconv.enclosedRegion_eq_hull, T.toPolygon_hull_eq_closedInterior]

/-- `UnimodularEquivTriangle` agrees with `UnimodularEquivPolygon` on `toPolygon`. -/
theorem unimodularEquivTriangle_iff_polygon
    {T₁ T₂ : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} :
    UnimodularEquivTriangle T₁ T₂ ↔ UnimodularEquivPolygon T₁.toPolygon T₂.toPolygon := by
  simp only [unimodularEquivTriangle_iff, unimodularEquivPolygon_iff,
    triangle_enclosedRegion_eq_closedInterior]

/-- Two lattice triangles are unimodularly equivalent if and only if an integer affine equivalence
`f : (Fin 2 → ℤ) ≃ᵃ[ℤ] (Fin 2 → ℤ)` sends `T₁.closedInterior` onto `T₂.closedInterior`. -/
theorem unimodularEquivTriangle_iff_exists_intAffineEquiv
    {T₁ T₂ : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} :
    UnimodularEquivTriangle T₁ T₂ ↔
      T₁.toPolygon.IsLatticePolygon ∧ T₂.toPolygon.IsLatticePolygon ∧
        ∃ f : (Fin 2 → ℤ) ≃ᵃ[ℤ] (Fin 2 → ℤ),
          intAffineEquivToEuclidean f '' T₁.closedInterior = T₂.closedInterior := by
  simp only [unimodularEquivTriangle_iff, isAffineUnimodularMap_iff_exists_intAffineEquiv]
  constructor
  · rintro ⟨h₁, h₂, L, ⟨f, rfl⟩, himg⟩
    exact ⟨h₁, h₂, f, himg⟩
  · rintro ⟨h₁, h₂, f, himg⟩
    exact ⟨h₁, h₂, (intAffineEquivToEuclidean f).toAffineMap, ⟨f, rfl⟩, himg⟩

/-- Unimodular equivalence of lattice triangles is reflexive. -/
theorem UnimodularEquivTriangle.refl {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hT : T.toPolygon.IsLatticePolygon) : UnimodularEquivTriangle T T :=
  unimodularEquivTriangle_iff_polygon.mpr (UnimodularEquivPolygon.refl hT)

/-- Unimodular equivalence of lattice triangles is symmetric. -/
theorem UnimodularEquivTriangle.symm {T₁ T₂ : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (h : UnimodularEquivTriangle T₁ T₂) : UnimodularEquivTriangle T₂ T₁ :=
  unimodularEquivTriangle_iff_polygon.mpr
    (UnimodularEquivPolygon.symm (unimodularEquivTriangle_iff_polygon.mp h))

/-- Unimodular equivalence of lattice triangles is transitive. -/
theorem UnimodularEquivTriangle.trans {T₁ T₂ T₃ : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (h₁₂ : UnimodularEquivTriangle T₁ T₂) (h₂₃ : UnimodularEquivTriangle T₂ T₃) :
    UnimodularEquivTriangle T₁ T₃ :=
  unimodularEquivTriangle_iff_polygon.mpr
    (UnimodularEquivPolygon.trans
      (unimodularEquivTriangle_iff_polygon.mp h₁₂)
      (unimodularEquivTriangle_iff_polygon.mp h₂₃))

end UnimodularMaps

/-! ### Pick's Theorem, Area Facts, and Burnside's Lemma (`main.tex:75-90`) -/

section PickAndBurnside

/-- **Pick's theorem** (`main.tex:75-82`): for any nonempty simple lattice polygon `C`,
`area(C) = I + B / 2 - 1`. -/
theorem pick_theorem {n : ℕ} [NeZero n] (C : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (hS : C.IsSimple ℝ) (hlat : C.IsLatticePolygon) :
    volume.real C.enclosedRegion =
      ((latticePoints C.openEnclosedRegion).ncard : ℝ) +
        ((latticePoints (C.boundary ℝ)).ncard : ℝ) / 2 - 1 :=
  hS.pick_theorem_enclosedRegion hlat

/-- For `T = mkLatticeTriangle a b c hdet`, the Euclidean area equals `|det(b - a, c - a)| / 2`. -/
theorem triangle_area_eq_half_natAbs_intDet2 {a b c : Fin 2 → ℤ}
    (hdet : intDet2 (b - a) (c - a) ≠ 0) :
    volume.real (mkLatticeTriangle a b c hdet).closedInterior =
      ((intDet2 (b - a) (c - a)).natAbs : ℝ) / 2 := by
  let T := mkLatticeTriangle a b c hdet
  rw [← T.convexHull_eq_closedInterior, T.measureReal_convexHull_eq_abs_signedArea,
    Polygon.signedArea_three]
  simp only [T, Affine.Triangle.toPolygon_vertices, mkLatticeTriangle_points_zero,
    mkLatticeTriangle_points_one, mkLatticeTriangle_points_two, vsub_eq_sub,
    ← map_sub (intToEuclidean 2), ← intDet2_cast_eq_stdPlaneOrientation_areaForm]
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹), ← Int.cast_abs,
    ← Int.natCast_natAbs, Int.cast_natCast]
  ring

/-- Helper: area of a lattice triangle in `ℝ²` via interior and boundary lattice points. -/
theorem latticeTriangle_area_pick {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hT : T.toPolygon.IsLatticePolygon) :
    volume.real T.closedInterior =
      ((latticePoints (interior T.closedInterior)).ncard : ℝ) +
        ((latticePoints (frontier T.closedInterior)).ncard : ℝ) / 2 - 1 := by
  obtain ⟨a, b, c, hdet, rfl⟩ := exists_vertices_of_isLatticePolygon T hT
  rw [triangle_area_eq_half_natAbs_intDet2 hdet, mkLatticeTriangle_closedInterior]
  have hpick := congrArg (Int.cast (R := ℝ)) (pick_latticeTriangle_interior a b c hdet)
  push_cast at hpick
  have habs : ((intDet2 (b - a) (c - a)).natAbs : ℝ) = |(intDet2 (b - a) (c - a) : ℝ)| := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  linarith

/-- Unimodularly equivalent lattice triangles have the same area. -/
theorem UnimodularEquivTriangle.area_eq {T₁ T₂ : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (h : UnimodularEquivTriangle T₁ T₂) :
    volume.real T₁.closedInterior = volume.real T₂.closedInterior := by
  obtain ⟨hlat₁, hlat₂, f, himg⟩ := unimodularEquivTriangle_iff_exists_intAffineEquiv.mp h
  obtain ⟨a₁, b₁, c₁, hdet₁, rfl⟩ := exists_vertices_of_isLatticePolygon T₁ hlat₁
  obtain ⟨a₂, b₂, c₂, hdet₂, rfl⟩ := exists_vertices_of_isLatticePolygon T₂ hlat₂
  rw [latticeTriangle_area_pick hlat₁, latticeTriangle_area_pick hlat₂,
    mkLatticeTriangle_closedInterior, mkLatticeTriangle_closedInterior]
  rw [mkLatticeTriangle_closedInterior, mkLatticeTriangle_closedInterior] at himg
  have hf_int : intAffineEquivToEuclidean f '' interior (latticeTriangle a₁ b₁ c₁) =
      interior (latticeTriangle a₂ b₂ c₂) := by
    rw [(intAffineEquivToEuclidean_isHomeomorph f).image_interior, himg]
  have hf_fr : intAffineEquivToEuclidean f '' frontier (latticeTriangle a₁ b₁ c₁) =
      frontier (latticeTriangle a₂ b₂ c₂) := by
    rw [(intAffineEquivToEuclidean_isHomeomorph f).image_frontier, himg]
  have hint_card : (latticePoints (interior (latticeTriangle a₂ b₂ c₂))).ncard =
      (latticePoints (interior (latticeTriangle a₁ b₁ c₁))).ncard := by
    rw [← hf_int, latticePoints_image_intAffineEquivToEuclidean,
      Set.ncard_image_of_injective _ f.injective]
  have hfr_card : (latticePoints (frontier (latticeTriangle a₂ b₂ c₂))).ncard =
      (latticePoints (frontier (latticeTriangle a₁ b₁ c₁))).ncard := by
    rw [← hf_fr, latticePoints_image_intAffineEquivToEuclidean,
      Set.ncard_image_of_injective _ f.injective]
  rw [hint_card, hfr_card]

/-- Unimodular equivalence preserves `IsCleanTriangle`. -/
theorem UnimodularEquivTriangle.isClean_iff
    {T₁ T₂ : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} (h : UnimodularEquivTriangle T₁ T₂) :
    IsCleanTriangle T₁ ↔ IsCleanTriangle T₂ := by
  obtain ⟨hlat₁, hlat₂, f, himg⟩ := unimodularEquivTriangle_iff_exists_intAffineEquiv.mp h
  obtain ⟨a₁, b₁, c₁, hdet₁, rfl⟩ := exists_vertices_of_isLatticePolygon T₁ hlat₁
  obtain ⟨a₂, b₂, c₂, hdet₂, rfl⟩ := exists_vertices_of_isLatticePolygon T₂ hlat₂
  simp only [isCleanTriangle_mkLatticeTriangle_iff, isCleanLatticeTriangle_iff_ncard_frontier]
  rw [mkLatticeTriangle_closedInterior, mkLatticeTriangle_closedInterior] at himg
  have hf_fr : intAffineEquivToEuclidean f '' frontier (latticeTriangle a₁ b₁ c₁) =
      frontier (latticeTriangle a₂ b₂ c₂) := by
    rw [(intAffineEquivToEuclidean_isHomeomorph f).image_frontier, himg]
  have hfr_card : (latticePoints (frontier (latticeTriangle a₂ b₂ c₂))).ncard =
      (latticePoints (frontier (latticeTriangle a₁ b₁ c₁))).ncard := by
    rw [← hf_fr, latticePoints_image_intAffineEquivToEuclidean,
      Set.ncard_image_of_injective _ f.injective]
  rw [hfr_card]
  exact ⟨fun ⟨_, hc⟩ ↦ ⟨hdet₂, hc⟩, fun ⟨_, hc⟩ ↦ ⟨hdet₁, hc⟩⟩

/-- Unimodular equivalence preserves `IsEmptyTriangle`. -/
theorem UnimodularEquivTriangle.isEmpty_iff
    {T₁ T₂ : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} (h : UnimodularEquivTriangle T₁ T₂) :
    IsEmptyTriangle T₁ ↔ IsEmptyTriangle T₂ := by
  obtain ⟨hlat₁, hlat₂, f, himg⟩ := unimodularEquivTriangle_iff_exists_intAffineEquiv.mp h
  have hf_int : intAffineEquivToEuclidean f '' interior T₁.closedInterior =
      interior T₂.closedInterior := by
    rw [(intAffineEquivToEuclidean_isHomeomorph f).image_interior, himg]
  have heq : latticePoints (interior T₂.closedInterior) =
      f '' latticePoints (interior T₁.closedInterior) := by
    rw [← hf_int, latticePoints_image_intAffineEquivToEuclidean]
  simp only [isEmptyTriangle_iff, h.isClean_iff, heq, Set.image_eq_empty]

/-- A lattice triangle in `ℝ²` is empty if and only if its area equals `1 / 2`
(`main.tex:59, 84`). -/
theorem empty_iff_area_eq_half {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hT : T.toPolygon.IsLatticePolygon) :
    IsEmptyTriangle T ↔ volume.real T.closedInterior = 1 / 2 := by
  obtain ⟨a, b, c, hdet, rfl⟩ := exists_vertices_of_isLatticePolygon T hT
  rw [isEmptyTriangle_mkLatticeTriangle_iff, isEmptyLatticeTriangle_iff,
    isCleanLatticeTriangle_iff_ncard_frontier, triangle_area_eq_half_natAbs_intDet2 hdet]
  have hpick := pick_latticeTriangle_interior_nat a b c hdet
  have h3 := three_le_ncard_latticePoints_frontier_latticeTriangle hdet
  have hcomp := isCompact_latticeTriangle a b c
  have hfin : (latticePoints (interior (latticeTriangle a b c))).Finite :=
    finite_latticePoints_of_isBounded (hcomp.isBounded.subset interior_subset)
  constructor
  · rintro ⟨⟨_, hB⟩, hI⟩
    have hI0 : (latticePoints (interior (latticeTriangle a b c))).ncard = 0 := by
      rw [hI, Set.ncard_empty]
    have hdet1 : (intDet2 (b - a) (c - a)).natAbs = 1 := by omega
    rw [hdet1]; norm_num
  · intro harea
    have hdet1 : (intDet2 (b - a) (c - a)).natAbs = 1 := by
      have : ((intDet2 (b - a) (c - a)).natAbs : ℝ) = 1 := by linarith
      exact_mod_cast this
    have hI0 : (latticePoints (interior (latticeTriangle a b c))).ncard = 0 := by omega
    have hB3 : (latticePoints (frontier (latticeTriangle a b c))).ncard = 3 := by omega
    exact ⟨⟨hdet, hB3⟩, (Set.ncard_eq_zero hfin).mp hI0⟩

/-- Every clean lattice triangle in `ℝ²` has area `n / 2` with `n` odd (`main.tex:84`). -/
theorem clean_area_half_odd {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hclean : IsCleanTriangle T) :
    ∃ n : ℕ, Odd n ∧ volume.real T.closedInterior = (n : ℝ) / 2 := by
  obtain ⟨a, b, c, hdet, rfl⟩ := exists_vertices_of_isLatticePolygon T hclean.1
  rw [isCleanTriangle_mkLatticeTriangle_iff, isCleanLatticeTriangle_iff_ncard_frontier] at hclean
  have hpick := pick_latticeTriangle_interior_nat a b c hdet
  rw [hclean.2] at hpick
  refine ⟨(intDet2 (b - a) (c - a)).natAbs,
    ⟨(latticePoints (interior (latticeTriangle a b c))).ncard, by omega⟩,
    triangle_area_eq_half_natAbs_intDet2 hdet⟩

/-- **Burnside's lemma** (`main.tex:86-90`), multiplicative natural-number form: the sum of
fixed-point counts over `g : G` equals the number of orbits times `#G`. -/
theorem burnside_lemma_nat {G X : Type*} [Group G] [Fintype G] [Finite X] [MulAction G X] :
    (∑ g : G, Nat.card (MulAction.fixedBy X g)) =
      Nat.card (MulAction.orbitRel.Quotient G X) * Fintype.card G := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  have h := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G X
  simpa only [Nat.card_eq_fintype_card] using h

/-- **Burnside's lemma** (`main.tex:86-90`): for a finite group `G` acting on a finite set `X`,
the number of distinct orbits equals `(#G)⁻¹ ∑_{g ∈ G} #Fix(g)`. -/
theorem burnside_lemma {G X : Type*} [Group G] [Fintype G] [Finite X] [MulAction G X] :
    (Nat.card (MulAction.orbitRel.Quotient G X) : ℚ) =
      (1 / (Fintype.card G : ℚ)) * ∑ g : G, (Nat.card (MulAction.fixedBy X g) : ℚ) := by
  have hG : (Fintype.card G : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h := congrArg (Nat.cast (R := ℚ)) (burnside_lemma_nat (G := G) (X := X))
  push_cast at h
  rw [h, one_div]
  field_simp [hG]

end PickAndBurnside

/-! ### `IP(n)`, `imph(n)`, Canonical Triangles `T_m`, and `𝒯(n)` (`main.tex:260-265, 302, 318-319`)
-/

section ImphAndCleanCount

/-- `IP(n) = { x ∈ ℕ : 1 ≤ x ≤ n, gcd(x - 1, n) = 1 ∧ gcd(x, n) = 1 }` (`main.tex:262`). -/
def ipFinset (n : ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).filter fun x ↦ Nat.Coprime (x - 1) n ∧ Nat.Coprime x n

/-- Definitional unfolding of `ipFinset`. -/
theorem ipFinset_def (n : ℕ) :
    ipFinset n = (Finset.Icc 1 n).filter fun x ↦ Nat.Coprime (x - 1) n ∧ Nat.Coprime x n := by
  rfl

/-- Membership characterization for `ipFinset n`. -/
@[simp, grind =]
theorem mem_ipFinset {n x : ℕ} :
    x ∈ ipFinset n ↔ 1 ≤ x ∧ x ≤ n ∧ Nat.Coprime (x - 1) n ∧ Nat.Coprime x n := by
  simp [ipFinset, Finset.mem_filter, Finset.mem_Icc, and_assoc]

@[simp]
theorem ipFinset_zero : ipFinset 0 = ∅ := by
  ext x
  simp only [mem_ipFinset, Finset.notMem_empty, iff_false]
  omega

@[simp]
theorem ipFinset_one : ipFinset 1 = {1} := by
  ext x
  simp only [mem_ipFinset, Finset.mem_singleton]
  exact ⟨fun ⟨hx1, hxn, _⟩ ↦ by omega, fun h ↦ by rw [h]; simp⟩

/-- The imitation phi function `imph(n) = #IP(n)` (`main.tex:263-264`). -/
def imph (n : ℕ) : ℕ :=
  (ipFinset n).card

/-- Definitional unfolding of `imph`. -/
theorem imph_def (n : ℕ) : imph n = (ipFinset n).card := by
  rfl

@[simp]
theorem imph_zero : imph 0 = 0 := by
  simp [imph]

@[simp]
theorem imph_one : imph 1 = 1 := by
  simp [imph]

/-- `imph` bundled as an `ArithmeticFunction ℕ`. -/
def imphFn : ArithmeticFunction ℕ :=
  ⟨imph, imph_zero⟩

/-- Evaluation of `imphFn` at `n`. -/
@[simp]
theorem imphFn_apply (n : ℕ) : imphFn n = imph n := by
  rfl

/-- Nondegeneracy determinant for the canonical triangle `(0, 0), (1, 0), (m, h)` when `0 < h`. -/
theorem intDet2_canonTriangle (m : ℤ) (h : ℕ) (hh : 0 < h) :
    intDet2 ((![1, 0] : Fin 2 → ℤ) - ![0, 0]) (![m, (h : ℤ)] - ![0, 0]) ≠ 0 := by
  rw [intDet2_def]
  simp only [Pi.sub_apply, sub_zero, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, one_mul]
  exact_mod_cast hh.ne'

/-- The canonical lattice triangle `T_m` with vertices `(0, 0)`, `(1, 0)`, `(m, h)` for `0 < h`
(`main.tex:252-253, 302`). -/
noncomputable def canonTriangle (m : ℤ) (h : ℕ) (hh : 0 < h) :
    Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
  mkLatticeTriangle ![0, 0] ![1, 0] ![m, (h : ℤ)] (intDet2_canonTriangle m h hh)

/-- Definitional unfolding of `canonTriangle`. -/
theorem canonTriangle_def (m : ℤ) (h : ℕ) (hh : 0 < h) :
    canonTriangle m h hh =
      mkLatticeTriangle ![0, 0] ![1, 0] ![m, (h : ℤ)] (intDet2_canonTriangle m h hh) := by
  rfl

@[simp]
theorem canonTriangle_points_zero (m : ℤ) (h : ℕ) (hh : 0 < h) :
    (canonTriangle m h hh).points 0 = intToEuclidean 2 ![0, 0] := by
  rfl

@[simp]
theorem canonTriangle_points_one (m : ℤ) (h : ℕ) (hh : 0 < h) :
    (canonTriangle m h hh).points 1 = intToEuclidean 2 ![1, 0] := by
  rfl

@[simp]
theorem canonTriangle_points_two (m : ℤ) (h : ℕ) (hh : 0 < h) :
    (canonTriangle m h hh).points 2 = intToEuclidean 2 ![m, (h : ℤ)] := by
  rfl

/-- Every `canonTriangle m h hh` is a lattice polygon. -/
theorem canonTriangle_isLatticePolygon (m : ℤ) (h : ℕ) (hh : 0 < h) :
    (canonTriangle m h hh).toPolygon.IsLatticePolygon :=
  mkLatticeTriangle_isLatticePolygon _ _ _ _

/-- The closed interior of `canonTriangle m h hh`. -/
@[simp]
theorem canonTriangle_closedInterior (m : ℤ) (h : ℕ) (hh : 0 < h) :
    (canonTriangle m h hh).closedInterior = latticeTriangle ![0, 0] ![1, 0] ![m, (h : ℤ)] :=
  mkLatticeTriangle_closedInterior _ _ _ _

/-- The Euclidean area of `canonTriangle m h hh` is `h / 2`. -/
theorem canonTriangle_area (m : ℤ) (h : ℕ) (hh : 0 < h) :
    volume.real (canonTriangle m h hh).closedInterior = (h : ℝ) / 2 := by
  rw [canonTriangle_def, triangle_area_eq_half_natAbs_intDet2]
  have hdet : intDet2 ((![1, 0] : Fin 2 → ℤ) - ![0, 0]) (![m, (h : ℤ)] - ![0, 0]) = h := by
    rw [intDet2_def]; simp
  rw [hdet, Int.natAbs_natCast]

/-- `canonTriangle (m : ℤ) n hn` is clean if and only if `gcd(m - 1, n) = 1` and
`gcd(m, n) = 1`. -/
theorem isCleanTriangle_canonTriangle_iff {m n : ℕ} (hn : 0 < n) :
    IsCleanTriangle (canonTriangle (m : ℤ) n hn) ↔
      Int.gcd ((m : ℤ) - 1) (n : ℤ) = 1 ∧ Int.gcd (m : ℤ) (n : ℤ) = 1 := by
  rw [canonTriangle_def, isCleanTriangle_mkLatticeTriangle_iff, isCleanLatticeTriangle_iff_gcd]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero, zero_sub,
    Int.gcd_neg, Int.gcd_one_left]
  constructor
  · rintro ⟨_, _, h2, h3⟩
    exact ⟨h2, by simpa using h3⟩
  · rintro ⟨h2, h3⟩
    exact ⟨intDet2_canonTriangle _ _ hn, by decide, h2, by simpa using h3⟩

/-- When `1 ≤ m ≤ n`, `canonTriangle (m : ℤ) n hn` is clean if and only if `m ∈ ipFinset n`. -/
theorem isCleanTriangle_canonTriangle_iff_mem_ipFinset {m n : ℕ} (hn : 0 < n)
    (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    IsCleanTriangle (canonTriangle (m : ℤ) n hn) ↔ m ∈ ipFinset n := by
  rw [isCleanTriangle_canonTriangle_iff hn, mem_ipFinset]
  have hcast1 : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
  have hcop1 : Nat.Coprime (m - 1) n ↔ Int.gcd ((m : ℤ) - 1) (n : ℤ) = 1 := by
    rw [Nat.coprime_iff_gcd_eq_one, ← Int.gcd_natCast_natCast, hcast1]
  have hcop2 : Nat.Coprime m n ↔ Int.gcd (m : ℤ) (n : ℤ) = 1 := by
    rw [Nat.coprime_iff_gcd_eq_one, ← Int.gcd_natCast_natCast]
  simp only [hm1, hmn, hcop1, hcop2, true_and]

/-- The subtype of clean lattice triangles of Euclidean area `n / 2`. -/
abbrev CleanTriangleOfArea (n : ℕ) : Type :=
  { T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) //
    IsCleanTriangle T ∧ volume.real T.closedInterior = (n : ℝ) / 2 }

/-- Unimodular equivalence as a `Setoid` on `CleanTriangleOfArea n`. -/
def cleanTriangleSetoid (n : ℕ) : Setoid (CleanTriangleOfArea n) where
  r T₁ T₂ := UnimodularEquivTriangle T₁.1 T₂.1
  iseqv :=
    ⟨fun T ↦ UnimodularEquivTriangle.refl T.2.1.1,
     fun h ↦ h.symm,
     fun h₁₂ h₂₃ ↦ h₁₂.trans h₂₃⟩

/-- Relation characterization for `cleanTriangleSetoid`. -/
@[simp]
theorem cleanTriangleSetoid_r_iff {n : ℕ} (T₁ T₂ : CleanTriangleOfArea n) :
    (cleanTriangleSetoid n).r T₁ T₂ ↔ UnimodularEquivTriangle T₁.1 T₂.1 :=
  Iff.rfl

/-- Quotient equality criterion for `cleanTriangleSetoid`. -/
theorem cleanTriangleSetoid_mk_eq_iff {n : ℕ} {T₁ T₂ : CleanTriangleOfArea n} :
    Quotient.mk (cleanTriangleSetoid n) T₁ = Quotient.mk (cleanTriangleSetoid n) T₂ ↔
      UnimodularEquivTriangle T₁.1 T₂.1 :=
  ⟨fun h ↦ Quotient.exact h, fun h ↦ Quotient.sound h⟩

/-- The number `𝒯(n)` of unimodularly inequivalent clean lattice triangles of area `n / 2`
(`main.tex:318-319`). -/
noncomputable def cleanTriangleCount (n : ℕ) : ℕ :=
  Nat.card (Quotient (cleanTriangleSetoid n))

/-- Definitional unfolding of `cleanTriangleCount`. -/
theorem cleanTriangleCount_def (n : ℕ) :
    cleanTriangleCount n = Nat.card (Quotient (cleanTriangleSetoid n)) := by
  rfl

end ImphAndCleanCount

end Papers.arxiv_2012_11081
