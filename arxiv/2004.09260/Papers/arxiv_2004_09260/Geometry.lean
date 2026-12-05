module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Gournay, "Balancing non-rectangular
   tables", arXiv:2004.09260 (v3), https://arxiv.org/abs/2004.09260. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Geometry.Euclidean.Sphere.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Topology.Instances.AddCircle.Defs

import PaperLib.Geometry.Euclidean.RationalDistance.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Cyclic Table Geometry and Concrete Examples (`arXiv:2004.09260v3`)

This module formalizes the planar and three-dimensional Euclidean geometry of cyclic four-legged
tables, diagonal intersections, rational rotation assumptions, and concrete examples from Sections
1, 2.1–2.2, and 3.1 of Antoine Gournay, *Balancing non-rectangular tables* (`arXiv:2004.09260v3`,
`wobbly28.tex`).

## Main declarations

* `Papers.arxiv_2004_09260.TableLeg`: the four table legs `A`, `B`, `C`, `D` in cyclic order.
* `Papers.arxiv_2004_09260.CyclicTable`: a four-legged table whose feet lie on a common
  circumcircle in `ℝ²` with circumcenter `center`, positive radius `radius`, and initial angles
  `initAngle` normalized by `initAngle .A = 0`.
* `Papers.arxiv_2004_09260.CyclicTable.footPos` and
  `Papers.arxiv_2004_09260.CyclicTable.concyclic_footPos`: foot positions under rotation `θ` and
  concyclicity in `ℝ²` and under horizontal lift `lift3D` to `ℝ³`.
* `Papers.arxiv_2004_09260.DiagonalIntersection` and
  `Papers.arxiv_2004_09260.DiagonalIntersection.coplanar_lifted_feet_iff`: interior convex
  combination weights `τ, μ ∈ (0, 1)` of the diagonal intersection and the equivalence between
  3D coplanarity of lifted feet and the convex height identity.
* `Papers.arxiv_2004_09260.HasEqualDiagonals`,
  `Papers.arxiv_2004_09260.HasRationalDiagonalRotation`,
  `Papers.arxiv_2004_09260.HasRationalDiagonalEndRotation`, and
  `Papers.arxiv_2004_09260.finite_angle_orbit_of_rational_assumptions`: equal-diagonal and
  rational-rotation assumptions (Equation 3.1, Assumptions 3.2 and 3.3, Remark 3.1) and finiteness
  of the generated angle semigroup orbit.
* `Papers.arxiv_2004_09260.hexagonSymmetricTrapezoid` and
  `Papers.arxiv_2004_09260.planarRectangleTable`: concrete geometric examples of the hexagonal
  table (symmetric trapezoid with three equal sides) and a general planar rectangle.

## Source correspondence

* Section 2.1 (`wobbly28.tex`, lines 253–269): `TableLeg`, `CyclicTable`, `unitCirclePoint`,
  `CyclicTable.footPos`, `CyclicTable.footPos_translation`, `CyclicTable.concyclic_footPos`.
* Section 2.2 (`wobbly28.tex`, lines 270–309): `DiagonalIntersection`,
  `DiagonalIntersection.intersection_vector_eq`, `DiagonalIntersection.coplanar_lifted_feet_iff`.
* Section 3.1 (`wobbly28.tex`, lines 390–418): `HasEqualDiagonals` (Equation 3.1),
  `HasRationalDiagonalRotation` (Assumption 3.2), `HasRationalDiagonalEndRotation`
  (Assumption 3.3), and `finite_angle_orbit_of_rational_assumptions` (Remark 3.1).
* Sections 1.2 and 3.1 (`wobbly28.tex`, lines 182–188, 417): `hexagonSymmetricTrapezoid`,
  `planarRectangleTable`, and `not_isOfFinAddOrder_planarRectangleTable_two_one`.
-/

public section

namespace Papers.arxiv_2004_09260

/-! ### Four-Leg Table and Circumcircle Geometry -/

/-- The four legs `A`, `B`, `C`, `D` of a cyclic quadrilateral table in cyclic order. -/
inductive TableLeg : Type
  | A : TableLeg
  | B : TableLeg
  | C : TableLeg
  | D : TableLeg
  deriving DecidableEq, Repr

/-- Finiteness of the four table legs. -/
instance instFintypeTableLeg : Fintype TableLeg where
  elems := {.A, .B, .C, .D}
  complete x := by cases x <;> simp

/-- A rigid four-legged table whose feet lie on a common circumcircle in the horizontal plane,
with circumcenter `center`, positive circumradius `radius`, and initial angles `initAngle`
measured relative to `initAngle .A = 0`. -/
@[ext]
structure CyclicTable : Type where
  /-- Circumcenter `Z` of the circle containing the four feet. -/
  center : EuclideanSpace ℝ (Fin 2)
  /-- Circumradius `R > 0` of the circle containing the four feet. -/
  radius : ℝ
  /-- Positivity of the circumradius. -/
  radius_pos : 0 < radius
  /-- Initial angle `θ_E` of leg `E` in the reference position (`θ = 0`). -/
  initAngle : TableLeg → AddCircle (2 * Real.pi)
  /-- Normalization `θ_A = 0` in the reference position. -/
  initAngle_A : initAngle .A = 0

/-- The unit circle point in `ℝ²` corresponding to an angle `θ ∈ ℝ / 2πℤ`. -/
noncomputable def unitCirclePoint (θ : AddCircle (2 * Real.pi)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(AddCircle.toCircle θ : ℂ).re, (AddCircle.toCircle θ : ℂ).im]

/-- Unfolding lemma for `unitCirclePoint`. -/
theorem unitCirclePoint_def (θ : AddCircle (2 * Real.pi)) :
    unitCirclePoint θ =
      WithLp.toLp 2 ![(AddCircle.toCircle θ : ℂ).re, (AddCircle.toCircle θ : ℂ).im] := by
  rw [unitCirclePoint]

@[simp]
theorem unitCirclePoint_apply_zero (θ : AddCircle (2 * Real.pi)) :
    unitCirclePoint θ 0 = (AddCircle.toCircle θ : ℂ).re := by
  rw [unitCirclePoint_def]; rfl

@[simp]
theorem unitCirclePoint_apply_one (θ : AddCircle (2 * Real.pi)) :
    unitCirclePoint θ 1 = (AddCircle.toCircle θ : ℂ).im := by
  rw [unitCirclePoint_def]; rfl

/-- Evaluation of `unitCirclePoint` at a real angle `t : ℝ`. -/
theorem unitCirclePoint_coe (t : ℝ) :
    unitCirclePoint (t : AddCircle (2 * Real.pi)) =
      WithLp.toLp 2 ![Real.cos t, Real.sin t] := by
  ext i
  fin_cases i
  · simp [unitCirclePoint_def, AddCircle.toCircle_apply_mk, Circle.coe_exp,
      Complex.exp_ofReal_mul_I_re]
  · simp [unitCirclePoint_def, AddCircle.toCircle_apply_mk, Circle.coe_exp,
      Complex.exp_ofReal_mul_I_im]

/-- Every point on the unit circle has Euclidean norm `1`. -/
theorem norm_unitCirclePoint (θ : AddCircle (2 * Real.pi)) : ‖unitCirclePoint θ‖ = 1 := by
  induction θ using QuotientAddGroup.induction_on with
  | H t =>
    rw [unitCirclePoint_coe, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two, Real.cos_sq_add_sin_sq]

/-- Injectivity of `unitCirclePoint` on `ℝ / 2πℤ`. -/
theorem injective_unitCirclePoint : Function.Injective unitCirclePoint := by
  intro θ₁ θ₂ h
  have hre : (AddCircle.toCircle θ₁ : ℂ).re = (AddCircle.toCircle θ₂ : ℂ).re :=
    congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h
  have him : (AddCircle.toCircle θ₁ : ℂ).im = (AddCircle.toCircle θ₂ : ℂ).im :=
    congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) h
  exact AddCircle.injective_toCircle (by positivity) (Subtype.ext (Complex.ext hre him))

/-- Horizontal position in `ℝ²` of foot `E` after rotating the table `T` by angle `θ`. -/
noncomputable def CyclicTable.footPos (T : CyclicTable) (E : TableLeg)
    (θ : AddCircle (2 * Real.pi)) : EuclideanSpace ℝ (Fin 2) :=
  T.center + T.radius • unitCirclePoint (θ + T.initAngle E)

/-- Unfolding lemma for `CyclicTable.footPos`. -/
theorem CyclicTable.footPos_def (T : CyclicTable) (E : TableLeg)
    (θ : AddCircle (2 * Real.pi)) :
    T.footPos E θ = T.center + T.radius • unitCirclePoint (θ + T.initAngle E) := by
  rw [CyclicTable.footPos]

/-- Rotation of any leg `E` reduces to rotating leg `A` by `θ + T.initAngle E`. -/
theorem CyclicTable.footPos_translation (T : CyclicTable) (E : TableLeg)
    (θ : AddCircle (2 * Real.pi)) :
    T.footPos E θ = T.footPos .A (θ + T.initAngle E) := by
  simp [CyclicTable.footPos_def, T.initAngle_A]

/-- Every foot stays at distance `T.radius` from the circumcenter `T.center` at every angle. -/
theorem CyclicTable.dist_footPos_center (T : CyclicTable) (E : TableLeg)
    (θ : AddCircle (2 * Real.pi)) :
    dist (T.footPos E θ) T.center = T.radius := by
  rw [CyclicTable.footPos_def, dist_eq_norm, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg T.radius_pos.le, norm_unitCirclePoint, mul_one]

/-- When `T.initAngle` is injective, the four feet are pairwise distinct at every rotation `θ`. -/
theorem CyclicTable.footPos_injective (T : CyclicTable) (hinj : Function.Injective T.initAngle)
    (θ : AddCircle (2 * Real.pi)) :
    Function.Injective (fun E ↦ T.footPos E θ) := by
  intro E₁ E₂ h
  simp only [CyclicTable.footPos_def] at h
  have h1 := smul_right_injective _ T.radius_pos.ne' (add_left_cancel h)
  exact hinj (add_left_cancel (injective_unitCirclePoint h1))

/-- The four feet of a cyclic table are cospherical in `ℝ²` at every rotation angle `θ`. -/
theorem CyclicTable.cospherical_footPos (T : CyclicTable) (θ : AddCircle (2 * Real.pi)) :
    EuclideanGeometry.Cospherical
      ({T.footPos .A θ, T.footPos .B θ, T.footPos .C θ, T.footPos .D θ} :
        Set (EuclideanSpace ℝ (Fin 2))) := by
  refine ⟨T.center, T.radius, ?_⟩
  rintro p (rfl | rfl | rfl | rfl) <;> exact T.dist_footPos_center _ θ

/-- The four feet of a cyclic table are concyclic in `ℝ²` at every rotation angle `θ`. -/
theorem CyclicTable.concyclic_footPos (T : CyclicTable) (θ : AddCircle (2 * Real.pi)) :
    EuclideanGeometry.Concyclic
      ({T.footPos .A θ, T.footPos .B θ, T.footPos .C θ, T.footPos .D θ} :
        Set (EuclideanSpace ℝ (Fin 2))) :=
  ⟨T.cospherical_footPos θ, coplanar_of_finrank_eq_two _ (by simp)⟩

/-- Lift a planar point `(x, y) ∈ ℝ²` to `(x, y, z) ∈ ℝ³` at vertical height `z`. -/
noncomputable def lift3D (p : EuclideanSpace ℝ (Fin 2)) (z : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![p 0, p 1, z]

/-- Unfolding lemma for `lift3D`. -/
theorem lift3D_def (p : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    lift3D p z = WithLp.toLp 2 ![p 0, p 1, z] := by
  rw [lift3D]

@[simp]
theorem lift3D_apply_zero (p : EuclideanSpace ℝ (Fin 2)) (z : ℝ) : lift3D p z 0 = p 0 := by
  rw [lift3D_def]; rfl

@[simp]
theorem lift3D_apply_one (p : EuclideanSpace ℝ (Fin 2)) (z : ℝ) : lift3D p z 1 = p 1 := by
  rw [lift3D_def]; rfl

@[simp]
theorem lift3D_apply_two (p : EuclideanSpace ℝ (Fin 2)) (z : ℝ) : lift3D p z 2 = z := by
  rw [lift3D_def]; rfl

/-- Horizontal lifting to a common height preserves Euclidean distances. -/
theorem dist_lift3D_same_height (p q : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    dist (lift3D p z) (lift3D q z) = dist p q := by
  rw [dist_eq_norm, dist_eq_norm, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_three, Fin.sum_univ_two]

private theorem coplanar_of_linearFunctional_eq_const
    {s : Set (EuclideanSpace ℝ (Fin 3))}
    (φ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ) (hφ : φ ≠ 0) (c : ℝ)
    (hs : ∀ p ∈ s, φ p = c) :
    Coplanar ℝ s := by
  have hne : LinearMap.ker φ ≠ ⊤ := by
    intro htop
    apply hφ
    ext v
    have hv : v ∈ LinearMap.ker φ := by rw [htop]; trivial
    simpa using hv
  have hfin : Module.finrank ℝ (LinearMap.ker φ) ≤ 2 := by
    have h1 := Submodule.finrank_lt hne
    have h2 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
    omega
  have hle : vectorSpan ℝ s ≤ LinearMap.ker φ := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨p, hp, q, hq, rfl⟩
    simp [hs p hp, hs q hq]
  rw [coplanar_iff_finrank_le_two]
  exact (Submodule.finrank_mono hle).trans hfin

/-- The four feet lifted to any constant height `z` in `ℝ³` are cospherical. -/
theorem CyclicTable.cospherical_lift3D_footPos (T : CyclicTable)
    (θ : AddCircle (2 * Real.pi)) (z : ℝ) :
    EuclideanGeometry.Cospherical
      ({lift3D (T.footPos .A θ) z, lift3D (T.footPos .B θ) z,
        lift3D (T.footPos .C θ) z, lift3D (T.footPos .D θ) z} :
        Set (EuclideanSpace ℝ (Fin 3))) := by
  refine ⟨lift3D T.center z, T.radius, ?_⟩
  rintro p (rfl | rfl | rfl | rfl) <;>
    rw [dist_lift3D_same_height] <;> exact T.dist_footPos_center _ θ

/-- The four feet lifted to any constant height `z` in `ℝ³` are concyclic. -/
theorem CyclicTable.concyclic_lift3D_footPos (T : CyclicTable)
    (θ : AddCircle (2 * Real.pi)) (z : ℝ) :
    EuclideanGeometry.Concyclic
      ({lift3D (T.footPos .A θ) z, lift3D (T.footPos .B θ) z,
        lift3D (T.footPos .C θ) z, lift3D (T.footPos .D θ) z} :
        Set (EuclideanSpace ℝ (Fin 3))) := by
  refine ⟨T.cospherical_lift3D_footPos θ z, ?_⟩
  let φ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ v 2
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  refine coplanar_of_linearFunctional_eq_const φ ?_ z ?_
  · intro h0
    have h1 : (1 : ℝ) = 0 :=
      DFunLike.congr_fun h0 (WithLp.toLp 2 ![0, 0, 1] : EuclideanSpace ℝ (Fin 3))
    norm_num at h1
  · rintro p (rfl | rfl | rfl | rfl)
    · exact lift3D_apply_two (T.footPos .A θ) z
    · exact lift3D_apply_two (T.footPos .B θ) z
    · exact lift3D_apply_two (T.footPos .C θ) z
    · exact lift3D_apply_two (T.footPos .D θ) z

/-! ### Diagonal Intersection and 3D Coplanarity -/

/-- Interior convex-combination parameters `(τ, μ)` of the intersection point `X` of the two
diagonals `AC` and `BD` of a cyclic table `T` (`§2.2`). -/
structure DiagonalIntersection (T : CyclicTable) : Type where
  /-- Convex weight `τ ∈ (0, 1)` along diagonal `AC`. -/
  τ : ℝ
  /-- Strict interior condition `0 < τ < 1`. -/
  hτ : τ ∈ Set.Ioo (0 : ℝ) 1
  /-- Convex weight `μ ∈ (0, 1)` along diagonal `BD`. -/
  μ : ℝ
  /-- Strict interior condition `0 < μ < 1`. -/
  hμ : μ ∈ Set.Ioo (0 : ℝ) 1
  /-- Equality of the two diagonal convex combinations at `θ = 0`. -/
  intersection_eq :
    τ • T.footPos .A 0 + (1 - τ) • T.footPos .C 0 =
      μ • T.footPos .B 0 + (1 - μ) • T.footPos .D 0

/-- Relative to any planar origin `O`, the diagonal intersection `X` satisfies both convex
vector identities `X - O = τ (A - O) + (1 - τ) (C - O) = μ (B - O) + (1 - μ) (D - O)`. -/
theorem DiagonalIntersection.intersection_vector_eq {T : CyclicTable}
    (d : DiagonalIntersection T) (O : EuclideanSpace ℝ (Fin 2)) :
    (d.τ • T.footPos .A 0 + (1 - d.τ) • T.footPos .C 0) - O =
      d.τ • (T.footPos .A 0 - O) + (1 - d.τ) • (T.footPos .C 0 - O) ∧
    (d.τ • T.footPos .A 0 + (1 - d.τ) • T.footPos .C 0) - O =
      d.μ • (T.footPos .B 0 - O) + (1 - d.μ) • (T.footPos .D 0 - O) := by
  refine ⟨?_, ?_⟩
  · module
  · rw [d.intersection_eq]; module

private noncomputable def rotate2D (θ : AddCircle (2 * Real.pi)) :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun v :=
    let c := (AddCircle.toCircle θ : ℂ)
    WithLp.toLp 2 ![c.re * v 0 - c.im * v 1, c.im * v 0 + c.re * v 1]
  map_add' u v := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r v := by ext i; fin_cases i <;> simp <;> ring

private theorem rotate2D_unitCirclePoint (θ α : AddCircle (2 * Real.pi)) :
    rotate2D θ (unitCirclePoint α) = unitCirclePoint (θ + α) := by
  ext i; fin_cases i <;> simp [rotate2D, unitCirclePoint_def, AddCircle.toCircle_add]; ring

private theorem norm_rotate2D (θ : AddCircle (2 * Real.pi)) (v : EuclideanSpace ℝ (Fin 2)) :
    ‖rotate2D θ v‖ = ‖v‖ := by
  induction θ using QuotientAddGroup.induction_on with
  | H t =>
    have hre : (AddCircle.toCircle (t : AddCircle (2 * Real.pi)) : ℂ).re = Real.cos t := by
      simp [AddCircle.toCircle_apply_mk, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
    have him : (AddCircle.toCircle (t : AddCircle (2 * Real.pi)) : ℂ).im = Real.sin t := by
      simp [AddCircle.toCircle_apply_mk, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    simp only [rotate2D, LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_two, hre, him,
      WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    have hcs := Real.cos_sq_add_sin_sq t
    calc
      (Real.cos t * v 0 - Real.sin t * v 1) ^ 2 + (Real.sin t * v 0 + Real.cos t * v 1) ^ 2
        = (Real.cos t ^ 2 + Real.sin t ^ 2) * (v 0 ^ 2 + v 1 ^ 2) := by ring
      _ = v 0 ^ 2 + v 1 ^ 2 := by rw [hcs, one_mul]

/-- The diagonal intersection convex-combination identity persists at every rotation angle `θ`. -/
theorem DiagonalIntersection.intersection_rotated_eq {T : CyclicTable}
    (d : DiagonalIntersection T) (θ : AddCircle (2 * Real.pi)) :
    d.τ • T.footPos .A θ + (1 - d.τ) • T.footPos .C θ =
      d.μ • T.footPos .B θ + (1 - d.μ) • T.footPos .D θ := by
  have hfoot : ∀ E : TableLeg,
      T.footPos E θ = T.center + rotate2D θ (T.footPos E 0 - T.center) := by
    intro E
    simp [CyclicTable.footPos_def, map_smul, rotate2D_unitCirclePoint]
  have hvec := d.intersection_vector_eq T.center
  have hrot := congrArg (rotate2D θ) (hvec.1.symm.trans hvec.2)
  simp only [map_add, map_smul] at hrot
  rw [hfoot .A, hfoot .C, hfoot .B, hfoot .D, smul_add, smul_add, smul_add, smul_add,
    add_add_add_comm, ← add_smul, add_sub_cancel, one_smul,
    add_add_add_comm, ← add_smul, add_sub_cancel, one_smul, hrot]

private theorem CyclicTable.not_collinear_ABC (T : CyclicTable)
    (hinj : Function.Injective T.initAngle) :
    ¬ Collinear ℝ
      ({T.footPos .A 0, T.footPos .B 0, T.footPos .C 0} : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro hcol
  have finj := T.footPos_injective hinj 0
  let S : Finset (EuclideanSpace ℝ (Fin 2)) :=
    {T.footPos .A 0, T.footPos .B 0, T.footPos .C 0}
  have hScard : S.card = 3 := by
    have hAB : T.footPos .A 0 ≠ T.footPos .B 0 := finj.ne (by decide)
    have hAC : T.footPos .A 0 ≠ T.footPos .C 0 := finj.ne (by decide)
    have hBC : T.footPos .B 0 ≠ T.footPos .C 0 := finj.ne (by decide)
    simp [S, hAB, hAC, hBC]
  have hcosph : EuclideanGeometry.Cospherical (S : Set (EuclideanSpace ℝ (Fin 2))) := by
    refine (T.cospherical_footPos 0).subset ?_
    intro x hx
    simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> simp
  have hle := PaperLib.EuclideanGeometry.card_le_two_of_collinear_of_cospherical
    (by simpa [S] using hcol) hcosph
  omega

private theorem linearIndependent_vsub_of_not_collinear
    {A B C : EuclideanSpace ℝ (Fin 2)}
    (hncol : ¬ Collinear ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2)))) :
    LinearIndependent ℝ ![A -ᵥ B, C -ᵥ B] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, vsub_eq_sub] at hg
  have hg0 : g 0 = 0 := by
    by_contra h0
    have hA : A = (-(g 0)⁻¹ * g 1) • (C -ᵥ B) +ᵥ B := by
      have h1 : A - B = (-(g 0)⁻¹ * g 1) • (C - B) := by
        calc
          A - B = (g 0)⁻¹ • (g 0 • (A - B)) := by rw [inv_smul_smul₀ h0]
          _ = (g 0)⁻¹ • (-(g 1 • (C - B))) := by rw [eq_neg_of_add_eq_zero_left hg]
          _ = (-(g 0)⁻¹ * g 1) • (C - B) := by rw [smul_neg, ← neg_smul, smul_smul]
      simpa [vsub_eq_sub, vadd_eq_add] using congrArg (· + B) h1
    apply hncol
    rw [hA]
    exact collinear_insert_of_mem_affineSpan_pair
      (smul_vsub_vadd_mem_affineSpan_pair (-(g 0)⁻¹ * g 1) B C)
  have hg1 : g 1 = 0 := by
    by_contra h1
    have hC : C = (-(g 1)⁻¹ * g 0) • (A -ᵥ B) +ᵥ B := by
      have h2 : C - B = (-(g 1)⁻¹ * g 0) • (A - B) := by
        calc
          C - B = (g 1)⁻¹ • (g 1 • (C - B)) := by rw [inv_smul_smul₀ h1]
          _ = (g 1)⁻¹ • (-(g 0 • (A - B))) := by rw [eq_neg_of_add_eq_zero_right hg]
          _ = (-(g 1)⁻¹ * g 0) • (A - B) := by rw [smul_neg, ← neg_smul, smul_smul]
      simpa [vsub_eq_sub, vadd_eq_add] using congrArg (· + B) h2
    have hset : ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2))) = {C, B, A} := by
      ext x; simp [or_comm, or_left_comm]
    apply hncol
    rw [hset, hC]
    exact collinear_insert_of_mem_affineSpan_pair
      (smul_vsub_vadd_mem_affineSpan_pair (-(g 1)⁻¹ * g 0) B A)
  intro i; fin_cases i <;> assumption

private theorem coplanar_lifted_quad_iff
    {A B C D : EuclideanSpace ℝ (Fin 2)} {τ μ : ℝ} (h1μ : 1 - μ ≠ 0)
    (hX : τ • A + (1 - τ) • C = μ • B + (1 - μ) • D)
    (hncol : ¬ Collinear ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2))))
    (zA zB zC zD : ℝ) :
    Coplanar ℝ
      ({lift3D A zA, lift3D B zB, lift3D C zC, lift3D D zD} :
        Set (EuclideanSpace ℝ (Fin 3))) ↔
      τ * zA + (1 - τ) * zC = μ * zB + (1 - μ) * zD := by
  constructor
  · intro hcop
    have hli2 := linearIndependent_vsub_of_not_collinear hncol
    let proj : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      { toFun := fun v ↦ WithLp.toLp 2 ![v 0, v 1]
        map_add' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
        map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> rfl }
    let v₁ : EuclideanSpace ℝ (Fin 3) := lift3D A zA -ᵥ lift3D B zB
    let v₂ : EuclideanSpace ℝ (Fin 3) := lift3D C zC -ᵥ lift3D B zB
    have hpAB : proj v₁ = A -ᵥ B := by ext i; fin_cases i <;> rfl
    have hpCB : proj v₂ = C -ᵥ B := by ext i; fin_cases i <;> rfl
    have hli3 : LinearIndependent ℝ (fun i : Fin 2 ↦ if i = 0 then v₁ else v₂) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      simp only [Fin.sum_univ_two, ↓reduceIte, Fin.one_eq_zero_iff, Nat.succ_ne_self] at hg
      have hpg := congrArg proj hg
      rw [map_add, map_smul, map_smul, map_zero, hpAB, hpCB] at hpg
      exact Fintype.linearIndependent_iff.mp hli2 g (by simpa [Fin.sum_univ_two] using hpg)
    let W := Submodule.span ℝ ({v₁, v₂} : Set (EuclideanSpace ℝ (Fin 3)))
    have hWle : W ≤ vectorSpan ℝ ({lift3D A zA, lift3D B zB, lift3D C zC, lift3D D zD} :
        Set (EuclideanSpace ℝ (Fin 3))) := by
      rw [Submodule.span_le]
      rintro v (rfl | rfl) <;> exact vsub_mem_vectorSpan ℝ (by simp) (by simp)
    have hWfin : Module.finrank ℝ W = 2 := by
      have hrange : Set.range (fun i : Fin 2 ↦ if i = 0 then v₁ else v₂) = {v₁, v₂} := by
        ext x
        simp only [Set.mem_range, Fin.exists_fin_two, Set.mem_insert_iff,
          Set.mem_singleton_iff, eq_comm]
        norm_num
      have hcongr := congrArg
        (fun S : Set (EuclideanSpace ℝ (Fin 3)) ↦ Module.finrank ℝ (Submodule.span ℝ S)) hrange
      dsimp only [W]
      rw [← hcongr, finrank_span_eq_card hli3, Fintype.card_fin]
    have hVfin := coplanar_iff_finrank_le_two.mp hcop
    have hVge := Submodule.finrank_mono hWle
    have hWeq := Submodule.eq_of_le_of_finrank_eq hWle (by omega)
    have hDB : lift3D D zD -ᵥ lift3D B zB ∈ W := by
      rw [hWeq]; exact vsub_mem_vectorSpan ℝ (by simp) (by simp)
    rw [Submodule.mem_span_pair] at hDB
    rcases hDB with ⟨α, β, hαβ⟩
    have hproj := congrArg proj hαβ
    have hpDB : proj (lift3D D zD -ᵥ lift3D B zB) = D -ᵥ B := by ext i; fin_cases i <;> rfl
    rw [map_add, map_smul, map_smul, hpDB, hpAB, hpCB] at hproj
    have h2 : D -ᵥ B = ((1 - μ)⁻¹ * τ) • (A -ᵥ B) + ((1 - μ)⁻¹ * (1 - τ)) • (C -ᵥ B) := by
      have hmul : (1 - μ) • (D -ᵥ B) = τ • (A -ᵥ B) + (1 - τ) • (C -ᵥ B) := by
        simp only [vsub_eq_sub]; module_nf; rw [hX]; module
      calc
        D -ᵥ B = (1 - μ)⁻¹ • ((1 - μ) • (D -ᵥ B)) := by rw [inv_smul_smul₀ h1μ]
        _ = ((1 - μ)⁻¹ * τ) • (A -ᵥ B) + ((1 - μ)⁻¹ * (1 - τ)) • (C -ᵥ B) := by
          rw [hmul, smul_add, smul_smul, smul_smul]
    have hcomb : (α - (1 - μ)⁻¹ * τ) • (A -ᵥ B) + (β - (1 - μ)⁻¹ * (1 - τ)) • (C -ᵥ B) = 0 := by
      rw [sub_smul, sub_smul, ← add_sub_add_comm, hproj, h2, sub_self]
    have hzero := Fintype.linearIndependent_iff.mp hli2
      ![α - (1 - μ)⁻¹ * τ, β - (1 - μ)⁻¹ * (1 - τ)] (by simpa [Fin.sum_univ_two] using hcomb)
    have hα : α = (1 - μ)⁻¹ * τ := sub_eq_zero.mp (hzero 0)
    have hβ : β = (1 - μ)⁻¹ * (1 - τ) := sub_eq_zero.mp (hzero 1)
    have hz := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hαβ
    simp only [v₁, v₂, vsub_eq_sub, PiLp.sub_apply, lift3D_apply_two, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, hα, hβ] at hz
    have hmulz := congrArg (fun t : ℝ ↦ (1 - μ) * t) hz
    field_simp [h1μ] at hmulz
    linarith
  · intro hz
    have hX' : τ • lift3D A zA + (1 - τ) • lift3D C zC =
        μ • lift3D B zB + (1 - μ) • lift3D D zD := by
      ext i; fin_cases i
      · exact congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) hX
      · exact congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) hX
      · simpa using hz
    let S3 : Set (EuclideanSpace ℝ (Fin 3)) := {lift3D A zA, lift3D B zB, lift3D C zC}
    have hDB : lift3D D zD -ᵥ lift3D B zB ∈ vectorSpan ℝ S3 := by
      have heq : lift3D D zD -ᵥ lift3D B zB =
          ((1 - μ)⁻¹ * τ) • (lift3D A zA -ᵥ lift3D B zB) +
            ((1 - μ)⁻¹ * (1 - τ)) • (lift3D C zC -ᵥ lift3D B zB) := by
        have h1 : (1 - μ) • (lift3D D zD -ᵥ lift3D B zB) =
            τ • (lift3D A zA -ᵥ lift3D B zB) + (1 - τ) • (lift3D C zC -ᵥ lift3D B zB) := by
          ext i
          have hi := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v i) hX'
          simp only [vsub_eq_sub, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
            smul_eq_mul] at hi ⊢
          linarith
        calc
          lift3D D zD -ᵥ lift3D B zB = (1 - μ)⁻¹ • ((1 - μ) • (lift3D D zD -ᵥ lift3D B zB)) := by
            rw [inv_smul_smul₀ h1μ]
          _ = ((1 - μ)⁻¹ * τ) • (lift3D A zA -ᵥ lift3D B zB) +
                ((1 - μ)⁻¹ * (1 - τ)) • (lift3D C zC -ᵥ lift3D B zB) := by
            rw [h1, smul_add, smul_smul, smul_smul]
      rw [heq]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (vsub_mem_vectorSpan ℝ (by simp [S3]) (by simp [S3])))
        (Submodule.smul_mem _ _ (vsub_mem_vectorSpan ℝ (by simp [S3]) (by simp [S3])))
    have hDmem : lift3D D zD ∈ affineSpan ℝ S3 := by
      rw [← vsub_vadd (lift3D D zD) (lift3D B zB)]
      exact AffineSubspace.vadd_mem_of_mem_direction
        ((direction_affineSpan ℝ S3).symm ▸ hDB) (subset_affineSpan ℝ S3 (by simp [S3]))
    have hset : ({lift3D A zA, lift3D B zB, lift3D C zC, lift3D D zD} :
        Set (EuclideanSpace ℝ (Fin 3))) = insert (lift3D D zD) S3 := by
      ext x; simp [S3, or_comm, or_left_comm]
    rw [hset, coplanar_insert_iff_of_mem_affineSpan hDmem]
    exact coplanar_triple ℝ (lift3D A zA) (lift3D B zB) (lift3D C zC)

/-- Lifted feet `{lift3D A z_A, lift3D B z_B, lift3D C z_C, lift3D D z_D}` are coplanar in `ℝ³`
if and only if their heights satisfy `τ * z_A + (1 - τ) * z_C = μ * z_B + (1 - μ) * z_D`. -/
theorem DiagonalIntersection.coplanar_lifted_feet_iff {T : CyclicTable}
    (d : DiagonalIntersection T) (hinj : Function.Injective T.initAngle)
    (zA zB zC zD : ℝ) :
    Coplanar ℝ
      ({lift3D (T.footPos .A 0) zA, lift3D (T.footPos .B 0) zB,
        lift3D (T.footPos .C 0) zC, lift3D (T.footPos .D 0) zD} :
        Set (EuclideanSpace ℝ (Fin 3))) ↔
      d.τ * zA + (1 - d.τ) * zC = d.μ * zB + (1 - d.μ) * zD :=
  coplanar_lifted_quad_iff (sub_ne_zero.mpr d.hμ.2.ne') d.intersection_eq
    (T.not_collinear_ABC hinj) zA zB zC zD

/-! ### Diagonal Length and Rational Rotation Assumptions -/

/-- Assumption `ass-len` (`§3.1`): the two diagonals `AC` and `BD` of the cyclic table have equal
Euclidean length. -/
def HasEqualDiagonals (T : CyclicTable) : Prop :=
  dist (T.footPos .A 0) (T.footPos .C 0) = dist (T.footPos .B 0) (T.footPos .D 0)

/-- Unfolding lemma for `HasEqualDiagonals`. -/
theorem hasEqualDiagonals_def (T : CyclicTable) :
    HasEqualDiagonals T =
      (dist (T.footPos .A 0) (T.footPos .C 0) = dist (T.footPos .B 0) (T.footPos .D 0)) := by
  rw [HasEqualDiagonals]

/-- Equal diagonals persist at every rotation angle `θ`. -/
theorem HasEqualDiagonals.dist_eq_at {T : CyclicTable} (h : HasEqualDiagonals T)
    (θ : AddCircle (2 * Real.pi)) :
    dist (T.footPos .A θ) (T.footPos .C θ) = dist (T.footPos .B θ) (T.footPos .D θ) := by
  have hdist : ∀ E₁ E₂ : TableLeg,
      dist (T.footPos E₁ θ) (T.footPos E₂ θ) = dist (T.footPos E₁ 0) (T.footPos E₂ 0) := by
    intro E₁ E₂
    have heq : T.footPos E₁ θ - T.footPos E₂ θ =
        rotate2D θ (T.footPos E₁ 0 - T.footPos E₂ 0) := by
      simp [CyclicTable.footPos_def, map_sub, map_smul, rotate2D_unitCirclePoint]
    rw [dist_eq_norm, dist_eq_norm, heq, norm_rotate2D]
  rw [hdist .A .C, hdist .B .D]
  exact h

/-- Assumption 3.2 (`§3.1`, `wobbly28.tex`, lines 410–412): there exists a rotation of finite
additive order in `ℝ / 2πℤ` bringing the diagonal chord `{A, C}` onto `{B, D}` in either cyclic
orientation (`A ↦ B, C ↦ D` or `A ↦ D, C ↦ B`). -/
def HasRationalDiagonalRotation (T : CyclicTable) : Prop :=
  ∃ ψ : AddCircle (2 * Real.pi), IsOfFinAddOrder ψ ∧
    ((T.initAngle .A + ψ = T.initAngle .B ∧ T.initAngle .C + ψ = T.initAngle .D) ∨
     (T.initAngle .A + ψ = T.initAngle .D ∧ T.initAngle .C + ψ = T.initAngle .B))

/-- Unfolding lemma for `HasRationalDiagonalRotation`. -/
theorem hasRationalDiagonalRotation_def (T : CyclicTable) :
    HasRationalDiagonalRotation T =
      (∃ ψ : AddCircle (2 * Real.pi), IsOfFinAddOrder ψ ∧
        ((T.initAngle .A + ψ = T.initAngle .B ∧ T.initAngle .C + ψ = T.initAngle .D) ∨
         (T.initAngle .A + ψ = T.initAngle .D ∧ T.initAngle .C + ψ = T.initAngle .B))) := by
  rw [HasRationalDiagonalRotation]

/-- Assumption 3.3 (`§3.1`, `wobbly28.tex`, lines 413–415): the rotations bringing one end of each
diagonal onto its opposite end have finite additive order in `ℝ / 2πℤ`. -/
def HasRationalDiagonalEndRotation (T : CyclicTable) : Prop :=
  IsOfFinAddOrder (T.initAngle .C - T.initAngle .A) ∧
    IsOfFinAddOrder (T.initAngle .D - T.initAngle .B)

/-- Unfolding lemma for `HasRationalDiagonalEndRotation`. -/
theorem hasRationalDiagonalEndRotation_def (T : CyclicTable) :
    HasRationalDiagonalEndRotation T =
      (IsOfFinAddOrder (T.initAngle .C - T.initAngle .A) ∧
        IsOfFinAddOrder (T.initAngle .D - T.initAngle .B)) := by
  rw [HasRationalDiagonalEndRotation]

/-- Under `HasRationalDiagonalRotation T` (Assumption 3.2) and
`HasRationalDiagonalEndRotation T` (Assumption 3.3), each of `θ_B`, `θ_C`, `θ_D` has finite
additive order in `ℝ / 2πℤ`, and the generated semigroup orbit
`{k₁ • θ_B + k₂ • θ_C + k₃ • θ_D | k₁, k₂, k₃ ∈ ℕ}` is finite (Remark 3.1). -/
theorem finite_angle_orbit_of_rational_assumptions {T : CyclicTable}
    (hrot2 : HasRationalDiagonalRotation T) (hrot : HasRationalDiagonalEndRotation T) :
    IsOfFinAddOrder (T.initAngle .B) ∧
      IsOfFinAddOrder (T.initAngle .C) ∧
      IsOfFinAddOrder (T.initAngle .D) ∧
      ({x : AddCircle (2 * Real.pi) |
          ∃ (k₁ k₂ k₃ : ℕ),
            x = k₁ • T.initAngle .B + k₂ • T.initAngle .C + k₃ • T.initAngle .D}).Finite := by
  have hC : IsOfFinAddOrder (T.initAngle .C) := by
    simpa [hasRationalDiagonalEndRotation_def, T.initAngle_A] using hrot.1
  rcases hrot2 with ⟨ψ, hψ, ⟨hAB, _⟩ | ⟨hAD, _⟩⟩
  · have hB : IsOfFinAddOrder (T.initAngle .B) := by
      rw [← hAB, T.initAngle_A, zero_add]; exact hψ
    have hD : IsOfFinAddOrder (T.initAngle .D) := by
      have hsum : (T.initAngle .D - T.initAngle .B) + T.initAngle .B = T.initAngle .D :=
        sub_add_cancel _ _
      rw [← hsum]
      exact hrot.2.add hB
    refine ⟨hB, hC, hD, ?_⟩
    let nB := addOrderOf (T.initAngle .B)
    let nC := addOrderOf (T.initAngle .C)
    let nD := addOrderOf (T.initAngle .D)
    let f : Fin nB × Fin nC × Fin nD → AddCircle (2 * Real.pi) :=
      fun ⟨a, b, c⟩ ↦ a.1 • T.initAngle .B + b.1 • T.initAngle .C + c.1 • T.initAngle .D
    refine (Set.finite_range f).subset ?_
    rintro x ⟨k₁, k₂, k₃, rfl⟩
    have hmod : ∀ (u : AddCircle (2 * Real.pi)) (k : ℕ), k • u = (k % addOrderOf u) • u := by
      intro u k
      conv_lhs => rw [← Nat.div_add_mod k (addOrderOf u)]
      rw [add_nsmul, mul_nsmul, addOrderOf_nsmul_eq_zero, smul_zero, zero_add]
    refine ⟨(⟨k₁ % nB, Nat.mod_lt k₁ (addOrderOf_pos_iff.mpr hB)⟩,
      ⟨k₂ % nC, Nat.mod_lt k₂ (addOrderOf_pos_iff.mpr hC)⟩,
      ⟨k₃ % nD, Nat.mod_lt k₃ (addOrderOf_pos_iff.mpr hD)⟩), ?_⟩
    simp only [f]
    rw [← hmod (T.initAngle .B) k₁, ← hmod (T.initAngle .C) k₂, ← hmod (T.initAngle .D) k₃]
  · have hD : IsOfFinAddOrder (T.initAngle .D) := by
      rw [← hAD, T.initAngle_A, zero_add]; exact hψ
    have hB : IsOfFinAddOrder (T.initAngle .B) := by
      have hsub : T.initAngle .D - (T.initAngle .D - T.initAngle .B) = T.initAngle .B :=
        sub_sub_cancel _ _
      rw [← hsub, sub_eq_add_neg]
      exact hD.add hrot.2.neg
    refine ⟨hB, hC, hD, ?_⟩
    let nB := addOrderOf (T.initAngle .B)
    let nC := addOrderOf (T.initAngle .C)
    let nD := addOrderOf (T.initAngle .D)
    let f : Fin nB × Fin nC × Fin nD → AddCircle (2 * Real.pi) :=
      fun ⟨a, b, c⟩ ↦ a.1 • T.initAngle .B + b.1 • T.initAngle .C + c.1 • T.initAngle .D
    refine (Set.finite_range f).subset ?_
    rintro x ⟨k₁, k₂, k₃, rfl⟩
    have hmod : ∀ (u : AddCircle (2 * Real.pi)) (k : ℕ), k • u = (k % addOrderOf u) • u := by
      intro u k
      conv_lhs => rw [← Nat.div_add_mod k (addOrderOf u)]
      rw [add_nsmul, mul_nsmul, addOrderOf_nsmul_eq_zero, smul_zero, zero_add]
    refine ⟨(⟨k₁ % nB, Nat.mod_lt k₁ (addOrderOf_pos_iff.mpr hB)⟩,
      ⟨k₂ % nC, Nat.mod_lt k₂ (addOrderOf_pos_iff.mpr hC)⟩,
      ⟨k₃ % nD, Nat.mod_lt k₃ (addOrderOf_pos_iff.mpr hD)⟩), ?_⟩
    simp only [f]
    rw [← hmod (T.initAngle .B) k₁, ← hmod (T.initAngle .C) k₂, ← hmod (T.initAngle .D) k₃]

/-! ### Concrete Geometric Examples -/

/-- Symmetric trapezoid obtained by cutting a regular unit hexagon along a main diameter (`§1`). -/
noncomputable def hexagonSymmetricTrapezoid : CyclicTable where
  center := 0
  radius := 1
  radius_pos := zero_lt_one
  initAngle
    | .A => 0
    | .B => ((Real.pi / 3 : ℝ) : AddCircle (2 * Real.pi))
    | .C => ((2 * Real.pi / 3 : ℝ) : AddCircle (2 * Real.pi))
    | .D => ((Real.pi : ℝ) : AddCircle (2 * Real.pi))
  initAngle_A := rfl

/-- Exact coordinates of the four feet of `hexagonSymmetricTrapezoid` in reference position. -/
theorem hexagonSymmetricTrapezoid_footPos_eq :
    hexagonSymmetricTrapezoid.footPos .A 0 = WithLp.toLp 2 ![1, 0] ∧
      hexagonSymmetricTrapezoid.footPos .B 0 = WithLp.toLp 2 ![1 / 2, Real.sqrt 3 / 2] ∧
      hexagonSymmetricTrapezoid.footPos .C 0 = WithLp.toLp 2 ![-(1 / 2), Real.sqrt 3 / 2] ∧
      hexagonSymmetricTrapezoid.footPos .D 0 = WithLp.toLp 2 ![-1, 0] := by
  have h23 : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i; fin_cases i <;>
      simp [hexagonSymmetricTrapezoid, CyclicTable.footPos_def]
  · ext i; fin_cases i <;>
      simp [hexagonSymmetricTrapezoid, CyclicTable.footPos_def, unitCirclePoint_coe]
  · simp only [hexagonSymmetricTrapezoid, CyclicTable.footPos_def, zero_add, one_smul,
      unitCirclePoint_coe]
    ext i; fin_cases i
    · rw [h23, Real.cos_pi_sub, Real.cos_pi_div_three]; rfl
    · rw [h23, Real.sin_pi_sub, Real.sin_pi_div_three]; rfl
  · ext i; fin_cases i <;>
      simp [hexagonSymmetricTrapezoid, CyclicTable.footPos_def, unitCirclePoint_coe]

/-- `hexagonSymmetricTrapezoid` has three unit sides (`AB`, `BC`, `CD`), base `DA = 2`,
equal diagonals of length `√3`, and is not a rectangle (`§1`). -/
theorem hexagonSymmetricTrapezoid_sides_and_diagonals :
    dist (hexagonSymmetricTrapezoid.footPos .A 0) (hexagonSymmetricTrapezoid.footPos .B 0) = 1 ∧
      dist (hexagonSymmetricTrapezoid.footPos .B 0) (hexagonSymmetricTrapezoid.footPos .C 0) = 1 ∧
      dist (hexagonSymmetricTrapezoid.footPos .C 0) (hexagonSymmetricTrapezoid.footPos .D 0) = 1 ∧
      dist (hexagonSymmetricTrapezoid.footPos .D 0) (hexagonSymmetricTrapezoid.footPos .A 0) = 2 ∧
      ¬ (dist (hexagonSymmetricTrapezoid.footPos .A 0) (hexagonSymmetricTrapezoid.footPos .B 0) =
            dist (hexagonSymmetricTrapezoid.footPos .C 0)
              (hexagonSymmetricTrapezoid.footPos .D 0) ∧
          dist (hexagonSymmetricTrapezoid.footPos .B 0)
              (hexagonSymmetricTrapezoid.footPos .C 0) =
            dist (hexagonSymmetricTrapezoid.footPos .D 0)
              (hexagonSymmetricTrapezoid.footPos .A 0)) ∧
      dist (hexagonSymmetricTrapezoid.footPos .A 0) (hexagonSymmetricTrapezoid.footPos .C 0) =
        Real.sqrt 3 ∧
      dist (hexagonSymmetricTrapezoid.footPos .B 0) (hexagonSymmetricTrapezoid.footPos .D 0) =
        Real.sqrt 3 ∧
      HasEqualDiagonals hexagonSymmetricTrapezoid := by
  obtain ⟨hA, hB, hC, hD⟩ := hexagonSymmetricTrapezoid_footPos_eq
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hdist : ∀ (x₁ y₁ x₂ y₂ : ℝ),
      dist (WithLp.toLp 2 ![x₁, y₁] : EuclideanSpace ℝ (Fin 2)) (WithLp.toLp 2 ![x₂, y₂]) =
        Real.sqrt ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) := by
    intro x₁ y₁ x₂ y₂
    rw [dist_eq_norm, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two]
  have hAB : dist (hexagonSymmetricTrapezoid.footPos .A 0)
      (hexagonSymmetricTrapezoid.footPos .B 0) = 1 := by
    rw [hA, hB, hdist]
    have hv : (1 - 1 / 2 : ℝ) ^ 2 + (0 - Real.sqrt 3 / 2) ^ 2 = 1 := by linarith
    rw [hv, Real.sqrt_one]
  have hBC : dist (hexagonSymmetricTrapezoid.footPos .B 0)
      (hexagonSymmetricTrapezoid.footPos .C 0) = 1 := by
    rw [hB, hC, hdist]; norm_num
  have hCD : dist (hexagonSymmetricTrapezoid.footPos .C 0)
      (hexagonSymmetricTrapezoid.footPos .D 0) = 1 := by
    rw [hC, hD, hdist]
    have hv : (-(1 / 2) - -1 : ℝ) ^ 2 + (Real.sqrt 3 / 2 - 0) ^ 2 = 1 := by linarith
    rw [hv, Real.sqrt_one]
  have hDA : dist (hexagonSymmetricTrapezoid.footPos .D 0)
      (hexagonSymmetricTrapezoid.footPos .A 0) = 2 := by
    rw [hD, hA, hdist]
    rw [show (-1 - 1 : ℝ) ^ 2 + (0 - 0) ^ 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hAC : dist (hexagonSymmetricTrapezoid.footPos .A 0)
      (hexagonSymmetricTrapezoid.footPos .C 0) = Real.sqrt 3 := by
    rw [hA, hC, hdist]
    have hv : (1 - -(1 / 2) : ℝ) ^ 2 + (0 - Real.sqrt 3 / 2) ^ 2 = 3 := by linarith
    rw [hv]
  have hBD : dist (hexagonSymmetricTrapezoid.footPos .B 0)
      (hexagonSymmetricTrapezoid.footPos .D 0) = Real.sqrt 3 := by
    rw [hB, hD, hdist]
    have hv : (1 / 2 - -1 : ℝ) ^ 2 + (Real.sqrt 3 / 2 - 0) ^ 2 = 3 := by linarith
    rw [hv]
  refine ⟨hAB, hBC, hCD, hDA, fun ⟨_, h2⟩ ↦ by linarith, hAC, hBD, hAC.trans hBD.symm⟩

/-- `hexagonSymmetricTrapezoid` satisfies both rational rotation assumptions (Assumptions 3.2 and
3.3, `§3.1`). -/
theorem hexagonSymmetricTrapezoid_rational_rotations :
    HasRationalDiagonalRotation hexagonSymmetricTrapezoid ∧
      HasRationalDiagonalEndRotation hexagonSymmetricTrapezoid := by
  have h6 : (6 : ℕ) • ((Real.pi / 3 : ℝ) : AddCircle (2 * Real.pi)) = 0 := by
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul]
    norm_num [show (6 : ℝ) * (Real.pi / 3) = 2 * Real.pi by ring]
  have h3 : (3 : ℕ) • ((2 * Real.pi / 3 : ℝ) : AddCircle (2 * Real.pi)) = 0 := by
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul]
    norm_num [show (3 : ℝ) * (2 * Real.pi / 3) = 2 * Real.pi by ring]
  have hDB : ((Real.pi : ℝ) : AddCircle (2 * Real.pi)) -
      ((Real.pi / 3 : ℝ) : AddCircle (2 * Real.pi)) =
      ((2 * Real.pi / 3 : ℝ) : AddCircle (2 * Real.pi)) := by
    rw [← AddCircle.coe_sub]; congr 1; ring
  have hCadd : ((2 * Real.pi / 3 : ℝ) : AddCircle (2 * Real.pi)) +
      ((Real.pi / 3 : ℝ) : AddCircle (2 * Real.pi)) =
      ((Real.pi : ℝ) : AddCircle (2 * Real.pi)) := by
    rw [← AddCircle.coe_add]; congr 1; ring
  rw [hasRationalDiagonalRotation_def, hasRationalDiagonalEndRotation_def]
  refine ⟨⟨((Real.pi / 3 : ℝ) : AddCircle (2 * Real.pi)),
      isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨6, by norm_num, h6⟩,
      Or.inl ⟨by simp [hexagonSymmetricTrapezoid],
        by simpa [hexagonSymmetricTrapezoid] using hCadd⟩⟩,
    isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨3, by norm_num, ?_⟩,
    isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨3, by norm_num, ?_⟩⟩
  · simpa [hexagonSymmetricTrapezoid] using h3
  · simpa [hexagonSymmetricTrapezoid, hDB] using h3

/-- Explicit diagonal intersection `(τ = 1/3, μ = 2/3)` at `(0, √3 / 3)` for
`hexagonSymmetricTrapezoid`. -/
noncomputable def hexagonSymmetricTrapezoid_diagonalIntersection :
    DiagonalIntersection hexagonSymmetricTrapezoid where
  τ := 1 / 3
  hτ := ⟨by norm_num, by norm_num⟩
  μ := 2 / 3
  hμ := ⟨by norm_num, by norm_num⟩
  intersection_eq := by
    obtain ⟨hA, hB, hC, hD⟩ := hexagonSymmetricTrapezoid_footPos_eq
    rw [hA, hB, hC, hD]
    ext i; fin_cases i <;> simp <;> ring

/-- The diagonal intersection point of `hexagonSymmetricTrapezoid` is `(0, √3 / 3)`. -/
theorem hexagonSymmetricTrapezoid_diagonalIntersection_point :
    hexagonSymmetricTrapezoid_diagonalIntersection.τ •
        hexagonSymmetricTrapezoid.footPos .A 0 +
      (1 - hexagonSymmetricTrapezoid_diagonalIntersection.τ) •
        hexagonSymmetricTrapezoid.footPos .C 0 =
      WithLp.toLp 2 ![0, Real.sqrt 3 / 3] := by
  obtain ⟨hA, _, hC, _⟩ := hexagonSymmetricTrapezoid_footPos_eq
  simp only [hexagonSymmetricTrapezoid_diagonalIntersection, hA, hC]
  ext i; fin_cases i <;> simp <;> ring

/-- A planar rectangle table with side lengths `a > 0` and `b > 0`, inscribed in a circle of
radius `√(a² + b²) / 2` centered at `0` (`§3.2`). -/
noncomputable def planarRectangleTable (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : CyclicTable where
  center := 0
  radius := Real.sqrt (a ^ 2 + b ^ 2) / 2
  radius_pos := by positivity
  initAngle
    | .A => 0
    | .B => ((2 * Real.arctan (b / a) : ℝ) : AddCircle (2 * Real.pi))
    | .C => ((Real.pi : ℝ) : AddCircle (2 * Real.pi))
    | .D => ((Real.pi + 2 * Real.arctan (b / a) : ℝ) : AddCircle (2 * Real.pi))
  initAngle_A := rfl

/-- A planar rectangle table automatically satisfies `HasEqualDiagonals` (`ass-len`) and
`HasRationalDiagonalEndRotation` (`ass-rot`, with half-turn `π` of order `2`) (`§3.2`). -/
theorem planarRectangleTable_assumptions (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    HasEqualDiagonals (planarRectangleTable a b ha hb) ∧
      HasRationalDiagonalEndRotation (planarRectangleTable a b ha hb) := by
  let T := planarRectangleTable a b ha hb
  have hA : T.footPos .A 0 = WithLp.toLp 2 ![T.radius, 0] := by
    ext i; fin_cases i <;>
      simp [T, planarRectangleTable, CyclicTable.footPos_def]
  have hC : T.footPos .C 0 = WithLp.toLp 2 ![-T.radius, 0] := by
    ext i; fin_cases i <;>
      simp [T, planarRectangleTable, CyclicTable.footPos_def, unitCirclePoint_coe]
  have hB : T.footPos .B 0 =
      T.radius • unitCirclePoint ((2 * Real.arctan (b / a) : ℝ) : AddCircle (2 * Real.pi)) := by
    simp [T, planarRectangleTable, CyclicTable.footPos_def]
  have hD : T.footPos .D 0 =
      -T.radius • unitCirclePoint ((2 * Real.arctan (b / a) : ℝ) : AddCircle (2 * Real.pi)) := by
    simp only [T, planarRectangleTable, CyclicTable.footPos_def, zero_add, unitCirclePoint_coe]
    ext i; fin_cases i <;> simp [Real.cos_add, Real.sin_add]
  have hAC : dist (T.footPos .A 0) (T.footPos .C 0) = 2 * T.radius := by
    rw [hA, hC, dist_eq_norm, EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_two, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      sub_neg_eq_add, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero, Real.norm_eq_abs, sq_abs]
    rw [show (T.radius + T.radius) ^ 2 = (2 * T.radius) ^ 2 by ring,
      Real.sqrt_sq (by linarith [T.radius_pos])]
  have hBD : dist (T.footPos .B 0) (T.footPos .D 0) = 2 * T.radius := by
    rw [hB, hD, dist_eq_norm, neg_smul, sub_neg_eq_add, ← add_smul, norm_smul,
      Real.norm_of_nonneg (by linarith [T.radius_pos]), norm_unitCirclePoint, mul_one]
    ring
  have h2pi : (2 : ℕ) • ((Real.pi : ℝ) : AddCircle (2 * Real.pi)) = 0 := by
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul]; norm_num
  have hDB : T.initAngle .D - T.initAngle .B = ((Real.pi : ℝ) : AddCircle (2 * Real.pi)) := by
    simp only [T, planarRectangleTable, ← AddCircle.coe_sub]; congr 1; ring
  rw [hasRationalDiagonalEndRotation_def]
  refine ⟨hAC.trans hBD.symm,
    isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2, by norm_num, ?_⟩,
    isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2, by norm_num, ?_⟩⟩
  · simpa [T, planarRectangleTable] using h2pi
  · rw [hDB]; exact h2pi

private def gauss34Pow : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 => (3 * (gauss34Pow n).1 - 4 * (gauss34Pow n).2,
      4 * (gauss34Pow n).1 + 3 * (gauss34Pow n).2)

private theorem gauss34Pow_complex (n : ℕ) :
    ((3 + 4 * Complex.I : ℂ) ^ n) =
      ((gauss34Pow n).1 : ℂ) + ((gauss34Pow n).2 : ℂ) * Complex.I := by
  induction n with
  | zero => simp [gauss34Pow]
  | succ n ih =>
    rw [pow_succ, ih]
    simp only [gauss34Pow, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
    calc
      (((gauss34Pow n).1 : ℂ) + ((gauss34Pow n).2 : ℂ) * Complex.I) * (3 + 4 * Complex.I)
        = (3 * ((gauss34Pow n).1 : ℂ) + 4 * ((gauss34Pow n).2 : ℂ) * Complex.I ^ 2) +
            (4 * ((gauss34Pow n).1 : ℂ) + 3 * ((gauss34Pow n).2 : ℂ)) * Complex.I := by ring
      _ = (3 * ((gauss34Pow n).1 : ℂ) - 4 * ((gauss34Pow n).2 : ℂ)) +
            (4 * ((gauss34Pow n).1 : ℂ) + 3 * ((gauss34Pow n).2 : ℂ)) * Complex.I := by
          rw [Complex.I_sq]; ring

private theorem gauss34Pow_mod_five (n : ℕ) :
    ((gauss34Pow n).1 + 2 * (gauss34Pow n).2) % 5 = 1 := by
  induction n with
  | zero => decide
  | succ n ih => simp only [gauss34Pow]; omega

/-- For side lengths `a = 2` and `b = 1`, the diagonal-rotation angle `2 arctan(1/2)` is not of
finite additive order, so `HasRationalDiagonalRotation` (`ass-rot2`) fails (`§3.2`, line 464). -/
theorem not_isOfFinAddOrder_planarRectangleTable_two_one :
    ¬ IsOfFinAddOrder
      ((planarRectangleTable 2 1 (by norm_num) (by norm_num)).initAngle .B) := by
  intro hfin
  rw [isOfFinAddOrder_iff_nsmul_eq_zero] at hfin
  rcases hfin with ⟨n, hn, hzero⟩
  have htoCircle : AddCircle.toCircle
      (n • (planarRectangleTable 2 1 (by norm_num) (by norm_num)).initAngle .B) = 1 := by
    rw [hzero, AddCircle.toCircle_zero]
  rw [AddCircle.toCircle_nsmul] at htoCircle
  have hpowC : ((AddCircle.toCircle
      ((planarRectangleTable 2 1 (by norm_num) (by norm_num)).initAngle .B) : ℂ) ^ n) = 1 := by
    exact_mod_cast congrArg Subtype.val htoCircle
  let α := Real.arctan (1 / 2)
  have hsq5 : Real.sqrt (1 + (1 / 2 : ℝ) ^ 2) = Real.sqrt 5 / 2 := by
    rw [show (1 + (1 / 2 : ℝ) ^ 2) = 5 / 4 by norm_num, Real.sqrt_div (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hcos : Real.cos α = 2 / Real.sqrt 5 := by rw [Real.cos_arctan, hsq5]; ring
  have hsin : Real.sin α = 1 / Real.sqrt 5 := by rw [Real.sin_arctan, hsq5]; ring
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hcos2 : Real.cos (2 * α) = 3 / 5 := by
    rw [Real.cos_two_mul, hcos]
    calc
      2 * (2 / Real.sqrt 5) ^ 2 - 1 = 8 / Real.sqrt 5 ^ 2 - 1 := by ring
      _ = 3 / 5 := by rw [h5]; norm_num
  have hsin2 : Real.sin (2 * α) = 4 / 5 := by
    rw [Real.sin_two_mul, hsin, hcos]
    calc
      2 * (1 / Real.sqrt 5) * (2 / Real.sqrt 5) = 4 / Real.sqrt 5 ^ 2 := by ring
      _ = 4 / 5 := by rw [h5]
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  have hval : (AddCircle.toCircle
      ((planarRectangleTable 2 1 (by norm_num) (by norm_num)).initAngle .B) : ℂ) =
      (3 + 4 * Complex.I) / 5 := by
    have harg : (2 * Real.arctan (1 / 2) : ℝ) = 2 * α := rfl
    simp only [planarRectangleTable, AddCircle.toCircle_apply_mk, div_self hpi, one_mul,
      Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      harg, hcos2, hsin2]
    push_cast; ring
  rw [hval, div_pow] at hpowC
  have heqC : ((gauss34Pow n).1 : ℂ) + ((gauss34Pow n).2 : ℂ) * Complex.I =
      (((5 : ℝ) ^ n : ℝ) : ℂ) := by
    rw [div_eq_iff (pow_ne_zero n (by norm_num)), one_mul, gauss34Pow_complex] at hpowC
    simpa [Complex.ofReal_pow] using hpowC
  have hreZ : (gauss34Pow n).1 = (5 : ℤ) ^ n := by
    have hreC : ((gauss34Pow n).1 : ℝ) = (5 : ℝ) ^ n := by
      have h := congrArg Complex.re heqC
      simp only [Complex.add_re, Complex.intCast_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.I_im, Complex.intCast_im, mul_one, sub_self, add_zero, Complex.ofReal_re] at h
      exact h
    exact_mod_cast hreC
  have himZ : (gauss34Pow n).2 = 0 := by
    have himC : ((gauss34Pow n).2 : ℝ) = 0 := by
      have h := congrArg Complex.im heqC
      simp only [Complex.add_im, Complex.intCast_im, Complex.mul_im, Complex.I_re, mul_zero,
        Complex.I_im, Complex.intCast_re, mul_one, add_zero, zero_add, Complex.ofReal_im] at h
      exact h
    exact_mod_cast himC
  have hmod := gauss34Pow_mod_five n
  rw [hreZ, himZ] at hmod
  have hdvd : (5 : ℤ) ∣ (5 : ℤ) ^ n + 2 * 0 := dvd_add (dvd_pow_self 5 hn.ne') (dvd_zero _)
  omega

/-- Corollary (`§3.1`): `HasRationalDiagonalRotation` (Assumption 3.2) fails for a `2 × 1`
rectangle in both diagonal orientations. -/
theorem not_hasRationalDiagonalRotation_planarRectangleTable_two_one :
    ¬ HasRationalDiagonalRotation
      (planarRectangleTable 2 1 (by norm_num) (by norm_num)) := by
  rw [hasRationalDiagonalRotation_def]
  rintro ⟨ψ, hψ, ⟨hAB, _⟩ | ⟨hAD, _⟩⟩
  · apply not_isOfFinAddOrder_planarRectangleTable_two_one
    have hψeq : ψ = (planarRectangleTable 2 1 (by norm_num) (by norm_num)).initAngle .B := by
      simpa [planarRectangleTable] using hAB
    rwa [← hψeq]
  · apply not_isOfFinAddOrder_planarRectangleTable_two_one
    have hψeq : ψ = ((Real.pi : ℝ) : AddCircle (2 * Real.pi)) +
        (planarRectangleTable 2 1 (by norm_num) (by norm_num)).initAngle .B := by
      have h1 : ψ = ((Real.pi + 2 * Real.arctan (1 / 2) : ℝ) : AddCircle (2 * Real.pi)) := by
        simpa [planarRectangleTable] using hAD
      rw [h1, AddCircle.coe_add]
      rfl
    have h2pi : (2 : ℕ) • ((Real.pi : ℝ) : AddCircle (2 * Real.pi)) = 0 := by
      rw [← AddCircle.coe_nsmul, nsmul_eq_mul]; norm_num
    obtain ⟨n, hn, hzero⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hψ
    rw [isOfFinAddOrder_iff_nsmul_eq_zero]
    refine ⟨n * 2, by positivity, ?_⟩
    have h2ψ : (2 : ℕ) • ψ =
        (2 : ℕ) • (planarRectangleTable 2 1 (by norm_num) (by norm_num)).initAngle .B := by
      rw [hψeq, smul_add, h2pi, zero_add]
    calc
      (n * 2) • (planarRectangleTable 2 1 (by norm_num) (by norm_num)).initAngle .B
        = n • ((2 : ℕ) • (planarRectangleTable 2 1 (by norm_num) (by norm_num)).initAngle .B) := by
            rw [mul_nsmul, smul_comm]
      _ = n • ((2 : ℕ) • ψ) := by rw [← h2ψ]
      _ = (2 : ℕ) • (n • ψ) := smul_comm n 2 ψ
      _ = 0 := by rw [hzero, smul_zero]

end Papers.arxiv_2004_09260
