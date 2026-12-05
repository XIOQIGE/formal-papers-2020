module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tongseok Lim, Robert J. McCann, "On the
   cardinality of sets in ${\bf R}^d$ obeying a slightly obtuse angle bound", arXiv:2007.13871v4,
   https://arxiv.org/abs/2007.13871v4. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Sphere.VoronoiComparison
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Affine.Isometry
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Angle Bounds, Critical Simplex Angles, and Spherical Cone Curvature

This module formalizes the geometric definitions, dimensional monotonicity properties, low-dimension
evaluations, and high-dimension asymptotic bounds from Section 1 of Lim and McCann
(`arXiv:2007.13871v4`) under standard Lean axioms.

For `A ⊆ ℝ^d`, `angleBound A` is the smallest `θ ∈ [0, π]` bounding every angle `∠xyz` determined by
`x, y, z ∈ A` with `x ≠ y` and `z ≠ y`. We define the critical regular-simplex angle
`theta d = arccos (-1 / d)`, the spherical Jung half-angle `eta d θ`, the circular cone
`cone u η ⊆ ℝ^{d + 1}`, and the normalized outward-normal spherical cap measure `coneCurvature d η`
(with reciprocal bound `invConeCurvatureBound d θ`). We prove equivalence between the integral
definition of `coneCurvature` and the outward-normal surface-area fraction on `S^d`, strict
antitonicity of `coneCurvature` in `η` and `d`, dimensional monotonicity of `invConeCurvatureBound`,
closed-form evaluations for `d = 1, 2`, and the asymptotic upper bound at `θ = π / 2` as `d → ∞`.

## Main declarations

* `Papers.arxiv_2007_13871.angleBound`: smallest upper bound in `[0, π]` on angles in `A ⊆ ℝ^d`,
  with `isLeast_angleBound`, `angleBound_le_iff`, `angleBound_eq_sSup`, `angleBound_mono`,
  similarity/isometry invariance, and evaluations on pairs, equilateral triangles, and lines.
* `Papers.arxiv_2007_13871.theta`, `Papers.arxiv_2007_13871.eta`: critical regular-simplex angle
  and spherical Jung half-angle, with `sin_theta_div_two`, `theta_mem_Ioo`, `theta_succ_lt`,
  `eta_mem_Ioo`, `eta_strictMono`, and `eta_lt_eta_succ`.
* `Papers.arxiv_2007_13871.cone`, `Papers.arxiv_2007_13871.coneCurvature`,
  `Papers.arxiv_2007_13871.invConeCurvatureBound`: circular cone `C_{u, η}`, zeroth vertex
  curvature `f_d(η)`, and reciprocal bound `1 / f_d(η_d(θ))`, with `convex_cone`,
  `coneCurvature_eq_roundSphereVolume`, `coneCurvature_eq_toSphere`, and
  `coneCurvature_eq_hausdorff`.
* `Papers.arxiv_2007_13871.coneCurvature_anti_eta`,
  `Papers.arxiv_2007_13871.coneCurvature_anti_dim`,
  `Papers.arxiv_2007_13871.inv_coneCurvature_strictMono_dim`,
  `Papers.arxiv_2007_13871.inv_coneCurvature_mono_dim`: monotonicity in `η` and `d`.
* `Papers.arxiv_2007_13871.eta_one_eq`, `Papers.arxiv_2007_13871.coneCurvature_one_eq`,
  `Papers.arxiv_2007_13871.inv_coneCurvature_one_eq`,
  `Papers.arxiv_2007_13871.coneCurvature_two_eq`,
  `Papers.arxiv_2007_13871.inv_coneCurvature_two_pi_div_two_eq`: explicit formulas for `d = 1, 2`.
* `Papers.arxiv_2007_13871.eta_pi_div_two_eq`,
  `Papers.arxiv_2007_13871.inv_coneCurvature_eta_pi_div_two_lt`,
  `Papers.arxiv_2007_13871.inv_coneCurvature_eta_pi_div_two_asymptotic`: high-dimensional bound at
  `θ = π / 2`.

## Source correspondence

* Section 1 (`arXiv:2007.13871v4`, `main.tex`): Definition 1.1 (`angleBound`), Equation (1.1)
  (`theta`, `sin_theta_div_two`, `eta`), Equations (1.2) and (1.3) (`cone`, `coneCurvature`,
  `coneCurvature_eq_toSphere`), Remark 1.4 (`coneCurvature_anti_eta`, `coneCurvature_anti_dim`,
  `inv_coneCurvature_mono_dim`), Example 1.5 (`inv_coneCurvature_one_eq`,
  `inv_coneCurvature_two_pi_div_two_eq`), and Claim 1.6 (`inv_coneCurvature_eta_pi_div_two_lt`,
  proved strictly for all `d ≥ 2` without error term, and
  `inv_coneCurvature_eta_pi_div_two_asymptotic`).
-/

public section

noncomputable section

namespace Papers.arxiv_2007_13871

open MeasureTheory Set Filter Function Asymptotics
open scoped ENNReal Topology RealInnerProductSpace

/-! ### Maximum Angle Bound of a Point Set -/

section AngleBound

/-- The smallest `θ ∈ [0, π]` such that every triple `x, y, z ∈ A` with `x ≠ y` and `z ≠ y`
satisfies `cos θ ≤ ⟪‖x - y‖⁻¹ • (x - y), ‖z - y‖⁻¹ • (z - y)⟫`. -/
def angleBound {d : ℕ} (A : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  sInf {θ ∈ Set.Icc (0 : ℝ) Real.pi | ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x ≠ y → z ≠ y →
    Real.cos θ ≤ ⟪‖x - y‖⁻¹ • (x - y), ‖z - y‖⁻¹ • (z - y)⟫}

theorem angleBound_def {d : ℕ} (A : Set (EuclideanSpace ℝ (Fin d))) :
    angleBound A = sInf {θ ∈ Set.Icc (0 : ℝ) Real.pi | ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x ≠ y → z ≠ y →
      Real.cos θ ≤ ⟪‖x - y‖⁻¹ • (x - y), ‖z - y‖⁻¹ • (z - y)⟫} := by rfl

private theorem inner_normalize_sub_eq_cos_angle {d : ℕ} {x y z : EuclideanSpace ℝ (Fin d)}
    (hxy : x ≠ y) (hzy : z ≠ y) :
    ⟪‖x - y‖⁻¹ • (x - y), ‖z - y‖⁻¹ • (z - y)⟫ =
      Real.cos (InnerProductGeometry.angle (x - y) (z - y)) := by
  rw [real_inner_smul_left, real_inner_smul_right, InnerProductGeometry.cos_angle]
  field_simp [norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy),
    norm_ne_zero_iff.mpr (sub_ne_zero.mpr hzy)]

private theorem cos_le_inner_normalize_iff_angle_le {d : ℕ} {x y z : EuclideanSpace ℝ (Fin d)}
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) Real.pi) (hxy : x ≠ y) (hzy : z ≠ y) :
    Real.cos θ ≤ ⟪‖x - y‖⁻¹ • (x - y), ‖z - y‖⁻¹ • (z - y)⟫ ↔
      InnerProductGeometry.angle (x - y) (z - y) ≤ θ := by
  rw [inner_normalize_sub_eq_cos_angle hxy hzy]
  exact Real.strictAntiOn_cos.le_iff_ge hθ
    ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩

private def admissibleAngles {d : ℕ} (A : Set (EuclideanSpace ℝ (Fin d))) : Set ℝ :=
  {θ ∈ Set.Icc (0 : ℝ) Real.pi | ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x ≠ y → z ≠ y →
    InnerProductGeometry.angle (x - y) (z - y) ≤ θ}

private lemma admissibleAngles_eq {d : ℕ} (A : Set (EuclideanSpace ℝ (Fin d))) :
    {θ ∈ Set.Icc (0 : ℝ) Real.pi | ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x ≠ y → z ≠ y →
      Real.cos θ ≤ ⟪‖x - y‖⁻¹ • (x - y), ‖z - y‖⁻¹ • (z - y)⟫} = admissibleAngles A := by
  ext θ; simp only [admissibleAngles, Set.mem_ofPred_eq]
  exact and_congr_right fun hθ ↦ forall₂_congr fun _ _ ↦ forall₂_congr fun _ _ ↦
    forall₂_congr fun _ _ ↦ forall₂_congr fun hxy hzy ↦
      cos_le_inner_normalize_iff_angle_le hθ hxy hzy

/-- `angleBound A` equals the infimum of all `θ ∈ [0, π]` bounding every angle `∠xyz` for
`x, y, z ∈ A` with `x ≠ y` and `z ≠ y`. -/
theorem angleBound_eq_sInf_angle {d : ℕ} (A : Set (EuclideanSpace ℝ (Fin d))) :
    angleBound A = sInf {θ ∈ Set.Icc (0 : ℝ) Real.pi | ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x ≠ y → z ≠ y →
      InnerProductGeometry.angle (x - y) (z - y) ≤ θ} := by
  rw [angleBound_def, admissibleAngles_eq, admissibleAngles]

/-- `angleBound A` is the least element of the set of admissible angle bounds in `[0, π]`. -/
theorem isLeast_angleBound {d : ℕ} (A : Set (EuclideanSpace ℝ (Fin d))) :
    IsLeast {θ ∈ Set.Icc (0 : ℝ) Real.pi | ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x ≠ y → z ≠ y →
      InnerProductGeometry.angle (x - y) (z - y) ≤ θ} (angleBound A) := by
  change IsLeast (admissibleAngles A) (angleBound A)
  have hpi : Real.pi ∈ admissibleAngles A :=
    ⟨⟨Real.pi_pos.le, le_rfl⟩, fun _ _ _ _ _ _ _ _ ↦ InnerProductGeometry.angle_le_pi _ _⟩
  have hne : (admissibleAngles A).Nonempty := ⟨Real.pi, hpi⟩
  have hbdd : BddBelow (admissibleAngles A) := ⟨0, fun _ hθ ↦ hθ.1.1⟩
  rw [angleBound_def, admissibleAngles_eq]
  exact ⟨⟨⟨le_csInf hne fun _ hθ ↦ hθ.1.1, csInf_le hbdd hpi⟩,
    fun x hx y hy z hz hxy hzy ↦ le_csInf hne fun _ hθ ↦ hθ.2 x hx y hy z hz hxy hzy⟩,
    fun _ hθ ↦ csInf_le hbdd hθ⟩

/-- For any `A ⊆ ℝ^d`, `angleBound A` lies in `[0, π]`. -/
theorem angleBound_mem_Icc {d : ℕ} (A : Set (EuclideanSpace ℝ (Fin d))) :
    angleBound A ∈ Set.Icc (0 : ℝ) Real.pi := (isLeast_angleBound A).1.1

/-- For any `A ⊆ ℝ^d`, `0 ≤ angleBound A`. -/
theorem angleBound_nonneg {d : ℕ} (A : Set (EuclideanSpace ℝ (Fin d))) : 0 ≤ angleBound A :=
  (angleBound_mem_Icc A).1

/-- For any `A ⊆ ℝ^d`, `angleBound A ≤ π`. -/
theorem angleBound_le_pi {d : ℕ} (A : Set (EuclideanSpace ℝ (Fin d))) : angleBound A ≤ Real.pi :=
  (angleBound_mem_Icc A).2

/-- Every triple `x, y, z ∈ A` with `x ≠ y` and `z ≠ y` has angle `∠xyz ≤ angleBound A`. -/
theorem angle_le_angleBound {d : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))}
    {x y z : EuclideanSpace ℝ (Fin d)} (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A)
    (hxy : x ≠ y) (hzy : z ≠ y) :
    InnerProductGeometry.angle (x - y) (z - y) ≤ angleBound A :=
  (isLeast_angleBound A).1.2 x hx y hy z hz hxy hzy

/-- Every triple `x, y, z ∈ A` (`x ≠ y`, `z ≠ y`) satisfies the unit-vector inner-product bound
with `cos (angleBound A)`. -/
theorem cos_angleBound_le_inner {d : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))}
    {x y z : EuclideanSpace ℝ (Fin d)} (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A)
    (hxy : x ≠ y) (hzy : z ≠ y) :
    Real.cos (angleBound A) ≤ ⟪‖x - y‖⁻¹ • (x - y), ‖z - y‖⁻¹ • (z - y)⟫ :=
  (cos_le_inner_normalize_iff_angle_le (angleBound_mem_Icc A) hxy hzy).mpr
    (angle_le_angleBound hx hy hz hxy hzy)

/-- For `θ ∈ [0, π]`, `angleBound A ≤ θ` iff every angle `∠xyz` in `A` (`x ≠ y`, `z ≠ y`) is at
most `θ`. -/
theorem angleBound_le_iff {d : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))} {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) Real.pi) :
    angleBound A ≤ θ ↔ ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x ≠ y → z ≠ y →
      InnerProductGeometry.angle (x - y) (z - y) ≤ θ :=
  ⟨fun hle _ hx _ hy _ hz hxy hzy ↦ (angle_le_angleBound hx hy hz hxy hzy).trans hle,
    fun hall ↦ (isLeast_angleBound A).2 ⟨hθ, hall⟩⟩

/-- For `θ ∈ [0, π]`, `angleBound A ≤ θ` iff `cos θ` lower-bounds all normalized inner products
of pairs `(x - y, z - y)` with `x, y, z ∈ A`, `x ≠ y`, and `z ≠ y`. -/
theorem angleBound_le_iff_cos {d : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))} {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) Real.pi) :
    angleBound A ≤ θ ↔ ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x ≠ y → z ≠ y →
      Real.cos θ ≤ ⟪‖x - y‖⁻¹ • (x - y), ‖z - y‖⁻¹ • (z - y)⟫ := by
  rw [angleBound_le_iff hθ]
  exact forall₂_congr fun _ _ ↦ forall₂_congr fun _ _ ↦ forall₂_congr fun _ _ ↦
    forall₂_congr fun hxy hzy ↦ (cos_le_inner_normalize_iff_angle_le hθ hxy hzy).symm

/-- For `θ ∈ [0, π]`, `angleBound A ≤ θ` iff every pairwise distinct triple `x, y, z ∈ A`
satisfies `∠xyz ≤ θ`. -/
theorem angleBound_le_iff_pairwise_ne {d : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))} {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) Real.pi) :
    angleBound A ≤ θ ↔ ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x ≠ y → z ≠ y → x ≠ z →
      InnerProductGeometry.angle (x - y) (z - y) ≤ θ := by
  rw [angleBound_le_iff hθ]
  refine ⟨fun h x hx y hy z hz hxy hzy _ ↦ h x hx y hy z hz hxy hzy,
    fun h x hx y hy z hz hxy hzy ↦ ?_⟩
  by_cases hxz : x = z
  · subst hxz; rw [InnerProductGeometry.angle_self (sub_ne_zero.mpr hxy)]; exact hθ.1
  · exact h x hx y hy z hz hxy hzy hxz

/-- Monotonicity of `angleBound` under set inclusion `A ⊆ B`. -/
theorem angleBound_mono {d : ℕ} {A B : Set (EuclideanSpace ℝ (Fin d))} (hAB : A ⊆ B) :
    angleBound A ≤ angleBound B :=
  (angleBound_le_iff (angleBound_mem_Icc B)).mpr fun _ hx _ hy _ hz hxy hzy ↦
    angle_le_angleBound (hAB hx) (hAB hy) (hAB hz) hxy hzy

/-- Any subsingleton `A ⊆ ℝ^d` has `angleBound A = 0`. -/
theorem angleBound_eq_zero_of_subsingleton {d : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : A.Subsingleton) : angleBound A = 0 :=
  le_antisymm ((angleBound_le_iff ⟨le_rfl, Real.pi_pos.le⟩).mpr
    fun _ hx _ hy _ _ hxy ↦ False.elim (hxy (hA hx hy))) (angleBound_nonneg A)

@[simp, grind =]
theorem angleBound_empty (d : ℕ) : angleBound (∅ : Set (EuclideanSpace ℝ (Fin d))) = 0 :=
  angleBound_eq_zero_of_subsingleton Set.subsingleton_empty

@[simp, grind =]
theorem angleBound_singleton {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    angleBound ({x} : Set (EuclideanSpace ℝ (Fin d))) = 0 :=
  angleBound_eq_zero_of_subsingleton Set.subsingleton_singleton

@[simp, grind =]
theorem angleBound_pair {d : ℕ} (a b : EuclideanSpace ℝ (Fin d)) :
    angleBound ({a, b} : Set (EuclideanSpace ℝ (Fin d))) = 0 := by
  refine le_antisymm ?_ (angleBound_nonneg _)
  rw [angleBound_le_iff_pairwise_ne ⟨le_rfl, Real.pi_pos.le⟩]
  rintro x (rfl | rfl) y (rfl | rfl) z (rfl | rfl) hxy hzy hxz <;>
    first | exact False.elim (hxy rfl) | exact False.elim (hzy rfl) | exact False.elim (hxz rfl)

/-- Supremum characterization of `angleBound A` across all triples `x, y, z ∈ A` (`x ≠ y`, `z ≠ y`).
-/
theorem angleBound_eq_sSup {d : ℕ} (A : Set (EuclideanSpace ℝ (Fin d))) :
    angleBound A = sSup {α : ℝ | ∃ x ∈ A, ∃ y ∈ A, ∃ z ∈ A,
      x ≠ y ∧ z ≠ y ∧ InnerProductGeometry.angle (x - y) (z - y) = α} := by
  set S : Set ℝ := {α : ℝ | ∃ x ∈ A, ∃ y ∈ A, ∃ z ∈ A,
    x ≠ y ∧ z ≠ y ∧ InnerProductGeometry.angle (x - y) (z - y) = α}
  by_cases hsub : A.Subsingleton
  · have hS : S = ∅ := by
      ext α; simp only [S, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨x, hx, y, hy, _, _, hxy, -⟩; exact hxy (hsub hx hy)
    rw [angleBound_eq_zero_of_subsingleton hsub, hS, Real.sSup_empty]
  · obtain ⟨a, ha, b, hb, hab⟩ := Set.not_subsingleton_iff.mp hsub
    have h0S : (0 : ℝ) ∈ S := ⟨a, ha, b, hb, a, ha, hab, hab,
      InnerProductGeometry.angle_self (sub_ne_zero.mpr hab)⟩
    have hSne : S.Nonempty := ⟨0, h0S⟩
    have hSbdd : BddAbove S := ⟨Real.pi, by
      rintro _ ⟨_, _, _, _, _, _, -, -, rfl⟩; exact InnerProductGeometry.angle_le_pi _ _⟩
    refine le_antisymm ?_ (csSup_le hSne ?_)
    · refine (angleBound_le_iff ⟨le_csSup hSbdd h0S, csSup_le hSne (by
        rintro _ ⟨_, _, _, _, _, _, -, -, rfl⟩; exact InnerProductGeometry.angle_le_pi _ _)⟩).mpr ?_
      exact fun x hx y hy z hz hxy hzy ↦ le_csSup hSbdd ⟨x, hx, y, hy, z, hz, hxy, hzy, rfl⟩
    · rintro _ ⟨x, hx, y, hy, z, hz, hxy, hzy, rfl⟩; exact angle_le_angleBound hx hy hz hxy hzy

/-- `angleBound` is invariant under every affine isometric embedding `ℝ^{d₁} →ᵃⁱ[ℝ] ℝ^{d₂}`. -/
@[simp]
theorem angleBound_image_affineIsometry {d₁ d₂ : ℕ}
    (f : EuclideanSpace ℝ (Fin d₁) →ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d₂))
    (A : Set (EuclideanSpace ℝ (Fin d₁))) : angleBound (f '' A) = angleBound A := by
  have hsub : ∀ u v, f u - f v = f.linearIsometry (u - v) := fun u v ↦ (f.map_vsub u v).symm
  refine le_antisymm ?_ ?_
  · rw [angleBound_le_iff (angleBound_mem_Icc A)]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩ hxy hzy
    rw [hsub x y, hsub z y, f.linearIsometry.angle_map]
    exact angle_le_angleBound hx hy hz (fun h ↦ hxy (congrArg f h)) (fun h ↦ hzy (congrArg f h))
  · rw [angleBound_le_iff (angleBound_mem_Icc (f '' A))]
    intro x hx y hy z hz hxy hzy
    rw [← f.linearIsometry.angle_map (x - y) (z - y), ← hsub x y, ← hsub z y]
    exact angle_le_angleBound (Set.mem_image_of_mem f hx) (Set.mem_image_of_mem f hy)
      (Set.mem_image_of_mem f hz) (f.injective.ne hxy) (f.injective.ne hzy)

@[simp]
theorem angleBound_image_affineIsometryEquiv {d₁ d₂ : ℕ}
    (f : EuclideanSpace ℝ (Fin d₁) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d₂))
    (A : Set (EuclideanSpace ℝ (Fin d₁))) : angleBound (f '' A) = angleBound A :=
  angleBound_image_affineIsometry f.toAffineIsometry A

@[simp]
theorem angleBound_image_linearIsometry {d₁ d₂ : ℕ}
    (f : EuclideanSpace ℝ (Fin d₁) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d₂))
    (A : Set (EuclideanSpace ℝ (Fin d₁))) : angleBound (f '' A) = angleBound A :=
  angleBound_image_affineIsometry f.toAffineIsometry A

@[simp]
theorem angleBound_image_linearIsometryEquiv {d₁ d₂ : ℕ}
    (f : EuclideanSpace ℝ (Fin d₁) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d₂))
    (A : Set (EuclideanSpace ℝ (Fin d₁))) : angleBound (f '' A) = angleBound A :=
  angleBound_image_linearIsometry f.toLinearIsometry A

/-- Translation invariance of `angleBound` under vector addition `v +ᵥ ·`. -/
theorem angleBound_image_vadd {d : ℕ} (v : EuclideanSpace ℝ (Fin d))
    (A : Set (EuclideanSpace ℝ (Fin d))) : angleBound ((v +ᵥ ·) '' A) = angleBound A :=
  angleBound_image_affineIsometryEquiv
    (AffineIsometryEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin d)) v) A

/-- Left-translation invariance of `angleBound`. -/
theorem angleBound_image_add_left {d : ℕ} (v : EuclideanSpace ℝ (Fin d))
    (A : Set (EuclideanSpace ℝ (Fin d))) : angleBound ((v + ·) '' A) = angleBound A :=
  angleBound_image_vadd v A

/-- Right-translation invariance of `angleBound`. -/
theorem angleBound_image_add_right {d : ℕ} (v : EuclideanSpace ℝ (Fin d))
    (A : Set (EuclideanSpace ℝ (Fin d))) : angleBound ((· + v) '' A) = angleBound A := by
  simpa only [add_comm] using angleBound_image_add_left v A

/-- Invariance of `angleBound` under nonzero scalar dilation `r • ·` (`r ≠ 0`). -/
theorem angleBound_image_smul {d : ℕ} {r : ℝ} (hr : r ≠ 0)
    (A : Set (EuclideanSpace ℝ (Fin d))) : angleBound ((r • ·) '' A) = angleBound A := by
  refine le_antisymm ?_ ?_
  · rw [angleBound_le_iff (angleBound_mem_Icc A)]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩ hxy hzy
    rw [← smul_sub, ← smul_sub, InnerProductGeometry.angle_smul_smul hr]
    exact angle_le_angleBound hx hy hz (fun h ↦ hxy (congrArg (r • ·) h))
      (fun h ↦ hzy (congrArg (r • ·) h))
  · rw [angleBound_le_iff (angleBound_mem_Icc ((r • ·) '' A))]
    intro x hx y hy z hz hxy hzy
    rw [← InnerProductGeometry.angle_smul_smul hr (x - y) (z - y), smul_sub, smul_sub]
    exact angle_le_angleBound (Set.mem_image_of_mem (r • ·) hx)
      (Set.mem_image_of_mem (r • ·) hy) (Set.mem_image_of_mem (r • ·) hz)
      ((smul_right_injective _ hr).ne hxy) ((smul_right_injective _ hr).ne hzy)

/-- Benchmark check: the three standard basis vectors in `ℝ³` form an equilateral triangle with
`angleBound` equal to `π / 3`. -/
theorem angleBound_equilateral_stdSimplex :
    angleBound ({EuclideanSpace.single (0 : Fin 3) (1 : ℝ),
      EuclideanSpace.single (1 : Fin 3) (1 : ℝ),
      EuclideanSpace.single (2 : Fin 3) (1 : ℝ)} : Set (EuclideanSpace ℝ (Fin 3))) =
        Real.pi / 3 := by
  let e : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun i ↦ EuclideanSpace.single i (1 : ℝ)
  have hpair : ∀ i j k : Fin 3, i ≠ j → k ≠ j → i ≠ k →
      InnerProductGeometry.angle (e i - e j) (e k - e j) = Real.pi / 3 := by
    intro i j k hij hkj hik
    have hinner : ⟪e i - e j, e k - e j⟫ = 1 := by
      simp [e, inner_sub_left, inner_sub_right, EuclideanSpace.inner_single_right,
        hij.symm, hkj, hik.symm]
    have hnorm : ∀ a b : Fin 3, a ≠ b → ‖e a - e b‖ = Real.sqrt 2 := fun a b hab ↦ by
      rw [← Real.sqrt_sq (norm_nonneg _), norm_sub_pow_two_real]
      simp [e, EuclideanSpace.inner_single_right, hab]; norm_num
    rw [InnerProductGeometry.angle, hinner, hnorm i j hij, hnorm k j hkj,
      Real.mul_self_sqrt (by norm_num), show (1 : ℝ) / 2 = Real.cos (Real.pi / 3) by
        rw [Real.cos_pi_div_three],
      Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
  refine le_antisymm ?_ ?_
  · rw [angleBound_le_iff_pairwise_ne ⟨by positivity, by linarith [Real.pi_pos]⟩]
    have hmem : ∀ x ∈ ({e 0, e 1, e 2} : Set (EuclideanSpace ℝ (Fin 3))), ∃ i, x = e i := by
      rintro x (rfl | rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
    intro x hx y hy z hz hxy hzy hxz
    obtain ⟨i, rfl⟩ := hmem x hx; obtain ⟨j, rfl⟩ := hmem y hy; obtain ⟨k, rfl⟩ := hmem z hz
    exact (hpair i j k (fun h ↦ hxy (congrArg e h)) (fun h ↦ hzy (congrArg e h))
      (fun h ↦ hxz (congrArg e h))).le
  · have hne01 : e 0 ≠ e 1 := fun h ↦ by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h; simp [e] at h0
    have hne21 : e 2 ≠ e 1 := fun h ↦ by
      have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h; simp [e] at h2
    have h012 := angle_le_angleBound (A := {e 0, e 1, e 2}) (x := e 0) (y := e 1) (z := e 2)
      (Set.mem_insert _ _) (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))) hne01 hne21
    rwa [hpair 0 1 2 (by decide) (by decide) (by decide)] at h012

/-- Benchmark check: three collinear points `{-e₀, 0, e₀}` in `ℝ^d` (`d ≥ 1`) have `angleBound = π`.
-/
theorem angleBound_collinear_triple {d : ℕ} (hd : 1 ≤ d) :
    let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
    angleBound ({-e₀, 0, e₀} : Set (EuclideanSpace ℝ (Fin d))) = Real.pi := by
  intro e₀
  have he0 : e₀ ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, hd⟩) h; simp [e₀] at h0
  refine le_antisymm (angleBound_le_pi _) ?_
  have hle := angle_le_angleBound (A := {-e₀, 0, e₀}) (x := e₀) (y := 0) (z := -e₀)
    (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) (Set.mem_insert _ _) he0 (neg_ne_zero.mpr he0)
  simpa only [sub_zero, InnerProductGeometry.angle_self_neg_of_ne_zero he0] using hle

end AngleBound

/-! ### Critical Simplex Angle `theta` and Spherical Jung Half-Angle `eta` -/

section ThetaAndEta

/-- The critical regular-simplex angle `θ_d = arccos (-1 / d)`. -/
def theta (d : ℕ) : ℝ := Real.arccos (-(1 : ℝ) / d)

theorem theta_def (d : ℕ) : theta d = Real.arccos (-(1 : ℝ) / d) := by rfl

@[simp, grind =] theorem theta_one : theta 1 = Real.pi := by simp [theta]

/-- Explicit evaluation `theta 2 = 2 * π / 3`. -/
theorem theta_two : theta 2 = 2 * Real.pi / 3 := by
  rw [theta, show -(1 : ℝ) / (2 : ℕ) = Real.cos (2 * Real.pi / 3) by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]; norm_num,
    Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]

private theorem neg_one_div_mem_Icc {d : ℕ} (hd : 1 ≤ d) :
    -(1 : ℝ) / d ∈ Set.Icc (-1 : ℝ) 1 := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (Nat.succ_le_iff.mp hd)
  exact ⟨by rw [neg_div, neg_le_neg_iff, div_le_one hd_pos]; exact_mod_cast hd,
    (div_nonpos_of_nonpos_of_nonneg (by norm_num) hd_pos.le).trans zero_le_one⟩

@[simp] theorem cos_theta {d : ℕ} (hd : 1 ≤ d) : Real.cos (theta d) = -(1 : ℝ) / d :=
  Real.cos_arccos (neg_one_div_mem_Icc hd).1 (neg_one_div_mem_Icc hd).2

/-- For every `d : ℕ`, `0 ≤ theta d`. -/
theorem theta_nonneg (d : ℕ) : 0 ≤ theta d := Real.arccos_nonneg _

/-- For every `d : ℕ`, `theta d ≤ π`. -/
theorem theta_le_pi (d : ℕ) : theta d ≤ Real.pi := Real.arccos_le_pi _

/-- For every `d : ℕ`, `theta d ∈ [0, π]`. -/
theorem theta_mem_Icc (d : ℕ) : theta d ∈ Set.Icc (0 : ℝ) Real.pi :=
  ⟨theta_nonneg d, theta_le_pi d⟩

/-- For `d ≥ 1`, `π / 2 < theta d`. -/
theorem pi_div_two_lt_theta {d : ℕ} (hd : 1 ≤ d) : Real.pi / 2 < theta d := by
  rw [theta, Real.pi_div_two_lt_arccos]
  exact div_neg_of_neg_of_pos neg_one_lt_zero (by exact_mod_cast hd)

/-- For `d ≥ 2`, `theta d ∈ (π / 2, π)`. -/
theorem theta_mem_Ioo {d : ℕ} (hd : 2 ≤ d) : theta d ∈ Set.Ioo (Real.pi / 2) Real.pi := by
  refine ⟨pi_div_two_lt_theta (by omega), ?_⟩
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  rw [theta, ← Real.arccos_neg_one]
  refine Real.strictAntiOn_arccos ⟨by norm_num, by norm_num⟩ (neg_one_div_mem_Icc (by omega)) ?_
  rw [neg_div, neg_lt_neg_iff, div_lt_one (by positivity)]; linarith

/-- `theta` is strictly decreasing on `{d : ℕ | 1 ≤ d}`. -/
theorem theta_strictAntiOn : StrictAntiOn theta (Set.Ici 1) := by
  intro d₁ hd₁ d₂ hd₂ hlt
  have h1 : (0 : ℝ) < d₁ := by exact_mod_cast (show 0 < d₁ from hd₁)
  refine Real.strictAntiOn_arccos (neg_one_div_mem_Icc hd₁) (neg_one_div_mem_Icc hd₂) ?_
  rw [neg_div, neg_div, neg_lt_neg_iff]
  exact one_div_lt_one_div_of_lt h1 (by exact_mod_cast hlt)

/-- For `d ≥ 1`, `theta (d + 1) < theta d`. -/
theorem theta_succ_lt {d : ℕ} (hd : 1 ≤ d) : theta (d + 1) < theta d :=
  theta_strictAntiOn hd (show 1 ≤ d + 1 by omega) (Nat.lt_succ_self d)

/-- As `d → ∞`, `theta d → π / 2`. -/
theorem tendsto_theta_atTop : Tendsto theta atTop (𝓝 (Real.pi / 2)) := by
  rw [← Real.arccos_zero]
  exact (Real.continuous_arccos.tendsto 0).comp
    ((tendsto_const_nhds (x := (-1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)

/-- Half-angle identity `sin (theta d / 2) = √((d + 1) / (2 * d))` for `d ≥ 1`. -/
theorem sin_theta_div_two {d : ℕ} (hd : 1 ≤ d) :
    Real.sin (theta d / 2) = Real.sqrt ((d + 1 : ℝ) / (2 * d)) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hnonneg : 0 ≤ Real.sin (theta d / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (div_nonneg (theta_nonneg d) two_pos.le)
      (by linarith [theta_le_pi d, Real.pi_pos])
  have hcos : Real.cos (theta d) = 1 - 2 * Real.sin (theta d / 2) ^ 2 := by
    conv_lhs => rw [show theta d = 2 * (theta d / 2) by ring, Real.cos_two_mul']
    linarith [Real.sin_sq_add_cos_sq (theta d / 2)]
  rw [cos_theta hd] at hcos
  have hsq : Real.sin (theta d / 2) ^ 2 = (d + 1 : ℝ) / (2 * d) := by
    field_simp [hd_pos.ne'] at hcos ⊢; linarith
  rw [← Real.sqrt_sq hnonneg, hsq]

/-- For `d ≥ 1`, `0 < sin (theta d / 2)`. -/
theorem sin_theta_div_two_pos {d : ℕ} (hd : 1 ≤ d) : 0 < Real.sin (theta d / 2) := by
  rw [sin_theta_div_two hd]; have : (0 : ℝ) < d := by exact_mod_cast hd
  positivity

/-- Spherical Jung half-angle `η_d(θ) = arcsin (sin (θ / 2) / sin (theta d / 2))`. -/
def eta (d : ℕ) (θ : ℝ) : ℝ := Real.arcsin (Real.sin (θ / 2) / Real.sin (theta d / 2))

theorem eta_def (d : ℕ) (θ : ℝ) :
    eta d θ = Real.arcsin (Real.sin (θ / 2) / Real.sin (theta d / 2)) := by rfl

private lemma sin_div_sin_theta_mem_Icc {d : ℕ} (hd : 1 ≤ d) {θ : ℝ}
    (hθ₀ : 0 ≤ θ) (hθ : θ ≤ theta d) :
    Real.sin (θ / 2) / Real.sin (theta d / 2) ∈ Set.Icc (0 : ℝ) 1 := by
  have hspos := sin_theta_div_two_pos hd
  have hnum_nonneg : 0 ≤ Real.sin (θ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [theta_le_pi d, Real.pi_pos])
  have hle : Real.sin (θ / 2) ≤ Real.sin (theta d / 2) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
      (by linarith [theta_le_pi d]) (by linarith)
  exact ⟨div_nonneg hnum_nonneg hspos.le, (div_le_one hspos).mpr hle⟩

/-- For `d ≥ 1` and `0 ≤ θ ≤ theta d`, `sin (eta d θ) = sin (θ / 2) / sin (theta d / 2)`. -/
theorem sin_eta {d : ℕ} (hd : 1 ≤ d) {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ : θ ≤ theta d) :
    Real.sin (eta d θ) = Real.sin (θ / 2) / Real.sin (theta d / 2) := by
  have hm := sin_div_sin_theta_mem_Icc hd hθ₀ hθ
  exact Real.sin_arcsin (by linarith [hm.1]) hm.2

/-- Inversion formula recovering `θ` from `eta d θ` when `d ≥ 1` and `0 ≤ θ ≤ theta d`. -/
theorem two_mul_arcsin_sin_theta_mul_sin_eta {d : ℕ} (hd : 1 ≤ d) {θ : ℝ}
    (hθ₀ : 0 ≤ θ) (hθ : θ ≤ theta d) :
    2 * Real.arcsin (Real.sin (theta d / 2) * Real.sin (eta d θ)) = θ := by
  rw [sin_eta hd hθ₀ hθ, mul_div_cancel₀ _ (sin_theta_div_two_pos hd).ne',
    Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [theta_le_pi d])]; ring

/-- For `d ≥ 1` and `0 < θ < theta d`, `eta d θ ∈ (0, π / 2)`. -/
theorem eta_mem_Ioo {d : ℕ} (hd : 1 ≤ d) {θ : ℝ} (hθ₀ : 0 < θ) (hθ : θ < theta d) :
    eta d θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2) := by
  have hspos := sin_theta_div_two_pos hd
  have hnum_pos : 0 < Real.sin (θ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [theta_le_pi d, Real.pi_pos])
  have hlt : Real.sin (θ / 2) < Real.sin (theta d / 2) :=
    Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], by linarith [theta_le_pi d]⟩
      ⟨by linarith [theta_nonneg d, Real.pi_pos], by linarith [theta_le_pi d]⟩ (by linarith)
  have hdiv_pos : 0 < Real.sin (θ / 2) / Real.sin (theta d / 2) := div_pos hnum_pos hspos
  have hdiv_lt : Real.sin (θ / 2) / Real.sin (theta d / 2) < 1 := (div_lt_one hspos).mpr hlt
  rw [eta_def]; constructor
  · rw [← Real.arcsin_zero]
    exact Real.strictMonoOn_arcsin ⟨by norm_num, by norm_num⟩ ⟨by linarith, hdiv_lt.le⟩ hdiv_pos
  · rw [← Real.arcsin_one]
    exact Real.strictMonoOn_arcsin ⟨by linarith, hdiv_lt.le⟩ ⟨by norm_num, by norm_num⟩ hdiv_lt

/-- For `d ≥ 1`, `eta d` is strictly increasing on `[0, theta d]`. -/
theorem eta_strictMonoOn {d : ℕ} (hd : 1 ≤ d) : StrictMonoOn (eta d) (Set.Icc 0 (theta d)) := by
  intro θ₁ h1 θ₂ h2 hlt
  have hsin_lt : Real.sin (θ₁ / 2) < Real.sin (θ₂ / 2) :=
    Real.strictMonoOn_sin ⟨by linarith [h1.1, Real.pi_pos], by linarith [h1.2, theta_le_pi d]⟩
      ⟨by linarith [h2.1, Real.pi_pos], by linarith [h2.2, theta_le_pi d]⟩ (by linarith)
  have hm1 := sin_div_sin_theta_mem_Icc hd h1.1 h1.2
  have hm2 := sin_div_sin_theta_mem_Icc hd h2.1 h2.2
  exact Real.strictMonoOn_arcsin ⟨by linarith [hm1.1], hm1.2⟩ ⟨by linarith [hm2.1], hm2.2⟩
    (div_lt_div_of_pos_right hsin_lt (sin_theta_div_two_pos hd))

/-- For `d ≥ 1` and `0 ≤ θ₁ < θ₂ ≤ theta d`, `eta d θ₁ < eta d θ₂`. -/
theorem eta_strictMono {d : ℕ} (hd : 1 ≤ d) {θ₁ θ₂ : ℝ}
    (h1 : 0 ≤ θ₁) (h2 : θ₂ ≤ theta d) (hlt : θ₁ < θ₂) : eta d θ₁ < eta d θ₂ :=
  eta_strictMonoOn hd ⟨h1, hlt.le.trans h2⟩ ⟨h1.trans hlt.le, h2⟩ hlt

/-- For `d ≥ 1` and `0 < θ ≤ theta (d + 1)`, `eta d θ < eta (d + 1) θ`. -/
theorem eta_lt_eta_succ {d : ℕ} (hd : 1 ≤ d) {θ : ℝ}
    (hθ₀ : 0 < θ) (hθ : θ ≤ theta (d + 1)) : eta d θ < eta (d + 1) θ := by
  have htd := theta_succ_lt hd
  have hnum_pos : 0 < Real.sin (θ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [theta_le_pi (d + 1), Real.pi_pos])
  have hden_lt : Real.sin (theta (d + 1) / 2) < Real.sin (theta d / 2) :=
    Real.strictMonoOn_sin
      ⟨by linarith [theta_nonneg (d + 1), Real.pi_pos], by linarith [theta_le_pi (d + 1)]⟩
      ⟨by linarith [theta_nonneg d, Real.pi_pos], by linarith [theta_le_pi d]⟩ (by linarith)
  have hm1 := sin_div_sin_theta_mem_Icc hd hθ₀.le (hθ.trans htd.le)
  have hm2 := sin_div_sin_theta_mem_Icc (by omega : 1 ≤ d + 1) hθ₀.le hθ
  exact Real.strictMonoOn_arcsin ⟨by linarith [hm1.1], hm1.2⟩ ⟨by linarith [hm2.1], hm2.2⟩
    (div_lt_div_of_pos_left hnum_pos (sin_theta_div_two_pos (by omega)) hden_lt)

end ThetaAndEta

/-! ### Circular Cones and Spherical Cone Curvature -/

section ConeAndCurvature

/-- The circular cone `C_{u, η} = {x ∈ ℝ^{d + 1} | ‖u‖ * ‖x‖ * cos η ≤ ⟪u, x⟫}` of half-angle `η`
about `u`. -/
def cone {d : ℕ} (u : EuclideanSpace ℝ (Fin (d + 1))) (η : ℝ) :
    Set (EuclideanSpace ℝ (Fin (d + 1))) := {x | ‖u‖ * ‖x‖ * Real.cos η ≤ ⟪u, x⟫}

theorem cone_def {d : ℕ} (u : EuclideanSpace ℝ (Fin (d + 1))) (η : ℝ) :
    cone u η = {x : EuclideanSpace ℝ (Fin (d + 1)) | ‖u‖ * ‖x‖ * Real.cos η ≤ ⟪u, x⟫} := by rfl

@[simp, grind =] theorem mem_cone_iff {d : ℕ} {u x : EuclideanSpace ℝ (Fin (d + 1))} {η : ℝ} :
    x ∈ cone u η ↔ ‖u‖ * ‖x‖ * Real.cos η ≤ ⟪u, x⟫ := Iff.rfl

/-- The apex `0` belongs to every circular cone `cone u η`. -/
theorem zero_mem_cone {d : ℕ} (u : EuclideanSpace ℝ (Fin (d + 1))) (η : ℝ) :
    (0 : EuclideanSpace ℝ (Fin (d + 1))) ∈ cone u η := by simp [cone]

/-- Every circular cone `cone u η` is closed under nonnegative scalar multiplication. -/
theorem smul_mem_cone {d : ℕ} {u x : EuclideanSpace ℝ (Fin (d + 1))} {η r : ℝ}
    (hr : 0 ≤ r) (hx : x ∈ cone u η) : r • x ∈ cone u η := by
  rw [mem_cone_iff] at hx ⊢
  rw [norm_smul, Real.norm_of_nonneg hr, real_inner_smul_right]; nlinarith

/-- Scaling the axis `u` by `r > 0` leaves `cone u η` unchanged. -/
theorem cone_smul_left {d : ℕ} (u : EuclideanSpace ℝ (Fin (d + 1))) (η : ℝ) {r : ℝ}
    (hr : 0 < r) : cone (r • u) η = cone u η := by
  ext x; simp only [mem_cone_iff, norm_smul, Real.norm_of_nonneg hr.le, real_inner_smul_left]
  exact ⟨fun h ↦ le_of_mul_le_mul_left (a := r) (by linarith) hr, fun h ↦ by nlinarith⟩

/-- Whenever `0 ≤ cos η`, the circular cone `cone u η` is convex. -/
theorem convex_cone {d : ℕ} (u : EuclideanSpace ℝ (Fin (d + 1))) {η : ℝ}
    (hη : 0 ≤ Real.cos η) : Convex ℝ (cone u η) := by
  intro x hx y hy a b ha hb _; rw [mem_cone_iff] at hx hy ⊢
  have hnorm : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ :=
    (norm_add_le _ _).trans_eq (by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
  have huc : 0 ≤ ‖u‖ * Real.cos η := mul_nonneg (norm_nonneg u) hη
  have h2 := add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]; nlinarith

/-- For `η ∈ [0, π]` and unit vectors `u, x ∈ S^d`, `x ∈ cone u η` iff the spherical distance
between `u` and `x` is at most `η`. -/
theorem coe_mem_cone_iff_sphericalDist_le {d : ℕ}
    (u x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) {η : ℝ}
    (hη : η ∈ Set.Icc (0 : ℝ) Real.pi) :
    (x : EuclideanSpace ℝ (Fin (d + 1))) ∈ cone (u : EuclideanSpace ℝ (Fin (d + 1))) η ↔
      Metric.sphericalDist u x ≤ η := by
  rw [mem_cone_iff, norm_eq_of_mem_sphere u, norm_eq_of_mem_sphere x, one_mul, one_mul,
    ← Metric.cos_sphericalDist u x]
  exact Real.strictAntiOn_cos.le_iff_ge hη
    ⟨Metric.sphericalDist_nonneg u x, Metric.sphericalDist_le_pi u x⟩

/-- Normalized outward-normal spherical cap measure (zeroth vertex curvature) `f_d(η)`. -/
def coneCurvature (d : ℕ) (η : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..Real.pi, Real.sin t ^ (d - 1))⁻¹ *
    ∫ t in (0 : ℝ)..(Real.pi / 2 - η), Real.sin t ^ (d - 1)

theorem coneCurvature_def (d : ℕ) (η : ℝ) :
    coneCurvature d η = (∫ t in (0 : ℝ)..Real.pi, Real.sin t ^ (d - 1))⁻¹ *
      ∫ t in (0 : ℝ)..(Real.pi / 2 - η), Real.sin t ^ (d - 1) := by rfl

private lemma intervalIntegrable_sin_pow (k : ℕ) (a b : ℝ) :
    IntervalIntegrable (fun t ↦ Real.sin t ^ k) volume a b :=
  (Real.continuous_sin.pow k).intervalIntegrable a b

private lemma integral_sin_pow_pos (k : ℕ) {a : ℝ} (ha0 : 0 < a) (hapi : a ≤ Real.pi) :
    0 < ∫ t in (0 : ℝ)..a, Real.sin t ^ k :=
  intervalIntegral.intervalIntegral_pos_of_pos_on (intervalIntegrable_sin_pow k 0 a)
    (fun _ ht ↦ pow_pos (Real.sin_pos_of_pos_of_lt_pi ht.1 (ht.2.trans_le hapi)) k) ha0

/-- For every `d : ℕ` and `η ∈ (0, π / 2)`, `0 < coneCurvature d η`. -/
theorem coneCurvature_pos {d : ℕ} {η : ℝ} (hη : η ∈ Set.Ioo (0 : ℝ) (Real.pi / 2)) :
    0 < coneCurvature d η := by
  rw [coneCurvature_def]
  exact mul_pos (inv_pos.mpr (integral_sin_pow_pos (d - 1) Real.pi_pos le_rfl))
    (integral_sin_pow_pos (d - 1) (by linarith [hη.2]) (by linarith [hη.1, Real.pi_pos]))

/-- Outward unit normals to `cone u η` (`u ≠ 0`, `η ∈ [0, π / 2]`) form the closed spherical cap
`{x ∈ S^d | sin η ≤ ⟪x, -(‖u‖⁻¹ • u)⟫}`. -/
theorem forall_mem_cone_inner_nonpos_iff {d : ℕ} {u : EuclideanSpace ℝ (Fin (d + 1))}
    (hu : u ≠ 0) {η : ℝ} (hη : η ∈ Set.Icc (0 : ℝ) (Real.pi / 2))
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    (∀ z ∈ cone u η, ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), z⟫ ≤ 0) ↔
      Real.sin η ≤ ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), -(‖u‖⁻¹ • u)⟫ := by
  let E := EuclideanSpace ℝ (Fin (d + 1))
  have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu
  obtain ⟨e, he_def⟩ : ∃ e : E, e = ‖u‖⁻¹ • u := ⟨_, rfl⟩
  have he_norm : ‖e‖ = 1 := by
    rw [he_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hun.le), inv_mul_cancel₀ hun.ne']
  let es : Metric.sphere (0 : E) 1 := ⟨e, mem_sphere_zero_iff_norm.mpr he_norm⟩
  have hsin_nonneg : 0 ≤ Real.sin η :=
    Real.sin_nonneg_of_nonneg_of_le_pi hη.1 (by linarith [hη.2, Real.pi_pos])
  have hcone_e : cone u η = cone e η := by
    conv_lhs => rw [show u = ‖u‖ • e by simp [he_def, smul_smul, mul_inv_cancel₀ hun.ne']]
    exact cone_smul_left e η hun
  rw [hcone_e, ← he_def]
  refine ⟨fun hall ↦ ?_, fun hcap z hz ↦ ?_⟩
  · obtain ⟨c, hc_def⟩ : ∃ c : ℝ, c = ⟪(x : E), e⟫ := ⟨_, rfl⟩
    obtain ⟨w, hw_def⟩ : ∃ w : E, w = (x : E) - c • e := ⟨_, rfl⟩
    have hwe : ⟪w, e⟫ = 0 := by
      rw [hw_def, hc_def, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
        he_norm]; ring
    have hx_decomp : (x : E) = c • e + w := by simp [hw_def]
    have hcw_sq : c ^ 2 + ‖w‖ ^ 2 = 1 := by
      have h1 : ‖(x : E)‖ ^ 2 = 1 := by rw [norm_eq_of_mem_sphere x, one_pow]
      rwa [hx_decomp, norm_add_sq_real, real_inner_smul_left, real_inner_comm w e, hwe,
        mul_zero, mul_zero, add_zero, norm_smul, he_norm, mul_one, Real.norm_eq_abs, sq_abs] at h1
    have hc_nonpos : c ≤ 0 := hc_def ▸ hall e (by
      rw [mem_cone_iff, he_norm, one_mul, one_mul, real_inner_self_eq_norm_sq, he_norm, one_pow]
      exact Real.cos_le_one η)
    rw [inner_neg_right, ← hc_def]
    by_cases hw0 : w = 0
    · have hc1 : c ^ 2 = 1 := by simpa [hw0] using hcw_sq
      have hc_eq : c = -1 := by nlinarith
      rw [hc_eq, neg_neg]; exact Real.sin_le_one η
    · have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      obtain ⟨w₀, hw0_def⟩ : ∃ w₀ : E, w₀ = ‖w‖⁻¹ • w := ⟨_, rfl⟩
      have hw0_norm : ‖w₀‖ = 1 := by
        rw [hw0_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hwn.le),
          inv_mul_cancel₀ hwn.ne']
      have hw0_orth : ⟪e, w₀⟫ = 0 := by
        rw [hw0_def, real_inner_smul_right, real_inner_comm, hwe, mul_zero]
      have hz_norm : ‖Real.cos η • e + Real.sin η • w₀‖ = 1 :=
        TauCeti.norm_cos_smul_add_sin_smul es ⟨w₀, mem_sphere_zero_iff_norm.mpr hw0_norm⟩
          hw0_orth η
      have hz_mem : Real.cos η • e + Real.sin η • w₀ ∈ cone e η := by
        rw [mem_cone_iff, he_norm, hz_norm, one_mul, one_mul, inner_add_right,
          real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq, he_norm,
          one_pow, mul_one, hw0_orth, mul_zero, add_zero]
      have hxz : ⟪(x : E), Real.cos η • e + Real.sin η • w₀⟫ =
          c * Real.cos η + ‖w‖ * Real.sin η := by
        have hww0 : ⟪w, w₀⟫ = ‖w‖ := by
          rw [hw0_def, real_inner_smul_right, real_inner_self_eq_norm_sq]; field_simp [hwn.ne']
        simp only [hx_decomp, inner_add_left, inner_add_right, real_inner_smul_left,
          real_inner_smul_right, real_inner_self_eq_norm_sq, he_norm, hw0_orth, hwe, hww0]; ring
      have hmul : ‖w‖ * Real.sin η ≤ (-c) * Real.cos η := by linarith [hxz ▸ hall _ hz_mem]
      have hsq := pow_le_pow_left₀ (mul_nonneg (norm_nonneg w) hsin_nonneg) hmul 2
      have hcsq : Real.sin η ^ 2 ≤ (-c) ^ 2 := by
        nlinarith [hcw_sq, Real.cos_sq_add_sin_sq η, hsq]
      exact (sq_le_sq₀ hsin_nonneg (by linarith)).mp hcsq
  · by_cases hz0 : z = 0
    · simp [hz0]
    · have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      let zs : Metric.sphere (0 : E) 1 := ⟨‖z‖⁻¹ • z, by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hzn.le),
          inv_mul_cancel₀ hzn.ne']⟩
      have hdist_ez : Metric.sphericalDist es zs ≤ η :=
        (coe_mem_cone_iff_sphericalDist_le es zs ⟨hη.1, by linarith [hη.2, Real.pi_pos]⟩).mp
          (smul_mem_cone (inv_nonneg.mpr hzn.le) hz)
      have hdist_xne : Metric.sphericalDist x (-es) ≤ Real.pi / 2 - η :=
        (Real.strictAntiOn_cos.le_iff_ge ⟨by linarith [hη.2], by linarith [hη.1, Real.pi_pos]⟩
          ⟨Metric.sphericalDist_nonneg _ _, Metric.sphericalDist_le_pi _ _⟩).mp
          (by rw [Metric.cos_sphericalDist, Real.cos_pi_div_two_sub]; exact hcap)
      have htri := Metric.sphericalDist_triangle x zs es
      rw [Metric.sphericalDist_comm zs es] at htri
      rw [Metric.sphericalDist_neg_right] at hdist_xne
      have hinner_nonpos : ⟪(x : E), (zs : E)⟫ ≤ 0 := by
        rw [← Metric.cos_sphericalDist]
        exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith)
          (by linarith [Metric.sphericalDist_le_pi x zs, Real.pi_pos])
      rw [show z = ‖z‖ • (zs : E) by simp [zs, smul_smul, mul_inv_cancel₀ hzn.ne'],
        real_inner_smul_right]
      exact mul_nonpos_of_nonneg_of_nonpos hzn.le hinner_nonpos

private lemma toSphere_univ_eq_roundSphereVolume {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {n : ℕ} (hV : Module.finrank ℝ V = n + 1) :
    (volume : Measure V).toSphere Set.univ = ENNReal.ofReal (TauCeti.roundSphereVolume n) := by
  rw [TauCeti.toSphere_volume_eq_comap_euclideanHausdorffMeasure,
    (MeasurableEmbedding.subtype_coe Metric.isClosed_sphere.measurableSet).comap_apply,
    image_univ, Subtype.range_coe, hV, Nat.add_sub_cancel,
    TauCeti.euclideanHausdorffMeasure_sphere_eq_ofReal_roundSphereVolume hV]

private lemma toSphere_orthogonal_univ {d : ℕ} (hd : 1 ≤ d)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    (volume : Measure (ℝ ∙ (p : EuclideanSpace ℝ (Fin (d + 1))))ᗮ).toSphere Set.univ =
      ENNReal.ofReal (TauCeti.roundSphereVolume (d - 1)) := by
  have hp0 : (p : EuclideanSpace ℝ (Fin (d + 1))) ≠ 0 := fun h ↦ by
    have hn := norm_eq_of_mem_sphere p; rw [h, norm_zero] at hn; exact zero_ne_one hn
  refine toSphere_univ_eq_roundSphereVolume ?_
  have h := (ℝ ∙ (p : EuclideanSpace ℝ (Fin (d + 1)))).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton hp0, finrank_euclideanSpace_fin] at h; omega

private lemma roundSphereVolume_eq_mul_integral_sin {d : ℕ} (hd : 1 ≤ d) :
    TauCeti.roundSphereVolume d =
      TauCeti.roundSphereVolume (d - 1) * ∫ t in (0 : ℝ)..Real.pi, Real.sin t ^ (d - 1) := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) = d + 1 :=
    finrank_euclideanSpace_fin
  let p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 :=
    ⟨EuclideanSpace.single 0 (1 : ℝ), by rw [mem_sphere_zero_iff_norm, PiLp.norm_single, norm_one]⟩
  have huniv_rhs : (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere Set.univ =
      ENNReal.ofReal (TauCeti.roundSphereVolume (d - 1) *
        ∫ t in (0 : ℝ)..Real.pi, Real.sin t ^ (d - 1)) := by
    rw [← lintegral_one,
      Metric.lintegral_toSphere_eq_lintegral_polar (by rw [hfin]; omega) p measurable_const]
    have hsub : Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) - 2 = d - 1 := by
      rw [hfin]; omega
    simp_rw [hsub, mul_one]
    have hint_eq : ∫⁻ t in Ioo (0 : ℝ) Real.pi, ENNReal.ofReal (Real.sin t ^ (d - 1)) =
        ENNReal.ofReal (∫ t in (0 : ℝ)..Real.pi, Real.sin t ^ (d - 1)) := by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
        ← ofReal_integral_eq_lintegral_ofReal (intervalIntegrable_sin_pow (d - 1) 0 Real.pi).1
          (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦
            pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ht.1.le ht.2) _),
        ← intervalIntegral.integral_of_le Real.pi_pos.le]
    simp_rw [hint_eq]
    rw [lintegral_const, toSphere_orthogonal_univ hd p, mul_comm,
      ← ENNReal.ofReal_mul (TauCeti.roundSphereVolume_pos _).le]
  have htr := congrArg ENNReal.toReal
    ((toSphere_univ_eq_roundSphereVolume hfin).symm.trans huniv_rhs)
  rwa [ENNReal.toReal_ofReal (TauCeti.roundSphereVolume_pos d).le,
    ENNReal.toReal_ofReal (mul_nonneg (TauCeti.roundSphereVolume_pos (d - 1)).le
      (integral_sin_pow_pos (d - 1) Real.pi_pos le_rfl).le)] at htr

private lemma toSphere_cap_eq_roundSphereVolume_mul_integral {d : ℕ} (hd : 1 ≤ d)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) {α : ℝ}
    (hα0 : 0 ≤ α) (hαpi : α < Real.pi) :
    ((volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere
      {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 |
        Real.cos α ≤ ⟪(x : EuclideanSpace ℝ (Fin (d + 1))),
          (p : EuclideanSpace ℝ (Fin (d + 1)))⟫}) =
      ENNReal.ofReal (TauCeti.roundSphereVolume (d - 1) *
        ∫ t in (0 : ℝ)..α, Real.sin t ^ (d - 1)) := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) = d + 1 :=
    finrank_euclideanSpace_fin
  set s := Metric.closedSphericalCap (p : EuclideanSpace ℝ (Fin (d + 1))) (Real.cos α)
  have hs_meas : MeasurableSet s :=
    (Metric.isClosed_closedSphericalCap _ (Real.cos α)).measurableSet
  rw [← Metric.closedSphericalCap_def (p : EuclideanSpace ℝ (Fin (d + 1))) (Real.cos α),
    ← lintegral_indicator_one hs_meas,
    Metric.lintegral_toSphere_eq_lintegral_polar (by rw [hfin]; omega) p
      (measurable_one.indicator hs_meas)]
  have hsub_dim : Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) - 2 = d - 1 := by
    rw [hfin]; omega
  simp_rw [hsub_dim]
  have hinner_int : ∀ θ : Metric.sphere (0 : (ℝ ∙ (p : EuclideanSpace ℝ (Fin (d + 1))))ᗮ) 1,
      ∫⁻ t in Ioo (0 : ℝ) Real.pi,
          ENNReal.ofReal (Real.sin t ^ (d - 1)) * s.indicator 1 (Metric.polarSphere p (θ, t)) =
        ENNReal.ofReal (∫ t in (0 : ℝ)..α, Real.sin t ^ (d - 1)) := fun θ ↦ by
    have hset : Ioo (0 : ℝ) Real.pi ∩ Iic α = Ioc (0 : ℝ) α := by
      ext t; simp only [mem_inter_iff, mem_Ioo, mem_Iic, mem_Ioc]
      exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.trans_lt hαpi⟩, h.2⟩⟩
    have hcongr : ∫⁻ t in Ioo (0 : ℝ) Real.pi,
          ENNReal.ofReal (Real.sin t ^ (d - 1)) * s.indicator 1 (Metric.polarSphere p (θ, t)) =
        ∫⁻ t in Ioo (0 : ℝ) Real.pi,
          (Iic α).indicator (fun t ↦ ENNReal.ofReal (Real.sin t ^ (d - 1))) t :=
      setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
        have hmem : Metric.polarSphere p (θ, t) ∈ s ↔ t ≤ α := by
          rw [Metric.mem_closedSphericalCap, Metric.inner_polarSphere_self]
          exact Real.strictAntiOn_cos.le_iff_ge ⟨hα0, hαpi.le⟩ ⟨ht.1.le, ht.2.le⟩
        by_cases hta : t ≤ α
        · rw [indicator_of_mem (hmem.mpr hta), indicator_of_mem hta, Pi.one_apply, mul_one]
        · rw [indicator_of_notMem (mt hmem.mp hta), indicator_of_notMem hta, mul_zero]
    rw [hcongr, lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
      inter_comm, hset, ← ofReal_integral_eq_lintegral_ofReal
        (intervalIntegrable_sin_pow (d - 1) 0 α).1
        (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦
          pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ht.1.le (ht.2.trans hαpi.le)) _),
      ← intervalIntegral.integral_of_le hα0]
  simp_rw [hinner_int]
  rw [lintegral_const, toSphere_orthogonal_univ hd p, mul_comm,
    ← ENNReal.ofReal_mul (TauCeti.roundSphereVolume_pos _).le]

/-- Sphere-area ratio representation `f_d(η) = (ω_{d - 1} / ω_d) ∫_0^{π / 2 - η} sin^{d - 1} t dt`
for `d ≥ 1`. -/
theorem coneCurvature_eq_roundSphereVolume {d : ℕ} (hd : 1 ≤ d) (η : ℝ) :
    coneCurvature d η = (TauCeti.roundSphereVolume (d - 1) / TauCeti.roundSphereVolume d) *
      ∫ t in (0 : ℝ)..(Real.pi / 2 - η), Real.sin t ^ (d - 1) := by
  rw [coneCurvature_def, roundSphereVolume_eq_mul_integral_sin hd]
  field_simp [(TauCeti.roundSphereVolume_pos (d - 1)).ne',
    (integral_sin_pow_pos (d - 1) Real.pi_pos le_rfl).ne']

/-- Geometric normal-cap identity: for `d ≥ 1`, `u ≠ 0`, and `η ∈ [0, π / 2]`, `coneCurvature d η`
equals the fraction of `volume.toSphere` on `S^d` occupied by outward unit normals to `cone u η`. -/
theorem coneCurvature_eq_toSphere {d : ℕ} (hd : 1 ≤ d)
    {u : EuclideanSpace ℝ (Fin (d + 1))} (hu : u ≠ 0) {η : ℝ}
    (hη : η ∈ Set.Icc (0 : ℝ) (Real.pi / 2)) :
    coneCurvature d η =
      ((volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere Set.univ)⁻¹.toReal *
        ((volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere
          {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 |
            ∀ z ∈ cone u η, ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), z⟫ ≤ 0}).toReal := by
  have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu
  let p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 := ⟨-(‖u‖⁻¹ • u), by
    rw [mem_sphere_zero_iff_norm, norm_neg, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hun.le), inv_mul_cancel₀ hun.ne']⟩
  have hset : {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 |
        ∀ z ∈ cone u η, ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), z⟫ ≤ 0} =
      {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 |
        Real.cos (Real.pi / 2 - η) ≤
          ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), (p : EuclideanSpace ℝ (Fin (d + 1)))⟫} := by
    ext x; simp only [Set.mem_ofPred_eq, p, Real.cos_pi_div_two_sub]
    exact forall_mem_cone_inner_nonpos_iff hu hη x
  have hα0 : 0 ≤ Real.pi / 2 - η := by linarith [hη.2]
  have hαpi : Real.pi / 2 - η < Real.pi := by linarith [hη.1, Real.pi_pos]
  have hint_nonneg : 0 ≤ ∫ t in (0 : ℝ)..(Real.pi / 2 - η), Real.sin t ^ (d - 1) :=
    intervalIntegral.integral_nonneg hα0 fun t ht ↦
      pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (ht.2.trans hαpi.le)) _
  rw [hset, toSphere_univ_eq_roundSphereVolume finrank_euclideanSpace_fin,
    toSphere_cap_eq_roundSphereVolume_mul_integral hd p hα0 hαpi, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (TauCeti.roundSphereVolume_pos d).le,
    ENNReal.toReal_ofReal (mul_nonneg (TauCeti.roundSphereVolume_pos (d - 1)).le hint_nonneg),
    coneCurvature_eq_roundSphereVolume hd η]; ring

/-- Hausdorff surface-measure form of `coneCurvature_eq_toSphere` on `S^d ⊆ ℝ^{d + 1}`. -/
theorem coneCurvature_eq_hausdorff {d : ℕ} (hd : 1 ≤ d)
    {u : EuclideanSpace ℝ (Fin (d + 1))} (hu : u ≠ 0) {η : ℝ}
    (hη : η ∈ Set.Icc (0 : ℝ) (Real.pi / 2)) :
    coneCurvature d η = (TauCeti.roundSphereVolume d)⁻¹ *
      (μHE[d] {x : EuclideanSpace ℝ (Fin (d + 1)) |
        x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ∧
          ∀ z ∈ cone u η, ⟪x, z⟫ ≤ 0}).toReal := by
  let cap : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :=
    {x | ∀ z ∈ cone u η, ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), z⟫ ≤ 0}
  have himg : ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 →
        EuclideanSpace ℝ (Fin (d + 1))) '' cap =
      {x | x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ∧
        ∀ z ∈ cone u η, ⟪x, z⟫ ≤ 0} := by
    ext x; simp only [mem_image, Subtype.exists, exists_and_right, exists_eq_right,
      Set.mem_ofPred_eq, cap, exists_prop]
  rw [coneCurvature_eq_toSphere hd hu hη,
    toSphere_univ_eq_roundSphereVolume finrank_euclideanSpace_fin, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (TauCeti.roundSphereVolume_pos d).le]
  congr 2
  rw [TauCeti.toSphere_volume_eq_comap_euclideanHausdorffMeasure,
    (MeasurableEmbedding.subtype_coe Metric.isClosed_sphere.measurableSet).comap_apply,
    finrank_euclideanSpace_fin, Nat.add_sub_cancel, himg]

end ConeAndCurvature

/-! ### Dimensional and Angular Monotonicity -/

section Monotonicity

/-- For every `d : ℕ`, `coneCurvature d` is strictly decreasing on `[0, π / 2]`. -/
theorem coneCurvature_strictAntiOn_Icc (d : ℕ) :
    StrictAntiOn (coneCurvature d) (Set.Icc (0 : ℝ) (Real.pi / 2)) := by
  intro η₁ h₁ η₂ h₂ hlt; rw [coneCurvature_def, coneCurvature_def]
  refine mul_lt_mul_of_pos_left ?_ (inv_pos.mpr (integral_sin_pow_pos (d - 1) Real.pi_pos le_rfl))
  set a := Real.pi / 2 - η₂ with ha_def; set b := Real.pi / 2 - η₁ with hb_def
  have hab : a < b := by linarith
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_sin_pow (d - 1) 0 a) (intervalIntegrable_sin_pow (d - 1) a b)
  have hpos : 0 < ∫ t in a..b, Real.sin t ^ (d - 1) :=
    intervalIntegral.intervalIntegral_pos_of_pos_on (intervalIntegrable_sin_pow (d - 1) a b)
      (fun t ht ↦ pow_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith [h₂.2, ht.1, ha_def])
        (by linarith [h₁.1, ht.2, hb_def, Real.pi_pos])) (d - 1)) hab
  linarith

/-- Strict antitonicity of `coneCurvature d` in `η` on `(0, π / 2)`. -/
theorem coneCurvature_anti_eta {d : ℕ} {η₁ η₂ : ℝ}
    (h₁ : η₁ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2)) (h₂ : η₂ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2))
    (hlt : η₁ < η₂) : coneCurvature d η₂ < coneCurvature d η₁ :=
  coneCurvature_strictAntiOn_Icc d ⟨h₁.1.le, h₁.2.le⟩ ⟨h₂.1.le, h₂.2.le⟩ hlt

private lemma integral_sin_pow_zero_pi_split (k : ℕ) (a : ℝ) :
    ∫ t in (0 : ℝ)..Real.pi, Real.sin t ^ k =
      2 * (∫ t in (0 : ℝ)..a, Real.sin t ^ k) + ∫ t in a..(Real.pi - a), Real.sin t ^ k := by
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_sin_pow k 0 a) (intervalIntegrable_sin_pow k a (Real.pi - a))
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_sin_pow k 0 (Real.pi - a))
    (intervalIntegrable_sin_pow k (Real.pi - a) Real.pi)
  have hsym : ∫ t in (Real.pi - a)..Real.pi, Real.sin t ^ k =
      ∫ t in (0 : ℝ)..a, Real.sin t ^ k := by
    simpa only [Real.sin_pi_sub, sub_self, sub_sub_cancel] using
      intervalIntegral.integral_comp_sub_left (fun u ↦ Real.sin u ^ k) Real.pi
        (a := Real.pi - a) (b := Real.pi)
  linarith

/-- Strict dimensional antitonicity: for `d ≥ 1` and `η ∈ (0, π / 2)`,
`coneCurvature (d + 1) η < coneCurvature d η`. -/
theorem coneCurvature_anti_dim {d : ℕ} (hd : 1 ≤ d) {η : ℝ}
    (hη : η ∈ Set.Ioo (0 : ℝ) (Real.pi / 2)) :
    coneCurvature (d + 1) η < coneCurvature d η := by
  set a := Real.pi / 2 - η with ha_def
  have ha0 : 0 < a := by linarith [hη.2, ha_def]
  have ha_pi2 : a < Real.pi / 2 := by linarith [hη.1, ha_def]
  have ha_sub : a < Real.pi - a := by linarith
  have hsina_pos : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi ha0 (by linarith [Real.pi_pos])
  set I₀ := ∫ t in (0 : ℝ)..a, Real.sin t ^ (d - 1)
  set I₁ := ∫ t in (0 : ℝ)..a, Real.sin t ^ d
  set J₀ := ∫ s in a..(Real.pi - a), Real.sin s ^ (d - 1)
  set J₁ := ∫ s in a..(Real.pi - a), Real.sin s ^ d
  have hpow_succ : ∀ x : ℝ, Real.sin x ^ d = Real.sin x ^ (d - 1) * Real.sin x := fun x ↦ by
    rw [← pow_succ, show d - 1 + 1 = d by omega]
  have hI_cmp : I₁ < Real.sin a * I₀ := by
    have hdiff_pos : 0 < ∫ t in (0 : ℝ)..a,
        (Real.sin a * Real.sin t ^ (d - 1) - Real.sin t ^ d) := by
      refine intervalIntegral.intervalIntegral_pos_of_pos_on
        (((intervalIntegrable_sin_pow (d - 1) 0 a).const_mul (Real.sin a)).sub
          (intervalIntegrable_sin_pow d 0 a)) (fun t ht ↦ ?_) ha0
      have hst_pos := pow_pos (Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, ha_pi2]))
        (d - 1)
      have hst_lt := Real.strictMonoOn_sin ⟨by linarith [ht.1, Real.pi_pos],
        by linarith [ht.2, ha_pi2]⟩ ⟨by linarith [Real.pi_pos], ha_pi2.le⟩ ht.2
      rw [hpow_succ t]; nlinarith
    rw [intervalIntegral.integral_sub (f := fun t ↦ Real.sin a * Real.sin t ^ (d - 1))
      (g := fun t ↦ Real.sin t ^ d)
      ((intervalIntegrable_sin_pow (d - 1) 0 a).const_mul (Real.sin a))
      (intervalIntegrable_sin_pow d 0 a), intervalIntegral.integral_const_mul] at hdiff_pos
    linarith
  have hJ_cmp : Real.sin a * J₀ < J₁ := by
    have hdiff_pos : 0 < ∫ s in a..(Real.pi - a),
        (Real.sin s ^ d - Real.sin a * Real.sin s ^ (d - 1)) := by
      refine intervalIntegral.intervalIntegral_pos_of_pos_on
        ((intervalIntegrable_sin_pow d a (Real.pi - a)).sub
          ((intervalIntegrable_sin_pow (d - 1) a (Real.pi - a)).const_mul (Real.sin a)))
        (fun s hs ↦ ?_) ha_sub
      have hss_pos : 0 < Real.sin s ^ (d - 1) :=
        pow_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith [hs.1]) (by linarith [hs.2])) (d - 1)
      have hss_gt : Real.sin a < Real.sin s := by
        rcases le_or_gt s (Real.pi / 2) with hs_le | hs_gt
        · exact Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], ha_pi2.le⟩
            ⟨by linarith [hs.1, Real.pi_pos], hs_le⟩ hs.1
        · rw [← Real.sin_pi_sub s]
          exact Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], ha_pi2.le⟩
            ⟨by linarith [hs.2, Real.pi_pos], by linarith⟩ (by linarith [hs.2])
      rw [hpow_succ s]; nlinarith
    rw [intervalIntegral.integral_sub (f := fun s ↦ Real.sin s ^ d)
      (g := fun s ↦ Real.sin a * Real.sin s ^ (d - 1))
      (intervalIntegrable_sin_pow d a (Real.pi - a))
      ((intervalIntegrable_sin_pow (d - 1) a (Real.pi - a)).const_mul (Real.sin a)),
      intervalIntegral.integral_const_mul] at hdiff_pos
    linarith
  have hI₁_pos : 0 < I₁ := integral_sin_pow_pos d ha0 (by linarith [Real.pi_pos])
  have hJ₀_pos : 0 < J₀ := intervalIntegral.intervalIntegral_pos_of_pos_on
    (intervalIntegrable_sin_pow (d - 1) a (Real.pi - a))
    (fun s hs ↦ pow_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith [hs.1]) (by linarith [hs.2]))
      (d - 1)) ha_sub
  have hcross : I₁ * J₀ < I₀ * J₁ := lt_of_mul_lt_mul_left (a := Real.sin a) (by
    calc Real.sin a * (I₁ * J₀) = I₁ * (Real.sin a * J₀) := by ring
      _ < (Real.sin a * I₀) * J₁ := mul_lt_mul'' hI_cmp hJ_cmp hI₁_pos.le
          (mul_pos hsina_pos hJ₀_pos).le
      _ = Real.sin a * (I₀ * J₁) := by ring) hsina_pos.le
  have hD₀_pos := integral_sin_pow_pos (d - 1) Real.pi_pos le_rfl
  have hD₁_pos := integral_sin_pow_pos d Real.pi_pos le_rfl
  have htot : I₁ * (∫ t in (0 : ℝ)..Real.pi, Real.sin t ^ (d - 1)) <
      I₀ * (∫ t in (0 : ℝ)..Real.pi, Real.sin t ^ d) := by
    rw [integral_sin_pow_zero_pi_split (d - 1) a, integral_sin_pow_zero_pi_split d a]
    change I₁ * (2 * I₀ + J₀) < I₀ * (2 * I₁ + J₁); linarith
  rw [coneCurvature_def, coneCurvature_def, Nat.add_sub_cancel]
  change (∫ t in (0 : ℝ)..Real.pi, Real.sin t ^ d)⁻¹ * I₁ <
    (∫ t in (0 : ℝ)..Real.pi, Real.sin t ^ (d - 1))⁻¹ * I₀
  rwa [inv_mul_eq_div, inv_mul_eq_div, div_lt_div_iff₀ hD₁_pos hD₀_pos]

/-- Non-strict dimensional antitonicity: for `1 ≤ d₁ ≤ d₂` and `η ∈ (0, π / 2)`,
`coneCurvature d₂ η ≤ coneCurvature d₁ η`. -/
theorem coneCurvature_anti_dim_le {d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁) (hle : d₁ ≤ d₂) {η : ℝ}
    (hη : η ∈ Set.Ioo (0 : ℝ) (Real.pi / 2)) : coneCurvature d₂ η ≤ coneCurvature d₁ η := by
  induction hle with
  | refl => exact le_rfl
  | @step m hm ih => exact (coneCurvature_anti_dim (hd₁.trans hm) hη).le.trans ih

/-- The reciprocal cone-curvature cardinality upper bound `(coneCurvature d (eta d θ))⁻¹`. -/
def invConeCurvatureBound (d : ℕ) (θ : ℝ) : ℝ := (coneCurvature d (eta d θ))⁻¹

theorem invConeCurvatureBound_def (d : ℕ) (θ : ℝ) :
    invConeCurvatureBound d θ = (coneCurvature d (eta d θ))⁻¹ := by rfl

/-- One-step dimensional monotonicity: for `d ≥ 1` and `0 < θ < theta (d + 1)`,
`(coneCurvature d (eta d θ))⁻¹ < (coneCurvature (d + 1) (eta (d + 1) θ))⁻¹`. -/
theorem inv_coneCurvature_lt_succ {d : ℕ} (hd : 1 ≤ d) {θ : ℝ}
    (hθ₀ : 0 < θ) (hθ : θ < theta (d + 1)) :
    (coneCurvature d (eta d θ))⁻¹ < (coneCurvature (d + 1) (eta (d + 1) θ))⁻¹ := by
  have hηd := eta_mem_Ioo hd hθ₀ (hθ.trans (theta_succ_lt hd))
  have hηd1 := eta_mem_Ioo (by omega : 1 ≤ d + 1) hθ₀ hθ
  exact (inv_lt_inv₀ (coneCurvature_pos hηd) (coneCurvature_pos hηd1)).mpr
    ((coneCurvature_anti_eta hηd hηd1 (eta_lt_eta_succ hd hθ₀ hθ.le)).trans
      (coneCurvature_anti_dim hd hηd))

/-- Strict dimensional monotonicity: for `1 ≤ d₁ < d₂` and `0 < θ < theta d₂`,
`(coneCurvature d₁ (eta d₁ θ))⁻¹ < (coneCurvature d₂ (eta d₂ θ))⁻¹`. -/
theorem inv_coneCurvature_strictMono_dim {d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁) (hlt : d₁ < d₂) {θ : ℝ}
    (hθ₀ : 0 < θ) (hθ : θ < theta d₂) :
    (coneCurvature d₁ (eta d₁ θ))⁻¹ < (coneCurvature d₂ (eta d₂ θ))⁻¹ := by
  induction hlt with
  | refl => exact inv_coneCurvature_lt_succ hd₁ hθ₀ hθ
  | @step m hm ih =>
    have hm1 : 1 ≤ m := le_trans hd₁ (Nat.le_of_lt hm)
    exact (ih (hθ.trans (theta_succ_lt hm1))).trans (inv_coneCurvature_lt_succ hm1 hθ₀ hθ)

/-- Dimensional monotonicity of `(coneCurvature d (eta d θ))⁻¹` across `1 ≤ d₁ ≤ d₂`. -/
theorem inv_coneCurvature_mono_dim {d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁) (hle : d₁ ≤ d₂) {θ : ℝ}
    (hθ₀ : 0 < θ) (hθ : θ < theta d₂) :
    (coneCurvature d₁ (eta d₁ θ))⁻¹ ≤ (coneCurvature d₂ (eta d₂ θ))⁻¹ := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · exact (inv_coneCurvature_strictMono_dim hd₁ hlt hθ₀ hθ).le

/-- Dimensional monotonicity of `invConeCurvatureBound` across `1 ≤ d₁ ≤ d₂` for
`0 < θ < theta d₂`. -/
theorem invConeCurvatureBound_mono_dim {d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁) (hle : d₁ ≤ d₂) {θ : ℝ}
    (hθ₀ : 0 < θ) (hθ : θ < theta d₂) :
    invConeCurvatureBound d₁ θ ≤ invConeCurvatureBound d₂ θ :=
  inv_coneCurvature_mono_dim hd₁ hle hθ₀ hθ

/-- Strict angular monotonicity: for `d ≥ 1` and `0 < θ₁ < θ₂ < theta d`,
`invConeCurvatureBound d θ₁ < invConeCurvatureBound d θ₂`. -/
theorem invConeCurvatureBound_strictMono_theta {d : ℕ} (hd : 1 ≤ d) {θ₁ θ₂ : ℝ}
    (hθ₁ : 0 < θ₁) (hθ₂ : θ₂ < theta d) (hlt : θ₁ < θ₂) :
    invConeCurvatureBound d θ₁ < invConeCurvatureBound d θ₂ := by
  have hη₁ := eta_mem_Ioo hd hθ₁ (hlt.trans hθ₂)
  have hη₂ := eta_mem_Ioo hd (hθ₁.trans hlt) hθ₂
  exact (inv_lt_inv₀ (coneCurvature_pos hη₁) (coneCurvature_pos hη₂)).mpr
    (coneCurvature_anti_eta hη₁ hη₂ (eta_strictMono hd hθ₁.le hθ₂.le hlt))

end Monotonicity

/-! ### Explicit Low-Dimension Formulas (`d = 1` and `d = 2`) -/

section LowDimensions

/-- For `θ ∈ [0, π]`, `eta 1 θ = θ / 2`. -/
theorem eta_one_eq_of_mem_Icc {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) Real.pi) : eta 1 θ = θ / 2 := by
  rw [eta_def, theta_one, Real.sin_pi_div_two, div_one]
  exact Real.arcsin_sin (by linarith [hθ.1, Real.pi_pos]) (by linarith [hθ.2])

/-- For `θ ∈ (0, π)`, `eta 1 θ = θ / 2`. -/
theorem eta_one_eq {θ : ℝ} (hθ₀ : 0 < θ) (hθ : θ < Real.pi) : eta 1 θ = θ / 2 :=
  eta_one_eq_of_mem_Icc ⟨hθ₀.le, hθ.le⟩

/-- Explicit closed form `coneCurvature 1 η = 1 / 2 - η / π`. -/
theorem coneCurvature_one_eq (η : ℝ) : coneCurvature 1 η = 1 / 2 - η / Real.pi := by
  rw [coneCurvature_def]
  simp only [Nat.sub_self, pow_zero, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    mul_one]
  have hpi := Real.pi_ne_zero; field_simp

/-- For `θ ∈ (0, π)`, `(coneCurvature 1 (eta 1 θ))⁻¹ = 2 * π / (π - θ)`. -/
theorem inv_coneCurvature_one_eq {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) Real.pi) :
    (coneCurvature 1 (eta 1 θ))⁻¹ = 2 * Real.pi / (Real.pi - θ) := by
  rw [eta_one_eq hθ.1 hθ.2, coneCurvature_one_eq]
  have hpi := Real.pi_ne_zero; have hsub : Real.pi - θ ≠ 0 := sub_ne_zero.mpr hθ.2.ne'
  field_simp

@[simp] theorem inv_coneCurvature_one_zero : (coneCurvature 1 (eta 1 0))⁻¹ = 2 := by
  rw [eta_one_eq_of_mem_Icc ⟨le_rfl, Real.pi_pos.le⟩, coneCurvature_one_eq]; norm_num

/-- Exact evaluation `(coneCurvature 1 (eta 1 (π / 3)))⁻¹ = 3`. -/
theorem inv_coneCurvature_one_pi_div_three : (coneCurvature 1 (eta 1 (Real.pi / 3)))⁻¹ = 3 := by
  rw [inv_coneCurvature_one_eq ⟨by positivity, by linarith [Real.pi_pos]⟩]
  have hpi := Real.pi_ne_zero; field_simp; ring

/-- Exact evaluation `(coneCurvature 1 (eta 1 (π / 2)))⁻¹ = 4`. -/
theorem inv_coneCurvature_one_pi_div_two : (coneCurvature 1 (eta 1 (Real.pi / 2)))⁻¹ = 4 := by
  rw [inv_coneCurvature_one_eq ⟨by positivity, by linarith [Real.pi_pos]⟩]
  have hpi := Real.pi_ne_zero; field_simp; ring

/-- Right-hand limit of `(coneCurvature 1 (eta 1 θ))⁻¹` as `θ → 0⁺` equals `2`. -/
theorem tendsto_inv_coneCurvature_one_zero :
    Tendsto (fun θ ↦ (coneCurvature 1 (eta 1 θ))⁻¹) (𝓝[>] 0) (𝓝 2) := by
  have hcont : ContinuousAt (fun θ : ℝ ↦ 2 * Real.pi / (Real.pi - θ)) 0 :=
    ContinuousAt.div (by fun_prop) (by fun_prop) (by linarith [Real.pi_pos])
  have hlim : Tendsto (fun θ : ℝ ↦ 2 * Real.pi / (Real.pi - θ)) (𝓝[>] 0)
      (𝓝 (2 * Real.pi / (Real.pi - 0))) := hcont.tendsto.mono_left nhdsWithin_le_nhds
  rw [sub_zero, mul_div_cancel_right₀ 2 Real.pi_ne_zero] at hlim
  exact hlim.congr' (by
    filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with θ hθ; exact (inv_coneCurvature_one_eq hθ).symm)

/-- Left-hand limit of `(coneCurvature 1 (eta 1 θ))⁻¹` as `θ → π⁻` is `+∞`. -/
theorem tendsto_inv_coneCurvature_one_pi :
    Tendsto (fun θ ↦ (coneCurvature 1 (eta 1 θ))⁻¹) (𝓝[<] Real.pi) atTop := by
  have hsub : Tendsto (fun θ : ℝ ↦ Real.pi - θ) (𝓝[<] Real.pi) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]; refine ⟨?_, ?_⟩
    · have hc : ContinuousAt (fun θ : ℝ ↦ Real.pi - θ) Real.pi :=
        (continuous_const.sub continuous_id).continuousAt
      simpa only [sub_self] using hc.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with θ (hθ : θ < Real.pi); exact sub_pos.mpr hθ
  have hdiv : Tendsto (fun θ : ℝ ↦ 2 * Real.pi / (Real.pi - θ)) (𝓝[<] Real.pi) atTop := by
    simpa only [div_eq_mul_inv, Function.comp_def] using
      Tendsto.const_mul_atTop (by positivity : 0 < 2 * Real.pi) (tendsto_inv_nhdsGT_zero.comp hsub)
  exact hdiv.congr' (by
    filter_upwards [Ioo_mem_nhdsLT Real.pi_pos] with θ hθ; exact (inv_coneCurvature_one_eq hθ).symm)

/-- For `d ≥ 1` and `0 < θ < theta d`, `2 < invConeCurvatureBound d θ`. -/
theorem two_lt_invConeCurvatureBound {d : ℕ} (hd : 1 ≤ d) {θ : ℝ}
    (hθ₀ : 0 < θ) (hθ : θ < theta d) : 2 < invConeCurvatureBound d θ := by
  have hθpi : θ < Real.pi := hθ.trans_le (theta_le_pi d)
  have h1 : 2 < invConeCurvatureBound 1 θ := by
    rw [invConeCurvatureBound_def, inv_coneCurvature_one_eq ⟨hθ₀, hθpi⟩,
      lt_div_iff₀ (sub_pos.mpr hθpi)]; linarith
  exact h1.trans_le (invConeCurvatureBound_mono_dim le_rfl hd hθ₀ hθ)

/-- Explicit closed form `coneCurvature 2 η = (1 - cos (π / 2 - η)) / 2`. -/
theorem coneCurvature_two_eq (η : ℝ) :
    coneCurvature 2 η = (1 - Real.cos (Real.pi / 2 - η)) / 2 := by
  rw [coneCurvature_def, show (2 : ℕ) - 1 = 1 from rfl]
  simp only [pow_one, integral_sin, Real.cos_zero, Real.cos_pi]; ring

/-- Sine closed form `coneCurvature 2 η = (1 - sin η) / 2`. -/
theorem coneCurvature_two_eq_sin (η : ℝ) : coneCurvature 2 η = (1 - Real.sin η) / 2 := by
  rw [coneCurvature_two_eq, Real.cos_pi_div_two_sub]

private lemma sqrt_two_div_two_eq_sqrt_half : Real.sqrt 2 / 2 = Real.sqrt (1 / 2 : ℝ) := by
  rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  field_simp; linarith

/-- Exact evaluation `(coneCurvature 2 (eta 2 (π / 2)))⁻¹ = 6 + 2 * √6`. -/
theorem inv_coneCurvature_two_pi_div_two_eq :
    (coneCurvature 2 (eta 2 (Real.pi / 2)))⁻¹ = 6 + 2 * Real.sqrt 6 := by
  have hθ2 : Real.pi / 2 ≤ theta 2 := (pi_div_two_lt_theta (by decide : 1 ≤ 2)).le
  have hsin_eta : Real.sin (eta 2 (Real.pi / 2)) = Real.sqrt (2 / 3 : ℝ) := by
    rw [sin_eta (by decide : 1 ≤ 2) (by positivity) hθ2,
      show Real.pi / 2 / 2 = Real.pi / 4 by ring, Real.sin_pi_div_four,
      sin_theta_div_two (by decide : 1 ≤ 2), sqrt_two_div_two_eq_sqrt_half,
      ← Real.sqrt_div (by positivity)]; norm_num
  rw [coneCurvature_two_eq_sin, hsin_eta]
  have hmul1 : Real.sqrt (2 / 3 : ℝ) * Real.sqrt 6 = 2 := by
    rw [← Real.sqrt_mul (by norm_num), show (2 / 3 : ℝ) * 6 = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hmul2 : 3 * Real.sqrt (2 / 3 : ℝ) = Real.sqrt 6 := by
    conv_lhs => arg 1; rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    rw [← Real.sqrt_mul (by norm_num), show (3 : ℝ) ^ 2 * (2 / 3) = 6 by norm_num]
  exact inv_eq_of_mul_eq_one_right (by linarith)

/-- Numerical enclosure `10.89 < (coneCurvature 2 (eta 2 (π / 2)))⁻¹ < 10.9`. -/
theorem inv_coneCurvature_two_pi_div_two_bounds :
    (1089 : ℝ) / 100 < (coneCurvature 2 (eta 2 (Real.pi / 2)))⁻¹ ∧
      (coneCurvature 2 (eta 2 (Real.pi / 2)))⁻¹ < (109 : ℝ) / 10 := by
  rw [inv_coneCurvature_two_pi_div_two_eq]
  have hlo : (2445 : ℝ) / 1000 < Real.sqrt 6 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2445 / 1000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hhi : Real.sqrt 6 < (245 : ℝ) / 100 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 245 / 100)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  exact ⟨by linarith, by linarith⟩

end LowDimensions

/-! ### High-Dimensional Asymptotic Bound at `θ = π / 2` -/

section Asymptotics

/-- Exact formula `eta d (π / 2) = arcsin √(1 - 1 / (d + 1))` for `d ≥ 1`. -/
theorem eta_pi_div_two_eq {d : ℕ} (hd : 1 ≤ d) :
    eta d (Real.pi / 2) = Real.arcsin (Real.sqrt (1 - 1 / ((d : ℝ) + 1))) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  rw [eta_def, show Real.pi / 2 / 2 = Real.pi / 4 by ring, Real.sin_pi_div_four,
    sin_theta_div_two hd, sqrt_two_div_two_eq_sqrt_half, ← Real.sqrt_div (by positivity)]
  congr 2; field_simp [hd_pos.ne', (show (d : ℝ) + 1 ≠ 0 by positivity)]; ring

private lemma sin_pi_div_two_sub_eta_pi_div_two {d : ℕ} (hd : 1 ≤ d) :
    Real.sin (Real.pi / 2 - eta d (Real.pi / 2)) = (Real.sqrt ((d : ℝ) + 1))⁻¹ := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hx_nonneg : 0 ≤ 1 - 1 / ((d : ℝ) + 1) :=
    sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) (by positivity))
  rw [Real.sin_pi_div_two_sub, eta_pi_div_two_eq hd, Real.cos_arcsin, Real.sq_sqrt hx_nonneg,
    show 1 - (1 - 1 / ((d : ℝ) + 1)) = ((d : ℝ) + 1)⁻¹ by ring, Real.sqrt_inv]

private lemma exp_mul_log_div_two_eq_sqrt_pow {d : ℕ} (hd : 1 ≤ d) :
    Real.exp ((d : ℝ) * Real.log d / 2) = (Real.sqrt d) ^ d := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  rw [mul_div_assoc, Real.exp_nat_mul]; congr 1
  rw [← Real.sqrt_sq (Real.exp_pos _).le, sq, ← Real.exp_add, add_halves, Real.exp_log hd_pos]

private lemma sq_le_three_halves_pow {d : ℕ} (hd : 2 ≤ d) :
    (d : ℝ) ^ 2 ≤ (3 / 2 : ℝ) ^ (3 * d - 2) := by
  induction hd with
  | refl => norm_num
  | @step m hm ih =>
    change ((m + 1 : ℕ) : ℝ) ^ 2 ≤ (3 / 2 : ℝ) ^ (3 * (m + 1) - 2)
    have hm_nat : 2 ≤ m := hm
    have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm_nat
    have hstep1 : ((m : ℝ) + 1) ^ 2 ≤ (3 / 2 : ℝ) ^ 3 * (m : ℝ) ^ 2 := by nlinarith
    rw [Nat.cast_add, Nat.cast_one, show 3 * (m + 1) - 2 = (3 * m - 2) + 3 by omega, pow_add]
    exact hstep1.trans ((mul_le_mul_of_nonneg_left ih (by positivity)).trans_eq (mul_comm _ _))

/-- Sharp upper bound for all `d ≥ 2`:
`(coneCurvature d (eta d (π / 2)))⁻¹ < 2 * (π / 2) ^ (2 * d - 1) * exp (d * log d / 2)`. -/
theorem inv_coneCurvature_eta_pi_div_two_lt {d : ℕ} (hd : 2 ≤ d) :
    (coneCurvature d (eta d (Real.pi / 2)))⁻¹ <
      2 * (Real.pi / 2) ^ (2 * d - 1) * Real.exp ((d : ℝ) * Real.log d / 2) := by
  have hd1 : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd1
  set α := Real.pi / 2 - eta d (Real.pi / 2) with hα_def
  have hη := eta_mem_Ioo hd1 (by positivity) (pi_div_two_lt_theta hd1)
  have hα0 : 0 < α := by linarith [hη.2, hα_def]
  have hα_pi2 : α < Real.pi / 2 := by linarith [hη.1, hα_def]
  have hsc_int : IntervalIntegrable (fun t ↦ Real.sin t ^ (d - 1) * Real.cos t) volume 0 α :=
    ((Real.continuous_sin.pow (d - 1)).mul Real.continuous_cos).intervalIntegrable 0 α
  have hftc : ∫ t in (0 : ℝ)..α, Real.sin t ^ (d - 1) * Real.cos t = Real.sin α ^ d / (d : ℝ) := by
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) α,
        HasDerivAt (fun x ↦ Real.sin x ^ d / (d : ℝ)) (Real.sin t ^ (d - 1) * Real.cos t) t :=
      fun t _ ↦ (((Real.hasDerivAt_sin t).pow d).div_const (d : ℝ)).congr_deriv
        (by field_simp [hd_pos.ne'])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hsc_int, Real.sin_zero,
      zero_pow (by omega), zero_div, sub_zero]
  have hnum_gt : Real.sin α ^ d / (d : ℝ) < ∫ t in (0 : ℝ)..α, Real.sin t ^ (d - 1) := by
    rw [← hftc]
    have hdiff : 0 < ∫ t in (0 : ℝ)..α,
        (Real.sin t ^ (d - 1) - Real.sin t ^ (d - 1) * Real.cos t) := by
      refine intervalIntegral.intervalIntegral_pos_of_pos_on
        ((intervalIntegrable_sin_pow (d - 1) 0 α).sub hsc_int) (fun t ht ↦ ?_) hα0
      have hs_pos := pow_pos (Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, hα_pi2]))
        (d - 1)
      have hc_lt : Real.cos t < 1 := Real.cos_zero ▸ Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
        ⟨ht.1.le, by linarith [ht.2, hα_pi2]⟩ ht.1
      nlinarith
    rw [intervalIntegral.integral_sub (f := fun t ↦ Real.sin t ^ (d - 1))
      (g := fun t ↦ Real.sin t ^ (d - 1) * Real.cos t)
      (intervalIntegrable_sin_pow (d - 1) 0 α) hsc_int] at hdiff
    linarith
  have hden_le : ∫ t in (0 : ℝ)..Real.pi, Real.sin t ^ (d - 1) ≤ 2 := by
    rw [show (2 : ℝ) = ∫ t in (0 : ℝ)..Real.pi, Real.sin t by
      rw [integral_sin, Real.cos_zero, Real.cos_pi]; norm_num]
    refine intervalIntegral.integral_mono_on Real.pi_pos.le
      (intervalIntegrable_sin_pow (d - 1) 0 Real.pi)
      (Real.continuous_sin.intervalIntegrable 0 Real.pi) fun t ht ↦ ?_
    have hs0 : 0 ≤ Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2
    calc Real.sin t ^ (d - 1) = Real.sin t ^ (d - 2) * Real.sin t := by
          rw [← pow_succ, show d - 2 + 1 = d - 1 by omega]
      _ ≤ 1 * Real.sin t := mul_le_mul_of_nonneg_right (pow_le_one₀ hs0 (Real.sin_le_one t)) hs0
      _ = Real.sin t := one_mul _
  have hden_pos := integral_sin_pow_pos (d - 1) Real.pi_pos le_rfl
  have hnum_int_pos := integral_sin_pow_pos (d - 1) hα0 (by linarith [Real.pi_pos])
  have hinv_le : (coneCurvature d (eta d (Real.pi / 2)))⁻¹ <
      2 * (d : ℝ) * (Real.sqrt ((d : ℝ) + 1)) ^ d := by
    refine (inv_lt_comm₀ (by positivity) (coneCurvature_pos hη)).mp ?_
    rw [coneCurvature_def, show (2 * (d : ℝ) * (Real.sqrt ((d : ℝ) + 1)) ^ d)⁻¹ =
      (2 : ℝ)⁻¹ * (Real.sin α ^ d / (d : ℝ)) by
        rw [hα_def, sin_pi_div_two_sub_eta_pi_div_two hd1, inv_pow]; field_simp [hd_pos.ne']]
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_left hnum_gt (by positivity))
      (mul_le_mul_of_nonneg_right (inv_anti₀ hden_pos hden_le) hnum_int_pos.le)
  refine hinv_le.trans ?_; rw [exp_mul_log_div_two_eq_sqrt_pow hd1]
  have hpi3 : (3 / 2 : ℝ) < Real.pi / 2 := by linarith [Real.pi_gt_three]
  have hsq_lt : ((d : ℝ) * (Real.sqrt ((d : ℝ) + 1)) ^ d) ^ 2 <
      ((Real.pi / 2) ^ (2 * d - 1) * (Real.sqrt d) ^ d) ^ 2 := by
    rw [mul_pow, ← pow_mul, mul_comm d 2, pow_mul, Real.sq_sqrt (by positivity),
      mul_pow, ← pow_mul, show (2 * d - 1) * 2 = 4 * d - 2 by omega,
      ← pow_mul, mul_comm d 2, pow_mul, Real.sq_sqrt (by positivity)]
    have hd2_real : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have hdp1_le : ((d : ℝ) + 1) ^ d ≤ (3 / 2 : ℝ) ^ d * (d : ℝ) ^ d := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) d
    have hmid : (d : ℝ) ^ 2 * ((d : ℝ) + 1) ^ d ≤ (3 / 2 : ℝ) ^ (4 * d - 2) * (d : ℝ) ^ d := by
      calc (d : ℝ) ^ 2 * ((d : ℝ) + 1) ^ d
          ≤ (d : ℝ) ^ 2 * ((3 / 2 : ℝ) ^ d * (d : ℝ) ^ d) :=
            mul_le_mul_of_nonneg_left hdp1_le (by positivity)
        _ = ((d : ℝ) ^ 2 * (3 / 2 : ℝ) ^ d) * (d : ℝ) ^ d := by ring
        _ ≤ ((3 / 2 : ℝ) ^ (3 * d - 2) * (3 / 2 : ℝ) ^ d) * (d : ℝ) ^ d :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (sq_le_three_halves_pow hd) (by positivity))
              (by positivity)
        _ = (3 / 2 : ℝ) ^ (4 * d - 2) * (d : ℝ) ^ d := by
            rw [← pow_add, show 3 * d - 2 + d = 4 * d - 2 by omega]
    exact lt_of_le_of_lt hmid (mul_lt_mul_of_pos_right
      (pow_lt_pow_left₀ hpi3 (by positivity) (by omega)) (pow_pos hd_pos d))
  linarith [(sq_lt_sq₀ (by positivity) (by positivity)).mp hsq_lt]

/-- Upper bound valid for every `d ≥ 1`: `(coneCurvature d (eta d (π / 2)))⁻¹ <
2 * (π / 2) ^ (2 * d - 1) * exp (d * log d / 2) * (1 + d⁻¹)`. -/
theorem inv_coneCurvature_eta_pi_div_two_lt_all {d : ℕ} (hd : 1 ≤ d) :
    (coneCurvature d (eta d (Real.pi / 2)))⁻¹ <
      2 * (Real.pi / 2) ^ (2 * d - 1) * Real.exp ((d : ℝ) * Real.log d / 2) *
        (1 + (d : ℝ)⁻¹) := by
  rcases eq_or_lt_of_le hd with rfl | hd2
  · rw [inv_coneCurvature_one_pi_div_two]
    simp only [Nat.mul_one, Nat.cast_one, Real.log_one, mul_zero, zero_div, Real.exp_zero, inv_one]
    norm_num; linarith [Real.pi_gt_three]
  · have hlt := inv_coneCurvature_eta_pi_div_two_lt hd2
    have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
    have h1 : 1 < 1 + (d : ℝ)⁻¹ := lt_add_of_pos_right 1 (by positivity)
    have hbase_pos : 0 < 2 * (Real.pi / 2) ^ (2 * d - 1) *
        Real.exp ((d : ℝ) * Real.log d / 2) := by positivity
    nlinarith

/-- Asymptotic big-`O` formulation as `d → ∞`: there exists `g =O[atTop] (fun d ↦ (d : ℝ)⁻¹)` such
that `(coneCurvature d (eta d (π / 2)))⁻¹ < 2 * (π / 2) ^ (2 * d - 1) * exp (d * log d / 2) *
(1 + g d)` for all `d ≥ 1`. -/
theorem inv_coneCurvature_eta_pi_div_two_asymptotic :
    ∃ g : ℕ → ℝ, g =O[atTop] (fun d : ℕ ↦ (d : ℝ)⁻¹) ∧
      ∀ d : ℕ, 1 ≤ d →
        (coneCurvature d (eta d (Real.pi / 2)))⁻¹ <
          2 * (Real.pi / 2) ^ (2 * d - 1) * Real.exp ((d : ℝ) * Real.log d / 2) * (1 + g d) :=
  ⟨fun d : ℕ ↦ (d : ℝ)⁻¹, isBigO_refl _ _, fun _ hd ↦ inv_coneCurvature_eta_pi_div_two_lt_all hd⟩

/-- Eventual big-`O` upper bound at `θ = π / 2`: there exists `g =O[atTop] (fun d ↦ (d : ℝ)⁻¹)`
such that `(coneCurvature d (eta d (π / 2)))⁻¹ <
2 * (π / 2) ^ (2 * d - 1) * exp (d * log d / 2) * (1 + g d)` eventually as `d → ∞`. -/
theorem inv_coneCurvature_eta_pi_div_two_eventually_lt :
    ∃ g : ℕ → ℝ, g =O[atTop] (fun d : ℕ ↦ (d : ℝ)⁻¹) ∧
      ∀ᶠ d : ℕ in atTop,
        (coneCurvature d (eta d (Real.pi / 2)))⁻¹ <
          2 * (Real.pi / 2) ^ (2 * d - 1) * Real.exp ((d : ℝ) * Real.log d / 2) * (1 + g d) := by
  refine ⟨0, isBigO_zero _ _, ?_⟩
  filter_upwards [eventually_ge_atTop 2] with d hd
  simpa using inv_coneCurvature_eta_pi_div_two_lt hd

end Asymptotics

end Papers.arxiv_2007_13871
