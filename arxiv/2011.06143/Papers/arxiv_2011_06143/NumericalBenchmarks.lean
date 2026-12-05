module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yekaterina Epshteyn, Thuong Nguyen,
   "Adaptive Central-Upwind Scheme on Triangular Grids for the Saint-Venant System",
   arXiv:2011.06143 (v1), https://arxiv.org/abs/2011.06143v1. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.UniformTriangulation
public import Papers.arxiv_2011_06143.WeakMassAndManning
public import Papers.arxiv_2011_06143.CentralUpwindScheme
public import Papers.arxiv_2011_06143.AdaptiveTimeEvolution
public import Papers.arxiv_2011_06143.ErrorEstimator

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Rectangular Triangular Meshes, Velocity Desingularization, and Shallow-Water Benchmarks

Section 4 numerical-benchmark infrastructure and intended-domain non-vacuity synthesis for the
adaptive central-upwind scheme on unstructured triangular grids, formalized from Section 4 of
Epshteyn and Nguyen (`arXiv:2011.06143v1`, lines 1299–2185) under standard Lean axioms.

## Main declarations
* `rectGridPoint`, `rectLowerTri`, `rectUpperTri`, `rectMeshTriOfIdx`, `rectUniformTriMesh`,
  `rectUniformTriMesh_unit`, `card_rectUniformTriMesh`, `triArea_rectLowerTri`,
  `triArea_rectUpperTri`, `sum_triArea_rectUniformTriMesh`, `triMinAltitude_rectLowerTri`,
  `triMinAltitude_rectUpperTri`, `triMinAltitude_rectLowerTri_eq_rectUpperTri`,
  `triMinAltitude_mem_rectUniformTriMesh`, `maxIndicator_triMinAltitude_rectUniformTriMesh`,
  `cellLevel_rectUniformTriMesh_eq_zero`.
* `desingTau`, `desingTau_nonneg`, `desingTau_pos`, `desingTau_rectUniformTriMesh`,
  `desingVelocity`, `desingVelocity_zero_depth`, `desingVelocity_of_ge`,
  `desingVelocity_eq_div_of_tau_le_pow_four`, `abs_desingVelocity_le`.
* `ex1Bed`, `ex1InitW`, `ex1InitU`, `ex1InitV`, `half_le_ex1Init_depth`,
  `hasScalarPartialsAt2D_ex1Bed`, `ex1Bed_lakeAtRest_conservative`, `ex1Bed_lakeAtRest_manning`.
* `ex2SubmergedBed`, `ex2InitW`, `fifth_le_ex2Init_depth_zero`,
  `hasScalarPartialsAt2D_ex2SubmergedBed`, `ex2SubmergedBed_lakeAtRest_conservative`,
  `ex2SubmergedBed_lakeAtRest_weakMass`, `ex2SubmergedBed_lakeAtRest_manning`.
* `ex2IslandBed`, `ex2IslandInitW`, `ex2IslandBed_continuous`, `ex2IslandBed_le_ex2IslandInitW`,
  `ex2Island_dry_at_center`, `ex2Island_wet_at_origin`.
* `ex3DamBreakBed`, `ex3DamBreakInitW`, `ex3DamBreakBed_lt_half_of_lt_one`,
  `ex3DamBreakBed_le_ex3DamBreakInitW`, `ex3DamBreak_reservoir_depth_pos`,
  `ex3DamBreak_dry_downstream`, `ex2BenchmarkMesh`, `ex2BenchmarkMesh_joint_synthesis`,
  `ex2BenchmarkMesh_adaptiveSSPRK2_synthesis`.

## Source correspondence
* Section 4 (, lines 1317–1336): `rectUniformTriMesh`, `desingTau`,
  `desingVelocity`, `cellLevel_rectUniformTriMesh_eq_zero`.
* Section 4.1 (, lines 1348–1359): `ex1Bed`, `ex1InitW`, `ex1InitU`, `ex1InitV`.
* Section 4.2 (, `(4.1)`–`(4.4)`, lines 1568–1785): `ex2SubmergedBed`, `ex2InitW`,
  `ex2IslandBed`, `ex2IslandInitW`, `ex2BenchmarkMesh_joint_synthesis`,
  `ex2BenchmarkMesh_adaptiveSSPRK2_synthesis`.
* Section 4.3 (, lines 1996–2014): `ex3DamBreakBed`, `ex3DamBreakInitW`,
  `ex1Bed_lakeAtRest_manning`, `ex2SubmergedBed_lakeAtRest_manning`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2011_06143

open FiniteElement.TaylorHood MeasureTheory
open scoped Topology

private lemma eq_fin2 (s : Fin 2) : s = 0 ∨ s = 1 := by fin_cases s <;> simp
private lemma eq_fin3 (k : Fin 3) : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
private lemma mat_cons_two {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 2 = c := rfl

private lemma cramer_zero_2d {a b v10 v11 v20 v21 : ℝ} (hdet : v10 * v21 - v20 * v11 ≠ 0)
    (h0 : a * v10 + b * v20 = 0) (h1 : a * v11 + b * v21 = 0) : a = 0 ∧ b = 0 := by
  have ha : a * (v10 * v21 - v20 * v11) = 0 := by linear_combination v21 * h0 - v20 * h1
  have hb : b * (v10 * v21 - v20 * v11) = 0 := by linear_combination v10 * h1 - v11 * h0
  exact ⟨(mul_eq_zero.mp ha).resolve_right hdet, (mul_eq_zero.mp hb).resolve_right hdet⟩

private lemma affineIndependent_of_det2d_ne_zero {pts : Fin 3 → Vec2}
    (hdet : (pts 1 0 - pts 0 0) * (pts 2 1 - pts 0 1) -
      (pts 2 0 - pts 0 0) * (pts 1 1 - pts 0 1) ≠ 0) : AffineIndependent ℝ pts := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ pts 0,
    ← linearIndependent_equiv (finSuccAboveEquiv (0 : Fin 3))]
  refine Fintype.linearIndependent_iff.mpr fun g hg j ↦ ?_
  have h0 := congrArg (fun u : Vec2 ↦ u 0) hg; have h1 := congrArg (fun u : Vec2 ↦ u 1) hg
  simp only [Fin.sum_univ_two, Function.comp_apply, finSuccAboveEquiv_apply, Fin.succAbove_zero,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, vsub_eq_sub, PiLp.add_apply, PiLp.smul_apply,
    PiLp.sub_apply, PiLp.zero_apply, smul_eq_mul] at h0 h1
  obtain ⟨hg0, hg1⟩ := cramer_zero_2d hdet h0 h1
  rcases eq_fin2 j with rfl | rfl <;> assumption

/-! ### 1. Uniform `2 × N × N` Rectangular Triangular Mesh on `[0, Lx] × [0, Ly]` -/

/-- Lattice vertex `(Lx * i / N, Ly * j / N) ∈ Vec2` of the `N × N` grid on `[0, Lx] × [0, Ly]`. -/
noncomputable def rectGridPoint (Lx Ly : ℝ) (N i j : ℕ) : Vec2 :=
  vec2 (Lx * (i : ℝ) / N) (Ly * (j : ℝ) / N)
theorem rectGridPoint_def (Lx Ly : ℝ) (N i j : ℕ) :
    rectGridPoint Lx Ly N i j = vec2 (Lx * (i : ℝ) / N) (Ly * (j : ℝ) / N) := by rfl
@[simp, grind =] theorem rectGridPoint_zero (Lx Ly : ℝ) (N i j : ℕ) :
    rectGridPoint Lx Ly N i j 0 = Lx * (i : ℝ) / N := by rfl
@[simp, grind =] theorem rectGridPoint_one (Lx Ly : ℝ) (N i j : ℕ) :
    rectGridPoint Lx Ly N i j 1 = Ly * (j : ℝ) / N := by rfl
theorem rectGridPoint_unit (N i j : ℕ) : rectGridPoint 1 1 N i j = gridPoint N i j := by
  ext k; rcases eq_fin2 k with rfl | rfl <;> simp

private lemma affineIndependent_rectTri {Lx Ly : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly)
    {N : ℕ} (hN : 0 < N) (i j : Fin N) (isUpper : Bool) :
    AffineIndependent ℝ (if isUpper then
      ![rectGridPoint Lx Ly N i j, rectGridPoint Lx Ly N (i + 1) (j + 1),
        rectGridPoint Lx Ly N i (j + 1)]
      else ![rectGridPoint Lx Ly N i j, rectGridPoint Lx Ly N (i + 1) j,
        rectGridPoint Lx Ly N (i + 1) (j + 1)]) := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  refine affineIndependent_of_det2d_ne_zero ?_
  cases isUpper <;>
  · simp only [Bool.false_eq_true, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
      mat_cons_two, rectGridPoint_zero, rectGridPoint_one, Nat.cast_add, Nat.cast_one, sub_self,
      mul_zero, zero_mul, sub_zero]
    rw [show (Lx * ((i : ℝ) + 1) / N - Lx * (i : ℝ) / N) *
        (Ly * ((j : ℝ) + 1) / N - Ly * (j : ℝ) / N) = Lx * Ly / (N : ℝ) ^ 2 by
      field_simp [hNne]; ring]; positivity

/-- Lower-right triangle of cell `(i, j)` in the `2 × N × N` mesh on `[0, Lx] × [0, Ly]`. -/
noncomputable def rectLowerTri (Lx Ly : ℝ) (hLx : 0 < Lx) (hLy : 0 < Ly)
    (N : ℕ) (hN : 0 < N) (i j : Fin N) : Affine.Triangle ℝ Vec2 where
  points := ![rectGridPoint Lx Ly N i j, rectGridPoint Lx Ly N (i + 1) j,
    rectGridPoint Lx Ly N (i + 1) (j + 1)]
  independent := by simpa using affineIndependent_rectTri hLx hLy hN i j false

/-- Upper-left triangle of cell `(i, j)` in the `2 × N × N` mesh on `[0, Lx] × [0, Ly]`. -/
noncomputable def rectUpperTri (Lx Ly : ℝ) (hLx : 0 < Lx) (hLy : 0 < Ly)
    (N : ℕ) (hN : 0 < N) (i j : Fin N) : Affine.Triangle ℝ Vec2 where
  points := ![rectGridPoint Lx Ly N i j, rectGridPoint Lx Ly N (i + 1) (j + 1),
    rectGridPoint Lx Ly N i (j + 1)]
  independent := by simpa using affineIndependent_rectTri hLx hLy hN i j true

@[simp, grind =] theorem rectLowerTri_points_zero (Lx Ly : ℝ) (hLx : 0 < Lx) (hLy : 0 < Ly)
    (N : ℕ) (hN : 0 < N) (i j : Fin N) :
    (rectLowerTri Lx Ly hLx hLy N hN i j).points 0 = rectGridPoint Lx Ly N i j := by rfl
@[simp, grind =] theorem rectLowerTri_points_one (Lx Ly : ℝ) (hLx : 0 < Lx) (hLy : 0 < Ly)
    (N : ℕ) (hN : 0 < N) (i j : Fin N) :
    (rectLowerTri Lx Ly hLx hLy N hN i j).points 1 = rectGridPoint Lx Ly N (i + 1) j := by rfl
@[simp, grind =] theorem rectLowerTri_points_two (Lx Ly : ℝ) (hLx : 0 < Lx) (hLy : 0 < Ly)
    (N : ℕ) (hN : 0 < N) (i j : Fin N) :
    (rectLowerTri Lx Ly hLx hLy N hN i j).points 2 =
      rectGridPoint Lx Ly N (i + 1) (j + 1) := by rfl
@[simp, grind =] theorem rectUpperTri_points_zero (Lx Ly : ℝ) (hLx : 0 < Lx) (hLy : 0 < Ly)
    (N : ℕ) (hN : 0 < N) (i j : Fin N) :
    (rectUpperTri Lx Ly hLx hLy N hN i j).points 0 = rectGridPoint Lx Ly N i j := by rfl
@[simp, grind =] theorem rectUpperTri_points_one (Lx Ly : ℝ) (hLx : 0 < Lx) (hLy : 0 < Ly)
    (N : ℕ) (hN : 0 < N) (i j : Fin N) :
    (rectUpperTri Lx Ly hLx hLy N hN i j).points 1 =
      rectGridPoint Lx Ly N (i + 1) (j + 1) := by rfl
@[simp, grind =] theorem rectUpperTri_points_two (Lx Ly : ℝ) (hLx : 0 < Lx) (hLy : 0 < Ly)
    (N : ℕ) (hN : 0 < N) (i j : Fin N) :
    (rectUpperTri Lx Ly hLx hLy N hN i j).points 2 = rectGridPoint Lx Ly N i (j + 1) := by rfl

/-- Indexed rectangular triangle map `(i, j, b)` selecting `rectUpperTri` vs `rectLowerTri`. -/
noncomputable def rectMeshTriOfIdx (Lx Ly : ℝ) (hLx : 0 < Lx) (hLy : 0 < Ly)
    (N : ℕ) (hN : 0 < N) (idx : Fin N × Fin N × Bool) : Affine.Triangle ℝ Vec2 :=
  if idx.2.2 then rectUpperTri Lx Ly hLx hLy N hN idx.1 idx.2.1
  else rectLowerTri Lx Ly hLx hLy N hN idx.1 idx.2.1
theorem rectMeshTriOfIdx_def (Lx Ly : ℝ) (hLx : 0 < Lx) (hLy : 0 < Ly)
    (N : ℕ) (hN : 0 < N) (idx : Fin N × Fin N × Bool) :
    rectMeshTriOfIdx Lx Ly hLx hLy N hN idx =
      if idx.2.2 then rectUpperTri Lx Ly hLx hLy N hN idx.1 idx.2.1
      else rectLowerTri Lx Ly hLx hLy N hN idx.1 idx.2.1 := by rfl

theorem rectMeshTriOfIdx_injective (Lx Ly : ℝ) (hLx : 0 < Lx) (hLy : 0 < Ly)
    (N : ℕ) (hN : 0 < N) : Function.Injective (rectMeshTriOfIdx Lx Ly hLx hLy N hN) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hp0_eq : ∀ idx, (rectMeshTriOfIdx Lx Ly hLx hLy N hN idx).points 0 =
      rectGridPoint Lx Ly N idx.1 idx.2.1 := fun ⟨_, _, b⟩ ↦ by cases b <;> rfl
  rintro ⟨i₁, j₁, b₁⟩ ⟨i₂, j₂, b₂⟩ h
  have hp0 := congrArg (fun T : Affine.Triangle ℝ Vec2 ↦ T.points 0) h
  rw [hp0_eq, hp0_eq] at hp0
  have hi : i₁ = i₂ := Fin.ext <| Nat.cast_injective <| mul_left_cancel₀ hLx.ne' <|
    (div_left_inj₀ hNpos.ne').mp (by simpa using congrArg (fun u : Vec2 ↦ u 0) hp0)
  have hj : j₁ = j₂ := Fin.ext <| Nat.cast_injective <| mul_left_cancel₀ hLy.ne' <|
    (div_left_inj₀ hNpos.ne').mp (by simpa using congrArg (fun u : Vec2 ↦ u 1) hp0)
  subst hi; subst hj
  have hb : b₁ = b₂ := by
    cases b₁ <;> cases b₂ <;> try rfl
    all_goals
      exfalso; have h1 := congrArg (fun T : Affine.Triangle ℝ Vec2 ↦ T.points 1 1) h
      simp only [rectMeshTriOfIdx_def, Bool.false_eq_true, ↓reduceIte, rectLowerTri_points_one,
        rectUpperTri_points_one, rectGridPoint_one, Nat.cast_add, Nat.cast_one] at h1
      nlinarith [(div_left_inj₀ hNpos.ne').mp h1, hLy]
  subst hb; rfl

/-- Uniform structured `2 × N × N` diagonal-split triangular mesh covering `[0, Lx] × [0, Ly]`. -/
noncomputable def rectUniformTriMesh (Lx Ly : ℝ) (hLx : 0 < Lx) (hLy : 0 < Ly)
    (N : ℕ) (hN : 0 < N) : Finset (Affine.Triangle ℝ Vec2) :=
  Finset.univ.map ⟨rectMeshTriOfIdx Lx Ly hLx hLy N hN,
    rectMeshTriOfIdx_injective Lx Ly hLx hLy N hN⟩
theorem rectUniformTriMesh_def (Lx Ly : ℝ) (hLx : 0 < Lx) (hLy : 0 < Ly) (N : ℕ) (hN : 0 < N) :
    rectUniformTriMesh Lx Ly hLx hLy N hN =
      Finset.univ.map ⟨rectMeshTriOfIdx Lx Ly hLx hLy N hN,
        rectMeshTriOfIdx_injective Lx Ly hLx hLy N hN⟩ := by rfl

theorem rectLowerTri_mem_rectUniformTriMesh (Lx Ly : ℝ) (hLx : 0 < Lx) (hLy : 0 < Ly)
    (N : ℕ) (hN : 0 < N) (i j : Fin N) :
    rectLowerTri Lx Ly hLx hLy N hN i j ∈ rectUniformTriMesh Lx Ly hLx hLy N hN :=
  Finset.mem_map.mpr ⟨(i, j, false), Finset.mem_univ _, rfl⟩
theorem rectUpperTri_mem_rectUniformTriMesh (Lx Ly : ℝ) (hLx : 0 < Lx) (hLy : 0 < Ly)
    (N : ℕ) (hN : 0 < N) (i j : Fin N) :
    rectUpperTri Lx Ly hLx hLy N hN i j ∈ rectUniformTriMesh Lx Ly hLx hLy N hN :=
  Finset.mem_map.mpr ⟨(i, j, true), Finset.mem_univ _, rfl⟩

theorem mem_rectUniformTriMesh_iff (Lx Ly : ℝ) (hLx : 0 < Lx) (hLy : 0 < Ly)
    (N : ℕ) (hN : 0 < N) {T : Affine.Triangle ℝ Vec2} :
    T ∈ rectUniformTriMesh Lx Ly hLx hLy N hN ↔
      ∃ i j : Fin N,
        T = rectLowerTri Lx Ly hLx hLy N hN i j ∨ T = rectUpperTri Lx Ly hLx hLy N hN i j := by
  rw [rectUniformTriMesh_def, Finset.mem_map]
  refine ⟨fun ⟨⟨i, j, b⟩, _, h⟩ ↦ ?_, fun ⟨i, j, h⟩ ↦ ?_⟩
  · cases b <;> exact ⟨i, j, by simp [rectMeshTriOfIdx_def] at h; simp [h.symm]⟩
  · rcases h with rfl | rfl
    exacts [⟨(i, j, false), Finset.mem_univ _, rfl⟩, ⟨(i, j, true), Finset.mem_univ _, rfl⟩]

/-- On `[0, 1]²`, `rectUniformTriMesh` coincides with `uniformTriMesh`. -/
theorem rectUniformTriMesh_unit (N : ℕ) (hN : 0 < N) :
    rectUniformTriMesh 1 1 zero_lt_one zero_lt_one N hN = uniformTriMesh N hN := by
  ext T; rw [mem_rectUniformTriMesh_iff, mem_uniformTriMesh_iff]
  have hlow : ∀ i j : Fin N, rectLowerTri 1 1 zero_lt_one zero_lt_one N hN i j =
      lowerTri N hN i j := fun i j ↦ Affine.Simplex.ext fun k ↦ by
    rcases eq_fin3 k with rfl | rfl | rfl <;> simp [rectGridPoint_unit]
  have hup : ∀ i j : Fin N, rectUpperTri 1 1 zero_lt_one zero_lt_one N hN i j =
      upperTri N hN i j := fun i j ↦ Affine.Simplex.ext fun k ↦ by
    rcases eq_fin3 k with rfl | rfl | rfl <;> simp [rectGridPoint_unit]
  simp_rw [hlow, hup]

@[simp, grind =] theorem card_rectUniformTriMesh (Lx Ly : ℝ) (hLx : 0 < Lx) (hLy : 0 < Ly)
    (N : ℕ) (hN : 0 < N) : (rectUniformTriMesh Lx Ly hLx hLy N hN).card = 2 * N ^ 2 := by
  rw [rectUniformTriMesh_def, Finset.card_map, Finset.card_univ, Fintype.card_prod,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; ring

@[simp] theorem triSignedArea2D_rectLowerTri (Lx Ly : ℝ) (hLx : 0 < Lx) (hLy : 0 < Ly)
    (N : ℕ) (hN : 0 < N) (i j : Fin N) :
    triSignedArea2D (rectLowerTri Lx Ly hLx hLy N hN i j) = Lx * Ly / (2 * (N : ℝ) ^ 2) := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp only [triSignedArea2D_def, rectLowerTri_points_zero, rectLowerTri_points_one,
    rectLowerTri_points_two, rectGridPoint_zero, rectGridPoint_one, Nat.cast_add, Nat.cast_one]
  field_simp [hNne]; ring
@[simp] theorem triSignedArea2D_rectUpperTri (Lx Ly : ℝ) (hLx : 0 < Lx) (hLy : 0 < Ly)
    (N : ℕ) (hN : 0 < N) (i j : Fin N) :
    triSignedArea2D (rectUpperTri Lx Ly hLx hLy N hN i j) = Lx * Ly / (2 * (N : ℝ) ^ 2) := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp only [triSignedArea2D_def, rectUpperTri_points_zero, rectUpperTri_points_one,
    rectUpperTri_points_two, rectGridPoint_zero, rectGridPoint_one, Nat.cast_add, Nat.cast_one]
  field_simp [hNne]; ring

@[simp, grind =] theorem triArea_rectLowerTri (Lx Ly : ℝ) (hLx : 0 < Lx) (hLy : 0 < Ly)
    (N : ℕ) (hN : 0 < N) (i j : Fin N) :
    triArea (rectLowerTri Lx Ly hLx hLy N hN i j) = Lx * Ly / (2 * (N : ℝ) ^ 2) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [triArea_def, triSignedArea2D_rectLowerTri, abs_of_pos (by positivity)]
@[simp, grind =] theorem triArea_rectUpperTri (Lx Ly : ℝ) (hLx : 0 < Lx) (hLy : 0 < Ly)
    (N : ℕ) (hN : 0 < N) (i j : Fin N) :
    triArea (rectUpperTri Lx Ly hLx hLy N hN i j) = Lx * Ly / (2 * (N : ℝ) ^ 2) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [triArea_def, triSignedArea2D_rectUpperTri, abs_of_pos (by positivity)]

theorem triArea_mem_rectUniformTriMesh {Lx Ly : ℝ} {hLx : 0 < Lx} {hLy : 0 < Ly}
    {N : ℕ} {hN : 0 < N} {T : Affine.Triangle ℝ Vec2}
    (hT : T ∈ rectUniformTriMesh Lx Ly hLx hLy N hN) :
    triArea T = Lx * Ly / (2 * (N : ℝ) ^ 2) := by
  obtain ⟨i, j, rfl | rfl⟩ := (mem_rectUniformTriMesh_iff Lx Ly hLx hLy N hN).mp hT <;> simp

/-- Exact total area partition: all `2 N²` cell areas in `rectUniformTriMesh` sum to `Lx * Ly`. -/
@[grind =] theorem sum_triArea_rectUniformTriMesh (Lx Ly : ℝ) (hLx : 0 < Lx) (hLy : 0 < Ly)
    (N : ℕ) (hN : 0 < N) :
    (∑ T ∈ rectUniformTriMesh Lx Ly hLx hLy N hN, triArea T) = Lx * Ly := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [Finset.sum_congr rfl fun T hT ↦ triArea_mem_rectUniformTriMesh hT, Finset.sum_const,
    card_rectUniformTriMesh, nsmul_eq_mul]; push_cast; field_simp [hNne]

private lemma edgeLength_eq_of_sq {T : Affine.Triangle ℝ Vec2} {k : Fin 3} {L : ℝ} (hL : 0 < L)
    (hsq : (triEdgeVec T k 0) ^ 2 + (triEdgeVec T k 1) ^ 2 = L ^ 2) : triEdgeLength T k = L := by
  have h : triEdgeLength T k ^ 2 = L ^ 2 := by rw [triEdgeLength_def, norm_sq_eq_coord_sum, hsq]
  nlinarith [triEdgeLength_pos T k]

private lemma hyp_altitude_le_legs {Lx Ly : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly) {N : ℕ} (hN : 0 < N) :
    let h_hyp := Lx * Ly / ((N : ℝ) * Real.sqrt (Lx ^ 2 + Ly ^ 2))
    h_hyp ≤ Lx / N ∧ h_hyp ≤ Ly / N := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hLx_le : Lx ≤ Real.sqrt (Lx ^ 2 + Ly ^ 2) :=
    Real.le_sqrt_of_sq_le (by linarith [sq_nonneg Ly])
  have hLy_le : Ly ≤ Real.sqrt (Lx ^ 2 + Ly ^ 2) :=
    Real.le_sqrt_of_sq_le (by linarith [sq_nonneg Lx])
  refine ⟨?_, ?_⟩
  · calc Lx * Ly / ((N : ℝ) * Real.sqrt (Lx ^ 2 + Ly ^ 2))
        ≤ Lx * Ly / ((N : ℝ) * Ly) := div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_left hLy_le hNpos.le)
      _ = Lx / N := by field_simp [hLy.ne', hNpos.ne']
  · calc Lx * Ly / ((N : ℝ) * Real.sqrt (Lx ^ 2 + Ly ^ 2))
        ≤ Lx * Ly / ((N : ℝ) * Lx) := div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_left hLx_le hNpos.le)
      _ = Ly / N := by field_simp [hLx.ne', hNpos.ne']

/-- Exact minimum altitude `Lx * Ly / (N * √(Lx² + Ly²))` of every lower-right cell. -/
@[simp, grind =] theorem triMinAltitude_rectLowerTri (Lx Ly : ℝ) (hLx : 0 < Lx) (hLy : 0 < Ly)
    (N : ℕ) (hN : 0 < N) (i j : Fin N) :
    triMinAltitude (rectLowerTri Lx Ly hLx hLy N hN i j) =
      Lx * Ly / ((N : ℝ) * Real.sqrt (Lx ^ 2 + Ly ^ 2)) := by
  set T := rectLowerTri Lx Ly hLx hLy N hN i j
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN; have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  have hrt_pos : 0 < Real.sqrt (Lx ^ 2 + Ly ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hl0 : triEdgeLength T 0 = Ly / N := edgeLength_eq_of_sq (by positivity) (by
    simp only [T, triEdgeVec_apply, edgeStartIdx_zero, edgeEndIdx_zero, rectLowerTri_points_one,
      rectLowerTri_points_two, rectGridPoint_zero, rectGridPoint_one, Nat.cast_add, Nat.cast_one]
    field_simp [hNne]; ring)
  have hl1 : triEdgeLength T 1 = Real.sqrt (Lx ^ 2 + Ly ^ 2) / N :=
    edgeLength_eq_of_sq (by positivity) (by
      rw [div_pow, Real.sq_sqrt (by positivity)]
      simp only [T, triEdgeVec_apply, edgeStartIdx_one, edgeEndIdx_one, rectLowerTri_points_two,
        rectLowerTri_points_zero, rectGridPoint_zero, rectGridPoint_one, Nat.cast_add, Nat.cast_one]
      field_simp [hNne]; ring)
  have hl2 : triEdgeLength T 2 = Lx / N := edgeLength_eq_of_sq (by positivity) (by
    simp only [T, triEdgeVec_apply, edgeStartIdx_two, edgeEndIdx_two, rectLowerTri_points_zero,
      rectLowerTri_points_one, rectGridPoint_zero, rectGridPoint_one, Nat.cast_add, Nat.cast_one]
    field_simp [hNne]; ring)
  obtain ⟨hle1, hle2⟩ := hyp_altitude_le_legs hLx hLy hN
  rw [triMinAltitude_def, triAltitude_def, triAltitude_def, triAltitude_def, triArea_rectLowerTri,
    hl0, hl1, hl2, show 2 * (Lx * Ly / (2 * (N : ℝ) ^ 2)) / (Ly / N) = Lx / N by
      field_simp [hNne, hLy.ne'],
    show 2 * (Lx * Ly / (2 * (N : ℝ) ^ 2)) / (Real.sqrt (Lx ^ 2 + Ly ^ 2) / N) =
      Lx * Ly / ((N : ℝ) * Real.sqrt (Lx ^ 2 + Ly ^ 2)) by field_simp [hNne, hrt_pos.ne'],
    show 2 * (Lx * Ly / (2 * (N : ℝ) ^ 2)) / (Lx / N) = Ly / N by field_simp [hNne, hLx.ne'],
    min_eq_left hle2, min_eq_right hle1]

/-- Exact minimum altitude `Lx * Ly / (N * √(Lx² + Ly²))` of every upper-left cell. -/
@[simp, grind =] theorem triMinAltitude_rectUpperTri (Lx Ly : ℝ) (hLx : 0 < Lx) (hLy : 0 < Ly)
    (N : ℕ) (hN : 0 < N) (i j : Fin N) :
    triMinAltitude (rectUpperTri Lx Ly hLx hLy N hN i j) =
      Lx * Ly / ((N : ℝ) * Real.sqrt (Lx ^ 2 + Ly ^ 2)) := by
  set T := rectUpperTri Lx Ly hLx hLy N hN i j
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN; have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  have hrt_pos : 0 < Real.sqrt (Lx ^ 2 + Ly ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hl0 : triEdgeLength T 0 = Lx / N := edgeLength_eq_of_sq (by positivity) (by
    simp only [T, triEdgeVec_apply, edgeStartIdx_zero, edgeEndIdx_zero, rectUpperTri_points_one,
      rectUpperTri_points_two, rectGridPoint_zero, rectGridPoint_one, Nat.cast_add, Nat.cast_one]
    field_simp [hNne]; ring)
  have hl1 : triEdgeLength T 1 = Ly / N := edgeLength_eq_of_sq (by positivity) (by
    simp only [T, triEdgeVec_apply, edgeStartIdx_one, edgeEndIdx_one, rectUpperTri_points_two,
      rectUpperTri_points_zero, rectGridPoint_zero, rectGridPoint_one, Nat.cast_add, Nat.cast_one]
    field_simp [hNne]; ring)
  have hl2 : triEdgeLength T 2 = Real.sqrt (Lx ^ 2 + Ly ^ 2) / N :=
    edgeLength_eq_of_sq (by positivity) (by
      rw [div_pow, Real.sq_sqrt (by positivity)]
      simp only [T, triEdgeVec_apply, edgeStartIdx_two, edgeEndIdx_two, rectUpperTri_points_zero,
        rectUpperTri_points_one, rectGridPoint_zero, rectGridPoint_one, Nat.cast_add, Nat.cast_one]
      field_simp [hNne]; ring)
  obtain ⟨hle1, hle2⟩ := hyp_altitude_le_legs hLx hLy hN
  rw [triMinAltitude_def, triAltitude_def, triAltitude_def, triAltitude_def, triArea_rectUpperTri,
    hl0, hl1, hl2, show 2 * (Lx * Ly / (2 * (N : ℝ) ^ 2)) / (Lx / N) = Ly / N by
      field_simp [hNne, hLx.ne'],
    show 2 * (Lx * Ly / (2 * (N : ℝ) ^ 2)) / (Ly / N) = Lx / N by field_simp [hNne, hLy.ne'],
    show 2 * (Lx * Ly / (2 * (N : ℝ) ^ 2)) / (Real.sqrt (Lx ^ 2 + Ly ^ 2) / N) =
      Lx * Ly / ((N : ℝ) * Real.sqrt (Lx ^ 2 + Ly ^ 2)) by field_simp [hNne, hrt_pos.ne'],
    min_eq_right hle1, min_eq_right hle2]

/-- Every lower-right and upper-left cell in `rectUniformTriMesh` has identical minimum altitude. -/
theorem triMinAltitude_rectLowerTri_eq_rectUpperTri (Lx Ly : ℝ) (hLx : 0 < Lx) (hLy : 0 < Ly)
    (N : ℕ) (hN : 0 < N) (i j i' j' : Fin N) :
    triMinAltitude (rectLowerTri Lx Ly hLx hLy N hN i j) =
      triMinAltitude (rectUpperTri Lx Ly hLx hLy N hN i' j') := by simp

theorem triMinAltitude_mem_rectUniformTriMesh {Lx Ly : ℝ} {hLx : 0 < Lx} {hLy : 0 < Ly}
    {N : ℕ} {hN : 0 < N} {T : Affine.Triangle ℝ Vec2}
    (hT : T ∈ rectUniformTriMesh Lx Ly hLx hLy N hN) :
    triMinAltitude T = Lx * Ly / ((N : ℝ) * Real.sqrt (Lx ^ 2 + Ly ^ 2)) := by
  obtain ⟨i, j, rfl | rfl⟩ := (mem_rectUniformTriMesh_iff Lx Ly hLx hLy N hN).mp hT <;> simp

/-- Global maximum minimum altitude on `rectUniformTriMesh` equals the uniform cell altitude. -/
@[simp, grind =] theorem maxIndicator_triMinAltitude_rectUniformTriMesh
    (Lx Ly : ℝ) (hLx : 0 < Lx) (hLy : 0 < Ly) (N : ℕ) (hN : 0 < N) :
    FiniteElement.maxIndicator (rectUniformTriMesh Lx Ly hLx hLy N hN) triMinAltitude =
      Lx * Ly / ((N : ℝ) * Real.sqrt (Lx ^ 2 + Ly ^ 2)) := by
  have h0 : rectLowerTri Lx Ly hLx hLy N hN ⟨0, hN⟩ ⟨0, hN⟩ ∈
      rectUniformTriMesh Lx Ly hLx hLy N hN :=
    rectLowerTri_mem_rectUniformTriMesh Lx Ly hLx hLy N hN _ _
  refine le_antisymm ?_ (by simpa using FiniteElement.le_maxIndicator (η := triMinAltitude) h0)
  exact (FiniteElement.maxIndicator_le_iff ⟨_, h0⟩).mpr fun T hT ↦
    by rw [triMinAltitude_mem_rectUniformTriMesh hT]

/-- Every cell in `rectUniformTriMesh` sits at dyadic cell level `0`, and each 1-to-4 midpoint
child `regularChild T s` sits at dyadic cell level `1`. -/
theorem cellLevel_rectUniformTriMesh_eq_zero {Lx Ly : ℝ} {hLx : 0 < Lx} {hLy : 0 < Ly}
    {N : ℕ} {hN : 0 < N} {T : Affine.Triangle ℝ Vec2}
    (hT : T ∈ rectUniformTriMesh Lx Ly hLx hLy N hN) :
    let r_max := FiniteElement.maxIndicator (rectUniformTriMesh Lx Ly hLx hLy N hN) triMinAltitude
    cellLevel r_max (triMinAltitude T) = 0 ∧
      ∀ s : Fin 4, cellLevel r_max (triMinAltitude (regularChild T s)) = 1 := by
  dsimp only
  have hr_eq : FiniteElement.maxIndicator (rectUniformTriMesh Lx Ly hLx hLy N hN) triMinAltitude =
      triMinAltitude T := by
    rw [maxIndicator_triMinAltitude_rectUniformTriMesh, triMinAltitude_mem_rectUniformTriMesh hT]
  rw [hr_eq]
  refine ⟨cellLevel_self (triMinAltitude_pos T), fun s ↦ ?_⟩
  simpa using cellLevel_regularChild_dyadic T (triMinAltitude_pos T)
    (by simp : triMinAltitude T = triMinAltitude T / (2 : ℝ) ^ 0) s

/-! ### 2. Velocity Desingularization Near Dry States -/

/-- Mesh-scale desingularization parameter `τ = max_{j ∈ mesh} (area j)²`. -/
noncomputable def desingTau {α : Type*} (mesh : Finset α) (area : α → ℝ) : ℝ :=
  FiniteElement.maxIndicator mesh (fun j ↦ (area j) ^ 2)
theorem desingTau_def {α : Type*} (mesh : Finset α) (area : α → ℝ) :
    desingTau mesh area = FiniteElement.maxIndicator mesh (fun j ↦ (area j) ^ 2) := by rfl
@[simp] theorem desingTau_empty {α : Type*} (area : α → ℝ) :
    desingTau (∅ : Finset α) area = 0 := by rw [desingTau_def, FiniteElement.maxIndicator_empty]
theorem desingTau_nonneg {α : Type*} (mesh : Finset α) (area : α → ℝ) :
    0 ≤ desingTau mesh area := FiniteElement.maxIndicator_nonneg fun j _ ↦ sq_nonneg (area j)
theorem sq_area_le_desingTau {α : Type*} {mesh : Finset α} (area : α → ℝ) {j : α}
    (hj : j ∈ mesh) : (area j) ^ 2 ≤ desingTau mesh area :=
  FiniteElement.le_maxIndicator (η := fun i ↦ (area i) ^ 2) hj
theorem desingTau_pos {α : Type*} {mesh : Finset α} {area : α → ℝ} {j : α}
    (hj : j ∈ mesh) (ha : area j ≠ 0) : 0 < desingTau mesh area :=
  (sq_pos_of_ne_zero ha).trans_le (sq_area_le_desingTau area hj)

@[simp, grind =] theorem desingTau_rectUniformTriMesh (Lx Ly : ℝ) (hLx : 0 < Lx) (hLy : 0 < Ly)
    (N : ℕ) (hN : 0 < N) :
    desingTau (rectUniformTriMesh Lx Ly hLx hLy N hN) triArea =
      (Lx * Ly / (2 * (N : ℝ) ^ 2)) ^ 2 := by
  have h0 : rectLowerTri Lx Ly hLx hLy N hN ⟨0, hN⟩ ⟨0, hN⟩ ∈
      rectUniformTriMesh Lx Ly hLx hLy N hN :=
    rectLowerTri_mem_rectUniformTriMesh Lx Ly hLx hLy N hN _ _
  refine le_antisymm ?_ (by simpa using sq_area_le_desingTau triArea h0)
  rw [desingTau_def]
  exact (FiniteElement.maxIndicator_le_iff ⟨_, h0⟩).mpr fun T hT ↦
    by rw [triArea_mem_rectUniformTriMesh hT]

/-- Desingularized velocity component from water depth `h` and discharge `q` with mesh scale `τ`
and depth threshold `ε`. -/
noncomputable def desingVelocity (τ ε h q : ℝ) : ℝ :=
  if h < ε then Real.sqrt 2 * h * q / Real.sqrt (h ^ 4 + max (h ^ 4) τ) else q / h
theorem desingVelocity_def (τ ε h q : ℝ) :
    desingVelocity τ ε h q =
      if h < ε then Real.sqrt 2 * h * q / Real.sqrt (h ^ 4 + max (h ^ 4) τ) else q / h := by rfl
theorem desingVelocity_of_lt {τ ε h q : ℝ} (hh : h < ε) :
    desingVelocity τ ε h q = Real.sqrt 2 * h * q / Real.sqrt (h ^ 4 + max (h ^ 4) τ) := by
  rw [desingVelocity_def, ite_eq_left_iff.mpr fun hnot ↦ (hnot hh).elim]
theorem desingVelocity_of_ge {τ ε h q : ℝ} (hh : ε ≤ h) : desingVelocity τ ε h q = q / h := by
  rw [desingVelocity_def, ite_eq_right_iff.mpr fun hlt ↦ (not_lt_of_ge hh hlt).elim]
theorem desingVelocity_zero_depth {τ ε q : ℝ} (hε : 0 < ε) : desingVelocity τ ε 0 q = 0 := by
  rw [desingVelocity_of_lt hε]; simp
@[simp, grind =] theorem desingVelocity_zero_discharge (τ ε h : ℝ) :
    desingVelocity τ ε h 0 = 0 := by rw [desingVelocity_def]; split_ifs <;> simp

/-- Normalization consistency: for `0 < h` and `τ ≤ h ^ 4`, `desingVelocity τ ε h q = q / h`. -/
theorem desingVelocity_eq_div_of_tau_le_pow_four {τ ε h q : ℝ} (hh : 0 < h) (hτ : τ ≤ h ^ 4) :
    desingVelocity τ ε h q = q / h := by
  rw [desingVelocity_def]; split_ifs with hlt
  · have hden : Real.sqrt (h ^ 4 + max (h ^ 4) τ) = Real.sqrt 2 * h ^ 2 := by
      rw [max_eq_left hτ, show h ^ 4 + h ^ 4 = 2 * (h ^ 2) ^ 2 by ring,
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq (sq_nonneg h)]
    have hrt2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    rw [hden]; field_simp [hh.ne', hrt2]
  · rfl

/-- Smooth bounded regularization near dry states: for `0 < τ` and `0 ≤ h < ε`,
`|desingVelocity τ ε h q| ≤ √2 * h * |q| / √τ`. -/
theorem abs_desingVelocity_le {τ ε h q : ℝ} (hτ : 0 < τ) (hh0 : 0 ≤ h) (hhε : h < ε) :
    |desingVelocity τ ε h q| ≤ Real.sqrt 2 * h * |q| / Real.sqrt τ := by
  rw [desingVelocity_of_lt hhε, abs_div, abs_mul, abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg 2), abs_of_nonneg hh0, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr hτ)
    (Real.sqrt_le_sqrt ((le_max_right (h ^ 4) τ).trans (le_add_of_nonneg_left (pow_nonneg hh0 4))))

/-! ### 3. Benchmark Topographies and Initial States -/

private lemma contDiff_gauss2D (A cx x0 cy y0 : ℝ) :
    ContDiff ℝ 1 (fun x : Vec2 ↦ A * Real.exp (-cx * (x 0 - x0) ^ 2 - cy * (x 1 - y0) ^ 2)) := by
  let p0 : Vec2 →L[ℝ] ℝ := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).comp
    (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap
  let p1 : Vec2 →L[ℝ] ℝ := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).comp
    (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap
  have c0 : ContDiff ℝ 1 (fun x : Vec2 ↦ x 0) := p0.contDiff
  have c1 : ContDiff ℝ 1 (fun x : Vec2 ↦ x 1) := p1.contDiff
  exact contDiff_const.mul (Real.contDiff_exp.comp
    ((contDiff_const.mul ((c0.sub contDiff_const).pow 2)).sub
      (contDiff_const.mul ((c1.sub contDiff_const).pow 2))))

private lemma hasScalarPartialsAt2D_of_contDiff {B : Vec2 → ℝ} (hB : ContDiff ℝ 1 B) (x : Vec2) :
    HasScalarPartialsAt2D B x :=
  have hd : DifferentiableAt ℝ B x := hB.differentiable one_ne_zero x
  have hc := fun i : Fin 2 ↦ (show DifferentiableAt ℝ B
    (x + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)) by simpa using hd).comp 0
    (((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add
      x).differentiableAt
  ⟨hc 0, hc 1⟩

private lemma gauss2D_le {A cx x0 cy y0 : ℝ} (hA : 0 ≤ A) (hcx : 0 ≤ cx) (hcy : 0 ≤ cy)
    (x : Vec2) : A * Real.exp (-cx * (x 0 - x0) ^ 2 - cy * (x 1 - y0) ^ 2) ≤ A := by
  have hexp_arg : -cx * (x 0 - x0) ^ 2 - cy * (x 1 - y0) ^ 2 ≤ 0 := by
    nlinarith [sq_nonneg (x 0 - x0), sq_nonneg (x 1 - y0)]
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr hexp_arg) hA).trans (mul_one A).le

/-! #### 3.1. Smooth Gaussian Hump Accuracy Benchmark -/

/-- Smooth single-hump bottom topography `B(x, y) = (1 / 2) exp(-25 (x - 1)² - 50 (y - 1 / 2)²)`. -/
noncomputable def ex1Bed (x : Vec2) : ℝ :=
  (1 / 2) * Real.exp (-25 * (x 0 - 1) ^ 2 - 50 * (x 1 - 1 / 2) ^ 2)
theorem ex1Bed_def (x : Vec2) :
    ex1Bed x = (1 / 2) * Real.exp (-25 * (x 0 - 1) ^ 2 - 50 * (x 1 - 1 / 2) ^ 2) := by rfl
/-- Constant initial water-surface elevation `w(x, y, 0) = 1` for the accuracy benchmark. -/
def ex1InitW (_ : Vec2) : ℝ := 1
theorem ex1InitW_def : ex1InitW = fun _ ↦ 1 := by rfl
@[simp, grind =] theorem ex1InitW_apply (x : Vec2) : ex1InitW x = 1 := by rfl
/-- Uniform initial horizontal `x`-velocity `u(x, y, 0) = 3 / 10` for the accuracy benchmark. -/
noncomputable def ex1InitU (_ : Vec2) : ℝ := 3 / 10
theorem ex1InitU_def : ex1InitU = fun _ ↦ 3 / 10 := by rfl
@[simp, grind =] theorem ex1InitU_apply (x : Vec2) : ex1InitU x = 3 / 10 := by rfl
/-- Zero initial horizontal `y`-velocity `v(x, y, 0) = 0` for the accuracy benchmark. -/
def ex1InitV (_ : Vec2) : ℝ := 0
theorem ex1InitV_def : ex1InitV = fun _ ↦ 0 := by rfl
@[simp, grind =] theorem ex1InitV_apply (x : Vec2) : ex1InitV x = 0 := by rfl
theorem ex1Bed_pos (x : Vec2) : 0 < ex1Bed x := by
  rw [ex1Bed_def]; exact mul_pos (by norm_num) (Real.exp_pos _)
theorem ex1Bed_le_half (x : Vec2) : ex1Bed x ≤ 1 / 2 := by
  rw [ex1Bed_def]; exact gauss2D_le (by norm_num) (by norm_num) (by norm_num) x
@[grind =] theorem ex1Bed_peak : ex1Bed (vec2 1 (1 / 2)) = 1 / 2 := by rw [ex1Bed_def]; simp
theorem half_le_ex1Init_depth (x : Vec2) : 1 / 2 ≤ ex1InitW x - ex1Bed x := by
  linarith [ex1InitW_apply x, ex1Bed_le_half x]
theorem contDiff_ex1Bed : ContDiff ℝ 1 ex1Bed := contDiff_gauss2D (1 / 2) 25 1 50 (1 / 2)
theorem hasScalarPartialsAt2D_ex1Bed (x : Vec2) : HasScalarPartialsAt2D ex1Bed x :=
  hasScalarPartialsAt2D_of_contDiff contDiff_ex1Bed x
theorem ex1Bed_lakeAtRest_conservative (g : ℝ) (I : Set ℝ) (Ω : Set Vec2) :
    SatisfiesSaintVenantConservative g I Ω ex1Bed
      (fun _ x ↦ ex1InitW x - ex1Bed x) (fun _ _ ↦ 0) (fun _ _ ↦ 0) :=
  satisfiesSaintVenantConservative_lakeAtRest g 1 I Ω fun x _ ↦ hasScalarPartialsAt2D_ex1Bed x
theorem ex1Bed_lakeAtRest_manning (I : Set ℝ) (Ω : Set Vec2) :
    SatisfiesSaintVenantManning (98 / 10) (1 / 100) I Ω ex1Bed
      (fun _ x ↦ ex1InitW x - ex1Bed x) (fun _ _ ↦ 0) (fun _ _ ↦ 0) :=
  satisfiesSaintVenantManning_lakeAtRest (98 / 10) (1 / 100) 1 I Ω
    (fun x _ ↦ hasScalarPartialsAt2D_ex1Bed x) (fun x _ ↦ by linarith [ex1Bed_le_half x])

/-! #### 3.2. Well-Balanced Submerged Gaussian Hump Benchmark -/

/-- Submerged Gaussian hump bottom topography
`B(x, y) = (4 / 5) exp(-5 (x - 9 / 10)² - 50 (y - 1 / 2)²)`. -/
noncomputable def ex2SubmergedBed (x : Vec2) : ℝ :=
  (4 / 5) * Real.exp (-5 * (x 0 - 9 / 10) ^ 2 - 50 * (x 1 - 1 / 2) ^ 2)
theorem ex2SubmergedBed_def (x : Vec2) :
    ex2SubmergedBed x =
      (4 / 5) * Real.exp (-5 * (x 0 - 9 / 10) ^ 2 - 50 * (x 1 - 1 / 2) ^ 2) := by rfl
/-- Strip-perturbed initial water surface (`1 + ε` on `1 / 20 < x < 3 / 20`, else `1`). -/
noncomputable def ex2InitW (ε : ℝ) (x : Vec2) : ℝ :=
  if 1 / 20 < x 0 ∧ x 0 < 3 / 20 then 1 + ε else 1
theorem ex2InitW_def (ε : ℝ) (x : Vec2) :
    ex2InitW ε x = if 1 / 20 < x 0 ∧ x 0 < 3 / 20 then 1 + ε else 1 := by rfl
@[simp, grind =] theorem ex2InitW_zero (x : Vec2) : ex2InitW 0 x = 1 := by
  rw [ex2InitW_def, add_zero, ite_id]
theorem ex2SubmergedBed_pos (x : Vec2) : 0 < ex2SubmergedBed x := by
  rw [ex2SubmergedBed_def]; exact mul_pos (by norm_num) (Real.exp_pos _)
theorem ex2SubmergedBed_le (x : Vec2) : ex2SubmergedBed x ≤ 4 / 5 := by
  rw [ex2SubmergedBed_def]; exact gauss2D_le (by norm_num) (by norm_num) (by norm_num) x
@[grind =] theorem ex2SubmergedBed_peak :
    ex2SubmergedBed (vec2 (9 / 10) (1 / 2)) = 4 / 5 := by rw [ex2SubmergedBed_def]; simp
theorem fifth_le_ex2Init_depth_zero (x : Vec2) :
    1 / 5 ≤ ex2InitW 0 x - ex2SubmergedBed x := by linarith [ex2InitW_zero x, ex2SubmergedBed_le x]
theorem contDiff_ex2SubmergedBed : ContDiff ℝ 1 ex2SubmergedBed :=
  contDiff_gauss2D (4 / 5) 5 (9 / 10) 50 (1 / 2)
theorem hasScalarPartialsAt2D_ex2SubmergedBed (x : Vec2) :
    HasScalarPartialsAt2D ex2SubmergedBed x :=
  hasScalarPartialsAt2D_of_contDiff contDiff_ex2SubmergedBed x
theorem ex2SubmergedBed_lakeAtRest_conservative (g : ℝ) (I : Set ℝ) (Ω : Set Vec2) :
    SatisfiesSaintVenantConservative g I Ω ex2SubmergedBed
      (fun _ x ↦ ex2InitW 0 x - ex2SubmergedBed x) (fun _ _ ↦ 0) (fun _ _ ↦ 0) := by
  simpa only [ex2InitW_zero] using satisfiesSaintVenantConservative_lakeAtRest g 1 I Ω
    fun x _ ↦ hasScalarPartialsAt2D_ex2SubmergedBed x

theorem ex2SubmergedBed_lakeAtRest_weakMass {T_final : ℝ} (hT : 0 < T_final)
    {Ω : Set Vec2} (hΩ : IsOpen Ω) :
    IsWeakMassConservation T_final Ω (fun _ x ↦ ex2InitW 0 x) (fun _ _ ↦ 0) (fun _ _ ↦ 0) := by
  have hh_cd : ContDiffOn ℝ 1 (Function.uncurry fun (_ : ℝ) x ↦ 1 - ex2SubmergedBed x)
      (Set.Icc 0 T_final ×ˢ Ω) :=
    (contDiff_const.sub (contDiff_ex2SubmergedBed.comp contDiff_snd)).contDiffOn
  have hweak := isWeakMassConservation_of_saintVenantConservative (g := 1) hT hΩ
    contDiff_ex2SubmergedBed.contDiffOn hh_cd contDiffOn_const contDiffOn_const
    (satisfiesSaintVenantConservative_lakeAtRest 1 1 (Set.Icc 0 T_final) Ω
      fun x _ ↦ hasScalarPartialsAt2D_ex2SubmergedBed x)
  simpa only [sub_add_cancel, mul_zero, ex2InitW_zero] using hweak

theorem ex2SubmergedBed_lakeAtRest_manning (I : Set ℝ) (Ω : Set Vec2) :
    SatisfiesSaintVenantManning (98 / 10) (1 / 100) I Ω ex2SubmergedBed
      (fun _ x ↦ ex2InitW 0 x - ex2SubmergedBed x) (fun _ _ ↦ 0) (fun _ _ ↦ 0) := by
  simpa only [ex2InitW_zero] using satisfiesSaintVenantManning_lakeAtRest (98 / 10) (1 / 100) 1
    I Ω (fun x _ ↦ hasScalarPartialsAt2D_ex2SubmergedBed x)
    (fun x _ ↦ by linarith [ex2SubmergedBed_le x])

/-! #### 3.3. Partially Submerged Conical Island with Wet/Dry Interface -/

/-- Partially submerged truncated-cone island topography centered at `(1 / 2, 1 / 2)`. -/
noncomputable def ex2IslandBed (x : Vec2) : ℝ :=
  let r := ‖x - vec2 (1 / 2) (1 / 2)‖
  if r ≤ 1 / 10 then 11 / 10 else if 1 / 10 < r ∧ r ≤ 1 / 5 then 11 * (1 / 5 - r) else 0
theorem ex2IslandBed_def (x : Vec2) :
    ex2IslandBed x =
      if ‖x - vec2 (1 / 2) (1 / 2)‖ ≤ 1 / 10 then 11 / 10
      else if 1 / 10 < ‖x - vec2 (1 / 2) (1 / 2)‖ ∧ ‖x - vec2 (1 / 2) (1 / 2)‖ ≤ 1 / 5 then
        11 * (1 / 5 - ‖x - vec2 (1 / 2) (1 / 2)‖)
      else 0 := by rfl
theorem norm_sub_islandCenter_eq_sqrt (x : Vec2) :
    ‖x - vec2 (1 / 2) (1 / 2)‖ = Real.sqrt ((x 0 - 1 / 2) ^ 2 + (x 1 - 1 / 2) ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_eq_coord_sum]; simp

/-- Strip-perturbed initial water-surface elevation around the partially submerged island. -/
noncomputable def ex2IslandInitW (ε : ℝ) (x : Vec2) : ℝ :=
  if 1 / 10 < x 0 ∧ x 0 < 1 / 5 then 1 + ε else max 1 (ex2IslandBed x)
theorem ex2IslandInitW_def (ε : ℝ) (x : Vec2) :
    ex2IslandInitW ε x =
      if 1 / 10 < x 0 ∧ x 0 < 1 / 5 then 1 + ε else max 1 (ex2IslandBed x) := by rfl

private lemma ex2IslandBed_eq_clamp (x : Vec2) :
    ex2IslandBed x = max 0 (min (11 / 10) (11 * (1 / 5 - ‖x - vec2 (1 / 2) (1 / 2)‖))) := by
  rw [ex2IslandBed_def]; set r := ‖x - vec2 (1 / 2) (1 / 2)‖; split_ifs with h1 h2
  · rw [min_eq_left (by linarith), max_eq_right (by norm_num)]
  · rw [min_eq_right (by linarith [h2.1]), max_eq_right (by linarith [h2.2])]
  · have hr : 1 / 5 < r := by by_contra hle; exact h2 ⟨lt_of_not_ge h1, not_lt.mp hle⟩
    rw [min_eq_right (by linarith), max_eq_left (by linarith)]

theorem ex2IslandBed_nonneg (x : Vec2) : 0 ≤ ex2IslandBed x := by
  rw [ex2IslandBed_eq_clamp]; exact le_max_left _ _
theorem ex2IslandBed_le (x : Vec2) : ex2IslandBed x ≤ 11 / 10 := by
  rw [ex2IslandBed_eq_clamp]; exact max_le (by norm_num) (min_le_left _ _)
@[grind =] theorem ex2IslandBed_center : ex2IslandBed (vec2 (1 / 2) (1 / 2)) = 11 / 10 := by
  rw [ex2IslandBed_def, sub_self, norm_zero]
  exact ite_eq_left_iff.mpr fun h ↦ (h (by norm_num)).elim
@[grind =] theorem ex2IslandBed_origin : ex2IslandBed (vec2 0 0) = 0 := by
  have hgt : 1 / 5 < ‖vec2 0 0 - vec2 (1 / 2) (1 / 2)‖ := by
    have hsq : (1 / 5 : ℝ) ^ 2 < ‖vec2 0 0 - vec2 (1 / 2) (1 / 2)‖ ^ 2 := by
      rw [vec2_sub, norm_vec2_sq]; norm_num
    nlinarith [norm_nonneg (vec2 0 0 - vec2 (1 / 2) (1 / 2))]
  rw [ex2IslandBed_def, ite_eq_right_iff.mpr fun h1 ↦ (not_lt_of_ge h1 (by linarith)).elim,
    ite_eq_right_iff.mpr fun h2 ↦ (not_lt_of_ge h2.2 hgt).elim]

theorem ex2IslandBed_continuous : Continuous ex2IslandBed := by
  rw [funext ex2IslandBed_eq_clamp]
  exact continuous_const.max (continuous_const.min
    (continuous_const.mul (continuous_const.sub (continuous_id.sub continuous_const).norm)))

/-- Geometric separation of the perturbation strip `(1 / 10, 1 / 5) × ℝ` from `r ≤ 1 / 5`: on
`1 / 10 < x 0 < 1 / 5`, `‖x - (1 / 2, 1 / 2)‖ > 3 / 10 > 1 / 5` so `ex2IslandBed x = 0`, ensuring
`ex2IslandBed x ≤ ex2IslandInitW ε x` everywhere on `Vec2` for `0 ≤ ε`. -/
theorem ex2IslandBed_le_ex2IslandInitW {ε : ℝ} (hε : 0 ≤ ε) (x : Vec2) :
    ex2IslandBed x ≤ ex2IslandInitW ε x := by
  rw [ex2IslandInitW_def]; split_ifs with hstrip
  · have hr_gt : 1 / 5 < ‖x - vec2 (1 / 2) (1 / 2)‖ := by
      have hsq : (3 / 10 : ℝ) ^ 2 < ‖x - vec2 (1 / 2) (1 / 2)‖ ^ 2 := by
        rw [norm_sq_eq_coord_sum]; simp only [PiLp.sub_apply, vec2_zero]
        have hx0 : 3 / 10 < -(x 0 - 1 / 2) := by linarith [hstrip.2]
        nlinarith [sq_nonneg ((x - vec2 (1 / 2) (1 / 2)) 1)]
      nlinarith [norm_nonneg (x - vec2 (1 / 2) (1 / 2))]
    have hbed0 : ex2IslandBed x = 0 := by
      rw [ex2IslandBed_def, ite_eq_right_iff.mpr fun h1 ↦ (not_lt_of_ge h1 (by linarith)).elim,
        ite_eq_right_iff.mpr fun h2 ↦ (not_lt_of_ge h2.2 hr_gt).elim]
    linarith
  · exact le_max_right 1 (ex2IslandBed x)

theorem ex2Island_dry_at_center (ε : ℝ) :
    ex2IslandInitW ε (vec2 (1 / 2) (1 / 2)) - ex2IslandBed (vec2 (1 / 2) (1 / 2)) = 0 := by
  rw [ex2IslandInitW_def, ex2IslandBed_center,
    ite_eq_right_iff.mpr fun h ↦ by norm_num at h, max_eq_right (by norm_num)]; ring
theorem ex2Island_wet_at_origin (ε : ℝ) :
    ex2IslandInitW ε (vec2 0 0) - ex2IslandBed (vec2 0 0) = 1 := by
  rw [ex2IslandInitW_def, ex2IslandBed_origin,
    ite_eq_right_iff.mpr fun h ↦ by norm_num at h, max_eq_left zero_le_one, sub_zero]

/-! #### 3.4. Three-Obstacle Dam-Break Benchmark -/

/-- Three-obstacle Gaussian bottom topography on `[0, 6] × [0, 6]`. -/
noncomputable def ex3DamBreakBed (x : Vec2) : ℝ :=
  max ((1 / 2) * Real.exp (-8 * (x 0 - 2) ^ 2 - 10 * (x 1 - 3) ^ 2))
    (max ((1 / 5) * Real.exp (-3 * (x 0 - 4) ^ 2 - 4 * (x 1 - 24 / 5) ^ 2))
      ((1 / 5) * Real.exp (-3 * (x 0 - 4) ^ 2 - 4 * (x 1 - 6 / 5) ^ 2)))
theorem ex3DamBreakBed_def (x : Vec2) :
    ex3DamBreakBed x =
      max ((1 / 2) * Real.exp (-8 * (x 0 - 2) ^ 2 - 10 * (x 1 - 3) ^ 2))
        (max ((1 / 5) * Real.exp (-3 * (x 0 - 4) ^ 2 - 4 * (x 1 - 24 / 5) ^ 2))
          ((1 / 5) * Real.exp (-3 * (x 0 - 4) ^ 2 - 4 * (x 1 - 6 / 5) ^ 2))) := by rfl

/-- Dam-break initial water surface (`1 / 2` on the upstream reservoir `0 ≤ x < 1`, else `B`). -/
noncomputable def ex3DamBreakInitW (x : Vec2) : ℝ :=
  if 0 ≤ x 0 ∧ x 0 < 1 then 1 / 2 else ex3DamBreakBed x
theorem ex3DamBreakInitW_def (x : Vec2) :
    ex3DamBreakInitW x = if 0 ≤ x 0 ∧ x 0 < 1 then 1 / 2 else ex3DamBreakBed x := by rfl

theorem ex3DamBreakBed_pos (x : Vec2) : 0 < ex3DamBreakBed x := by
  rw [ex3DamBreakBed_def]; exact (mul_pos (by norm_num) (Real.exp_pos _)).trans_le (le_max_left _ _)
theorem ex3DamBreakBed_le_half (x : Vec2) : ex3DamBreakBed x ≤ 1 / 2 := by
  rw [ex3DamBreakBed_def]
  refine max_le (gauss2D_le (by norm_num) (by norm_num) (by norm_num) x) (max_le ?_ ?_) <;>
    exact (gauss2D_le (by norm_num) (by norm_num) (by norm_num) x).trans (by norm_num)
@[grind =] theorem ex3DamBreakBed_peak_primary : ex3DamBreakBed (vec2 2 3) = 1 / 2 := by
  apply le_antisymm (ex3DamBreakBed_le_half _); rw [ex3DamBreakBed_def]
  exact (by simp : (1 / 2 : ℝ) ≤ (1 / 2) *
    Real.exp (-8 * (vec2 2 3 0 - 2) ^ 2 - 10 * (vec2 2 3 1 - 3) ^ 2)).trans (le_max_left _ _)
theorem ex3DamBreakBed_continuous : Continuous ex3DamBreakBed := by
  rw [funext ex3DamBreakBed_def]
  exact (contDiff_gauss2D (1 / 2) 8 2 10 3).continuous.max
    ((contDiff_gauss2D (1 / 5) 3 4 4 (24 / 5)).continuous.max
      (contDiff_gauss2D (1 / 5) 3 4 4 (6 / 5)).continuous)

/-- Strict sub-crest bound `ex3DamBreakBed x < 1 / 2` on `x 0 < 1` since `(x 0 - 2)² > 1`. -/
theorem ex3DamBreakBed_lt_half_of_lt_one {x : Vec2} (hx : x 0 < 1) :
    ex3DamBreakBed x < 1 / 2 := by
  rw [ex3DamBreakBed_def]
  have hexp_lt : Real.exp (-8 * (x 0 - 2) ^ 2 - 10 * (x 1 - 3) ^ 2) < 1 := by
    rw [Real.exp_lt_one_iff]; have hsq : 1 < (x 0 - 2) ^ 2 := by nlinarith
    nlinarith [sq_nonneg (x 1 - 3)]
  refine max_lt (by linarith) (max_lt ?_ ?_) <;>
    exact (gauss2D_le (by norm_num) (by norm_num) (by norm_num) x).trans_lt (by norm_num)

theorem ex3DamBreakBed_le_ex3DamBreakInitW (x : Vec2) :
    ex3DamBreakBed x ≤ ex3DamBreakInitW x := by
  rw [ex3DamBreakInitW_def]; split_ifs with h
  · exact ex3DamBreakBed_le_half x
  · exact le_rfl
theorem ex3DamBreak_reservoir_depth_pos {x : Vec2} (hx0 : 0 ≤ x 0) (hx1 : x 0 < 1) :
    0 < ex3DamBreakInitW x - ex3DamBreakBed x := by
  rw [ex3DamBreakInitW_def, ite_eq_left_iff.mpr fun hnot ↦ (hnot ⟨hx0, hx1⟩).elim]
  linarith [ex3DamBreakBed_lt_half_of_lt_one hx1]
theorem ex3DamBreak_dry_downstream {x : Vec2} (hx : 1 ≤ x 0) :
    ex3DamBreakInitW x - ex3DamBreakBed x = 0 := by
  rw [ex3DamBreakInitW_def, ite_eq_right_iff.mpr fun h ↦ (not_lt_of_ge hx h.2).elim, sub_self]

/-! ### 4. Intended-Domain Joint Non-Vacuity Synthesis on `rectUniformTriMesh` -/

/-- Concrete `2 × 2 × 2` (`8`-triangle) rectangular triangulation of `[0, 2] × [0, 1]`. -/
noncomputable def ex2BenchmarkMesh : Finset (Affine.Triangle ℝ Vec2) :=
  rectUniformTriMesh 2 1 two_pos zero_lt_one 2 two_pos
theorem ex2BenchmarkMesh_def :
    ex2BenchmarkMesh = rectUniformTriMesh 2 1 two_pos zero_lt_one 2 two_pos := by rfl

private lemma cellAvg_and_fullyFlooded_ex2 (T : Affine.Triangle ℝ Vec2) :
    cellAvgBed (fun k ↦ ex2SubmergedBed (T.points k)) ≤ 4 / 5 ∧
      classifyFloodState 1 (fun k ↦ ex2SubmergedBed (T.points k)) = FloodState.fullyFlooded := by
  have hmax : cellMaxBed (fun k ↦ ex2SubmergedBed (T.points k)) ≤ 4 / 5 := by
    rw [cellMaxBed_def]
    exact max_le (ex2SubmergedBed_le _) (max_le (ex2SubmergedBed_le _) (ex2SubmergedBed_le _))
  have havg := (cellAvgBed_le_cellMaxBed _).trans hmax
  exact ⟨havg, (classifyFloodState_eq_fullyFlooded_iff 1 _).mpr ⟨by linarith, by linarith⟩⟩

/-- **Intended-Domain Joint Synthesis Theorem**: on the `8`-triangle mesh `ex2BenchmarkMesh`
covering `[0, 2] × [0, 1]` over `ex2SubmergedBed` with `g = 1` and lake-at-rest surface `w = 1`,
every cell is `fullyFlooded` with positive minimum altitude `1 / √5` and `desingTau = 1 / 16 > 0`,
preserves lake-at-rest under `drainingEulerUpdate` and `semidiscreteRHS`, has vanishing WLR error
`wlrErrorIntegral = wlrErrorFormula = 0` with `wlrFlaggedCells = ∅`, and preserves domain/area
partition and depth nonnegativity under 1-to-4 `regularChild` refinement. -/
theorem ex2BenchmarkMesh_joint_synthesis {σ dt : ℝ} (hσ : 0 < σ) (hdt : 0 < dt) (t_half : ℝ) :
    let Δ := wlrScaleDelta ex2BenchmarkMesh id dt
    let e_cell : Affine.Triangle ℝ Vec2 → ℝ := fun T ↦ wlrCellError (fun k : Fin 3 ↦
      wlrErrorIntegral Δ t_half dt ![T] ![k] (fun _ ↦ 1) (fun _ ↦ 1) 0 0 0 0)
    ex2BenchmarkMesh.card = 8 ∧ (∑ T ∈ ex2BenchmarkMesh, triArea T) = 2 ∧
    desingTau ex2BenchmarkMesh triArea = 1 / 16 ∧ 0 < desingTau ex2BenchmarkMesh triArea ∧
    (∀ T ∈ ex2BenchmarkMesh,
      triMinAltitude T = 1 / Real.sqrt 5 ∧ 0 < triMinAltitude T ∧
      classifyFloodState 1 (fun k ↦ ex2SubmergedBed (T.points k)) = FloodState.fullyFlooded ∧
      1 / 5 ≤ 1 - cellAvgBed (fun k ↦ ex2SubmergedBed (T.points k))) ∧
    (∀ T ∈ ex2BenchmarkMesh, ∀ dt_jk a_in a_out : Fin 3 → ℝ,
      let B_V : Fin 3 → ℝ := fun κ ↦ ex2SubmergedBed (T.points κ)
      let B_M : Fin 3 → ℝ := fun k ↦ piecewiseLinearBed T B_V (triEdgeMidpoint T k)
      let H_rest : Fin 3 → StateVec := fun k ↦ centralUpwindFluxSafe 1 σ (B_M k)
        (triEdgeLength T k) (triOuterNormal T k) (a_in k) (a_out k) ![1, 0, 0] ![1, 0, 0]
      drainingEulerUpdate dt T ![1, 0, 0] dt_jk H_rest
        (wellBalancedSource 1 dt T dt_jk (fun _ ↦ 1) B_M (fun _ ↦ 1) B_V 0 0) = ![1, 0, 0] ∧
      semidiscreteRHS T H_rest
        (wellBalancedSource 1 dt T (fun _ ↦ dt) (fun _ ↦ 1) B_M (fun _ ↦ 1) B_V 0 0) = 0) ∧
    (∀ (C : ℕ) (tris : Fin C → Affine.Triangle ℝ Vec2) (nodeIdx : Fin C → Fin 3),
      wlrErrorIntegral Δ t_half dt tris nodeIdx (fun _ ↦ 1) (fun _ ↦ 1) 0 0 0 0 =
        wlrErrorFormula Δ dt tris nodeIdx (fun _ ↦ 1) (fun _ ↦ 1) 0 0 0 0 ∧
      wlrErrorFormula Δ dt tris nodeIdx (fun _ ↦ 1) (fun _ ↦ 1) 0 0 0 0 = 0) ∧
    FiniteElement.IsWithinTolerance ex2BenchmarkMesh e_cell 0 ∧
    wlrFlaggedCells ex2BenchmarkMesh e_cell (1 / 10) = ∅ ∧
    (∀ T ∈ ex2BenchmarkMesh,
      (⋃ s : Fin 4, (regularChild T s).closedInterior) = T.closedInterior ∧
      (∑ s : Fin 4, triArea (regularChild T s)) = triArea T ∧
      ∀ (s : Fin 4) (d_nb H0 : Fin 3 → ℝ), (∀ k : Fin 3, 0 ≤ d_nb k) →
        classifyFloodState 1 (fun k ↦ ex2SubmergedBed ((regularChild T s).points k)) =
          FloodState.fullyFlooded ∧
        0 ≤ (1 - cellAvgBed (fun k ↦ ex2SubmergedBed ((regularChild T s).points k))) -
          (1 / triArea (regularChild T s)) * ∑ k : Fin 3,
            edgeDrainingStep dt
              (drainingStep dt (regularChild T s)
                (1 - cellAvgBed (fun k ↦ ex2SubmergedBed ((regularChild T s).points k))) H0)
              (d_nb k) (H0 k) * H0 k) := by
  intro Δ e_cell
  have hcard : ex2BenchmarkMesh.card = 8 := by rw [ex2BenchmarkMesh_def]; simp
  have harea : (∑ T ∈ ex2BenchmarkMesh, triArea T) = 2 := by
    rw [ex2BenchmarkMesh_def, sum_triArea_rectUniformTriMesh]; norm_num
  have htau : desingTau ex2BenchmarkMesh triArea = 1 / 16 := by
    rw [ex2BenchmarkMesh_def, desingTau_rectUniformTriMesh]; norm_num
  have he_zero : ∀ T ∈ ex2BenchmarkMesh, e_cell T = 0 := fun T _ ↦ by
    dsimp only [e_cell]
    have h0 : ∀ k : Fin 3, wlrErrorIntegral Δ t_half dt ![T] ![k]
        (fun _ ↦ 1) (fun _ ↦ 1) 0 0 0 0 = 0 := fun k ↦
      wlrErrorIntegral_lakeAtRest Δ t_half hdt ![T] ![k]
        (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
    rw [funext h0, wlrCellError_zero]
  obtain ⟨htol, hflag⟩ := wlrFlaggedCells_eq_empty_of_eq_zero ex2BenchmarkMesh he_zero (1 / 10)
  refine ⟨hcard, harea, htau, by linarith, ?_, ?_, ?_, htol, hflag, ?_⟩
  · intro T hT; rw [ex2BenchmarkMesh_def] at hT
    obtain ⟨havg, hfl⟩ := cellAvg_and_fullyFlooded_ex2 T
    have halt : triMinAltitude T = 1 / Real.sqrt 5 := by
      have hrt5 : Real.sqrt 5 ≠ 0 := by positivity
      rw [triMinAltitude_mem_rectUniformTriMesh hT, show (2 : ℝ) ^ 2 + 1 ^ 2 = 5 by norm_num]
      field_simp [hrt5]; ring
    exact ⟨halt, triMinAltitude_pos T, hfl, by linarith⟩
  · intro T _ dt_jk a_in a_out
    refine ⟨drainingEulerUpdate_lakeAtRest 1 hσ hdt T ![1, 0, 0] dt_jk a_in a_out
      (fun _ ↦ 1) _ (fun _ ↦ 1) _, ?_⟩
    rw [semidiscreteRHS_def]
    exact wellBalanced_semidiscrete_lakeAtRest 1 hdt T (fun _ ↦ 1) _ (fun _ ↦ 1) _ _ fun k ↦
      centralUpwindFluxSafe_lakeAtRest 1 hσ _ (triEdgeLength T k) (triOuterNormal T k)
        (a_in k) (a_out k) 1
  · intro C tris nodeIdx
    exact ⟨wlrErrorIntegral_eq_formula Δ t_half hdt tris nodeIdx _ _ _ _ _ _,
      wlrErrorFormula_lakeAtRest Δ dt tris nodeIdx
        (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)⟩
  · intro T _; refine ⟨iUnion_regularChild_closedInterior T, sum_triArea_regularChild T,
      fun s d_nb H0 hd ↦ ?_⟩
    obtain ⟨havg_c, hfl_c⟩ := cellAvg_and_fullyFlooded_ex2 (regularChild T s)
    exact ⟨hfl_c, drainingEuler_depth_nonneg (regularChild T s) (by linarith) hdt.le d_nb H0 hd⟩

/-- **End-to-End Adaptive SSPRK2 & Conservative Remeshing Synthesis**: on `ex2BenchmarkMesh` over
`ex2SubmergedBed` (`g = 1`, lake-at-rest surface `w = 1`), for any `0 < σ` and `0 < a_max`:
1. Coarse cells sit at dyadic level `0` and 1-to-4 `regularChild` cells sit at level `1` with
   positive reference step `dt = refTimeStep r_max a_max > 0`.
2. Adaptive local steps `localTimeStep dt 0 μ` and `localTimeStep dt 1 μ` strictly satisfy
   `SatisfiesCellCFL` on coarse and 1-to-4 refined cells whenever edge wave speeds are `≤ a_level`.
3. `adaptiveSSPRK2Step` with `centralUpwindFluxSafe` and `wellBalancedSource` preserves lake-at-rest
   `![1, 0, 0]`, and both `projectRefineAffine` and `projectCoarsen` conserve cell integrals across
   `regularChild T` while `projectCoarsen` preserves water-depth nonnegativity. -/
theorem ex2BenchmarkMesh_adaptiveSSPRK2_synthesis {σ a_max : ℝ} (hσ : 0 < σ) (ha_max : 0 < a_max) :
    let r_max := FiniteElement.maxIndicator ex2BenchmarkMesh triMinAltitude
    let dt := refTimeStep r_max a_max
    r_max = 1 / Real.sqrt 5 ∧ 0 < dt ∧
    ∀ T ∈ ex2BenchmarkMesh,
      cellLevel r_max (triMinAltitude T) = 0 ∧
      (∀ s : Fin 4, cellLevel r_max (triMinAltitude (regularChild T s)) = 1) ∧
      (∀ (a_level : ℝ) (a_in a_out : Fin 3 → ℝ),
        (∀ k : Fin 3, max (a_in k) (a_out k) ≤ a_level) →
        let μ := speedRatioMu a_level a_max
        SatisfiesCellCFL (localTimeStep dt 0 μ) T a_in a_out ∧
        ∀ s : Fin 4, SatisfiesCellCFL (localTimeStep dt 1 μ) (regularChild T s) a_in a_out) ∧
      (∀ (μ : ℝ) (dt_jk₁ a_in₁ a_out₁ dt_jk₂ a_in₂ a_out₂ : Fin 3 → ℝ),
        let dt_l := localTimeStep dt 0 μ
        let B_V : Fin 3 → ℝ := fun κ ↦ ex2SubmergedBed (T.points κ)
        let B_M : Fin 3 → ℝ := fun k ↦ piecewiseLinearBed T B_V (triEdgeMidpoint T k)
        let R₁ := adaptiveEulerStage T dt_l dt_jk₁
          (fun k ↦ centralUpwindFluxSafe 1 σ (B_M k) (triEdgeLength T k) (triOuterNormal T k)
            (a_in₁ k) (a_out₁ k) ![1, 0, 0] ![1, 0, 0])
          (wellBalancedSource 1 dt_l T dt_jk₁ (fun _ ↦ 1) B_M (fun _ ↦ 1) B_V
            (fun _ ↦ 0) (fun _ ↦ 0))
        let R₂ := adaptiveEulerStage T dt_l dt_jk₂
          (fun k ↦ centralUpwindFluxSafe 1 σ (B_M k) (triEdgeLength T k) (triOuterNormal T k)
            (a_in₂ k) (a_out₂ k) ![1, 0, 0] ![1, 0, 0])
          (wellBalancedSource 1 dt_l T dt_jk₂ (fun _ ↦ 1) B_M (fun _ ↦ 1) B_V
            (fun _ ↦ 0) (fun _ ↦ 0))
        adaptiveSSPRK2Step R₁ R₂ ![1, 0, 0] = ![1, 0, 0]) ∧
      (∀ U_bar Ux Uy : StateVec,
        ∑ s : Fin 4, triArea (regularChild T s) •
          projectRefineAffine T (regularChild T s) U_bar Ux Uy = triArea T • U_bar) ∧
      (∀ U_np1 : Fin 4 → StateVec,
        triArea T • projectCoarsen T (regularChild T) U_np1 =
          ∑ s : Fin 4, triArea (regularChild T s) • U_np1 s ∧
        ((∀ s : Fin 4, 0 ≤ waterDepth (U_np1 s)
          (piecewiseLinearBed T (fun κ ↦ ex2SubmergedBed (T.points κ))
            (triBarycenter (regularChild T s)))) →
        0 ≤ waterDepth (projectCoarsen T (regularChild T) U_np1)
          (cellAvgBed (fun κ ↦ ex2SubmergedBed (T.points κ))))) := by
  intro r_max dt
  have hrmax : r_max = 1 / Real.sqrt 5 := by
    have hrt5 : Real.sqrt 5 ≠ 0 := by positivity
    dsimp only [r_max]
    rw [ex2BenchmarkMesh_def, maxIndicator_triMinAltitude_rectUniformTriMesh,
      show (2 : ℝ) ^ 2 + 1 ^ 2 = 5 by norm_num]
    field_simp [hrt5]; ring
  have hrmax_pos : 0 < r_max := by rw [hrmax]; positivity
  have hdt_pos : 0 < dt := refTimeStep_pos hrmax_pos ha_max
  refine ⟨hrmax, hdt_pos, fun T hT ↦ ?_⟩
  have hT_mem : T ∈ rectUniformTriMesh 2 1 two_pos zero_lt_one 2 two_pos := by
    rwa [← ex2BenchmarkMesh_def]
  have hlev := cellLevel_rectUniformTriMesh_eq_zero hT_mem
  rw [← ex2BenchmarkMesh_def] at hlev
  obtain ⟨hlev0, hlev1⟩ := hlev
  refine ⟨hlev0, hlev1, ?_, ?_, projectRefineAffine_regularChild_conserves T, fun U_np1 ↦
    ⟨projectCoarsen_conserves T (regularChild T) U_np1,
      projectCoarsen_regularChild_depth_nonneg T _⟩⟩
  · intro a_level a_in a_out ha
    refine ⟨localTimeStep_satisfiesCellCFL ha_max T (triMinAltitude_pos T)
      (triMinAltitude_le T) hlev0.le ha, fun s ↦ ?_⟩
    exact localTimeStep_satisfiesCellCFL ha_max (regularChild T s)
      (triMinAltitude_pos (regularChild T s)) (triMinAltitude_le (regularChild T s)) (hlev1 s).le ha
  · intro μ dt_jk₁ a_in₁ a_out₁ dt_jk₂ a_in₂ a_out₂
    exact adaptiveSSPRK2Step_centralUpwind_lakeAtRest 1 hσ (localTimeStep_pos hdt_pos 0 μ) T
      ![1, 0, 0] dt_jk₁ a_in₁ a_out₁ (fun _ ↦ 1) _ (fun _ ↦ 1) _
      dt_jk₂ a_in₂ a_out₂ (fun _ ↦ 1) _ (fun _ ↦ 1) _

end Papers.arxiv_2011_06143
