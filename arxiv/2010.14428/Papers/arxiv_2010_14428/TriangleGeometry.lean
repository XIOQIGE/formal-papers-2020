module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas B. Martinsen, Anastasios M. Lekkas,
   Sébastien Gros, "Optimal model-based trajectory planning with static polygonal constraints",
   arXiv:2010.14428 (v1), https://arxiv.org/abs/2010.14428, DOI:
   https://doi.org/10.1109/TCST.2021.3094617. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Geometry.Euclidean.Angle.Oriented.Rotation
public import Mathlib.Geometry.Euclidean.Triangle

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases

/-!
# Planar Triangle Half-Space and Local Coordinate Representations

Formalizes the triangle constraint representations from Section 2.5 ("Implementation
considerations", `content/method.tex:314-379`, Figure 3 in
`article/figures/triangle_halfplane.tikz`) of Martinsen–Lekkas–Gros (`arXiv:2010.14428v1`):

1. **Half-space representation** (Eqs. `(10)–(11)`): `A_i p ≤ b_i ↔ p ∈ T_i` for counter-clockwise
   (with the paper's `-90°` rotation matrix `R`) and clockwise (with `-R`) non-degenerate triangles.
2. **Local triangle-centered coordinates** (Eqs. `(12)–(14)`): `p = C_i p' + d_i` with
   `C_i = [v_2 - v_1, v_3 - v_2]` and `d_i = v_1`, showing invertibility of `C_i` from affine
   independence and proving the repaired feasibility inequalities `0 ≤ p'_2 ≤ p'_1 ≤ 1` (since Eq.
   `(14)` in `content/method.tex:375` has a sign reversal `p'_1 - p'_2 ≤ 0`).
3. **Figure 3 witness**: concrete instantiation on the triangle `(1, 1), (5, 1), (3, 4)` from
   `article/figures/triangle_halfplane.tikz`.

## Main declarations

* `Papers.arxiv_2010_14428.planarCross`, `Papers.arxiv_2010_14428.planarCross_eq_areaForm`,
  `Papers.arxiv_2010_14428.planarCross_ne_zero_iff_affineIndependent`: signed planar orientation
  determinant connected to Mathlib's `Orientation.areaForm` and affine independence.
* `Papers.arxiv_2010_14428.rotMatCW`: the `2 × 2` rotation matrix `R` (`content/method.tex:351`).
* `Papers.arxiv_2010_14428.halfSpaceMatrix`, `Papers.arxiv_2010_14428.halfSpaceVec`:
  half-space constraint pair `(A_i, b_i)` (Eq. `(11)`).
* `Papers.arxiv_2010_14428.mem_closedInterior_iff_halfSpace_ccw`,
  `Papers.arxiv_2010_14428.mem_closedInterior_iff_halfSpace_cw`: equivalence Eqs. `(10)–(11)`.
* `Papers.arxiv_2010_14428.localCoordMatrix`, `Papers.arxiv_2010_14428.localCoordOffset`,
  `Papers.arxiv_2010_14428.localToGlobal`: affine coordinate change Eqs. `(12)–(13)`.
* `Papers.arxiv_2010_14428.localCoordMatrix_det_ne_zero`,
  `Papers.arxiv_2010_14428.localToGlobal_mem_closedInterior_iff`: repaired form of Eq. `(14)`.
* `Papers.arxiv_2010_14428.fig3Triangle`: concrete triangle from Figure 3.

## Source correspondence

* `content/method.tex:317-379` (Eqs. `(10)–(14)`) and `article/figures/triangle_halfplane.tikz`.

## Formalization notes

* Equation `(14)` in `content/method.tex:372-377` writes `0 ≤ p' ≤ 1` and `p'_1 - p'_2 ≤ 0`,
  which reverses the diagonal inequality (`p' = (0, 1)` lies outside the triangle while vertex
  `v_2` at `p' = (1, 0)` violates `p'_1 - p'_2 ≤ 0`). `localToGlobal_mem_closedInterior_iff`
  establishes the sharp equivalence `0 ≤ p'_2 ∧ p'_2 ≤ p'_1 ∧ p'_1 ≤ 1`.
-/

public section

open scoped Real InnerProductSpace EuclideanSpace

namespace Papers.arxiv_2010_14428

section PlanarOrientationHelpers

/-- Signed planar cross product `u 0 * v 1 - u 1 * v 0` on `EuclideanSpace ℝ (Fin 2)`. -/
def planarCross (u v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  u 0 * v 1 - u 1 * v 0

/-- Definitional unfolding of `planarCross`. -/
lemma planarCross_def (u v : EuclideanSpace ℝ (Fin 2)) :
    planarCross u v = u 0 * v 1 - u 1 * v 0 := by
  rfl

/-- `planarCross` coincides with the canonical Mathlib `Orientation.areaForm` on `ℝ²`. -/
theorem planarCross_eq_areaForm (u v : EuclideanSpace ℝ (Fin 2)) :
    planarCross u v =
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation.areaForm u v := by
  rw [Orientation.areaForm_to_volumeForm,
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation.volumeForm_robust
      (EuclideanSpace.basisFun (Fin 2) ℝ) rfl,
    Module.Basis.det_apply, Matrix.det_fin_two, planarCross_def]
  simp [EuclideanSpace.basisFun_toBasis, Module.Basis.toMatrix_apply, mul_comm]

private lemma planarCross_self (u : EuclideanSpace ℝ (Fin 2)) : planarCross u u = 0 := by
  rw [planarCross_def]; ring

private lemma planarCross_zero_left (v : EuclideanSpace ℝ (Fin 2)) : planarCross 0 v = 0 := by
  simp [planarCross_def]

private lemma planarCross_zero_right (u : EuclideanSpace ℝ (Fin 2)) : planarCross u 0 = 0 := by
  simp [planarCross_def]

private lemma planarCross_add_left (u₁ u₂ v : EuclideanSpace ℝ (Fin 2)) :
    planarCross (u₁ + u₂) v = planarCross u₁ v + planarCross u₂ v := by
  simp only [planarCross_def, PiLp.add_apply]; ring

private lemma planarCross_add_right (u v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    planarCross u (v₁ + v₂) = planarCross u v₁ + planarCross u v₂ := by
  simp only [planarCross_def, PiLp.add_apply]; ring

private lemma planarCross_smul_left (a : ℝ) (u v : EuclideanSpace ℝ (Fin 2)) :
    planarCross (a • u) v = a * planarCross u v := by
  simp only [planarCross_def, PiLp.smul_apply, smul_eq_mul]; ring

private lemma planarCross_smul_right (a : ℝ) (u v : EuclideanSpace ℝ (Fin 2)) :
    planarCross u (a • v) = a * planarCross u v := by
  simp only [planarCross_def, PiLp.smul_apply, smul_eq_mul]; ring

/-- Three planar points are affinely independent if and only if the signed orientation determinant
`planarCross (p₂ - p₁) (p₃ - p₁)` is non-zero. -/
theorem planarCross_ne_zero_iff_affineIndependent (p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 2)) :
    planarCross (p₂ - p₁) (p₃ - p₁) ≠ 0 ↔ AffineIndependent ℝ ![p₁, p₂, p₃] := by
  rw [affineIndependent_iff_of_fintype]
  constructor
  · intro hne w hwsum hwcomb
    rw [Finset.univ.weightedVSub_eq_linear_combination hwsum] at hwcomb
    have hsum : w 0 + w 1 + w 2 = 0 := by simpa [Fin.sum_univ_three, add_assoc] using hwsum
    have hcomb : w 0 • p₁ + w 1 • p₂ + w 2 • p₃ = 0 := by
      simpa [Fin.sum_univ_three, add_assoc] using hwcomb
    have hvec : w 1 • (p₂ - p₁) + w 2 • (p₃ - p₁) = 0 := by
      rw [show w 0 = -(w 1 + w 2) by linarith] at hcomb
      rw [show w 1 • (p₂ - p₁) + w 2 • (p₃ - p₁) =
        -(w 1 + w 2) • p₁ + w 1 • p₂ + w 2 • p₃ by module, hcomb]
    have hw2 : w 2 = 0 := by
      have hc := congr_arg (planarCross (p₂ - p₁)) hvec
      rw [planarCross_add_right, planarCross_smul_right, planarCross_self,
        planarCross_smul_right, planarCross_zero_right] at hc
      exact (mul_eq_zero.mp (by linarith :
        w 2 * planarCross (p₂ - p₁) (p₃ - p₁) = 0)).resolve_right hne
    have hw1 : w 1 = 0 := by
      have hc := congr_arg (fun z ↦ planarCross z (p₃ - p₁)) hvec
      rw [planarCross_add_left, planarCross_smul_left, planarCross_smul_left, planarCross_self,
        planarCross_zero_left] at hc
      exact (mul_eq_zero.mp (by linarith :
        w 1 * planarCross (p₂ - p₁) (p₃ - p₁) = 0)).resolve_right hne
    have hw0 : w 0 = 0 := by linarith
    intro i; fin_cases i <;> assumption
  · intro hind hzero
    set v := p₂ - p₁; set u := p₃ - p₁
    have hdet : v 0 * u 1 = v 1 * u 0 := by rw [planarCross_def] at hzero; linarith
    have hcoord : ∀ k : Fin 2, v k = 0 := by
      intro k
      have hsum : ∑ i : Fin 3, (![v k - u k, u k, -v k] : Fin 3 → ℝ) i = 0 := by
        simp [Fin.sum_univ_three]
      have hw := hind ![v k - u k, u k, -v k] hsum (by
        rw [Finset.univ.weightedVSub_eq_linear_combination hsum]
        ext i; fin_cases k <;> fin_cases i <;>
          simp only [Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] <;>
          (dsimp [v, u] at hdet ⊢; linarith))
      exact neg_eq_zero.mp (hw 2)
    have hp : p₂ = p₁ := sub_eq_zero.mp (by ext i; fin_cases i <;> simp [v, hcoord])
    have hsum : ∑ i : Fin 3, (![-1, 1, 0] : Fin 3 → ℝ) i = 0 := by simp [Fin.sum_univ_three]
    have hw := hind ![-1, 1, 0] hsum (by
      rw [Finset.univ.weightedVSub_eq_linear_combination hsum]; simp [Fin.sum_univ_three, hp])
    have := hw 1; norm_num at this

/-- Barycentric coordinate characterization of Mathlib's `Affine.Simplex.closedInterior`. -/
theorem mem_closedInterior_iff_barycentric {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    (s : Affine.Simplex ℝ V n) {y : V} :
    y ∈ s.closedInterior ↔
      ∃ α : Fin (n + 1) → ℝ, (∀ i, 0 ≤ α i) ∧ (∑ i, α i = 1) ∧ ∑ i, α i • s.points i = y := by
  rw [Affine.Simplex.closedInterior, Affine.Simplex.setInterior, Set.mem_ofPred_eq]
  refine ⟨fun ⟨α, hsum, hIcc, hy⟩ ↦ ?_, fun ⟨α, hnonneg, hsum, hy⟩ ↦ ?_⟩
  · refine ⟨α, fun i ↦ (hIcc i).1, hsum, ?_⟩
    rwa [← Finset.affineCombination_eq_linear_combination Finset.univ s.points α hsum]
  · refine ⟨α, hsum, fun i ↦ ⟨hnonneg i, ?_⟩, ?_⟩
    · rw [← hsum]
      exact Finset.single_le_sum (fun j _ ↦ hnonneg j) (Finset.mem_univ i)
    · rwa [Finset.affineCombination_eq_linear_combination Finset.univ s.points α hsum]

/-- Uniqueness of barycentric coordinates for an `Affine.Simplex` in a real vector space. -/
theorem barycentric_coords_injective {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    (s : Affine.Simplex ℝ V n) {α β : Fin (n + 1) → ℝ}
    (hα : ∑ i, α i = 1) (hβ : ∑ i, β i = 1)
    (h : ∑ i, α i • s.points i = ∑ i, β i • s.points i) : α = β := by
  rw [← Finset.affineCombination_eq_linear_combination Finset.univ s.points α hα,
    ← Finset.affineCombination_eq_linear_combination Finset.univ s.points β hβ] at h
  exact (affineIndependent_iff_eq_of_fintype_affineCombination_eq ℝ s.points).mp
    s.independent α β hα hβ h

/-- Every real simplex's `closedInterior` is convex. -/
theorem convex_closedInterior {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    (s : Affine.Simplex ℝ V n) : Convex ℝ s.closedInterior :=
  s.convexHull_eq_closedInterior ▸ convex_convexHull ℝ _

end PlanarOrientationHelpers

section HalfSpaceRepresentation

/-- Rotation matrix `R = [[0, 1], [-1, 0]]` (`-90°` planar rotation) from `content/method.tex:351`.
-/
def rotMatCW : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 0
    | 0, 1 => 1
    | 1, 0 => -1
    | 1, 1 => 0

/-- Entrywise unfolding of `rotMatCW`. -/
@[simp]
lemma rotMatCW_apply (i j : Fin 2) :
    rotMatCW i j =
      match i, j with
      | 0, 0 => 0
      | 0, 1 => 1
      | 1, 0 => -1
      | 1, 1 => 0 := by
  rfl

/-- Applying `rotMatCW` to a vector produces the negative of Mathlib's `rightAngleRotation`. -/
lemma rotMatCW_mulVec (v : EuclideanSpace ℝ (Fin 2)) :
    rotMatCW.mulVec v.ofLp =
      (-(EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation.rightAngleRotation v).ofLp := by
  have hrot : (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation.rightAngleRotation v =
      WithLp.toLp 2 ![-v 1, v 0] := by
    apply ext_inner_right ℝ
    intro w
    rw [Orientation.inner_rightAngleRotation_left, ← planarCross_eq_areaForm, planarCross_def]
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    ring
  rw [hrot]
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma rotMatCW_mulVec_dotProduct (e p : EuclideanSpace ℝ (Fin 2)) :
    (rotMatCW.mulVec e.ofLp) ⬝ᵥ p.ofLp = -planarCross e p := by
  simp [dotProduct, Fin.sum_univ_two, Matrix.mulVec, planarCross_def]
  ring

/-- Directed triangle edge vector `v_{i+1} - v_i` (cyclically ordered). -/
def triEdge (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) :
    EuclideanSpace ℝ (Fin 2) :=
  match i with
  | 0 => T.points 1 - T.points 0
  | 1 => T.points 2 - T.points 1
  | 2 => T.points 0 - T.points 2

/-- Definitional unfolding of `triEdge`. -/
lemma triEdge_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) :
    triEdge T i =
      match i with
      | 0 => T.points 1 - T.points 0
      | 1 => T.points 2 - T.points 1
      | 2 => T.points 0 - T.points 2 := by
  rfl

/-- Half-space constraint matrix `A_i ∈ ℝ^{3 × 2}` from Eq. `(11)` (`content/method.tex:335-340`),
whose `i`-th row is `(v_{i+1} - v_i)ᵀ Rᵀ = (R (v_{i+1} - v_i))ᵀ`. -/
def halfSpaceMatrix (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ (rotMatCW.mulVec (triEdge T i).ofLp) j

/-- Definitional unfolding of `halfSpaceMatrix`. -/
lemma halfSpaceMatrix_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    halfSpaceMatrix T = Matrix.of fun i j ↦ (rotMatCW.mulVec (triEdge T i).ofLp) j := by
  rfl

/-- Row evaluation of `halfSpaceMatrix`. -/
@[simp]
lemma halfSpaceMatrix_apply (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (i : Fin 3) (j : Fin 2) :
    halfSpaceMatrix T i j = (rotMatCW.mulVec (triEdge T i).ofLp) j := by
  rfl

/-- Half-space right-hand side vector `b_i ∈ ℝ^3` from Eq. `(11)` (`content/method.tex:341-346`),
whose `i`-th entry is `(v_{i+1} - v_i)ᵀ Rᵀ v_i`. -/
def halfSpaceVec (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) : Fin 3 → ℝ :=
  fun i ↦ (rotMatCW.mulVec (triEdge T i).ofLp) ⬝ᵥ (T.points i).ofLp

/-- Definitional unfolding of `halfSpaceVec`. -/
lemma halfSpaceVec_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) :
    halfSpaceVec T i = (rotMatCW.mulVec (triEdge T i).ofLp) ⬝ᵥ (T.points i).ofLp := by
  rfl

private lemma halfSpace_row_sub (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (p : EuclideanSpace ℝ (Fin 2)) (i : Fin 3) :
    ((halfSpaceMatrix T).mulVec p.ofLp) i - halfSpaceVec T i =
      -planarCross (triEdge T i) (p - T.points i) := by
  have hmul : ((halfSpaceMatrix T).mulVec p.ofLp) i =
      (rotMatCW.mulVec (triEdge T i).ofLp) ⬝ᵥ p.ofLp := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [hmul, halfSpaceVec_def]
  have hsub : (rotMatCW.mulVec (triEdge T i).ofLp) ⬝ᵥ p.ofLp -
      (rotMatCW.mulVec (triEdge T i).ofLp) ⬝ᵥ (T.points i).ofLp =
      (rotMatCW.mulVec (triEdge T i).ofLp) ⬝ᵥ (p - T.points i).ofLp := by
    simp [dotProduct, Fin.sum_univ_two]; ring
  rw [hsub, rotMatCW_mulVec_dotProduct]

private lemma tri_cross_identity (v₀ v₁ v₂ p : EuclideanSpace ℝ (Fin 2)) :
    planarCross (v₁ - v₀) (p - v₀) + planarCross (v₂ - v₁) (p - v₁) +
      planarCross (v₀ - v₂) (p - v₂) = planarCross (v₁ - v₀) (v₂ - v₀) := by
  simp only [planarCross_def, PiLp.sub_apply]
  ring

private lemma tri_barycentric_reconstruct {v₀ v₁ v₂ p : EuclideanSpace ℝ (Fin 2)}
    (hD : planarCross (v₁ - v₀) (v₂ - v₀) ≠ 0) :
    let D := planarCross (v₁ - v₀) (v₂ - v₀)
    let α₀ := planarCross (v₂ - v₁) (p - v₁) / D
    let α₁ := planarCross (v₀ - v₂) (p - v₂) / D
    let α₂ := planarCross (v₁ - v₀) (p - v₀) / D
    α₀ • v₀ + α₁ • v₁ + α₂ • v₂ = p := by
  intro D α₀ α₁ α₂
  ext k
  fin_cases k
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    dsimp [α₀, α₁, α₂, D]
    simp only [planarCross_def, PiLp.sub_apply] at hD ⊢
    field_simp
    ring
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    dsimp [α₀, α₁, α₂, D]
    simp only [planarCross_def, PiLp.sub_apply] at hD ⊢
    field_simp
    ring

private lemma tri_barycentric_cross (v₀ v₁ v₂ : EuclideanSpace ℝ (Fin 2)) (α : Fin 3 → ℝ)
    (hsum : ∑ i, α i = 1) :
    let p := ∑ i, α i • ![v₀, v₁, v₂] i
    let D := planarCross (v₁ - v₀) (v₂ - v₀)
    planarCross (v₁ - v₀) (p - v₀) = α 2 * D ∧
      planarCross (v₂ - v₁) (p - v₁) = α 0 * D ∧
      planarCross (v₀ - v₂) (p - v₂) = α 1 * D := by
  intro p D
  have hsum' : α 0 + α 1 + α 2 = 1 := by simpa [Fin.sum_univ_three] using hsum
  have hα0 : α 0 = 1 - α 1 - α 2 := by linarith
  have hp : p = α 0 • v₀ + α 1 • v₁ + α 2 • v₂ := by
    simp [p, Fin.sum_univ_three, add_assoc]
  refine ⟨?_, ?_, ?_⟩
  · rw [hp, hα0]
    dsimp only [D]
    simp only [planarCross_def, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  · rw [hp, hα0]
    dsimp only [D]
    simp only [planarCross_def, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  · rw [hp, hα0]
    dsimp only [D]
    simp only [planarCross_def, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring

/-- Every `Affine.Triangle` in `ℝ²` has non-zero signed orientation determinant
`planarCross (v_2 - v_1) (v_3 - v_1)`. -/
theorem triangle_planarCross_ne_zero (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    planarCross (T.points 1 - T.points 0) (T.points 2 - T.points 0) ≠ 0 := by
  have hind : AffineIndependent ℝ ![T.points 0, T.points 1, T.points 2] := by
    have heq : ![T.points 0, T.points 1, T.points 2] = T.points := by
      ext i j; fin_cases i <;> rfl
    simpa [heq] using T.independent
  exact (planarCross_ne_zero_iff_affineIndependent (T.points 0) (T.points 1) (T.points 2)).mpr
    hind

/-- Half-space equivalence (Eqs. `(10)–(11)`) for counter-clockwise triangles
(`0 < planarCross (v_2 - v_1) (v_3 - v_1)`): `A_i p ≤ b_i ↔ p ∈ T_i`. -/
theorem mem_closedInterior_iff_halfSpace_ccw
    {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hccw : 0 < planarCross (T.points 1 - T.points 0) (T.points 2 - T.points 0))
    (p : EuclideanSpace ℝ (Fin 2)) :
    (∀ i : Fin 3, ((halfSpaceMatrix T).mulVec p.ofLp) i ≤ halfSpaceVec T i) ↔
      p ∈ T.closedInterior := by
  have hrow : ∀ i : Fin 3,
      ((halfSpaceMatrix T).mulVec p.ofLp) i ≤ halfSpaceVec T i ↔
        0 ≤ planarCross (triEdge T i) (p - T.points i) := fun i ↦ by
    rw [← sub_nonpos, halfSpace_row_sub, neg_nonpos]
  simp_rw [hrow]
  constructor
  · intro hall
    let D := planarCross (T.points 1 - T.points 0) (T.points 2 - T.points 0)
    let α : Fin 3 → ℝ := fun i ↦
      match i with
      | 0 => planarCross (T.points 2 - T.points 1) (p - T.points 1) / D
      | 1 => planarCross (T.points 0 - T.points 2) (p - T.points 2) / D
      | 2 => planarCross (T.points 1 - T.points 0) (p - T.points 0) / D
    refine (mem_closedInterior_iff_barycentric T).mpr ⟨α, ?_, ?_, ?_⟩
    · intro i
      fin_cases i
      · exact div_nonneg (hall 1) hccw.le
      · exact div_nonneg (hall 2) hccw.le
      · exact div_nonneg (hall 0) hccw.le
    · rw [Fin.sum_univ_three]
      dsimp [α]
      have htot := tri_cross_identity (T.points 0) (T.points 1) (T.points 2) p
      have hD : D ≠ 0 := hccw.ne'
      field_simp
      dsimp [D] at *
      linarith
    · rw [Fin.sum_univ_three]
      dsimp [α]
      exact tri_barycentric_reconstruct hccw.ne'
  · intro hp i
    obtain ⟨α, hα0, hα1, rfl⟩ := (mem_closedInterior_iff_barycentric T).mp hp
    have heq : T.points = ![T.points 0, T.points 1, T.points 2] := by
      ext k j; fin_cases k <;> rfl
    have hbc := tri_barycentric_cross (T.points 0) (T.points 1) (T.points 2) α hα1
    rw [← heq] at hbc
    fin_cases i
    · change 0 ≤ planarCross (T.points 1 - T.points 0) ((∑ j, α j • T.points j) - T.points 0)
      rw [hbc.1]
      exact mul_nonneg (hα0 2) hccw.le
    · change 0 ≤ planarCross (T.points 2 - T.points 1) ((∑ j, α j • T.points j) - T.points 1)
      rw [hbc.2.1]
      exact mul_nonneg (hα0 0) hccw.le
    · change 0 ≤ planarCross (T.points 0 - T.points 2) ((∑ j, α j • T.points j) - T.points 2)
      rw [hbc.2.2]
      exact mul_nonneg (hα0 1) hccw.le

/-- Half-space equivalence (Eqs. `(10)–(11)`) for clockwise triangles
(`planarCross (v_2 - v_1) (v_3 - v_1) < 0`), using `-R` (`-halfSpaceMatrix T`, `-halfSpaceVec T`).
-/
theorem mem_closedInterior_iff_halfSpace_cw
    {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hcw : planarCross (T.points 1 - T.points 0) (T.points 2 - T.points 0) < 0)
    (p : EuclideanSpace ℝ (Fin 2)) :
    (∀ i : Fin 3, ((-halfSpaceMatrix T).mulVec p.ofLp) i ≤ -halfSpaceVec T i) ↔
      p ∈ T.closedInterior := by
  have hrow : ∀ i : Fin 3,
      ((-halfSpaceMatrix T).mulVec p.ofLp) i ≤ -halfSpaceVec T i ↔
        planarCross (triEdge T i) (p - T.points i) ≤ 0 := fun i ↦ by
    rw [Matrix.neg_mulVec, Pi.neg_apply, neg_le_neg_iff, ← sub_nonneg,
      halfSpace_row_sub, neg_nonneg]
  simp_rw [hrow]
  constructor
  · intro hall
    let D := planarCross (T.points 1 - T.points 0) (T.points 2 - T.points 0)
    let α : Fin 3 → ℝ := fun i ↦
      match i with
      | 0 => planarCross (T.points 2 - T.points 1) (p - T.points 1) / D
      | 1 => planarCross (T.points 0 - T.points 2) (p - T.points 2) / D
      | 2 => planarCross (T.points 1 - T.points 0) (p - T.points 0) / D
    refine (mem_closedInterior_iff_barycentric T).mpr ⟨α, ?_, ?_, ?_⟩
    · intro i
      fin_cases i
      · exact div_nonneg_of_nonpos (hall 1) hcw.le
      · exact div_nonneg_of_nonpos (hall 2) hcw.le
      · exact div_nonneg_of_nonpos (hall 0) hcw.le
    · rw [Fin.sum_univ_three]
      dsimp [α]
      have htot := tri_cross_identity (T.points 0) (T.points 1) (T.points 2) p
      have hD : D ≠ 0 := hcw.ne
      field_simp
      dsimp [D] at *
      linarith
    · rw [Fin.sum_univ_three]
      dsimp [α]
      exact tri_barycentric_reconstruct hcw.ne
  · intro hp i
    obtain ⟨α, hα0, hα1, rfl⟩ := (mem_closedInterior_iff_barycentric T).mp hp
    have heq : T.points = ![T.points 0, T.points 1, T.points 2] := by
      ext k j; fin_cases k <;> rfl
    have hbc := tri_barycentric_cross (T.points 0) (T.points 1) (T.points 2) α hα1
    rw [← heq] at hbc
    fin_cases i
    · change planarCross (T.points 1 - T.points 0) ((∑ j, α j • T.points j) - T.points 0) ≤ 0
      rw [hbc.1]
      exact mul_nonpos_of_nonneg_of_nonpos (hα0 2) hcw.le
    · change planarCross (T.points 2 - T.points 1) ((∑ j, α j • T.points j) - T.points 1) ≤ 0
      rw [hbc.2.1]
      exact mul_nonpos_of_nonneg_of_nonpos (hα0 0) hcw.le
    · change planarCross (T.points 0 - T.points 2) ((∑ j, α j • T.points j) - T.points 2) ≤ 0
      rw [hbc.2.2]
      exact mul_nonpos_of_nonneg_of_nonpos (hα0 1) hcw.le

end HalfSpaceRepresentation

section LocalTriangleCoordinates

/-- Local coordinate matrix `C_i = [v_2 - v_1, v_3 - v_2]` from Eq. `(12)`
(`content/method.tex:361-362`). -/
def localCoordMatrix (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun row col ↦
    match col with
    | 0 => (T.points 1 - T.points 0) row
    | 1 => (T.points 2 - T.points 1) row

/-- Definitional unfolding of `localCoordMatrix`. -/
lemma localCoordMatrix_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    localCoordMatrix T = Matrix.of fun row col ↦
      match col with
      | 0 => (T.points 1 - T.points 0) row
      | 1 => (T.points 2 - T.points 1) row := by
  rfl

/-- Local coordinate offset `d_i = v_1` from Eq. `(12)` (`content/method.tex:363-364`). -/
def localCoordOffset (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    EuclideanSpace ℝ (Fin 2) :=
  T.points 0

/-- Definitional unfolding of `localCoordOffset`. -/
lemma localCoordOffset_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    localCoordOffset T = T.points 0 := by
  rfl

/-- Affine map `p = C_i p' + d_i` from local triangle coordinates `p'` to global planar
coordinates `p` (Eq. `(13)`, `content/method.tex:368-370`). -/
def localToGlobal (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (p' : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ((localCoordMatrix T).mulVec p'.ofLp) + localCoordOffset T

/-- Definitional unfolding of `localToGlobal`. -/
lemma localToGlobal_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (p' : EuclideanSpace ℝ (Fin 2)) :
    localToGlobal T p' =
      WithLp.toLp 2 ((localCoordMatrix T).mulVec p'.ofLp) + localCoordOffset T := by
  rfl

/-- Determinant of `C_i` equals `planarCross (v_2 - v_1) (v_3 - v_1)`. -/
theorem localCoordMatrix_det (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    (localCoordMatrix T).det = planarCross (T.points 1 - T.points 0) (T.points 2 - T.points 0) := by
  rw [Matrix.det_fin_two]
  simp [localCoordMatrix, planarCross_def]
  ring

/-- `C_i` is invertible (`det C_i ≠ 0`) for every non-degenerate triangle `T`. -/
theorem localCoordMatrix_det_ne_zero (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    (localCoordMatrix T).det ≠ 0 := by
  rw [localCoordMatrix_det]
  exact triangle_planarCross_ne_zero T

/-- Expresses `localToGlobal T p'` as an affine combination of the three vertices of `T` with
barycentric weights `(1 - p'_1, p'_1 - p'_2, p'_2)`. -/
theorem localToGlobal_eq_barycentric (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (p' : EuclideanSpace ℝ (Fin 2)) :
    localToGlobal T p' =
      (1 - p' 0) • T.points 0 + (p' 0 - p' 1) • T.points 1 + p' 1 • T.points 2 := by
  ext k
  rw [localToGlobal_def, localCoordOffset_def, localCoordMatrix_def]
  fin_cases k <;>
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Matrix.of_apply, PiLp.sub_apply]
      ring

/-- Repaired local triangle coordinate inequalities (sharp replacement for Eq. `(14)` in
`content/method.tex:372-377`): `C_i p' + d_i ∈ T_i` if and only if `0 ≤ p'_2 ≤ p'_1 ≤ 1`. -/
theorem localToGlobal_mem_closedInterior_iff (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (p' : EuclideanSpace ℝ (Fin 2)) :
    localToGlobal T p' ∈ T.closedInterior ↔ 0 ≤ p' 1 ∧ p' 1 ≤ p' 0 ∧ p' 0 ≤ 1 := by
  let α : Fin 3 → ℝ := fun i ↦
    match i with
    | 0 => 1 - p' 0
    | 1 => p' 0 - p' 1
    | 2 => p' 1
  have hsum : ∑ i, α i = 1 := by
    rw [Fin.sum_univ_three]
    dsimp [α]
    ring
  have hcomb : ∑ i, α i • T.points i = localToGlobal T p' := by
    rw [Fin.sum_univ_three, localToGlobal_eq_barycentric]
  constructor
  · intro hp
    obtain ⟨β, hβ0, hβ1, hβp⟩ := (mem_closedInterior_iff_barycentric T).mp hp
    have hαβ := barycentric_coords_injective T hsum hβ1 (hcomb.trans hβp.symm)
    have h0 : 0 ≤ α 0 := hαβ ▸ hβ0 0
    have h1 : 0 ≤ α 1 := hαβ ▸ hβ0 1
    have h2 : 0 ≤ α 2 := hαβ ▸ hβ0 2
    dsimp [α] at h0 h1 h2
    exact ⟨h2, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3⟩
    refine (mem_closedInterior_iff_barycentric T).mpr ⟨α, ?_, hsum, hcomb⟩
    intro i
    fin_cases i <;> dsimp [α] <;> linarith

/-- Box-plus-difference phrasing of `localToGlobal_mem_closedInterior_iff` matching Eq. `(14)` with
the reversed sign fixed (`p'_2 - p'_1 ≤ 0`). -/
theorem localToGlobal_mem_closedInterior_iff_box (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (p' : EuclideanSpace ℝ (Fin 2)) :
    localToGlobal T p' ∈ T.closedInterior ↔
      (0 ≤ p' 0 ∧ p' 0 ≤ 1) ∧ (0 ≤ p' 1 ∧ p' 1 ≤ 1) ∧ p' 1 - p' 0 ≤ 0 := by
  rw [localToGlobal_mem_closedInterior_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1.trans h2, h3⟩, ⟨h1, h2.trans h3⟩, sub_nonpos.mpr h2⟩
  · rintro ⟨⟨_, h3⟩, ⟨h1, _⟩, hdiff⟩
    exact ⟨h1, sub_nonpos.mp hdiff, h3⟩

/-- Every triangle point `p ∈ T_i` is uniquely realized as `localToGlobal T p'` for `p'`
satisfying `0 ≤ p'_2 ≤ p'_1 ≤ 1`. -/
theorem existsUnique_localCoords_of_mem (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ T.closedInterior) :
    ∃! p' : EuclideanSpace ℝ (Fin 2),
      (0 ≤ p' 1 ∧ p' 1 ≤ p' 0 ∧ p' 0 ≤ 1) ∧ localToGlobal T p' = p := by
  obtain ⟨α, hα0, hα1, hαp⟩ := (mem_closedInterior_iff_barycentric T).mp hp
  let p' : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![α 1 + α 2, α 2]
  have hsum3 : α 0 + α 1 + α 2 = 1 := by simpa [Fin.sum_univ_three] using hα1
  have hp'0 : p' 0 = α 1 + α 2 := rfl
  have hp'1 : p' 1 = α 2 := rfl
  have hbounds : 0 ≤ p' 1 ∧ p' 1 ≤ p' 0 ∧ p' 0 ≤ 1 := by
    rw [hp'0, hp'1]
    exact ⟨hα0 2, by linarith [hα0 1], by linarith [hα0 0]⟩
  have heq : localToGlobal T p' = p := by
    have h1a : 1 - (α 1 + α 2) = α 0 := by linarith
    have h2a : α 1 + α 2 - α 2 = α 1 := by ring
    rw [localToGlobal_eq_barycentric, hp'0, hp'1, h1a, h2a, ← hαp, Fin.sum_univ_three]
  refine ⟨p', ⟨hbounds, heq⟩, ?_⟩
  rintro q' ⟨_, hqp⟩
  let β : Fin 3 → ℝ := fun i ↦
    match i with
    | 0 => 1 - q' 0
    | 1 => q' 0 - q' 1
    | 2 => q' 1
  have hcomb : ∑ i, β i • T.points i = p := by
    rw [Fin.sum_univ_three]
    dsimp [β]
    rwa [← localToGlobal_eq_barycentric]
  have hsumq : ∑ i, β i = 1 := by
    rw [Fin.sum_univ_three]; dsimp [β]; ring
  have hαq := barycentric_coords_injective T hsumq hα1 (hcomb.trans hαp.symm)
  have hq0 : 1 - q' 0 = α 0 := congr_fun hαq 0
  have hq2 : q' 1 = α 2 := congr_fun hαq 2
  ext j
  fin_cases j
  · change q' 0 = p' 0; rw [hp'0]; linarith
  · change q' 1 = p' 1; rw [hp'1]; exact hq2

end LocalTriangleCoordinates

section Figure3Witness

/-- Triangle from Figure 3 (`article/figures/triangle_halfplane.tikz`) with vertices
`v₁ = (1, 1)`, `v₂ = (5, 1)`, `v₃ = (3, 4)`. -/
noncomputable def fig3Triangle : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) where
  points := ![WithLp.toLp 2 ![1, 1], WithLp.toLp 2 ![5, 1], WithLp.toLp 2 ![3, 4]]
  independent := by
    refine (planarCross_ne_zero_iff_affineIndependent _ _ _).mp ?_
    simp [planarCross_def]
    norm_num

/-- `fig3Triangle` is positively oriented (counter-clockwise) with signed double-area `12`. -/
theorem fig3Triangle_ccw :
    planarCross (fig3Triangle.points 1 - fig3Triangle.points 0)
      (fig3Triangle.points 2 - fig3Triangle.points 0) = 12 := by
  simp [fig3Triangle, planarCross_def]
  norm_num

/-- Non-vacuity witness for Eqs. `(10)–(11)` and repaired Eq. `(14)` on Figure 3 (`v₁ = (1, 1)`,
`v₂ = (5, 1)`, `v₃ = (3, 4)`): the interior point `p = (3, 2)` satisfies both `A_i p ≤ b_i` and
local coordinates `p' = (2/3, 1/3)` with `0 ≤ p'_2 ≤ p'_1 ≤ 1`. -/
theorem fig3Triangle_interior_witness :
    let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 2]
    let p' : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2 / 3, 1 / 3]
    (∀ i : Fin 3, ((halfSpaceMatrix fig3Triangle).mulVec p.ofLp) i ≤ halfSpaceVec fig3Triangle i) ∧
      p ∈ fig3Triangle.closedInterior ∧
      localToGlobal fig3Triangle p' = p ∧
      (0 ≤ p' 1 ∧ p' 1 ≤ p' 0 ∧ p' 0 ≤ 1) := by
  intro p p'
  have hbounds : 0 ≤ p' 1 ∧ p' 1 ≤ p' 0 ∧ p' 0 ≤ 1 := by
    change 0 ≤ (1 / 3 : ℝ) ∧ (1 / 3 : ℝ) ≤ 2 / 3 ∧ (2 / 3 : ℝ) ≤ 1
    norm_num
  have heq : localToGlobal fig3Triangle p' = p := by
    rw [localToGlobal_eq_barycentric]
    ext k
    fin_cases k <;>
      · simp [fig3Triangle, p, p']
        norm_num
  have hp : p ∈ fig3Triangle.closedInterior :=
    heq ▸ (localToGlobal_mem_closedInterior_iff fig3Triangle p').mpr hbounds
  have hhs := (mem_closedInterior_iff_halfSpace_ccw
    (by rw [fig3Triangle_ccw]; norm_num) p).mpr hp
  exact ⟨hhs, hp, heq, hbounds⟩

end Figure3Witness

end Papers.arxiv_2010_14428
