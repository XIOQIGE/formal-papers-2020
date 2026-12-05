module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hendrik Speleers, Deepesh Toshniwal, "A
   general class of $C^1$ smooth rational splines: Application to construction of exact ellipses
   and ellipsoids", arXiv:2012.03229, https://arxiv.org/abs/2012.03229. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_03229.PolarPushforward
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Smooth Polar B-Splines: Single- and Double-Pole Theorems and Tangent Planes

Formalizes Theorem `thm:polar_properties`, Corollary `col:polar_properties_pullback`, and the
double-pole Corollary from Section 3.2 (`sec:polar-b-splines`, `conics_3d.tex:166-353`) of
`arXiv:2012.03229v1` on top of `Papers.arxiv-2012.03229.PolarPushforward`:

1. **Single-pole pushforward properties (`thm_polar_properties`)**: defines
   `polarSinglePushBasis` and proves linear independence, local support, convex partition of
   unity, and `ContDiffOn ℝ 1` on `polarImage segS segT hms` under `IsRegularPolarMap`.
2. **Single-pole pullback and tangent plane (`col_polar_properties_pullback`)**: defines
   `polarSingleSurfacePush` and `polarSingleSurfacePullback`, proves the pullback basis
   properties on `tpDomain segS segT`, and proves that any non-collinear bottom control triangle
   `{f 0, f 1, f 2}` determines a 2D injective tangent plane `affineSpan ℝ {f 0, f 1, f 2}` of
   `polarSingleSurfacePush` at `0`.
3. **Double-pole pushforward, pullback, and two-pole tangent planes
   (`col_polarDouble_properties_pullback`)**: defines `polarDoublePushBasisBottom`,
   `polarDoublePushBasisTop`, `polarDoubleSurfacePushBottom`, `polarDoubleSurfacePushTop`, and
   `polarDoubleSurfacePullback`, proving pullback basis properties, `ContDiffOn ℝ 1` on both
   polar charts (`IsRegularPolarMap` and `IsRegularTopPolarMap`), and well-defined 2D tangent
   planes at both poles when the bottom (`f 0, f 1, f 2`) and top (`f (d-3), f (d-2), f (d-1)`)
   control triangles are non-collinear.

## Source correspondence (`arXiv:2012.03229v1`)

* Section 3.2.1 (`conics_3d.tex:171-303`): `polarSinglePushBasis`,
  `polarSinglePushBasis_comp_polarMap`, `thm_polar_properties`, `polarSingleSurfacePush`,
  `polarSingleSurfacePullback`, `col_polar_properties_pullback`.
* Section 3.2.2 (`conics_3d.tex:313-353`, double-pole Corollary): `polarDoublePushBasisBottom`,
  `polarDoublePushBasisTop`, `polarDoubleSurfacePushBottom`, `polarDoubleSurfacePushTop`,
  `polarDoubleSurfacePullback`, `col_polarDouble_properties_pullback`.

## Formalization Notes

See `PolarErrata.lean` for the Remark `rmk:polar-local` degenerate-ray counterexample showing that
`IsRegularPolarMap` cannot be omitted in `thm:polar_properties`.
-/

public section

namespace Papers.arxiv_2012_03229

open Filter Set
open scoped Topology

/-! ### 1. Pole Tangent-Plane Geometry from Control Triangles -/

private noncomputable def poleTangentLinearMap {E : ℕ} (ρ₂ : ℝ)
    (p₀ p₁ p₂ : EuclideanSpace ℝ (Fin E)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin E) :=
  (innerSL ℝ !₂[triGradU ρ₂ 0, triGradV ρ₂ 0]).smulRight p₀ +
    (innerSL ℝ !₂[triGradU ρ₂ 1, triGradV ρ₂ 1]).smulRight p₁ +
    (innerSL ℝ !₂[triGradU ρ₂ 2, triGradV ρ₂ 2]).smulRight p₂

private lemma poleTangentLinearMap_apply {E : ℕ} (ρ₂ : ℝ)
    (p₀ p₁ p₂ : EuclideanSpace ℝ (Fin E)) (w : EuclideanSpace ℝ (Fin 2)) :
    poleTangentLinearMap ρ₂ p₀ p₁ p₂ w =
      inner ℝ w !₂[triGradU ρ₂ 0, triGradV ρ₂ 0] • p₀ +
        inner ℝ w !₂[triGradU ρ₂ 1, triGradV ρ₂ 1] • p₁ +
        inner ℝ w !₂[triGradU ρ₂ 2, triGradV ρ₂ 2] • p₂ := by
  simp only [poleTangentLinearMap, add_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, real_inner_comm]

private lemma poleTangentLinearMap_e0 {E : ℕ} {ρ₂ : ℝ} (hρ₂ : 0 < ρ₂)
    (p₀ p₁ p₂ : EuclideanSpace ℝ (Fin E)) :
    poleTangentLinearMap ρ₂ p₀ p₁ p₂ !₂[1, 0] =
      (-1 / (6 * ρ₂)) • ((p₁ - p₀) + (p₂ - p₀)) := by
  have hne : ρ₂ ≠ 0 := ne_of_gt hρ₂
  rw [poleTangentLinearMap_apply]
  have hi0 : inner ℝ (!₂[(1 : ℝ), 0]) !₂[triGradU ρ₂ 0, triGradV ρ₂ 0] = 1 / (3 * ρ₂) := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, triGradU_zero,
      triGradV_zero]
  have hi1 : inner ℝ (!₂[(1 : ℝ), 0]) !₂[triGradU ρ₂ 1, triGradV ρ₂ 1] = -1 / (6 * ρ₂) := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, triGradU_one,
      triGradV_one]
  have hi2 : inner ℝ (!₂[(1 : ℝ), 0]) !₂[triGradU ρ₂ 2, triGradV ρ₂ 2] = -1 / (6 * ρ₂) := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, triGradU_two,
      triGradV_two]
  rw [hi0, hi1, hi2]
  ext r
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp [hne]; ring

private lemma poleTangentLinearMap_e1 {E : ℕ} {ρ₂ : ℝ} (hρ₂ : 0 < ρ₂)
    (p₀ p₁ p₂ : EuclideanSpace ℝ (Fin E)) :
    poleTangentLinearMap ρ₂ p₀ p₁ p₂ !₂[0, 1] =
      (Real.sqrt 3 / (6 * ρ₂)) • ((p₁ - p₀) - (p₂ - p₀)) := by
  have hne : ρ₂ ≠ 0 := ne_of_gt hρ₂
  rw [poleTangentLinearMap_apply]
  have hi0 : inner ℝ (!₂[(0 : ℝ), 1]) !₂[triGradU ρ₂ 0, triGradV ρ₂ 0] = 0 := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, triGradU_zero,
      triGradV_zero]
  have hi1 : inner ℝ (!₂[(0 : ℝ), 1]) !₂[triGradU ρ₂ 1, triGradV ρ₂ 1] =
      Real.sqrt 3 / (6 * ρ₂) := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, triGradU_one,
      triGradV_one]
  have hi2 : inner ℝ (!₂[(0 : ℝ), 1]) !₂[triGradU ρ₂ 2, triGradV ρ₂ 2] =
      -Real.sqrt 3 / (6 * ρ₂) := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, triGradU_two,
      triGradV_two]
  rw [hi0, hi1, hi2]
  ext r
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp [hne]; ring

private lemma poleTangentLinearMap_properties {E : ℕ} {ρ₂ : ℝ} (hρ₂ : 0 < ρ₂)
    {p₀ p₁ p₂ : EuclideanSpace ℝ (Fin E)}
    (hnc : ¬ Collinear ℝ ({p₀, p₁, p₂} : Set (EuclideanSpace ℝ (Fin E)))) :
    let L := poleTangentLinearMap ρ₂ p₀ p₁ p₂
    Function.Injective L ∧
      LinearMap.range L.toLinearMap =
        (affineSpan ℝ ({p₀, p₁, p₂} : Set (EuclideanSpace ℝ (Fin E)))).direction ∧
      Module.finrank ℝ (LinearMap.range L.toLinearMap) = 2 ∧
      ((1 / 3 : ℝ) • (p₀ + p₁ + p₂) ∈
        affineSpan ℝ ({p₀, p₁, p₂} : Set (EuclideanSpace ℝ (Fin E)))) ∧
      AffineSubspace.mk' ((1 / 3 : ℝ) • (p₀ + p₁ + p₂)) (LinearMap.range L.toLinearMap) =
        affineSpan ℝ ({p₀, p₁, p₂} : Set (EuclideanSpace ℝ (Fin E))) := by
  intro L
  have hne : ρ₂ ≠ 0 := ne_of_gt hρ₂
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq3_ne : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have haff : AffineIndependent ℝ ![p₀, p₁, p₂] :=
    affineIndependent_iff_not_collinear_set.mpr hnc
  have hli : LinearIndependent ℝ ![p₁ - p₀, p₂ - p₀] := by
    simpa [vsub_eq_sub] using
      EuclideanGeometry.affineIndependent_fin_three_iff_linearIndependent_vsub.mp haff
  have he0 := poleTangentLinearMap_e0 hρ₂ p₀ p₁ p₂
  have he1 := poleTangentLinearMap_e1 hρ₂ p₀ p₁ p₂
  have hrange_eq : LinearMap.range L.toLinearMap =
      vectorSpan ℝ ({p₀, p₁, p₂} : Set (EuclideanSpace ℝ (Fin E))) := by
    have hvspan : vectorSpan ℝ ({p₀, p₁, p₂} : Set (EuclideanSpace ℝ (Fin E))) =
        Submodule.span ℝ {p₁ - p₀, p₂ - p₀} := by
      rw [vectorSpan_eq_span_vsub_set_right ℝ (Set.mem_insert p₀ _)]
      refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
      · rintro _ ⟨q, rfl | rfl | rfl, rfl⟩
        · dsimp only; rw [vsub_self]; exact Submodule.zero_mem _
        · dsimp only; rw [vsub_eq_sub]; exact Submodule.subset_span (Or.inl rfl)
        · dsimp only; rw [vsub_eq_sub]; exact Submodule.subset_span (Or.inr rfl)
      · rintro _ (rfl | rfl)
        · exact Submodule.subset_span ⟨p₁, Or.inr (Or.inl rfl), vsub_eq_sub p₁ p₀⟩
        · exact Submodule.subset_span ⟨p₂, Or.inr (Or.inr rfl), vsub_eq_sub p₂ p₀⟩
    rw [hvspan]
    apply le_antisymm
    · rintro _ ⟨w, rfl⟩
      have hw : w = w 0 • !₂[(1 : ℝ), 0] + w 1 • !₂[0, 1] := by
        ext r; fin_cases r <;> simp
      change L w ∈ Submodule.span ℝ {p₁ - p₀, p₂ - p₀}
      rw [hw, L.map_add, L.map_smul, L.map_smul, he0, he1]
      refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ?_))
        (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ?_))
      · exact Submodule.add_mem _ (Submodule.subset_span (Or.inl rfl))
          (Submodule.subset_span (Or.inr rfl))
      · exact Submodule.sub_mem _ (Submodule.subset_span (Or.inl rfl))
          (Submodule.subset_span (Or.inr rfl))
    · rw [Submodule.span_le]
      rintro v (rfl | rfl)
      · refine ⟨(-3 * ρ₂) • !₂[(1 : ℝ), 0] + (Real.sqrt 3 * ρ₂) • !₂[0, 1], ?_⟩
        change L _ = p₁ - p₀
        rw [L.map_add, L.map_smul, L.map_smul, he0, he1, smul_smul, smul_smul]
        ext r; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [hne, hsq3_ne]; rw [hsq3]; ring
      · refine ⟨(-3 * ρ₂) • !₂[(1 : ℝ), 0] - (Real.sqrt 3 * ρ₂) • !₂[0, 1], ?_⟩
        change L _ = p₂ - p₀
        rw [L.map_sub, L.map_smul, L.map_smul, he0, he1, smul_smul, smul_smul]
        ext r; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [hne, hsq3_ne]; rw [hsq3]; ring
  have hinj : Function.Injective L := by
    change Function.Injective L.toLinearMap
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro w hw
    have hw_eq : w = w 0 • !₂[(1 : ℝ), 0] + w 1 • !₂[0, 1] := by
      ext r; fin_cases r <;> simp
    have hL0 : L w = 0 := hw
    rw [hw_eq, L.map_add, L.map_smul, L.map_smul, he0, he1, smul_smul, smul_smul] at hL0
    have hcomb : (w 0 * (-1 / (6 * ρ₂)) + w 1 * (Real.sqrt 3 / (6 * ρ₂))) • (p₁ - p₀) +
        (w 0 * (-1 / (6 * ρ₂)) - w 1 * (Real.sqrt 3 / (6 * ρ₂))) • (p₂ - p₀) = 0 := by
      rw [← hL0]
      ext r; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hli' := Fintype.linearIndependent_iff.mp hli
    have hc : ∀ a b : ℝ, a • (p₁ - p₀) + b • (p₂ - p₀) = 0 → a = 0 ∧ b = 0 := fun a b hab ↦ by
      have h0' := hli' ![a, b] (by simpa [Fin.sum_univ_two] using hab)
      exact ⟨h0' 0, h0' 1⟩
    obtain ⟨ha, hb⟩ := hc _ _ hcomb
    have hw0 : w 0 = 0 := by
      have : w 0 * (-1 / (6 * ρ₂)) = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_right (by positivity)
    have hw1 : w 1 = 0 := by
      have : w 1 * (Real.sqrt 3 / (6 * ρ₂)) = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_right (by positivity)
    ext r; fin_cases r <;> assumption
  have hfin : Module.finrank ℝ (LinearMap.range L.toLinearMap) = 2 := by
    rw [hrange_eq]
    have hcard : Fintype.card (Fin 3) = 2 + 1 := rfl
    have hrng : Set.range ![p₀, p₁, p₂] = ({p₀, p₁, p₂} : Set (EuclideanSpace ℝ (Fin E))) := by
      simp_rw [Matrix.range_cons, Matrix.range_empty, Set.singleton_union, insert_empty_eq]
    rw [← hrng]
    exact haff.finrank_vectorSpan hcard
  have hmem_cent : (1 / 3 : ℝ) • (p₀ + p₁ + p₂) ∈
      affineSpan ℝ ({p₀, p₁, p₂} : Set (EuclideanSpace ℝ (Fin E))) := by
    have hcomb : (Finset.univ : Finset (Fin 3)).affineCombination ℝ ![p₀, p₁, p₂]
        (fun _ ↦ (1 / 3 : ℝ)) = (1 / 3 : ℝ) • (p₀ + p₁ + p₂) := by
      rw [Finset.affineCombination_eq_linear_combination Finset.univ _ _ (by norm_num),
        Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, smul_add]
      abel
    rw [← hcomb]
    have hrng : Set.range ![p₀, p₁, p₂] = ({p₀, p₁, p₂} : Set (EuclideanSpace ℝ (Fin E))) := by
      simp_rw [Matrix.range_cons, Matrix.range_empty, Set.singleton_union, insert_empty_eq]
    rw [← hrng]
    exact affineCombination_mem_affineSpan (by norm_num) ![p₀, p₁, p₂]
  refine ⟨hinj, hrange_eq.trans (direction_affineSpan ℝ _).symm, hfin, hmem_cent, ?_⟩
  rw [hrange_eq.trans (direction_affineSpan ℝ _).symm]
  exact AffineSubspace.mk'_eq hmem_cent

private lemma hasFDerivWithinAt_vec_sum {E d : ℕ} {f : Fin d → EuclideanSpace ℝ (Fin 2) → ℝ}
    {L : Fin d → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ} {pts : Fin d → EuclideanSpace ℝ (Fin E)}
    {S : Set (EuclideanSpace ℝ (Fin 2))} {x : EuclideanSpace ℝ (Fin 2)}
    (hf : ∀ l, HasFDerivWithinAt (f l) (L l) S x) :
    HasFDerivWithinAt (fun uv ↦ ∑ l : Fin d, f l uv • pts l)
      (∑ l : Fin d, (L l).smulRight (pts l)) S x := by
  have h := HasFDerivWithinAt.sum fun l (_ : l ∈ Finset.univ) ↦ (hf l).smul_const (pts l)
  convert h using 1
  ext uv; simp [Finset.sum_apply]

private lemma innerSL_zero_eq :
    innerSL ℝ (!₂[(0 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) = 0 := by
  have hz : (!₂[(0 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) = 0 := by
    ext r; fin_cases r <;> rfl
  rw [hz]
  ext w
  simp

private lemma sum_head_three_eq {M : Type*} [AddCommMonoid M] {d : ℕ} (hd : 3 ≤ d)
    (g : Fin 3 → M) :
    (∑ l : Fin d, if hl : l.1 < 3 then g ⟨l.1, hl⟩ else 0) =
      g ⟨0, by omega⟩ + g ⟨1, by omega⟩ + g ⟨2, by omega⟩ := by
  let img : Finset (Fin d) :=
    Finset.image (fun l : Fin 3 ↦ (⟨l.1, by omega⟩ : Fin d)) Finset.univ
  rw [← Finset.sum_subset (Finset.subset_univ img)]
  · rw [Finset.sum_image (fun a _ b _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)),
      Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
    have h0 : (⟨0, (by omega : 0 < d)⟩ : Fin d).1 < 3 := by dsimp; omega
    have h1 : (⟨1, (by omega : 1 < d)⟩ : Fin d).1 < 3 := by dsimp; omega
    have h2 : (⟨2, (by omega : 2 < d)⟩ : Fin d).1 < 3 := by dsimp; omega
    rw [dite_eq_left h0, dite_eq_left h1, dite_eq_left h2, add_assoc]
  · intro l _ hl
    have hnot : ¬ l.1 < 3 := fun hlt ↦
      hl (Finset.mem_image.mpr ⟨⟨l.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    exact dite_eq_right hnot

private lemma sum_head_three_smul {E d : ℕ} (hd : 3 ≤ d)
    (f : Fin d → EuclideanSpace ℝ (Fin E)) :
    (∑ l : Fin d, (if l.1 < 3 then (1 / 3 : ℝ) else 0) • f l) =
      (1 / 3 : ℝ) • (f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩) := by
  let g : Fin 3 → EuclideanSpace ℝ (Fin E) := fun m ↦ (1 / 3 : ℝ) • f ⟨m.1, by omega⟩
  have hrw : (∑ l : Fin d, (if l.1 < 3 then (1 / 3 : ℝ) else 0) • f l) =
      ∑ l : Fin d, if hl : l.1 < 3 then g ⟨l.1, hl⟩ else 0 := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    by_cases hl : l.1 < 3
    · simp [g, hl]
    · simp [hl]
  rw [hrw, sum_head_three_eq hd g]
  simp only [g, smul_add, add_assoc]

private lemma poleTangentLinearMap_eq_sum_head_three {E d : ℕ} (hd : 3 ≤ d) (ρ₂ : ℝ)
    (f : Fin d → EuclideanSpace ℝ (Fin E)) :
    (∑ l : Fin d,
        (if hl : l.1 < 3 then innerSL ℝ !₂[triGradU ρ₂ ⟨l.1, hl⟩, triGradV ρ₂ ⟨l.1, hl⟩]
         else (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)).smulRight (f l)) =
      poleTangentLinearMap ρ₂ (f ⟨0, by omega⟩) (f ⟨1, by omega⟩) (f ⟨2, by omega⟩) := by
  let g : Fin 3 → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin E) := fun m ↦
    (innerSL ℝ !₂[triGradU ρ₂ m, triGradV ρ₂ m]).smulRight (f ⟨m.1, by omega⟩)
  have hrw : (∑ l : Fin d,
        (if hl : l.1 < 3 then innerSL ℝ !₂[triGradU ρ₂ ⟨l.1, hl⟩, triGradV ρ₂ ⟨l.1, hl⟩]
         else (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)).smulRight (f l)) =
      ∑ l : Fin d, if hl : l.1 < 3 then g ⟨l.1, hl⟩ else 0 := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    by_cases hl : l.1 < 3
    · rw [dite_eq_left hl, dite_eq_left hl]
    · rw [dite_eq_right hl, dite_eq_right hl, ContinuousLinearMap.zero_smulRight]
  rw [hrw, sum_head_three_eq hd g]
  rfl

private lemma poleTangentLinearMap_eq_sum_tail_three {E d n0 : ℕ} (hd : d = n0 + 3) (ρ₂ : ℝ)
    (f : Fin d → EuclideanSpace ℝ (Fin E)) :
    (∑ l : Fin d,
        (if n0 ≤ l.1 then
           let m : Fin 3 := ⟨2 - (l.1 - n0), by omega⟩
           innerSL ℝ !₂[triGradU ρ₂ m, triGradV ρ₂ m]
         else (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)).smulRight (f l)) =
      poleTangentLinearMap ρ₂ (f ⟨d - 1, by omega⟩) (f ⟨d - 2, by omega⟩)
        (f ⟨d - 3, by omega⟩) := by
  let img : Finset (Fin d) :=
    Finset.image (fun m : Fin 3 ↦ (⟨n0 + m.1, by omega⟩ : Fin d)) Finset.univ
  rw [← Finset.sum_subset (Finset.subset_univ img)]
  · rw [Finset.sum_image (fun a _ b _ h ↦
      Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))]
    rw [Fin.sum_univ_three]
    dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two]
    have hge0 : n0 ≤ n0 + 0 := by omega
    have hge1 : n0 ≤ n0 + 1 := by omega
    have hge2 : n0 ≤ n0 + 2 := by omega
    rw [ite_eq_left hge0, ite_eq_left hge1, ite_eq_left hge2]
    have hm0 : (⟨2 - (n0 + 0 - n0), by omega⟩ : Fin 3) = 2 := by ext; simp
    have hm1 : (⟨2 - (n0 + 1 - n0), by omega⟩ : Fin 3) = 1 := by ext; simp
    have hm2 : (⟨2 - (n0 + 2 - n0), by omega⟩ : Fin 3) = 0 := by ext; simp
    have h0 : (⟨n0 + 0, by omega⟩ : Fin d) = ⟨d - 3, by omega⟩ := by ext; simp; omega
    have h1 : (⟨n0 + 1, by omega⟩ : Fin d) = ⟨d - 2, by omega⟩ := by ext; simp; omega
    have h2 : (⟨n0 + 2, by omega⟩ : Fin d) = ⟨d - 1, by omega⟩ := by ext; simp; omega
    rw [hm0, hm1, hm2, h0, h1, h2]
    dsimp [poleTangentLinearMap]
    abel
  · intro l _ hl
    have hnot : ¬ n0 ≤ l.1 := fun hge ↦
      hl (Finset.mem_image.mpr ⟨⟨l.1 - n0, by omega⟩, Finset.mem_univ _,
        Fin.ext (by dsimp; omega)⟩)
    rw [ite_eq_right hnot, ContinuousLinearMap.zero_smulRight]

private lemma sum_tail_three_smul {E d n0 : ℕ} (hd : d = n0 + 3)
    (f : Fin d → EuclideanSpace ℝ (Fin E)) :
    (∑ l : Fin d, (if n0 ≤ l.1 then (1 / 3 : ℝ) else 0) • f l) =
      (1 / 3 : ℝ) • (f ⟨d - 1, by omega⟩ + f ⟨d - 2, by omega⟩ + f ⟨d - 3, by omega⟩) := by
  let img : Finset (Fin d) :=
    Finset.image (fun m : Fin 3 ↦ (⟨n0 + m.1, by omega⟩ : Fin d)) Finset.univ
  rw [← Finset.sum_subset (Finset.subset_univ img)]
  · rw [Finset.sum_image (fun a _ b _ h ↦
      Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))]
    rw [Fin.sum_univ_three]
    dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two]
    have hge0 : n0 ≤ n0 + 0 := by omega
    have hge1 : n0 ≤ n0 + 1 := by omega
    have hge2 : n0 ≤ n0 + 2 := by omega
    rw [ite_eq_left hge0, ite_eq_left hge1, ite_eq_left hge2]
    have h0 : (⟨n0 + 0, by omega⟩ : Fin d) = ⟨d - 3, by omega⟩ := by ext; simp; omega
    have h1 : (⟨n0 + 1, by omega⟩ : Fin d) = ⟨d - 2, by omega⟩ := by ext; simp; omega
    have h2 : (⟨n0 + 2, by omega⟩ : Fin d) = ⟨d - 1, by omega⟩ := by ext; simp; omega
    rw [h0, h1, h2]
    simp only [smul_add]
    abel
  · intro l _ hl
    have hnot : ¬ n0 ≤ l.1 := fun hge ↦
      hl (Finset.mem_image.mpr ⟨⟨l.1 - n0, by omega⟩, Finset.mem_univ _,
        Fin.ext (by dsimp; omega)⟩)
    rw [ite_eq_right hnot, zero_smul]

/-! ### 2. Single-Pole Pushforward Basis & Theorem `thm:polar_properties` -/

/-- Pushforward smooth single-pole polar B-spline basis function `\hat{N}_l` on `polarImage`
(`conics_3d.tex:94, 174-265`). -/
noncomputable def polarSinglePushBasis {ms mt : ℕ} (segS : Fin ms → NurbsSegment)
    (segT : Fin mt → NurbsSegment) (hms : 0 < ms)
    (l : Fin (polarSingleDim (etaTotal segS) (mdbDim segT)))
    (uv : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  polarPushforward segS segT hms
    (fun p ↦ polarSingleE (etaTotal segS) (mdbDim segT) l
      (tpPairToFin (etaTotal segS) (mdbDim segT) p)) uv

theorem polarSinglePushBasis_def {ms mt : ℕ} (segS : Fin ms → NurbsSegment)
    (segT : Fin mt → NurbsSegment) (hms : 0 < ms)
    (l : Fin (polarSingleDim (etaTotal segS) (mdbDim segT))) :
    polarSinglePushBasis segS segT hms l =
      polarPushforward segS segT hms
        (fun p ↦ polarSingleE (etaTotal segS) (mdbDim segT) l
          (tpPairToFin (etaTotal segS) (mdbDim segT) p)) := by rfl

@[simp, grind =]
theorem polarSinglePushBasis_apply {ms mt : ℕ} (segS : Fin ms → NurbsSegment)
    (segT : Fin mt → NurbsSegment) (hms : 0 < ms)
    (l : Fin (polarSingleDim (etaTotal segS) (mdbDim segT)))
    (uv : EuclideanSpace ℝ (Fin 2)) :
    polarSinglePushBasis segS segT hms l uv =
      polarPushforward segS segT hms
        (fun p ↦ polarSingleE (etaTotal segS) (mdbDim segT) l
          (tpPairToFin (etaTotal segS) (mdbDim segT) p)) uv := by rfl

theorem polarSinglePushBasis_comp_polarMap {ms mt : ℕ} (segS : Fin ms → NurbsSegment)
    (segT : Fin mt → NurbsSegment) (hms : 0 < ms) (hmt : 0 < mt)
    (hsegS : ∀ i, (segS i).IsC1) (hsegT : ∀ j, (segT j).IsC1)
    (hreg : IsRegularPolarMap segS segT hms)
    (l : Fin (polarSingleDim (etaTotal segS) (mdbDim segT)))
    {st : ℝ × ℝ} (hst : st ∈ tpDomain segS segT) :
    polarSinglePushBasis segS segT hms l (polarMap segS segT hms st) =
      polarSingleBasis segS segT hms l st := by
  have hetaT := etaTotal_pos segT hmt hsegT
  have hα : ∃ α : ℝ, ∀ i : Fin (etaTotal segS),
      polarSingleE (etaTotal segS) (mdbDim segT) l
        (tpPairToFin (etaTotal segS) (mdbDim segT) (i, ⟨0, by rw [mdbDim_def]; omega⟩)) = α := by
    by_cases hl : l.1 < 3
    · refine ⟨1 / 3, fun i ↦ ?_⟩
      rw [polarSingleE_topLeft l _ hl (by simp; omega)]
      simp only [tpPairToFin_apply, zero_mul, add_zero]
      exact polarBarE_ring0 ⟨l.1, hl⟩ i
    · refine ⟨0, fun i ↦ ?_⟩
      exact polarSingleE_offDiag l _ (Or.inr ⟨by omega, by simp; omega⟩)
  obtain ⟨α, hα⟩ := hα
  rw [polarSinglePushBasis_apply, polarPushforward_comp_polarMap segS segT hms hmt hsegS hsegT
    hreg _ hα hst, polarSingleBasis_apply, tpBasisExpansion_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [smul_eq_mul, mul_comm]

private lemma polarSinglePushBasis_zero_eval {ms mt : ℕ} (segS : Fin ms → NurbsSegment)
    (segT : Fin mt → NurbsSegment) (hms : 0 < ms) (hmt : 0 < mt)
    (hsegS : ∀ i, (segS i).IsC1) (hsegT : ∀ j, (segT j).IsC1)
    (hreg : IsRegularPolarMap segS segT hms)
    (l : Fin (polarSingleDim (etaTotal segS) (mdbDim segT))) :
    polarSinglePushBasis segS segT hms l 0 = if l.1 < 3 then 1 / 3 else 0 := by
  have hetaT := etaTotal_pos segT hmt hsegT
  have h0S : (0 : ℝ) ∈ composedDomain segS 0 :=
    (mem_composedDomain_iff _ _ _).mpr ⟨le_rfl, (origin_lt_composedEnd segS 0 hms hsegS).le⟩
  have h0T : (0 : ℝ) ∈ composedDomain segT 0 :=
    (mem_composedDomain_iff _ _ _).mpr ⟨le_rfl, (origin_lt_composedEnd segT 0 hmt hsegT).le⟩
  have hS_pou := (thm_univariate_dta_compatibility_periodic segS 0 hms hsegS).2.2.2.1 0 h0S
  rw [← polarMap_bottom segS segT hms hmt hsegT 0,
    polarSinglePushBasis_comp_polarMap segS segT hms hmt hsegS hsegT hreg l
      ((mem_tpDomain_iff _ _ _).mpr ⟨h0S, h0T⟩),
    polarSingleBasis_apply, tpBasisExpansion_apply]
  have heval := tpComb_bottom_eval segS segT hms hmt hsegT 0 fun p ↦
    polarSingleE (etaTotal segS) (mdbDim segT) l (tpPairToFin (etaTotal segS) (mdbDim segT) p)
  simp only [smul_eq_mul] at heval
  have heval' : (∑ p, polarSingleE (etaTotal segS) (mdbDim segT) l
        (tpPairToFin (etaTotal segS) (mdbDim segT) p) * tpBasis segS segT hms p (0, 0)) =
      ∑ i : Fin (etaTotal segS), mdbPeriodicBasis segS 0 hms i 0 *
        polarSingleE (etaTotal segS) (mdbDim segT) l
          (tpPairToFin (etaTotal segS) (mdbDim segT) (i, ⟨0, by rw [mdbDim_def]; omega⟩)) := by
    rw [← heval]
    exact Finset.sum_congr rfl fun p _ ↦ mul_comm _ _
  rw [heval']
  by_cases hl : l.1 < 3
  · rw [ite_eq_left hl]
    calc
      ∑ i : Fin (etaTotal segS), mdbPeriodicBasis segS 0 hms i 0 *
          polarSingleE (etaTotal segS) (mdbDim segT) l
            (tpPairToFin (etaTotal segS) (mdbDim segT) (i, ⟨0, by rw [mdbDim_def]; omega⟩))
          = ∑ i : Fin (etaTotal segS), mdbPeriodicBasis segS 0 hms i 0 * (1 / 3) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [polarSingleE_topLeft l _ hl (by simp; omega)]
            simp [tpPairToFin_apply, polarBarE_ring0]
      _ = (∑ i, mdbPeriodicBasis segS 0 hms i 0) * (1 / 3) := (Finset.sum_mul _ _ _).symm
      _ = 1 / 3 := by rw [hS_pou, one_mul]
  · rw [ite_eq_right hl]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [polarSingleE_offDiag l _ (Or.inr ⟨by omega, by simp; omega⟩), mul_zero]

private lemma bottom_pole_witness_from_ring {ms mt : ℕ} (segS : Fin ms → NurbsSegment)
    (segT : Fin mt → NurbsSegment) (hms : 0 < ms) (hmt : 0 < mt)
    (hsegS : ∀ i, (segS i).IsC1) (hsegT : ∀ j, (segT j).IsC1)
    (hreg : IsRegularPolarMap segS segT hms)
    (c : Fin (etaTotal segS) × Fin (mdbDim segT) → ℝ) (α β γ : ℝ)
    (hring : ∀ i : Fin (etaTotal segS),
      c (i, ⟨0, by have := mdbDim_def segT; have := etaTotal_pos segT hmt hsegT; omega⟩) = α ∧
        c (i, ⟨1, by have := mdbDim_def segT; have := etaTotal_pos segT hmt hsegT; omega⟩) =
          α + inner ℝ (polarCtrlPt (etaTotal segS) (mdbDim segT) i
            ⟨1, by have := mdbDim_def segT; have := etaTotal_pos segT hmt hsegT; omega⟩) !₂[β, γ]) :
    ContDiffOn ℝ 1 (polarPushforward segS segT hms c) (polarImage segS segT hms) ∧
      HasFDerivWithinAt (polarPushforward segS segT hms c)
        (innerSL ℝ !₂[β, γ]) (polarImage segS segT hms) 0 := by
  have hetaT := etaTotal_pos segT hmt hsegT
  have hmT : 2 ≤ mdbDim segT := by rw [mdbDim_def]; omega
  have hS_pou := (thm_univariate_dta_compatibility_periodic segS 0 hms hsegS).2.2.2.1
  refine contDiffOn_polarPushforward_of_isPolarC1Bottom_witness segS segT hms hmt hsegS hsegT
    hreg c α β γ fun s hs ↦ ⟨?_, ?_⟩
  · have heval := tpComb_bottom_eval segS segT hms hmt hsegT s c
    simp only [smul_eq_mul] at heval
    rw [heval]
    calc
      ∑ i : Fin (etaTotal segS), mdbPeriodicBasis segS 0 hms i s * c (i, ⟨0, by omega⟩)
          = ∑ i : Fin (etaTotal segS), mdbPeriodicBasis segS 0 hms i s * α :=
            Finset.sum_congr rfl fun i _ ↦ by rw [(hring i).1]
      _ = (∑ i, mdbPeriodicBasis segS 0 hms i s) * α := (Finset.sum_mul _ _ _).symm
      _ = α := by rw [hS_pou s hs, one_mul]
  · have hderiv : derivWithin (fun t ↦ ∑ p : Fin (etaTotal segS) × Fin (mdbDim segT),
          tpBasis segS segT hms p (s, t) * c p) (composedDomain segT 0) 0 =
        (segT ⟨0, hmt⟩).leftDerivCoeff * ∑ i : Fin (etaTotal segS),
          mdbPeriodicBasis segS 0 hms i s * (c (i, ⟨1, hmT⟩) - c (i, ⟨0, by omega⟩)) := by
      simpa only [smul_eq_mul] using
        (tpComb_bottom_hasDerivWithinAt segS segT hms hmt hsegT s c).derivWithin
          (uniqueDiffWithinAt_composedDomain_zero segT hmt hsegT)
    rw [hderiv, polarMap_bottom_derivT segS segT hms hmt hsegT s, real_inner_smul_left, sum_inner]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [(hring i).1, (hring i).2, add_sub_cancel_left, real_inner_smul_left, mul_comm]

private lemma polarSinglePushBasis_hasFDerivWithinAt_zero {ms mt : ℕ}
    (segS : Fin ms → NurbsSegment) (segT : Fin mt → NurbsSegment) (hms : 0 < ms) (hmt : 0 < mt)
    (hsegS : ∀ i, (segS i).IsC1) (hsegT : ∀ j, (segT j).IsC1)
    (hreg : IsRegularPolarMap segS segT hms)
    (l : Fin (polarSingleDim (etaTotal segS) (mdbDim segT))) :
    have hetaT := etaTotal_pos segT hmt hsegT
    have hmT : 2 ≤ mdbDim segT := by rw [mdbDim_def]; omega
    let ρ₂ := polarRadius (mdbDim segT) ⟨1, hmT⟩
    ContDiffOn ℝ 1 (polarSinglePushBasis segS segT hms l) (polarImage segS segT hms) ∧
      HasFDerivWithinAt (polarSinglePushBasis segS segT hms l)
        (if hl : l.1 < 3 then innerSL ℝ !₂[triGradU ρ₂ ⟨l.1, hl⟩, triGradV ρ₂ ⟨l.1, hl⟩]
         else (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))
        (polarImage segS segT hms) 0 := by
  have hetaT := etaTotal_pos segT hmt hsegT
  have hmT : 2 ≤ mdbDim segT := by rw [mdbDim_def]; omega
  let ρ₂ := polarRadius (mdbDim segT) ⟨1, hmT⟩
  have hρ₂ := polarRadius_one_pos hmT
  let c : Fin (etaTotal segS) × Fin (mdbDim segT) → ℝ := fun p ↦
    polarSingleE (etaTotal segS) (mdbDim segT) l (tpPairToFin (etaTotal segS) (mdbDim segT) p)
  by_cases hl : l.1 < 3
  · dsimp only
    rw [dite_eq_left hl]
    let l3 : Fin 3 := ⟨l.1, hl⟩
    refine bottom_pole_witness_from_ring segS segT hms hmt hsegS hsegT hreg c
      (1 / 3) (triGradU ρ₂ l3) (triGradV ρ₂ l3) fun i ↦ ⟨?_, ?_⟩
    · dsimp only [c]
      rw [polarSingleE_topLeft l _ hl (by simp; omega)]
      have hidx : (⟨(tpPairToFin (etaTotal segS) (mdbDim segT) (i, ⟨0, by omega⟩)).1,
          by simp; omega⟩ : Fin (2 * etaTotal segS)) = ⟨i.1, by omega⟩ :=
        Fin.ext (by simp [tpPairToFin_apply])
      rw [hidx, polarBarE_ring0]
    · dsimp only [c]
      rw [polarSingleE_topLeft l _ hl (by simp; omega)]
      have hidx : (⟨(tpPairToFin (etaTotal segS) (mdbDim segT) (i, ⟨1, hmT⟩)).1,
          by simp; omega⟩ : Fin (2 * etaTotal segS)) = ⟨etaTotal segS + i.1, by omega⟩ :=
        Fin.ext (by simp [tpPairToFin_apply]; ring)
      rw [hidx, polarBarE_ring1_eq_triBaryCoord hmT l3 i,
        triBaryCoord_inner_repr hρ₂ l3, add_comm]
  · dsimp only
    rw [dite_eq_right hl]
    have h0 := bottom_pole_witness_from_ring segS segT hms hmt hsegS hsegT hreg c 0 0 0
      fun i ↦ ⟨polarSingleE_offDiag l _ (Or.inr ⟨by omega, by simp; omega⟩), by
        dsimp only [c]
        rw [polarSingleE_offDiag l _ (Or.inr ⟨by omega, by simp; omega⟩)]
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]⟩
    simpa only [c, ← polarSinglePushBasis_def, innerSL_zero_eq] using h0

/-- Theorem `thm:polar_properties` (`conics_3d.tex:263-265`): under `IsRegularPolarMap`, the
pushed-forward single-pole spline basis functions `\hat{N}_l` are $C^1$ on `polarImage`,
nonnegative, locally supported, form a partition of unity, and are linearly independent on
`polarImage`. -/
theorem thm_polar_properties {ms mt : ℕ} (segS : Fin ms → NurbsSegment)
    (segT : Fin mt → NurbsSegment) (hms : 0 < ms) (hmt : 0 < mt)
    (hsegS : ∀ i, (segS i).IsC1) (hsegT : ∀ j, (segT j).IsC1)
    (hnS : 3 ≤ etaTotal segS) (hreg : IsRegularPolarMap segS segT hms) :
    let d := polarSingleDim (etaTotal segS) (mdbDim segT)
    let Ωhat := polarImage segS segT hms
    (∀ l : Fin d, ContDiffOn ℝ 1 (polarSinglePushBasis segS segT hms l) Ωhat) ∧
      (∀ l : Fin d, ∀ uv ∈ Ωhat, 0 ≤ polarSinglePushBasis segS segT hms l uv) ∧
      (∀ uv ∈ Ωhat, ∑ l : Fin d, polarSinglePushBasis segS segT hms l uv = 1) ∧
      (∀ l : Fin d, Function.support (polarSinglePushBasis segS segT hms l) ⊆
        ⋃ p ∈ Finset.univ.filter (fun p : Fin (etaTotal segS) × Fin (mdbDim segT) ↦
            polarSingleE (etaTotal segS) (mdbDim segT) l
              (tpPairToFin (etaTotal segS) (mdbDim segT) p) ≠ 0),
          polarMap segS segT hms ''
            (tpDomain segS segT ∩ Function.support (tpBasis segS segT hms p))) ∧
      LinearIndependent ℝ
        (fun l : Fin d ↦ Set.domRestrict Ωhat (polarSinglePushBasis segS segT hms l)) := by
  intro d Ωhat
  have hprop := polarSingleBasis_properties segS segT hms hmt hsegS hsegT hnS
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro l
    exact contDiffOn_polarPushforward_of_isPolarC1Bottom segS segT hms hmt hsegS hsegT hreg _
      (isPolarC1Bottom_polarSingleBasis segS segT hms hmt hsegS hsegT l)
  · rintro l uv huv
    dsimp only [Ωhat] at huv; rw [polarImage_def] at huv
    obtain ⟨st, hst, rfl⟩ := huv
    rw [polarSinglePushBasis_comp_polarMap segS segT hms hmt hsegS hsegT hreg l hst]
    exact hprop.2.1 l st hst
  · rintro uv huv
    dsimp only [Ωhat] at huv; rw [polarImage_def] at huv
    obtain ⟨st, hst, rfl⟩ := huv
    simp_rw [polarSinglePushBasis_comp_polarMap segS segT hms hmt hsegS hsegT hreg _ hst]
    exact hprop.2.2.1 st hst
  · intro l uv huv
    rw [Function.mem_support, polarSinglePushBasis_apply] at huv
    by_cases himg : uv ∈ Ωhat
    · have himg' : uv ∈ polarMap segS segT hms '' tpDomain segS segT := by
        simpa only [Ωhat, polarImage_def] using himg
      obtain ⟨st, hst, rfl⟩ := himg'
      rw [← polarSinglePushBasis_apply,
        polarSinglePushBasis_comp_polarMap segS segT hms hmt hsegS hsegT hreg l hst] at huv
      have hsub := hprop.2.2.2.1 l huv
      obtain ⟨p, hp, hbp⟩ := Set.mem_iUnion₂.mp hsub
      exact Set.mem_iUnion₂.mpr ⟨p, hp, ⟨st, ⟨hst, hbp⟩, rfl⟩⟩
    · exact absurd (polarPushforward_of_not_mem _ _ _ _ himg) huv
  · rw [Fintype.linearIndependent_iff]
    intro c hc
    apply (Fintype.linearIndependent_iff.mp hprop.2.2.2.2) c
    ext ⟨st, hst⟩
    have hmem : polarMap segS segT hms st ∈ Ωhat := by
      rw [show Ωhat = polarMap segS segT hms '' tpDomain segS segT from polarImage_def _ _ _]
      exact ⟨st, hst, rfl⟩
    have hst_img := congr_fun hc ⟨polarMap segS segT hms st, hmem⟩
    simpa only [Finset.sum_apply, Pi.smul_apply, Set.domRestrict_apply, smul_eq_mul, Pi.zero_apply,
      polarSinglePushBasis_comp_polarMap segS segT hms hmt hsegS hsegT hreg _ hst] using hst_img

/-! ### 3. Single-Pole Surfaces & Corollary `col:polar_properties_pullback` -/

/-- Single-pole smooth polar surface on `polarImage` (`conics_3d.tex:279`). -/
noncomputable def polarSingleSurfacePush {ms mt E : ℕ} (segS : Fin ms → NurbsSegment)
    (segT : Fin mt → NurbsSegment) (hms : 0 < ms)
    (f : Fin (polarSingleDim (etaTotal segS) (mdbDim segT)) → EuclideanSpace ℝ (Fin E))
    (uv : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin E) :=
  ∑ l, polarSinglePushBasis segS segT hms l uv • f l

/-- Pulled-back single-pole smooth polar surface on `tpDomain` (`eq:polarSurface`,
`conics_3d.tex:283`). -/
noncomputable def polarSingleSurfacePullback {ms mt E : ℕ} (segS : Fin ms → NurbsSegment)
    (segT : Fin mt → NurbsSegment) (hms : 0 < ms)
    (f : Fin (polarSingleDim (etaTotal segS) (mdbDim segT)) → EuclideanSpace ℝ (Fin E))
    (st : ℝ × ℝ) : EuclideanSpace ℝ (Fin E) :=
  ∑ l, polarSingleBasis segS segT hms l st • f l

theorem polarSingleSurfacePush_comp_polarMap {ms mt E : ℕ} (segS : Fin ms → NurbsSegment)
    (segT : Fin mt → NurbsSegment) (hms : 0 < ms) (hmt : 0 < mt)
    (hsegS : ∀ i, (segS i).IsC1) (hsegT : ∀ j, (segT j).IsC1)
    (hreg : IsRegularPolarMap segS segT hms)
    (f : Fin (polarSingleDim (etaTotal segS) (mdbDim segT)) → EuclideanSpace ℝ (Fin E))
    {st : ℝ × ℝ} (hst : st ∈ tpDomain segS segT) :
    polarSingleSurfacePush segS segT hms f (polarMap segS segT hms st) =
      polarSingleSurfacePullback segS segT hms f st := by
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [polarSinglePushBasis_comp_polarMap segS segT hms hmt hsegS hsegT hreg l hst]

/-- Corollary `col:polar_properties_pullback` (`conics_3d.tex:301-303`): the pulled-back single
polar basis functions `{N_l}` are $C^1$, nonnegative, locally supported, form a partition of
unity, and are linearly independent on `tpDomain`; moreover, for any control points with
non-collinear control triangle `{f 0, f 1, f 2}`, the polar surface is $C^1$ on `polarImage`
and has a well-defined 2D tangent plane at `0` equal to `affineSpan ℝ {f 0, f 1, f 2}`. -/
theorem col_polar_properties_pullback {ms mt E : ℕ} (segS : Fin ms → NurbsSegment)
    (segT : Fin mt → NurbsSegment) (hms : 0 < ms) (hmt : 0 < mt)
    (hsegS : ∀ i, (segS i).IsC1) (hsegT : ∀ j, (segT j).IsC1)
    (hnS : 3 ≤ etaTotal segS) (hreg : IsRegularPolarMap segS segT hms)
    (f : Fin (polarSingleDim (etaTotal segS) (mdbDim segT)) → EuclideanSpace ℝ (Fin E)) :
    let d := polarSingleDim (etaTotal segS) (mdbDim segT)
    let Ω := tpDomain segS segT
    let Ωhat := polarImage segS segT hms
    let i₀ : Fin d := ⟨0, by dsimp [d]; rw [polarSingleDim_def]; omega⟩
    let i₁ : Fin d := ⟨1, by dsimp [d]; rw [polarSingleDim_def]; omega⟩
    let i₂ : Fin d := ⟨2, by dsimp [d]; rw [polarSingleDim_def]; omega⟩
    let S := polarSingleSurfacePush segS segT hms f
    (∀ l : Fin d, ContDiffOn ℝ 1 (polarSingleBasis segS segT hms l) Ω) ∧
      (∀ l : Fin d, ∀ st ∈ Ω, 0 ≤ polarSingleBasis segS segT hms l st) ∧
      (∀ st ∈ Ω, ∑ l : Fin d, polarSingleBasis segS segT hms l st = 1) ∧
      (∀ l : Fin d, Function.support (polarSingleBasis segS segT hms l) ⊆
        ⋃ p ∈ Finset.univ.filter (fun p : Fin (etaTotal segS) × Fin (mdbDim segT) ↦
            polarSingleE (etaTotal segS) (mdbDim segT) l
              (tpPairToFin (etaTotal segS) (mdbDim segT) p) ≠ 0),
          Function.support (tpBasis segS segT hms p)) ∧
      LinearIndependent ℝ (fun l : Fin d ↦ Set.domRestrict Ω (polarSingleBasis segS segT hms l)) ∧
      ContDiffOn ℝ 1 S Ωhat ∧
      (∀ st ∈ Ω, S (polarMap segS segT hms st) = polarSingleSurfacePullback segS segT hms f st) ∧
      (¬ Collinear ℝ ({f i₀, f i₁, f i₂} : Set (EuclideanSpace ℝ (Fin E))) →
        let L := fderivWithin ℝ S Ωhat 0
        Function.Injective L ∧
          LinearMap.range L.toLinearMap =
            (affineSpan ℝ ({f i₀, f i₁, f i₂} : Set (EuclideanSpace ℝ (Fin E)))).direction ∧
          Module.finrank ℝ (LinearMap.range L.toLinearMap) = 2 ∧
          (S 0 ∈ affineSpan ℝ ({f i₀, f i₁, f i₂} : Set (EuclideanSpace ℝ (Fin E)))) ∧
          AffineSubspace.mk' (S 0) (LinearMap.range L.toLinearMap) =
            affineSpan ℝ ({f i₀, f i₁, f i₂} : Set (EuclideanSpace ℝ (Fin E)))) := by
  intro d Ω Ωhat i₀ i₁ i₂ S
  have hprop := polarSingleBasis_properties segS segT hms hmt hsegS hsegT hnS
  have hpush := thm_polar_properties segS segT hms hmt hsegS hsegT hnS hreg
  have hS_cd : ContDiffOn ℝ 1 S Ωhat :=
    ContDiffOn.sum fun l _ ↦ (hpush.1 l).smul contDiffOn_const
  refine ⟨hprop.1, hprop.2.1, hprop.2.2.1, hprop.2.2.2.1, hprop.2.2.2.2, hS_cd,
    fun st hst ↦ polarSingleSurfacePush_comp_polarMap segS segT hms hmt hsegS hsegT hreg f hst,
    fun hnc ↦ ?_⟩
  have hetaT := etaTotal_pos segT hmt hsegT
  have hmT : 2 ≤ mdbDim segT := by rw [mdbDim_def]; omega
  let ρ₂ := polarRadius (mdbDim segT) ⟨1, hmT⟩
  have hρ₂ := polarRadius_one_pos hmT
  have hderiv := hasFDerivWithinAt_vec_sum (pts := f) fun l ↦
    (polarSinglePushBasis_hasFDerivWithinAt_zero segS segT hms hmt hsegS hsegT hreg l).2
  have hd3 : 3 ≤ d := by dsimp [d]; rw [polarSingleDim_def]; omega
  rw [poleTangentLinearMap_eq_sum_head_three hd3 ρ₂ f] at hderiv
  have hUd := uniqueDiffOn_polarImage hreg hmt hsegS hsegT 0
    (zero_mem_polarImage segS segT hms hmt hsegS hsegT)
  have hfd_eq : fderivWithin ℝ S Ωhat 0 = poleTangentLinearMap ρ₂ (f i₀) (f i₁) (f i₂) :=
    hderiv.fderivWithin hUd
  have hS0 : S 0 = (1 / 3 : ℝ) • (f i₀ + f i₁ + f i₂) := by
    dsimp [S, polarSingleSurfacePush]
    simp_rw [polarSinglePushBasis_zero_eval segS segT hms hmt hsegS hsegT hreg]
    exact sum_head_three_smul hd3 f
  rw [hfd_eq, hS0]
  exact poleTangentLinearMap_properties hρ₂ hnc

/-! ### 4. Double-Pole Pushforward Bases & Two-Pole Corollary (`sec:polar-spline-double`) -/

/-- Bottom-chart pushed-forward double-pole basis `\hat{N}_l` on `polarImage`
(`conics_3d.tex:316-352`). -/
noncomputable def polarDoublePushBasisBottom {ms mt : ℕ} (segS : Fin ms → NurbsSegment)
    (segT : Fin mt → NurbsSegment) (hms : 0 < ms)
    (l : Fin (polarDoubleDim (etaTotal segS) (mdbDim segT)))
    (uv : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  polarPushforward segS segT hms
    (fun p ↦ polarDoubleE (etaTotal segS) (mdbDim segT) l
      (tpPairToFin (etaTotal segS) (mdbDim segT) p)) uv

theorem polarDoublePushBasisBottom_def {ms mt : ℕ} (segS : Fin ms → NurbsSegment)
    (segT : Fin mt → NurbsSegment) (hms : 0 < ms)
    (l : Fin (polarDoubleDim (etaTotal segS) (mdbDim segT))) :
    polarDoublePushBasisBottom segS segT hms l =
      polarPushforward segS segT hms
        (fun p ↦ polarDoubleE (etaTotal segS) (mdbDim segT) l
          (tpPairToFin (etaTotal segS) (mdbDim segT) p)) := by rfl

@[simp, grind =]
theorem polarDoublePushBasisBottom_apply {ms mt : ℕ} (segS : Fin ms → NurbsSegment)
    (segT : Fin mt → NurbsSegment) (hms : 0 < ms)
    (l : Fin (polarDoubleDim (etaTotal segS) (mdbDim segT)))
    (uv : EuclideanSpace ℝ (Fin 2)) :
    polarDoublePushBasisBottom segS segT hms l uv =
      polarPushforward segS segT hms
        (fun p ↦ polarDoubleE (etaTotal segS) (mdbDim segT) l
          (tpPairToFin (etaTotal segS) (mdbDim segT) p)) uv := by rfl

/-- Top-chart pushed-forward double-pole basis `\hat{\hat{N}}_l` on `topPolarImage`
(`conics_3d.tex:141-156, 316-352`). -/
noncomputable def polarDoublePushBasisTop {ms mt : ℕ} (segS : Fin ms → NurbsSegment)
    (segT : Fin mt → NurbsSegment) (hms : 0 < ms)
    (l : Fin (polarDoubleDim (etaTotal segS) (mdbDim segT)))
    (uv : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  topPolarPushforward segS segT hms
    (fun p ↦ polarDoubleE (etaTotal segS) (mdbDim segT) l
      (tpPairToFin (etaTotal segS) (mdbDim segT) p)) uv

theorem polarDoublePushBasisTop_def {ms mt : ℕ} (segS : Fin ms → NurbsSegment)
    (segT : Fin mt → NurbsSegment) (hms : 0 < ms)
    (l : Fin (polarDoubleDim (etaTotal segS) (mdbDim segT))) :
    polarDoublePushBasisTop segS segT hms l =
      topPolarPushforward segS segT hms
        (fun p ↦ polarDoubleE (etaTotal segS) (mdbDim segT) l
          (tpPairToFin (etaTotal segS) (mdbDim segT) p)) := by rfl

@[simp, grind =]
theorem polarDoublePushBasisTop_apply {ms mt : ℕ} (segS : Fin ms → NurbsSegment)
    (segT : Fin mt → NurbsSegment) (hms : 0 < ms)
    (l : Fin (polarDoubleDim (etaTotal segS) (mdbDim segT)))
    (uv : EuclideanSpace ℝ (Fin 2)) :
    polarDoublePushBasisTop segS segT hms l uv =
      topPolarPushforward segS segT hms
        (fun p ↦ polarDoubleE (etaTotal segS) (mdbDim segT) l
          (tpPairToFin (etaTotal segS) (mdbDim segT) p)) uv := by rfl

theorem polarDoublePushBasisBottom_comp_polarMap {ms mt : ℕ} (segS : Fin ms → NurbsSegment)
    (segT : Fin mt → NurbsSegment) (hms : 0 < ms) (hmt : 0 < mt)
    (hsegS : ∀ i, (segS i).IsC1) (hsegT : ∀ j, (segT j).IsC1) (hnT : 4 ≤ mdbDim segT)
    (hreg : IsRegularPolarMap segS segT hms)
    (l : Fin (polarDoubleDim (etaTotal segS) (mdbDim segT)))
    {st : ℝ × ℝ} (hst : st ∈ tpDomain segS segT) :
    polarDoublePushBasisBottom segS segT hms l (polarMap segS segT hms st) =
      polarDoubleBasis segS segT hms l st := by
  have h2le : 2 * etaTotal segS ≤ etaTotal segS * (mdbDim segT - 2) := by
    rw [Nat.mul_comm 2]; exact Nat.mul_le_mul_left _ (by omega)
  have hα : ∃ α : ℝ, ∀ i : Fin (etaTotal segS),
      polarDoubleE (etaTotal segS) (mdbDim segT) l
        (tpPairToFin (etaTotal segS) (mdbDim segT) (i, ⟨0, by omega⟩)) = α := by
    by_cases hl : l.1 < 3
    · refine ⟨1 / 3, fun i ↦ ?_⟩
      rw [polarDoubleE_botBlock l _ hl (by simp; omega)]
      simp only [tpPairToFin_apply, zero_mul, add_zero]
      exact polarBarE_ring0 ⟨l.1, hl⟩ i
    · refine ⟨0, fun i ↦ ?_⟩
      have h0 : (tpPairToFin (etaTotal segS) (mdbDim segT) (i, ⟨0, by omega⟩)).1 = i.1 := by
        simp [tpPairToFin_apply]
      exact polarDoubleE_eq_zero_of_outside l _ (by omega) (by omega) (by omega)
  obtain ⟨α, hα⟩ := hα
  rw [polarDoublePushBasisBottom_apply, polarPushforward_comp_polarMap segS segT hms hmt hsegS
    hsegT hreg _ hα hst, polarDoubleBasis_apply, tpBasisExpansion_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [smul_eq_mul, mul_comm]

private lemma polarDoubleE_topRingL1_eq {ms mt : ℕ} (segS : Fin ms → NurbsSegment)
    (segT : Fin mt → NurbsSegment) (hms : 0 < ms) (hmt : 0 < mt)
    (hsegS : ∀ i, (segS i).IsC1) (hsegT : ∀ j, (segT j).IsC1) (hnT : 4 ≤ mdbDim segT)
    (l : Fin (polarDoubleDim (etaTotal segS) (mdbDim segT)))
    (hl : 3 + etaTotal segS * (mdbDim segT - 4) ≤ l.1) (i : Fin (etaTotal segS)) :
    polarDoubleE (etaTotal segS) (mdbDim segT) l
      (tpPairToFin (etaTotal segS) (mdbDim segT)
        (i, ⟨mdbDim segT - 1, by
          have := mdbDim_def segT; have := etaTotal_pos segT hmt hsegT; omega⟩)) = 1 / 3 := by
  have hetaS := etaTotal_pos segS hms hsegS
  have h2le : 2 * etaTotal segS ≤ etaTotal segS * (mdbDim segT - 2) := by
    rw [Nat.mul_comm 2]; exact Nat.mul_le_mul_left _ (by omega)
  have hstep : mdbDim segT - 1 = (mdbDim segT - 2) + 1 := by omega
  have hval1 : (tpPairToFin (etaTotal segS) (mdbDim segT)
      (i, ⟨mdbDim segT - 1, by
        have := mdbDim_def segT; have := etaTotal_pos segT hmt hsegT; omega⟩)).1 =
      i.1 + etaTotal segS * (mdbDim segT - 2) + etaTotal segS := by
    rw [tpPairToFin_apply]; dsimp
    rw [hstep, Nat.add_mul, one_mul, mul_comm (mdbDim segT - 2)]
    omega
  rw [polarDoubleE_topBlock hnT l _ hl (by omega)]
  have hidx : (⟨(tpPairToFin (etaTotal segS) (mdbDim segT)
      (i, ⟨mdbDim segT - 1, by
        have := mdbDim_def segT; have := etaTotal_pos segT hmt hsegT; omega⟩)).1 -
      etaTotal segS * (mdbDim segT - 2),
      polarDoubleE_col_sub_lt _ (by omega)⟩ : Fin (2 * etaTotal segS)) =
      ⟨etaTotal segS + i.1, by omega⟩ := Fin.ext (by dsimp; omega)
  rw [hidx, polarTopBarE_ringL1]

private lemma polarDoubleE_topRingL1_outside_eq {ms mt : ℕ} (segS : Fin ms → NurbsSegment)
    (segT : Fin mt → NurbsSegment) (hms : 0 < ms) (hmt : 0 < mt)
    (hsegS : ∀ i, (segS i).IsC1) (hsegT : ∀ j, (segT j).IsC1) (hnT : 4 ≤ mdbDim segT)
    (l : Fin (polarDoubleDim (etaTotal segS) (mdbDim segT)))
    (hl : ¬ 3 + etaTotal segS * (mdbDim segT - 4) ≤ l.1) (i : Fin (etaTotal segS)) :
    polarDoubleE (etaTotal segS) (mdbDim segT) l
      (tpPairToFin (etaTotal segS) (mdbDim segT)
        (i, ⟨mdbDim segT - 1, by
          have := mdbDim_def segT; have := etaTotal_pos segT hmt hsegT; omega⟩)) = 0 := by
  have hetaS := etaTotal_pos segS hms hsegS
  have h2le : 2 * etaTotal segS ≤ etaTotal segS * (mdbDim segT - 2) := by
    rw [Nat.mul_comm 2]; exact Nat.mul_le_mul_left _ (by omega)
  have hstep : mdbDim segT - 1 = (mdbDim segT - 2) + 1 := by omega
  have hval1 : (tpPairToFin (etaTotal segS) (mdbDim segT)
      (i, ⟨mdbDim segT - 1, by
        have := mdbDim_def segT; have := etaTotal_pos segT hmt hsegT; omega⟩)).1 =
      i.1 + etaTotal segS * (mdbDim segT - 2) + etaTotal segS := by
    rw [tpPairToFin_apply]; dsimp
    rw [hstep, Nat.add_mul, one_mul, mul_comm (mdbDim segT - 2)]
    omega
  exact polarDoubleE_eq_zero_of_outside l _ (by omega) (by omega) (by omega)

theorem polarDoublePushBasisTop_comp_topPolarMap {ms mt : ℕ} (segS : Fin ms → NurbsSegment)
    (segT : Fin mt → NurbsSegment) (hms : 0 < ms) (hmt : 0 < mt)
    (hsegS : ∀ i, (segS i).IsC1) (hsegT : ∀ j, (segT j).IsC1) (hnT : 4 ≤ mdbDim segT)
    (hreg : IsRegularTopPolarMap segS segT hms)
    (l : Fin (polarDoubleDim (etaTotal segS) (mdbDim segT)))
    {st : ℝ × ℝ} (hst : st ∈ tpDomain segS segT) :
    polarDoublePushBasisTop segS segT hms l (topPolarMap segS segT hms st) =
      polarDoubleBasis segS segT hms l st := by
  have hα : ∃ α : ℝ, ∀ i : Fin (etaTotal segS),
      polarDoubleE (etaTotal segS) (mdbDim segT) l
        (tpPairToFin (etaTotal segS) (mdbDim segT) (i, ⟨mdbDim segT - 1, by omega⟩)) = α := by
    by_cases hl : 3 + etaTotal segS * (mdbDim segT - 4) ≤ l.1
    · exact ⟨1 / 3, fun i ↦ polarDoubleE_topRingL1_eq segS segT hms hmt hsegS hsegT hnT l hl i⟩
    · exact ⟨0, fun i ↦
        polarDoubleE_topRingL1_outside_eq segS segT hms hmt hsegS hsegT hnT l hl i⟩
  obtain ⟨α, hα⟩ := hα
  rw [polarDoublePushBasisTop_apply, topPolarPushforward_comp_topPolarMap segS segT hms hmt hsegS
    hsegT hreg _ hα hst, polarDoubleBasis_apply, tpBasisExpansion_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [smul_eq_mul, mul_comm]

private lemma polarDoublePushBasisBottom_zero_eval {ms mt : ℕ} (segS : Fin ms → NurbsSegment)
    (segT : Fin mt → NurbsSegment) (hms : 0 < ms) (hmt : 0 < mt)
    (hsegS : ∀ i, (segS i).IsC1) (hsegT : ∀ j, (segT j).IsC1) (hnT : 4 ≤ mdbDim segT)
    (hreg : IsRegularPolarMap segS segT hms)
    (l : Fin (polarDoubleDim (etaTotal segS) (mdbDim segT))) :
    polarDoublePushBasisBottom segS segT hms l 0 = if l.1 < 3 then 1 / 3 else 0 := by
  have h2le : 2 * etaTotal segS ≤ etaTotal segS * (mdbDim segT - 2) := by
    rw [Nat.mul_comm 2]; exact Nat.mul_le_mul_left _ (by omega)
  have h0S : (0 : ℝ) ∈ composedDomain segS 0 :=
    (mem_composedDomain_iff _ _ _).mpr ⟨le_rfl, (origin_lt_composedEnd segS 0 hms hsegS).le⟩
  have h0T : (0 : ℝ) ∈ composedDomain segT 0 :=
    (mem_composedDomain_iff _ _ _).mpr ⟨le_rfl, (origin_lt_composedEnd segT 0 hmt hsegT).le⟩
  have hS_pou := (thm_univariate_dta_compatibility_periodic segS 0 hms hsegS).2.2.2.1 0 h0S
  rw [← polarMap_bottom segS segT hms hmt hsegT 0,
    polarDoublePushBasisBottom_comp_polarMap segS segT hms hmt hsegS hsegT hnT hreg l
      ((mem_tpDomain_iff _ _ _).mpr ⟨h0S, h0T⟩),
    polarDoubleBasis_apply, tpBasisExpansion_apply]
  have heval := tpComb_bottom_eval segS segT hms hmt hsegT 0 fun p ↦
    polarDoubleE (etaTotal segS) (mdbDim segT) l (tpPairToFin (etaTotal segS) (mdbDim segT) p)
  simp only [smul_eq_mul] at heval
  have heval' : (∑ p, polarDoubleE (etaTotal segS) (mdbDim segT) l
        (tpPairToFin (etaTotal segS) (mdbDim segT) p) * tpBasis segS segT hms p (0, 0)) =
      ∑ i : Fin (etaTotal segS), mdbPeriodicBasis segS 0 hms i 0 *
        polarDoubleE (etaTotal segS) (mdbDim segT) l
          (tpPairToFin (etaTotal segS) (mdbDim segT) (i, ⟨0, by omega⟩)) := by
    rw [← heval]; exact Finset.sum_congr rfl fun p _ ↦ mul_comm _ _
  rw [heval']
  by_cases hl : l.1 < 3
  · rw [ite_eq_left hl]
    calc
      ∑ i : Fin (etaTotal segS), mdbPeriodicBasis segS 0 hms i 0 *
          polarDoubleE (etaTotal segS) (mdbDim segT) l
            (tpPairToFin (etaTotal segS) (mdbDim segT) (i, ⟨0, by omega⟩))
          = ∑ i : Fin (etaTotal segS), mdbPeriodicBasis segS 0 hms i 0 * (1 / 3) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [polarDoubleE_botBlock l _ hl (by simp; omega)]
            simp [tpPairToFin_apply, polarBarE_ring0]
      _ = (∑ i, mdbPeriodicBasis segS 0 hms i 0) * (1 / 3) := (Finset.sum_mul _ _ _).symm
      _ = 1 / 3 := by rw [hS_pou, one_mul]
  · rw [ite_eq_right hl]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have h0 : (tpPairToFin (etaTotal segS) (mdbDim segT) (i, ⟨0, by omega⟩)).1 = i.1 := by
      simp [tpPairToFin_apply]
    rw [polarDoubleE_eq_zero_of_outside l _ (by omega) (by omega) (by omega), mul_zero]

private lemma polarDoublePushBasisTop_zero_eval {ms mt : ℕ} (segS : Fin ms → NurbsSegment)
    (segT : Fin mt → NurbsSegment) (hms : 0 < ms) (hmt : 0 < mt)
    (hsegS : ∀ i, (segS i).IsC1) (hsegT : ∀ j, (segT j).IsC1) (hnT : 4 ≤ mdbDim segT)
    (hreg : IsRegularTopPolarMap segS segT hms)
    (l : Fin (polarDoubleDim (etaTotal segS) (mdbDim segT))) :
    polarDoublePushBasisTop segS segT hms l 0 =
      if 3 + etaTotal segS * (mdbDim segT - 4) ≤ l.1 then 1 / 3 else 0 := by
  have h0S : (0 : ℝ) ∈ composedDomain segS 0 :=
    (mem_composedDomain_iff _ _ _).mpr ⟨le_rfl, (origin_lt_composedEnd segS 0 hms hsegS).le⟩
  have hT_mem : composedEnd segT 0 ∈ composedDomain segT 0 :=
    (mem_composedDomain_iff _ _ _).mpr ⟨(origin_lt_composedEnd segT 0 hmt hsegT).le, le_rfl⟩
  have hS_pou := (thm_univariate_dta_compatibility_periodic segS 0 hms hsegS).2.2.2.1 0 h0S
  rw [← topPolarMap_top segS segT hms hmt hsegT 0,
    polarDoublePushBasisTop_comp_topPolarMap segS segT hms hmt hsegS hsegT hnT hreg l
      ((mem_tpDomain_iff _ _ _).mpr ⟨h0S, hT_mem⟩),
    polarDoubleBasis_apply, tpBasisExpansion_apply]
  have heval := tpComb_top_eval segS segT hms hmt hsegT 0 fun p ↦
    polarDoubleE (etaTotal segS) (mdbDim segT) l (tpPairToFin (etaTotal segS) (mdbDim segT) p)
  simp only [smul_eq_mul] at heval
  have heval' : (∑ p, polarDoubleE (etaTotal segS) (mdbDim segT) l
        (tpPairToFin (etaTotal segS) (mdbDim segT) p) *
        tpBasis segS segT hms p (0, composedEnd segT 0)) =
      ∑ i : Fin (etaTotal segS), mdbPeriodicBasis segS 0 hms i 0 *
        polarDoubleE (etaTotal segS) (mdbDim segT) l
          (tpPairToFin (etaTotal segS) (mdbDim segT) (i, ⟨mdbDim segT - 1, by omega⟩)) := by
    rw [← heval]; exact Finset.sum_congr rfl fun p _ ↦ mul_comm _ _
  rw [heval']
  by_cases hl : 3 + etaTotal segS * (mdbDim segT - 4) ≤ l.1
  · rw [ite_eq_left hl]
    calc
      ∑ i : Fin (etaTotal segS), mdbPeriodicBasis segS 0 hms i 0 *
          polarDoubleE (etaTotal segS) (mdbDim segT) l
            (tpPairToFin (etaTotal segS) (mdbDim segT) (i, ⟨mdbDim segT - 1, by omega⟩))
          = ∑ i : Fin (etaTotal segS), mdbPeriodicBasis segS 0 hms i 0 * (1 / 3) :=
            Finset.sum_congr rfl fun i _ ↦ by
              rw [polarDoubleE_topRingL1_eq segS segT hms hmt hsegS hsegT hnT l hl i]
      _ = (∑ i, mdbPeriodicBasis segS 0 hms i 0) * (1 / 3) := (Finset.sum_mul _ _ _).symm
      _ = 1 / 3 := by rw [hS_pou, one_mul]
  · rw [ite_eq_right hl]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [polarDoubleE_topRingL1_outside_eq segS segT hms hmt hsegS hsegT hnT l hl i, mul_zero]

private lemma polarDoublePushBasisBottom_hasFDerivWithinAt_zero {ms mt : ℕ}
    (segS : Fin ms → NurbsSegment) (segT : Fin mt → NurbsSegment) (hms : 0 < ms) (hmt : 0 < mt)
    (hsegS : ∀ i, (segS i).IsC1) (hsegT : ∀ j, (segT j).IsC1) (hnT : 4 ≤ mdbDim segT)
    (hreg : IsRegularPolarMap segS segT hms)
    (l : Fin (polarDoubleDim (etaTotal segS) (mdbDim segT))) :
    have hmT : 2 ≤ mdbDim segT := by omega
    let ρ₂ := polarRadius (mdbDim segT) ⟨1, hmT⟩
    ContDiffOn ℝ 1 (polarDoublePushBasisBottom segS segT hms l) (polarImage segS segT hms) ∧
      HasFDerivWithinAt (polarDoublePushBasisBottom segS segT hms l)
        (if hl : l.1 < 3 then innerSL ℝ !₂[triGradU ρ₂ ⟨l.1, hl⟩, triGradV ρ₂ ⟨l.1, hl⟩]
         else (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))
        (polarImage segS segT hms) 0 := by
  have hmT : 2 ≤ mdbDim segT := by omega
  have h2le : 2 * etaTotal segS ≤ etaTotal segS * (mdbDim segT - 2) := by
    rw [Nat.mul_comm 2]; exact Nat.mul_le_mul_left _ (by omega)
  let ρ₂ := polarRadius (mdbDim segT) ⟨1, hmT⟩
  have hρ₂ := polarRadius_one_pos hmT
  let c : Fin (etaTotal segS) × Fin (mdbDim segT) → ℝ := fun p ↦
    polarDoubleE (etaTotal segS) (mdbDim segT) l (tpPairToFin (etaTotal segS) (mdbDim segT) p)
  dsimp only
  by_cases hl : l.1 < 3
  · rw [dite_eq_left hl]
    let l3 : Fin 3 := ⟨l.1, hl⟩
    refine bottom_pole_witness_from_ring segS segT hms hmt hsegS hsegT hreg c
      (1 / 3) (triGradU ρ₂ l3) (triGradV ρ₂ l3) fun i ↦ ⟨?_, ?_⟩
    · dsimp only [c]
      rw [polarDoubleE_botBlock l _ hl (by simp; omega)]
      have hidx : (⟨(tpPairToFin (etaTotal segS) (mdbDim segT) (i, ⟨0, by omega⟩)).1,
          by simp; omega⟩ : Fin (2 * etaTotal segS)) = ⟨i.1, by omega⟩ :=
        Fin.ext (by simp [tpPairToFin_apply])
      rw [hidx, polarBarE_ring0]
    · dsimp only [c]
      rw [polarDoubleE_botBlock l _ hl (by simp; omega)]
      have hidx : (⟨(tpPairToFin (etaTotal segS) (mdbDim segT) (i, ⟨1, hmT⟩)).1,
          by simp; omega⟩ : Fin (2 * etaTotal segS)) = ⟨etaTotal segS + i.1, by omega⟩ :=
        Fin.ext (by simp [tpPairToFin_apply]; ring)
      rw [hidx, polarBarE_ring1_eq_triBaryCoord hmT l3 i,
        triBaryCoord_inner_repr hρ₂ l3, add_comm]
  · rw [dite_eq_right hl]
    have h0 := bottom_pole_witness_from_ring segS segT hms hmt hsegS hsegT hreg c 0 0 0 fun i ↦
      ⟨by have h : (tpPairToFin (etaTotal segS) (mdbDim segT) (i, ⟨0, by omega⟩)).1 = i.1 := by
            simp [tpPairToFin_apply]
          exact polarDoubleE_eq_zero_of_outside l _ (by omega) (by omega) (by omega),
       by have h : (tpPairToFin (etaTotal segS) (mdbDim segT) (i, ⟨1, hmT⟩)).1 =
              i.1 + etaTotal segS := by simp [tpPairToFin_apply]
          dsimp only [c]
          rw [polarDoubleE_eq_zero_of_outside l _ (by omega) (by omega) (by omega)]
          simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]⟩
    simpa only [c, ← polarDoublePushBasisBottom_def, innerSL_zero_eq] using h0

private lemma top_pole_witness_from_ring {ms mt : ℕ} (segS : Fin ms → NurbsSegment)
    (segT : Fin mt → NurbsSegment) (hms : 0 < ms) (hmt : 0 < mt)
    (hsegS : ∀ i, (segS i).IsC1) (hsegT : ∀ j, (segT j).IsC1)
    (hreg : IsRegularTopPolarMap segS segT hms)
    (c : Fin (etaTotal segS) × Fin (mdbDim segT) → ℝ) (α β γ : ℝ)
    (hring : ∀ i : Fin (etaTotal segS),
      c (i, ⟨mdbDim segT - 1, by
          have := mdbDim_def segT; have := etaTotal_pos segT hmt hsegT; omega⟩) = α ∧
        c (i, ⟨mdbDim segT - 2, by
          have := mdbDim_def segT; have := etaTotal_pos segT hmt hsegT; omega⟩) =
          α + inner ℝ (topPolarCtrlPt (etaTotal segS) (mdbDim segT) i
            ⟨mdbDim segT - 2, by
              have := mdbDim_def segT; have := etaTotal_pos segT hmt hsegT; omega⟩) !₂[β, γ]) :
    ContDiffOn ℝ 1 (topPolarPushforward segS segT hms c) (topPolarImage segS segT hms) ∧
      HasFDerivWithinAt (topPolarPushforward segS segT hms c)
        (innerSL ℝ !₂[β, γ]) (topPolarImage segS segT hms) 0 := by
  have hetaT := etaTotal_pos segT hmt hsegT
  have hmT : 2 ≤ mdbDim segT := by rw [mdbDim_def]; omega
  let iLast : Fin mt := ⟨mt - 1, Nat.sub_lt hmt Nat.zero_lt_one⟩
  have hS_pou := (thm_univariate_dta_compatibility_periodic segS 0 hms hsegS).2.2.2.1
  refine contDiffOn_topPolarPushforward_of_isPolarC1Top_witness segS segT hms hmt hsegS hsegT
    hreg c α β γ fun s hs ↦ ⟨?_, ?_⟩
  · have heval := tpComb_top_eval segS segT hms hmt hsegT s c
    simp only [smul_eq_mul] at heval
    rw [heval]
    calc
      ∑ i : Fin (etaTotal segS), mdbPeriodicBasis segS 0 hms i s *
          c (i, ⟨mdbDim segT - 1, by omega⟩)
          = ∑ i : Fin (etaTotal segS), mdbPeriodicBasis segS 0 hms i s * α :=
            Finset.sum_congr rfl fun i _ ↦ by rw [(hring i).1]
      _ = (∑ i, mdbPeriodicBasis segS 0 hms i s) * α := (Finset.sum_mul _ _ _).symm
      _ = α := by rw [hS_pou s hs, one_mul]
  · have hderiv : derivWithin (fun t ↦ ∑ p : Fin (etaTotal segS) × Fin (mdbDim segT),
          tpBasis segS segT hms p (s, t) * c p) (composedDomain segT 0) (composedEnd segT 0) =
        (-(segT iLast).rightDerivCoeff) * ∑ i : Fin (etaTotal segS),
          mdbPeriodicBasis segS 0 hms i s *
            (c (i, ⟨mdbDim segT - 2, by omega⟩) - c (i, ⟨mdbDim segT - 1, by omega⟩)) := by
      have h := (tpComb_top_hasDerivWithinAt segS segT hms hmt hsegT s c).derivWithin
        (uniqueDiffWithinAt_composedDomain_end segT hmt hsegT)
      simp only [smul_eq_mul] at h
      rw [h, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change (segT iLast).rightDerivCoeff * _ = -(segT iLast).rightDerivCoeff * _
      ring
    rw [hderiv, topPolarMap_top_derivT segS segT hms hmt hsegT s, real_inner_smul_left, sum_inner]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [(hring i).1, (hring i).2, add_sub_cancel_left, real_inner_smul_left, mul_comm]

private lemma polarDoublePushBasisTop_hasFDerivWithinAt_zero {ms mt : ℕ}
    (segS : Fin ms → NurbsSegment) (segT : Fin mt → NurbsSegment) (hms : 0 < ms) (hmt : 0 < mt)
    (hsegS : ∀ i, (segS i).IsC1) (hsegT : ∀ j, (segT j).IsC1) (hnT : 4 ≤ mdbDim segT)
    (hreg : IsRegularTopPolarMap segS segT hms)
    (l : Fin (polarDoubleDim (etaTotal segS) (mdbDim segT))) :
    have hmT : 2 ≤ mdbDim segT := by omega
    let ρ₂ := polarRadius (mdbDim segT) ⟨1, hmT⟩
    ContDiffOn ℝ 1 (polarDoublePushBasisTop segS segT hms l) (topPolarImage segS segT hms) ∧
      HasFDerivWithinAt (polarDoublePushBasisTop segS segT hms l)
        (if 3 + etaTotal segS * (mdbDim segT - 4) ≤ l.1 then
           let m : Fin 3 := ⟨2 - (l.1 - (3 + etaTotal segS * (mdbDim segT - 4))), by
             have := Nat.lt_of_lt_of_eq l.2 (polarDoubleDim_def _ _); omega⟩
           innerSL ℝ !₂[triGradU ρ₂ m, triGradV ρ₂ m]
         else (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))
        (topPolarImage segS segT hms) 0 := by
  have hetaS := etaTotal_pos segS hms hsegS
  have hmT : 2 ≤ mdbDim segT := by omega
  have h2le : 2 * etaTotal segS ≤ etaTotal segS * (mdbDim segT - 2) := by
    rw [Nat.mul_comm 2]; exact Nat.mul_le_mul_left _ (by omega)
  let ρ₂ := polarRadius (mdbDim segT) ⟨1, hmT⟩
  have hρ₂ := polarRadius_one_pos hmT
  have hρ₂_ne : ρ₂ ≠ 0 := ne_of_gt hρ₂
  let c : Fin (etaTotal segS) × Fin (mdbDim segT) → ℝ := fun p ↦
    polarDoubleE (etaTotal segS) (mdbDim segT) l (tpPairToFin (etaTotal segS) (mdbDim segT) p)
  dsimp only
  by_cases hl : 3 + etaTotal segS * (mdbDim segT - 4) ≤ l.1
  · rw [ite_eq_left hl]
    have hrl : l.1 < etaTotal segS * (mdbDim segT - 4) + 6 :=
      Nat.lt_of_lt_of_eq l.2 (polarDoubleDim_def _ _)
    let l' : Fin 3 := ⟨l.1 - (3 + etaTotal segS * (mdbDim segT - 4)), by omega⟩
    let m : Fin 3 := ⟨2 - l'.1, by omega⟩
    refine top_pole_witness_from_ring segS segT hms hmt hsegS hsegT hreg c
      (1 / 3) (triGradU ρ₂ m) (triGradV ρ₂ m) fun i ↦ ⟨?_, ?_⟩
    · exact polarDoubleE_topRingL1_eq segS segT hms hmt hsegS hsegT hnT l hl i
    · have hval2 : (tpPairToFin (etaTotal segS) (mdbDim segT)
          (i, ⟨mdbDim segT - 2, by omega⟩)).1 = i.1 + etaTotal segS * (mdbDim segT - 2) := by
        rw [tpPairToFin_apply]; dsimp; rw [mul_comm]
      dsimp only [c]
      rw [polarDoubleE_topBlock hnT l _ hl (by omega)]
      have hidx : (⟨(tpPairToFin (etaTotal segS) (mdbDim segT)
          (i, ⟨mdbDim segT - 2, by omega⟩)).1 - etaTotal segS * (mdbDim segT - 2),
          polarDoubleE_col_sub_lt _ (by omega)⟩ : Fin (2 * etaTotal segS)) =
          ⟨i.1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hidx, polarTopBarE_ringL2 hetaS _ i]
      have hrad : topPolarRadius (mdbDim segT) ⟨mdbDim segT - 2, by omega⟩ = ρ₂ := by
        rw [← polarRadius_rev hmT]; congr 1; ext; dsimp; omega
      have hu0 : (triGradU 1 ⟨2 - (l.1 - (3 + etaTotal segS * (mdbDim segT - 4))), by omega⟩ : ℝ) =
          triGradU 1 m := rfl
      have hv0 : (triGradV 1 ⟨2 - (l.1 - (3 + etaTotal segS * (mdbDim segT - 4))), by omega⟩ : ℝ) =
          triGradV 1 m := rfl
      rw [topPolarCtrlPt_def, hrad, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        Fin.sum_univ_two, hu0, hv0]
      simp only [star_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hscale : ∀ k : Fin 3,
          ρ₂ * triGradU ρ₂ k = triGradU 1 k ∧ ρ₂ * triGradV ρ₂ k = triGradV 1 k := by
        intro k
        fin_cases k
        · change ρ₂ * triGradU ρ₂ 0 = triGradU 1 0 ∧ ρ₂ * triGradV ρ₂ 0 = triGradV 1 0
          rw [triGradU_zero, triGradU_zero, triGradV_zero, triGradV_zero]
          exact ⟨by field_simp [hρ₂_ne], by ring⟩
        · change ρ₂ * triGradU ρ₂ 1 = triGradU 1 1 ∧ ρ₂ * triGradV ρ₂ 1 = triGradV 1 1
          rw [triGradU_one, triGradU_one, triGradV_one, triGradV_one]
          exact ⟨by field_simp [hρ₂_ne], by field_simp [hρ₂_ne]⟩
        · change ρ₂ * triGradU ρ₂ 2 = triGradU 1 2 ∧ ρ₂ * triGradV ρ₂ 2 = triGradV 1 2
          rw [triGradU_two, triGradU_two, triGradV_two, triGradV_two]
          exact ⟨by field_simp [hρ₂_ne], by field_simp [hρ₂_ne]⟩
      rw [← (hscale m).1, ← (hscale m).2]; ring
  · rw [ite_eq_right hl]
    have h0 := top_pole_witness_from_ring segS segT hms hmt hsegS hsegT hreg c 0 0 0 fun i ↦
      ⟨polarDoubleE_topRingL1_outside_eq segS segT hms hmt hsegS hsegT hnT l hl i,
       by have hval2 : (tpPairToFin (etaTotal segS) (mdbDim segT)
              (i, ⟨mdbDim segT - 2, by omega⟩)).1 = i.1 + etaTotal segS * (mdbDim segT - 2) := by
            rw [tpPairToFin_apply]; dsimp; rw [mul_comm]
          dsimp only [c]
          rw [polarDoubleE_eq_zero_of_outside l _ (by omega) (by omega) (by omega)]
          simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]⟩
    simpa only [c, ← polarDoublePushBasisTop_def, innerSL_zero_eq] using h0

/-- Bottom-chart pushed-forward double-pole polar surface on `polarImage`
(`conics_3d.tex:316-352`). -/
noncomputable def polarDoubleSurfacePushBottom {ms mt E : ℕ} (segS : Fin ms → NurbsSegment)
    (segT : Fin mt → NurbsSegment) (hms : 0 < ms)
    (f : Fin (polarDoubleDim (etaTotal segS) (mdbDim segT)) → EuclideanSpace ℝ (Fin E))
    (uv : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin E) :=
  ∑ l, polarDoublePushBasisBottom segS segT hms l uv • f l

/-- Top-chart pushed-forward double-pole polar surface on `topPolarImage`
(`conics_3d.tex:316-352`). -/
noncomputable def polarDoubleSurfacePushTop {ms mt E : ℕ} (segS : Fin ms → NurbsSegment)
    (segT : Fin mt → NurbsSegment) (hms : 0 < ms)
    (f : Fin (polarDoubleDim (etaTotal segS) (mdbDim segT)) → EuclideanSpace ℝ (Fin E))
    (uv : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin E) :=
  ∑ l, polarDoublePushBasisTop segS segT hms l uv • f l

/-- Pulled-back double-pole smooth polar surface on `tpDomain` (`eq:polarSurface`,
`conics_3d.tex:347-352`). -/
noncomputable def polarDoubleSurfacePullback {ms mt E : ℕ} (segS : Fin ms → NurbsSegment)
    (segT : Fin mt → NurbsSegment) (hms : 0 < ms)
    (f : Fin (polarDoubleDim (etaTotal segS) (mdbDim segT)) → EuclideanSpace ℝ (Fin E))
    (st : ℝ × ℝ) : EuclideanSpace ℝ (Fin E) :=
  ∑ l, polarDoubleBasis segS segT hms l st • f l

theorem polarDoubleSurfacePullback_def {ms mt E : ℕ} (segS : Fin ms → NurbsSegment)
    (segT : Fin mt → NurbsSegment) (hms : 0 < ms)
    (f : Fin (polarDoubleDim (etaTotal segS) (mdbDim segT)) → EuclideanSpace ℝ (Fin E)) :
    polarDoubleSurfacePullback segS segT hms f =
      fun st ↦ ∑ l, polarDoubleBasis segS segT hms l st • f l := by rfl

@[simp, grind =]
theorem polarDoubleSurfacePullback_apply {ms mt E : ℕ} (segS : Fin ms → NurbsSegment)
    (segT : Fin mt → NurbsSegment) (hms : 0 < ms)
    (f : Fin (polarDoubleDim (etaTotal segS) (mdbDim segT)) → EuclideanSpace ℝ (Fin E))
    (st : ℝ × ℝ) :
    polarDoubleSurfacePullback segS segT hms f st =
      ∑ l, polarDoubleBasis segS segT hms l st • f l := by rfl

theorem polarDoubleSurfacePushBottom_comp_polarMap {ms mt E : ℕ} (segS : Fin ms → NurbsSegment)
    (segT : Fin mt → NurbsSegment) (hms : 0 < ms) (hmt : 0 < mt)
    (hsegS : ∀ i, (segS i).IsC1) (hsegT : ∀ j, (segT j).IsC1) (hnT : 4 ≤ mdbDim segT)
    (hreg : IsRegularPolarMap segS segT hms)
    (f : Fin (polarDoubleDim (etaTotal segS) (mdbDim segT)) → EuclideanSpace ℝ (Fin E))
    {st : ℝ × ℝ} (hst : st ∈ tpDomain segS segT) :
    polarDoubleSurfacePushBottom segS segT hms f (polarMap segS segT hms st) =
      polarDoubleSurfacePullback segS segT hms f st := by
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [polarDoublePushBasisBottom_comp_polarMap segS segT hms hmt hsegS hsegT hnT hreg l hst]

theorem polarDoubleSurfacePushTop_comp_topPolarMap {ms mt E : ℕ} (segS : Fin ms → NurbsSegment)
    (segT : Fin mt → NurbsSegment) (hms : 0 < ms) (hmt : 0 < mt)
    (hsegS : ∀ i, (segS i).IsC1) (hsegT : ∀ j, (segT j).IsC1) (hnT : 4 ≤ mdbDim segT)
    (hreg : IsRegularTopPolarMap segS segT hms)
    (f : Fin (polarDoubleDim (etaTotal segS) (mdbDim segT)) → EuclideanSpace ℝ (Fin E))
    {st : ℝ × ℝ} (hst : st ∈ tpDomain segS segT) :
    polarDoubleSurfacePushTop segS segT hms f (topPolarMap segS segT hms st) =
      polarDoubleSurfacePullback segS segT hms f st := by
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [polarDoublePushBasisTop_comp_topPolarMap segS segT hms hmt hsegS hsegT hnT hreg l hst]

/-- Double-pole Corollary (`conics_3d.tex:350-352`): the double-pole basis functions `{N_l}` are
$C^1$, nonnegative, locally supported, form a partition of unity, and are linearly independent on
`tpDomain`; under `IsRegularPolarMap` and `IsRegularTopPolarMap`, both pushforward bases and
surfaces are $C^1$ on `polarImage` and `topPolarImage`, and non-collinear bottom (`f 0, f 1, f 2`)
and top (`f (d-3), f (d-2), f (d-1)`) control triangles yield well-defined 2D tangent planes at
both poles. -/
theorem col_polarDouble_properties_pullback {ms mt E : ℕ} (segS : Fin ms → NurbsSegment)
    (segT : Fin mt → NurbsSegment) (hms : 0 < ms) (hmt : 0 < mt)
    (hsegS : ∀ i, (segS i).IsC1) (hsegT : ∀ j, (segT j).IsC1)
    (hnS : 3 ≤ etaTotal segS) (hnT : 4 ≤ mdbDim segT)
    (hregB : IsRegularPolarMap segS segT hms) (hregT : IsRegularTopPolarMap segS segT hms)
    (f : Fin (polarDoubleDim (etaTotal segS) (mdbDim segT)) → EuclideanSpace ℝ (Fin E)) :
    let d := polarDoubleDim (etaTotal segS) (mdbDim segT)
    let Ω := tpDomain segS segT
    let Ωbot := polarImage segS segT hms
    let Ωtop := topPolarImage segS segT hms
    let i₀ : Fin d := ⟨0, by dsimp [d]; rw [polarDoubleDim_def]; omega⟩
    let i₁ : Fin d := ⟨1, by dsimp [d]; rw [polarDoubleDim_def]; omega⟩
    let i₂ : Fin d := ⟨2, by dsimp [d]; rw [polarDoubleDim_def]; omega⟩
    let j₀ : Fin d := ⟨d - 3, by dsimp [d]; rw [polarDoubleDim_def]; omega⟩
    let j₁ : Fin d := ⟨d - 2, by dsimp [d]; rw [polarDoubleDim_def]; omega⟩
    let j₂ : Fin d := ⟨d - 1, by dsimp [d]; rw [polarDoubleDim_def]; omega⟩
    let Sbot := polarDoubleSurfacePushBottom segS segT hms f
    let Stop := polarDoubleSurfacePushTop segS segT hms f
    (∀ l : Fin d, ContDiffOn ℝ 1 (polarDoubleBasis segS segT hms l) Ω) ∧
      (∀ l : Fin d, ∀ st ∈ Ω, 0 ≤ polarDoubleBasis segS segT hms l st) ∧
      (∀ st ∈ Ω, ∑ l : Fin d, polarDoubleBasis segS segT hms l st = 1) ∧
      (∀ l : Fin d, Function.support (polarDoubleBasis segS segT hms l) ⊆
        ⋃ p ∈ Finset.univ.filter (fun p : Fin (etaTotal segS) × Fin (mdbDim segT) ↦
            polarDoubleE (etaTotal segS) (mdbDim segT) l
              (tpPairToFin (etaTotal segS) (mdbDim segT) p) ≠ 0),
          Function.support (tpBasis segS segT hms p)) ∧
      LinearIndependent ℝ (fun l : Fin d ↦ Set.domRestrict Ω (polarDoubleBasis segS segT hms l)) ∧
      (∀ l : Fin d, ContDiffOn ℝ 1 (polarDoublePushBasisBottom segS segT hms l) Ωbot) ∧
      (∀ l : Fin d, ContDiffOn ℝ 1 (polarDoublePushBasisTop segS segT hms l) Ωtop) ∧
      ContDiffOn ℝ 1 Sbot Ωbot ∧
      ContDiffOn ℝ 1 Stop Ωtop ∧
      (¬ Collinear ℝ ({f i₀, f i₁, f i₂} : Set (EuclideanSpace ℝ (Fin E))) →
        let L := fderivWithin ℝ Sbot Ωbot 0
        Function.Injective L ∧
          LinearMap.range L.toLinearMap =
            (affineSpan ℝ ({f i₀, f i₁, f i₂} : Set (EuclideanSpace ℝ (Fin E)))).direction ∧
          Module.finrank ℝ (LinearMap.range L.toLinearMap) = 2 ∧
          (Sbot 0 ∈ affineSpan ℝ ({f i₀, f i₁, f i₂} : Set (EuclideanSpace ℝ (Fin E)))) ∧
          AffineSubspace.mk' (Sbot 0) (LinearMap.range L.toLinearMap) =
            affineSpan ℝ ({f i₀, f i₁, f i₂} : Set (EuclideanSpace ℝ (Fin E)))) ∧
      (¬ Collinear ℝ ({f j₀, f j₁, f j₂} : Set (EuclideanSpace ℝ (Fin E))) →
        let L := fderivWithin ℝ Stop Ωtop 0
        Function.Injective L ∧
          LinearMap.range L.toLinearMap =
            (affineSpan ℝ ({f j₀, f j₁, f j₂} : Set (EuclideanSpace ℝ (Fin E)))).direction ∧
          Module.finrank ℝ (LinearMap.range L.toLinearMap) = 2 ∧
          (Stop 0 ∈ affineSpan ℝ ({f j₀, f j₁, f j₂} : Set (EuclideanSpace ℝ (Fin E)))) ∧
          AffineSubspace.mk' (Stop 0) (LinearMap.range L.toLinearMap) =
            affineSpan ℝ ({f j₀, f j₁, f j₂} : Set (EuclideanSpace ℝ (Fin E)))) := by
  intro d Ω Ωbot Ωtop i₀ i₁ i₂ j₀ j₁ j₂ Sbot Stop
  have hprop := polarDoubleBasis_properties segS segT hms hmt hsegS hsegT hnS hnT
  have hcdBot : ∀ l : Fin d, ContDiffOn ℝ 1 (polarDoublePushBasisBottom segS segT hms l) Ωbot :=
    fun l ↦ contDiffOn_polarPushforward_of_isPolarC1Bottom segS segT hms hmt hsegS hsegT hregB _
      (isPolarC1Bottom_polarDoubleBasis segS segT hms hmt hsegS hsegT hnT l)
  have hcdTop : ∀ l : Fin d, ContDiffOn ℝ 1 (polarDoublePushBasisTop segS segT hms l) Ωtop :=
    fun l ↦ contDiffOn_topPolarPushforward_of_isPolarC1Top segS segT hms hmt hsegS hsegT hregT _
      (isPolarC1Top_polarDoubleBasis segS segT hms hmt hsegS hsegT hnT l)
  have hSbot_cd : ContDiffOn ℝ 1 Sbot Ωbot :=
    ContDiffOn.sum fun l _ ↦ (hcdBot l).smul contDiffOn_const
  have hStop_cd : ContDiffOn ℝ 1 Stop Ωtop :=
    ContDiffOn.sum fun l _ ↦ (hcdTop l).smul contDiffOn_const
  refine ⟨hprop.1, hprop.2.1, hprop.2.2.1, hprop.2.2.2.1, hprop.2.2.2.2, hcdBot, hcdTop,
    hSbot_cd, hStop_cd, ?_, ?_⟩
  · intro hnc
    have hmT : 2 ≤ mdbDim segT := by omega
    let ρ₂ := polarRadius (mdbDim segT) ⟨1, hmT⟩
    have hρ₂ := polarRadius_one_pos hmT
    have hderiv := hasFDerivWithinAt_vec_sum (pts := f) fun l ↦
      (polarDoublePushBasisBottom_hasFDerivWithinAt_zero segS segT hms hmt hsegS hsegT hnT
        hregB l).2
    have hd3 : 3 ≤ d := by dsimp [d]; rw [polarDoubleDim_def]; omega
    rw [poleTangentLinearMap_eq_sum_head_three hd3 ρ₂ f] at hderiv
    have hUd := uniqueDiffOn_polarImage hregB hmt hsegS hsegT 0
      (zero_mem_polarImage segS segT hms hmt hsegS hsegT)
    have hfd_eq : fderivWithin ℝ Sbot Ωbot 0 = poleTangentLinearMap ρ₂ (f i₀) (f i₁) (f i₂) :=
      hderiv.fderivWithin hUd
    have hS0 : Sbot 0 = (1 / 3 : ℝ) • (f i₀ + f i₁ + f i₂) := by
      dsimp [Sbot, polarDoubleSurfacePushBottom]
      simp_rw [polarDoublePushBasisBottom_zero_eval segS segT hms hmt hsegS hsegT hnT hregB]
      rw [sum_head_three_smul hd3 f]
    rw [hfd_eq, hS0]
    exact poleTangentLinearMap_properties hρ₂ hnc
  · intro hnc
    have hmT : 2 ≤ mdbDim segT := by omega
    let ρ₂ := polarRadius (mdbDim segT) ⟨1, hmT⟩
    have hρ₂ := polarRadius_one_pos hmT
    let n0 := 3 + etaTotal segS * (mdbDim segT - 4)
    have hd_eq : d = n0 + 3 := by dsimp [d, n0]; rw [polarDoubleDim_def]; omega
    have hderiv : HasFDerivWithinAt (fun uv ↦ ∑ l, polarDoublePushBasisTop segS segT hms l uv • f l)
        (∑ l : Fin d,
          (if n0 ≤ l.1 then
             let m : Fin 3 := ⟨2 - (l.1 - n0), by omega⟩
             innerSL ℝ !₂[triGradU ρ₂ m, triGradV ρ₂ m]
           else (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)).smulRight (f l))
        (topPolarImage segS segT hms) 0 :=
      hasFDerivWithinAt_vec_sum (pts := f) fun l ↦
        (polarDoublePushBasisTop_hasFDerivWithinAt_zero segS segT hms hmt hsegS hsegT hnT hregT l).2
    rw [poleTangentLinearMap_eq_sum_tail_three hd_eq ρ₂ f] at hderiv
    have hUd := uniqueDiffOn_topPolarImage hregT hmt hsegS hsegT 0
      (zero_mem_topPolarImage segS segT hms hmt hsegS hsegT)
    have hfd_eq : fderivWithin ℝ Stop Ωtop 0 =
        poleTangentLinearMap ρ₂ (f j₂) (f j₁) (f j₀) := hderiv.fderivWithin hUd
    have hS0 : Stop 0 = (1 / 3 : ℝ) • (f j₂ + f j₁ + f j₀) := by
      dsimp [Stop, polarDoubleSurfacePushTop]
      simp_rw [polarDoublePushBasisTop_zero_eval segS segT hms hmt hsegS hsegT hnT hregT]
      change (∑ l : Fin d, (if n0 ≤ l.1 then (1 / 3 : ℝ) else 0) • f l) = _
      rw [sum_tail_three_smul hd_eq f]
    have hset : ({f j₂, f j₁, f j₀} : Set (EuclideanSpace ℝ (Fin E))) = {f j₀, f j₁, f j₂} := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    have hnc' : ¬ Collinear ℝ ({f j₂, f j₁, f j₀} : Set (EuclideanSpace ℝ (Fin E))) := by
      rwa [hset]
    rw [hfd_eq, hS0]
    simpa only [hset] using poleTangentLinearMap_properties hρ₂ hnc'

end Papers.arxiv_2012_03229
