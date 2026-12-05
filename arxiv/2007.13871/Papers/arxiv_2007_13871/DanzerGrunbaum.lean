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

public import PaperLib.Combinatorics.Polytope.CubeCover.AffineHyperplane
public import Papers.arxiv_2007_13871.Defs

import PaperLib.Combinatorics.Polytope.UniqueSinkOrientation.Basic
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The Danzer–Grünbaum Non-Obtuse Cardinality Bound ($|A| \le 2^d$) and Hypercube Sharpness

This module formalizes Erdős's non-obtuse cardinality conjecture (resolved by Danzer and Grünbaum,
1962) and its sharpness on the unit hypercube $\{0, 1\}^d \subset \mathbf{R}^d$, as stated in
Section 1 of Lim and McCann (`arXiv:2007.13871v4`, `main.tex:473–487`), proved under standard Lean
axioms:

* **Inner-product characterization**: `angleBound A ≤ π / 2` holds if and only if every triple
  `x, y, z ∈ A` satisfies `0 ≤ ⟪x - y, z - y⟫` (`angleBound_le_pi_div_two_iff_inner_nonneg`).
* **Danzer–Grünbaum bound (`|A| ≤ 2^d`)**: every subset `A ⊆ ℝ^d` satisfying `angleBound A ≤ π / 2`
  is finite and has cardinality at most `2 ^ d`
  (`finset_card_le_two_pow_of_angleBound_le_pi_div_two`,
  `card_le_two_pow_of_angleBound_le_pi_div_two`, `encard_le_two_pow_of_angleBound_le_pi_div_two`).
* **Hypercube sharpness**: the canonical vertex set `BooleanCube.hypercubeVertices (Fin d)` of
  `{0, 1}^d ⊆ ℝ^d` has cardinality `2 ^ d`, satisfies
  `angleBound (BooleanCube.hypercubeVertices (Fin d)) ≤ π / 2` in every dimension `d`, and attains
  `angleBound (BooleanCube.hypercubeVertices (Fin d)) = π / 2` for every `d ≥ 2`.
-/

namespace Papers.arxiv_2007_13871

open MeasureTheory
open PaperLib
open scoped RealInnerProductSpace

public section

/-- A subset `A ⊆ ℝ^d` satisfies the non-obtuse angle bound `angleBound A ≤ π / 2` if and only if
`0 ≤ ⟪x - y, z - y⟫` for all `x, y, z ∈ A`. -/
theorem angleBound_le_pi_div_two_iff_inner_nonneg {d : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))} :
    angleBound A ≤ Real.pi / 2 ↔ ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, 0 ≤ ⟪x - y, z - y⟫ := by
  have hpi2 : Real.pi / 2 ∈ Set.Icc (0 : ℝ) Real.pi :=
    ⟨by positivity, by linarith [Real.pi_pos]⟩
  rw [angleBound_le_iff_cos hpi2, Real.cos_pi_div_two]
  refine ⟨fun h x hx y hy z hz ↦ ?_, fun h x hx y hy z hz hxy hzy ↦ ?_⟩
  · by_cases hxy : x = y
    · simp [hxy]
    · by_cases hzy : z = y
      · simp [hzy]
      · have hnorm := h x hx y hy z hz hxy hzy
        rw [inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial] at hnorm
        have hp1 : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
        have hp2 : 0 < ‖z - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzy)
        have hmul : 0 ≤ (‖x - y‖ * ‖z - y‖) * (‖x - y‖⁻¹ * (‖z - y‖⁻¹ * ⟪x - y, z - y⟫)) :=
          mul_nonneg (mul_pos hp1 hp2).le hnorm
        have hcancel : (‖x - y‖ * ‖z - y‖) * (‖x - y‖⁻¹ * (‖z - y‖⁻¹ * ⟪x - y, z - y⟫)) =
            ⟪x - y, z - y⟫ := by field_simp [hp1.ne', hp2.ne']
        rwa [hcancel] at hmul
  · rw [inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]
    exact mul_nonneg (inv_nonneg.mpr (norm_nonneg _))
      (mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (h x hx y hy z hz))

private lemma inner_slab_of_nonneg_inner {k : ℕ} {S : Set (EuclideanSpace ℝ (Fin k))}
    (hS : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, 0 ≤ ⟪x - y, z - y⟫)
    {x y w : EuclideanSpace ℝ (Fin k)} (hx : x ∈ S) (hy : y ∈ S) (hw : w ∈ S) :
    ⟪x, y - x⟫ ≤ ⟪w, y - x⟫ ∧ ⟪w, y - x⟫ ≤ ⟪y, y - x⟫ := by
  have h1 : 0 ≤ ⟪w - x, y - x⟫ := hS w hw x hx y hy
  have h2 : 0 ≤ ⟪w - y, x - y⟫ := hS w hw y hy x hx
  rw [inner_sub_left] at h1
  have h2' : ⟪w - y, x - y⟫ = ⟪y, y - x⟫ - ⟪w, y - x⟫ := by
    rw [← neg_sub y x, inner_neg_right, inner_sub_left]; ring
  constructor <;> linarith

private lemma convex_slab {k : ℕ} (x y : EuclideanSpace ℝ (Fin k)) :
    Convex ℝ {z : EuclideanSpace ℝ (Fin k) |
      ⟪x, y - x⟫ ≤ ⟪z, y - x⟫ ∧ ⟪z, y - x⟫ ≤ ⟪y, y - x⟫} := by
  intro a ha b hb t s ht hs hts
  simp only [Set.mem_ofPred_eq, inner_add_left, real_inner_smul_left] at ha hb ⊢
  refine ⟨?_, ?_⟩
  · calc ⟪x, y - x⟫ = (t + s) * ⟪x, y - x⟫ := by rw [hts, one_mul]
      _ = t * ⟪x, y - x⟫ + s * ⟪x, y - x⟫ := add_mul _ _ _
      _ ≤ t * ⟪a, y - x⟫ + s * ⟪b, y - x⟫ :=
          add_le_add (mul_le_mul_of_nonneg_left ha.1 ht) (mul_le_mul_of_nonneg_left hb.1 hs)
  · calc t * ⟪a, y - x⟫ + s * ⟪b, y - x⟫
          ≤ t * ⟪y, y - x⟫ + s * ⟪y, y - x⟫ :=
            add_le_add (mul_le_mul_of_nonneg_left ha.2 ht) (mul_le_mul_of_nonneg_left hb.2 hs)
      _ = (t + s) * ⟪y, y - x⟫ := (add_mul _ _ _).symm
      _ = ⟪y, y - x⟫ := by rw [hts, one_mul]

private lemma homothety_half_apply {k : ℕ} (x z : EuclideanSpace ℝ (Fin k)) :
    AffineMap.homothety x (1 / 2 : ℝ) z = (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • z := by
  simp only [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add]; module

private lemma card_le_two_pow_of_affineSpan_eq_top {k : ℕ} {S : Finset (EuclideanSpace ℝ (Fin k))}
    (hS : ∀ x ∈ (S : Set (EuclideanSpace ℝ (Fin k))), ∀ y ∈ (S : Set (EuclideanSpace ℝ (Fin k))),
      ∀ z ∈ (S : Set (EuclideanSpace ℝ (Fin k))), 0 ≤ ⟪x - y, z - y⟫)
    (hspan : affineSpan ℝ (S : Set (EuclideanSpace ℝ (Fin k))) = ⊤) : S.card ≤ 2 ^ k := by
  set K : Set (EuclideanSpace ℝ (Fin k)) := convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin k)))
  have hK_conv : Convex ℝ K := convex_convexHull ℝ _
  have hK_comp : IsCompact K := S.finite_toSet.isCompact_convexHull ℝ
  have hK_span : affineSpan ℝ K = ⊤ :=
    top_unique (hspan.symm.le.trans (affineSpan_mono ℝ (subset_convexHull ℝ _)))
  have hK_int : (interior K).Nonempty :=
    hK_conv.interior_nonempty_iff_affineSpan_eq_top.mpr hK_span
  have hK_pos : 0 < volume K :=
    (isOpen_interior.measure_pos volume hK_int).trans_le (measure_mono interior_subset)
  have hK_lt_top : volume K < ⊤ := hK_comp.measure_lt_top
  let f : EuclideanSpace ℝ (Fin k) → Set (EuclideanSpace ℝ (Fin k)) :=
    fun x ↦ AffineMap.homothety x (1 / 2 : ℝ) '' K
  have hf_sub : ∀ x ∈ S, f x ⊆ K := by
    rintro x hx _ ⟨z, hz, rfl⟩
    rw [homothety_half_apply]
    exact hK_conv (subset_convexHull ℝ _ (Finset.mem_coe.mpr hx)) hz
      (by norm_num) (by norm_num) (by norm_num)
  have hf_meas : ∀ x ∈ S, NullMeasurableSet (f x) volume := fun x _ ↦ by
    have hcont : Continuous (AffineMap.homothety x (1 / 2 : ℝ)) := by
      change Continuous (fun z ↦ (1 / 2 : ℝ) • (z - x) + x); fun_prop
    exact (hK_comp.image hcont).isClosed.measurableSet.nullMeasurableSet
  have hf_vol : ∀ x, volume (f x) = ENNReal.ofReal ((1 / 2 : ℝ) ^ k) * volume K := fun x ↦ by
    rw [Measure.addHaar_image_homothety volume x (1 / 2 : ℝ) K, finrank_euclideanSpace_fin,
      abs_of_nonneg (by positivity)]
  have hf_disj : Set.Pairwise (S : Set (EuclideanSpace ℝ (Fin k)))
      (Function.onFun (AEDisjoint volume) f) := by
    intro x hx y hy hxy
    have hK_slab : K ⊆ {z | ⟪x, y - x⟫ ≤ ⟪z, y - x⟫ ∧ ⟪z, y - x⟫ ≤ ⟪y, y - x⟫} :=
      convexHull_min (fun w hw ↦ inner_slab_of_nonneg_inner hS hx hy hw) (convex_slab x y)
    let m : EuclideanSpace ℝ (Fin k) := (1 / 2 : ℝ) • (x + y)
    let H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin k)) :=
      AffineSubspace.mk' m (LinearMap.ker (innerSL ℝ (y - x)).toLinearMap)
    have hH_ne_top : H ≠ ⊤ := fun htop ↦ by
      have hyH : y ∈ H := htop ▸ trivial
      rw [AffineSubspace.mem_mk', LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
        innerSL_apply_apply] at hyH
      have hym : y -ᵥ m = (1 / 2 : ℝ) • (y - x) := by simp only [vsub_eq_sub, m]; module
      rw [hym, inner_smul_right] at hyH
      linarith [real_inner_self_pos.mpr (sub_ne_zero.mpr hxy.symm)]
    refine measure_mono_null ?_ (Measure.addHaar_affineSubspace volume H hH_ne_top)
    rintro p ⟨⟨z₁, hz₁, rfl⟩, ⟨z₂, hz₂, hp⟩⟩
    have hle : ⟪AffineMap.homothety x (1 / 2 : ℝ) z₁, y - x⟫ ≤
        (1 / 2 : ℝ) * (⟪x, y - x⟫ + ⟪y, y - x⟫) := by
      have hz₁_le := (hK_slab hz₁).2
      rw [homothety_half_apply, inner_add_left, real_inner_smul_left, real_inner_smul_left]
      linarith
    have hge : (1 / 2 : ℝ) * (⟪x, y - x⟫ + ⟪y, y - x⟫) ≤
        ⟪AffineMap.homothety x (1 / 2 : ℝ) z₁, y - x⟫ := by
      have hz₂_ge := (hK_slab hz₂).1
      rw [← hp, homothety_half_apply, inner_add_left, real_inner_smul_left, real_inner_smul_left]
      linarith
    change AffineMap.homothety x (1 / 2 : ℝ) z₁ ∈ H
    rw [AffineSubspace.mem_mk', LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
      innerSL_apply_apply, vsub_eq_sub, real_inner_comm, inner_sub_left, le_antisymm hle hge]
    simp only [m, real_inner_smul_left, inner_add_left]; ring
  have hsum_le : (S.card : ENNReal) * ENNReal.ofReal ((1 / 2 : ℝ) ^ k) * volume K ≤ volume K := by
    calc (S.card : ENNReal) * ENNReal.ofReal ((1 / 2 : ℝ) ^ k) * volume K
        = ∑ _x ∈ S, (ENNReal.ofReal ((1 / 2 : ℝ) ^ k) * volume K) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ = ∑ x ∈ S, volume (f x) := Finset.sum_congr rfl fun x _ ↦ (hf_vol x).symm
      _ = volume (⋃ x ∈ S, f x) := (measure_biUnion_finset₀ hf_disj hf_meas).symm
      _ ≤ volume K := measure_mono (Set.iUnion₂_subset hf_sub)
  have hmul_le : (S.card : ENNReal) * ENNReal.ofReal ((1 / 2 : ℝ) ^ k) ≤ 1 := by
    have h1 : volume K * ((S.card : ENNReal) * ENNReal.ofReal ((1 / 2 : ℝ) ^ k)) ≤
        volume K * 1 := by rwa [mul_comm, mul_one]
    exact (ENNReal.mul_le_mul_iff_right hK_pos.ne' hK_lt_top.ne).mp h1
  have hreal_le : (S.card : ℝ) * (1 / 2 : ℝ) ^ k ≤ 1 := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_one] at hmul_le
    exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp hmul_le
  have hcast : (S.card : ℝ) ≤ (2 : ℝ) ^ k := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    rw [one_div, inv_pow] at hreal_le
    calc (S.card : ℝ) = (S.card : ℝ) * ((2 : ℝ) ^ k)⁻¹ * (2 : ℝ) ^ k := by
          rw [mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one]
      _ ≤ 1 * (2 : ℝ) ^ k := mul_le_mul_of_nonneg_right hreal_le hpos.le
      _ = (2 : ℝ) ^ k := one_mul _
  exact_mod_cast hcast

/-- **Danzer–Grünbaum Theorem (1962)** for finite point sets: if `S : Finset ℝ^d` satisfies
`angleBound S ≤ π / 2`, then `S.card ≤ 2 ^ d`. -/
theorem finset_card_le_two_pow_of_angleBound_le_pi_div_two {d : ℕ}
    {S : Finset (EuclideanSpace ℝ (Fin d))}
    (hS : angleBound (S : Set (EuclideanSpace ℝ (Fin d))) ≤ Real.pi / 2) :
    S.card ≤ 2 ^ d := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · simp
  have hinner := angleBound_le_pi_div_two_iff_inner_nonneg.mp hS
  let A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)) :=
    affineSpan ℝ (S : Set (EuclideanSpace ℝ (Fin d)))
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := A.direction
  let k : ℕ := Module.finrank ℝ V
  let e : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k) := (stdOrthonormalBasis ℝ V).repr
  let L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin k) :=
    e.toLinearMap.comp V.orthogonalProjectionOnto.toLinearMap
  let Ψ : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] EuclideanSpace ℝ (Fin k) :=
    AffineMap.mk' (fun x ↦ L (x - p₀)) L p₀ (fun x ↦ by simp [vsub_eq_sub, vadd_eq_add])
  have hΨ_sub : ∀ {x y : EuclideanSpace ℝ (Fin d)} (hxy : x - y ∈ V),
      Ψ x - Ψ y = e ⟨x - y, hxy⟩ := fun {x y} hxy ↦ by
    change L (x - p₀) - L (y - p₀) = e ⟨x - y, hxy⟩
    rw [← map_sub, sub_sub_sub_cancel_right]
    change e (V.orthogonalProjectionOnto (x - y)) = e ⟨x - y, hxy⟩
    rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨x - y, hxy⟩]
  have hΨ_inner : ∀ {x y z : EuclideanSpace ℝ (Fin d)}, x ∈ S → y ∈ S → z ∈ S →
      ⟪Ψ x - Ψ y, Ψ z - Ψ y⟫ = ⟪x - y, z - y⟫ := fun {x y z} hx hy hz ↦ by
    have hxy : x - y ∈ V :=
      AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ hx) (subset_affineSpan ℝ _ hy)
    have hzy : z - y ∈ V :=
      AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ hz) (subset_affineSpan ℝ _ hy)
    rw [hΨ_sub hxy, hΨ_sub hzy, e.inner_map_map]; rfl
  have hΨ_inj : Set.InjOn Ψ (S : Set (EuclideanSpace ℝ (Fin d))) := fun x hx y hy hxy ↦ by
    have h0 : ⟪x - y, x - y⟫ = 0 := by rw [← hΨ_inner hx hy hx, hxy, sub_self, inner_zero_left]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)
  let S' : Finset (EuclideanSpace ℝ (Fin k)) := S.image Ψ
  have hS'_inner : ∀ a ∈ (S' : Set (EuclideanSpace ℝ (Fin k))),
      ∀ b ∈ (S' : Set (EuclideanSpace ℝ (Fin k))), ∀ c ∈ (S' : Set (EuclideanSpace ℝ (Fin k))),
      0 ≤ ⟪a - b, c - b⟫ := by
    intro a ha b hb c hc
    rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨y, hy, rfl⟩
    rcases Finset.mem_image.mp hc with ⟨z, hz, rfl⟩
    rw [hΨ_inner hx hy hz]
    exact hinner x hx y hy z hz
  have hS'_span : affineSpan ℝ (S' : Set (EuclideanSpace ℝ (Fin k))) = ⊤ := by
    have himg : (S' : Set (EuclideanSpace ℝ (Fin k))) = Ψ '' (S : Set _) := by simp [S']
    rw [himg, ← AffineSubspace.map_span]
    refine eq_top_iff.mpr fun z _ ↦ ?_
    let v : V := e.symm z
    refine ⟨(v : EuclideanSpace ℝ (Fin d)) +ᵥ p₀,
      AffineSubspace.vadd_mem_of_mem_direction v.2 (subset_affineSpan ℝ _ hp₀), ?_⟩
    change L ((v : EuclideanSpace ℝ (Fin d)) + p₀ - p₀) = z
    rw [add_sub_cancel_right]
    change e (V.orthogonalProjectionOnto (v : EuclideanSpace ℝ (Fin d))) = z
    rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self v,
      LinearIsometryEquiv.apply_symm_apply]
  have hk_le : k ≤ d := by simpa only [k, finrank_euclideanSpace_fin] using Submodule.finrank_le V
  calc S.card = S'.card := (Finset.card_image_of_injOn hΨ_inj).symm
    _ ≤ 2 ^ k := card_le_two_pow_of_affineSpan_eq_top hS'_inner hS'_span
    _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hk_le

/-- **Erdős's Conjecture / Danzer–Grünbaum Theorem (1962)** (`main.tex:477–480`): if
`A ⊆ ℝ^d` satisfies `angleBound A ≤ π / 2`, then `A` is finite and `A.ncard ≤ 2 ^ d`. -/
theorem card_le_two_pow_of_angleBound_le_pi_div_two {d : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : angleBound A ≤ Real.pi / 2) : A.Finite ∧ A.ncard ≤ 2 ^ d := by
  have hfin : A.Finite := by
    by_contra hinf
    obtain ⟨S, hSA, hScard⟩ := Set.Infinite.exists_subset_card_eq hinf (2 ^ d + 1)
    have hle := finset_card_le_two_pow_of_angleBound_le_pi_div_two
      ((angleBound_mono hSA).trans hA)
    omega
  refine ⟨hfin, ?_⟩
  rw [Set.ncard_eq_toFinset_card A hfin]
  exact finset_card_le_two_pow_of_angleBound_le_pi_div_two (by simpa using hA)

/-- Extended-cardinality formulation of the Danzer–Grünbaum bound (`|A| ≤ 2^d` in `{0, 1, …, ∞}`,
`main.tex:473–480`): if `angleBound A ≤ π / 2`, then `A.encard ≤ 2 ^ d`. -/
theorem encard_le_two_pow_of_angleBound_le_pi_div_two {d : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : angleBound A ≤ Real.pi / 2) : A.encard ≤ (2 : ℕ∞) ^ d := by
  obtain ⟨hfin, hncard⟩ := card_le_two_pow_of_angleBound_le_pi_div_two hA
  rw [← hfin.cast_ncard_eq]
  exact_mod_cast hncard

/-! ### Sharpness on the Unit Hypercube $\{0, 1\}^d \subset \mathbf{R}^d$ -/

/-- `BooleanCube.hypercubeVertices (Fin d)` is finite and has cardinality `2 ^ d`. -/
theorem finite_and_ncard_hypercubeVertices (d : ℕ) :
    (BooleanCube.hypercubeVertices (Fin d)).Finite ∧
      (BooleanCube.hypercubeVertices (Fin d)).ncard = 2 ^ d := by
  have hfin : (BooleanCube.hypercubeVertices (Fin d)).Finite :=
    Set.finite_coe_iff.mp (Finite.of_equiv _ (BooleanCube.euclidVertexEquiv d))
  refine ⟨hfin, ?_⟩
  rw [← Nat.card_coe_set_eq, Nat.card_congr (BooleanCube.euclidVertexEquiv d).symm]
  simp [Nat.card_eq_fintype_card]

/-- Every dimension's hypercube vertex set satisfies
`angleBound (BooleanCube.hypercubeVertices (Fin d)) ≤ π / 2`. -/
theorem angleBound_hypercubeVertices_le_pi_div_two (d : ℕ) :
    angleBound (BooleanCube.hypercubeVertices (Fin d)) ≤ Real.pi / 2 := by
  rw [angleBound_le_pi_div_two_iff_inner_nonneg]
  intro x hx y hy z hz
  simp only [BooleanCube.hypercubeVertices_def, Set.mem_ofPred_eq] at hx hy hz
  rw [PiLp.inner_apply]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  change 0 ≤ (z i - y i) * (x i - y i)
  rcases hx i with hx0 | hx1 <;> rcases hy i with hy0 | hy1 <;> rcases hz i with hz0 | hz1 <;>
    nlinarith

/-- For every `d ≥ 2`, the unit hypercube `BooleanCube.hypercubeVertices (Fin d)` attains
`angleBound (BooleanCube.hypercubeVertices (Fin d)) = π / 2` with cardinality `2 ^ d`,
witnessing sharpness of the Danzer–Grünbaum bound (`main.tex:482–483`). -/
theorem angleBound_hypercubeVertices_eq_pi_div_two {d : ℕ} (hd : 2 ≤ d) :
    angleBound (BooleanCube.hypercubeVertices (Fin d)) = Real.pi / 2 ∧
      (BooleanCube.hypercubeVertices (Fin d)).ncard = 2 ^ d := by
  refine ⟨le_antisymm (angleBound_hypercubeVertices_le_pi_div_two d) ?_,
    (finite_and_ncard_hypercubeVertices d).2⟩
  let i₀ : Fin d := ⟨0, by omega⟩
  let i₁ : Fin d := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := by simp [i₀, i₁]
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₀ 1
  let e₁ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₁ 1
  have h0_mem : (0 : EuclideanSpace ℝ (Fin d)) ∈ BooleanCube.hypercubeVertices (Fin d) :=
    BooleanCube.zero_mem_hypercubeVertices
  have he₀_mem : e₀ ∈ BooleanCube.hypercubeVertices (Fin d) := by
    rw [BooleanCube.hypercubeVertices_def]
    intro j
    by_cases hj : j = i₀ <;> simp [e₀, hj]
  have he₁_mem : e₁ ∈ BooleanCube.hypercubeVertices (Fin d) := by
    rw [BooleanCube.hypercubeVertices_def]
    intro j
    by_cases hj : j = i₁ <;> simp [e₁, hj]
  have he₀_ne : e₀ ≠ 0 := fun h ↦ by
    have := congr_arg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i₀) h; simp [e₀] at this
  have he₁_ne : e₁ ≠ 0 := fun h ↦ by
    have := congr_arg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i₁) h; simp [e₁] at this
  have horth : ⟪e₀ - 0, e₁ - 0⟫ = 0 := by
    simp [e₀, e₁, EuclideanSpace.inner_single_left, hi₀₁]
  have hang : InnerProductGeometry.angle (e₀ - 0) (e₁ - 0) = Real.pi / 2 :=
    (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two _ _).mp horth
  exact hang ▸ angle_le_angleBound he₀_mem h0_mem he₁_mem he₀_ne he₁_ne

end

end Papers.arxiv_2007_13871
