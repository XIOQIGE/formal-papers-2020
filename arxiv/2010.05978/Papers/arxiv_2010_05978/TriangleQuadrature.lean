module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex H. Barnett, "Efficient high-order
   accurate Fresnel diffraction via areal quadrature and the nonuniform FFT", arXiv:2010.05978
   (v2), https://arxiv.org/abs/2010.05978. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2010_05978.DilationQuadrature
public import Papers.arxiv_2010_05978.FresnelKernel

import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Planar Triangle Simplex Measure and Dilation Areal Quadrature

This module formalizes the planar triangle area formula and product Gauss–Legendre dilation
quadrature from Section 3.3 of `arXiv:2010.05978v2`:

1. **Planar triangle simplex**: open simplex `triangleSet v₀ v₁ v₂`, Borel measurability
   `measurableSet_triangleSet`, exact Lebesgue measure `volume_triangleSet` and real area
   `volume_real_triangleSet`, finite measure `measure_triangleSet_ne_top`, and ball enclosure
   lemmas `triangleSet_sub_ball` and `triangleSet_sub_ball_of_le`.
2. **Product Gauss–Legendre triangle dilation quadrature**: nodes `triangleDilationNode` and
   weights `triangleDilationWeight` obtained by translating `v₀` to the origin and applying radial
   dilation quadrature (Eqs. `(11)`–`(12)`) along the opposite segment
   `(1 - β)(v₁ - v₀) + β(v₂ - v₀)`, exactness for constants `triangleDilationQuadR_const_one`
   and monomials `triangleDilationQuadR_monomial_exact`, and direct-sum evaluation
   `fresnelDirectSum_triangleDilation_eq`.

## Main declarations

- `Papers.arxiv_2010_05978.triangleSet`, `Papers.arxiv_2010_05978.measurableSet_triangleSet`,
  `Papers.arxiv_2010_05978.volume_triangleSet`,
  `Papers.arxiv_2010_05978.volume_real_triangleSet`,
  `Papers.arxiv_2010_05978.measure_triangleSet_ne_top`,
  `Papers.arxiv_2010_05978.triangleSet_sub_ball`,
  `Papers.arxiv_2010_05978.triangleSet_sub_ball_of_le`
- `Papers.arxiv_2010_05978.triangleDilationNode`,
  `Papers.arxiv_2010_05978.triangleDilationWeight`,
  `Papers.arxiv_2010_05978.triangleDilationNode_eq_add_dilationArealNode`,
  `Papers.arxiv_2010_05978.triangleDilationWeight_eq_dilationArealWeight`,
  `Papers.arxiv_2010_05978.triangleDilationQuadR`,
  `Papers.arxiv_2010_05978.triangleDilationQuad`,
  `Papers.arxiv_2010_05978.triangleDilationQuadR_const_one`,
  `Papers.arxiv_2010_05978.triangleDilationQuadR_monomial_exact`,
  `Papers.arxiv_2010_05978.triangleDilationFlatNode`,
  `Papers.arxiv_2010_05978.triangleDilationFlatWeight`,
  `Papers.arxiv_2010_05978.fresnelDirectSum_triangleDilation_eq`

## Source correspondence

In `paper_resub.tex` (`arXiv:2010.05978v2`, Section 3.3):
- Product Gauss–Legendre triangle dilation quadrature (translating one vertex to the origin and
  applying Eqs. `(11)`–`(12)` along the opposite side): `triangleSet`,
  `volume_real_triangleSet`, `triangleDilationNode`, `triangleDilationWeight`,
  `triangleDilationQuadR`, `triangleDilationQuad`, `triangleDilationQuadR_const_one`,
  `triangleDilationQuadR_monomial_exact`, `fresnelDirectSum_triangleDilation_eq`.
-/

public section

noncomputable section

open Complex MeasureTheory Set Filter Metric
open scoped Topology Real Polynomial

namespace Papers.arxiv_2010_05978

/-- Open planar triangle interior with vertices `v₀, v₁, v₂ : ℂ`, parametrized by strict
barycentric coordinates `v₀ + u • (v₁ - v₀) + v • (v₂ - v₀)` with `0 < u`, `0 < v`,
and `u + v < 1`. -/
def triangleSet (v₀ v₁ v₂ : ℂ) : Set ℂ :=
  {z : ℂ | ∃ u v : ℝ, 0 < u ∧ 0 < v ∧ u + v < 1 ∧
    z = v₀ + u • (v₁ - v₀) + v • (v₂ - v₀)}

theorem triangleSet_def (v₀ v₁ v₂ : ℂ) :
    triangleSet v₀ v₁ v₂ =
      {z : ℂ | ∃ u v : ℝ, 0 < u ∧ 0 < v ∧ u + v < 1 ∧
        z = v₀ + u • (v₁ - v₀) + v • (v₂ - v₀)} := by rfl

/-- Membership characterization for `triangleSet`. -/
@[simp, grind =]
theorem mem_triangleSet_iff (v₀ v₁ v₂ z : ℂ) :
    z ∈ triangleSet v₀ v₁ v₂ ↔
      ∃ u v : ℝ, 0 < u ∧ 0 < v ∧ u + v < 1 ∧
        z = v₀ + u • (v₁ - v₀) + v • (v₂ - v₀) := by rfl

private def stdSimplex2 : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1}

private def stdSimplex2Compact (n : ℕ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 1 / ((n : ℝ) + 1) ≤ p.1 ∧ 1 / ((n : ℝ) + 1) ≤ p.2 ∧
    p.1 + p.2 ≤ 1 - 1 / ((n : ℝ) + 1)}

private lemma isCompact_stdSimplex2Compact (n : ℕ) : IsCompact (stdSimplex2Compact n) := by
  have hsub : stdSimplex2Compact n ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
    intro ⟨u, v⟩ ⟨hu, hv, huv⟩
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hclosed : IsClosed (stdSimplex2Compact n) :=
    (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_le (continuous_fst.add continuous_snd) continuous_const))
  exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hclosed hsub

private lemma stdSimplex2_eq_iUnion : stdSimplex2 = ⋃ n : ℕ, stdSimplex2Compact n := by
  ext ⟨u, v⟩
  simp only [stdSimplex2, stdSimplex2Compact, mem_ofPred_eq, mem_iUnion]
  constructor
  · rintro ⟨hu, hv, huv⟩
    set m : ℝ := min (min u v) (1 - (u + v))
    have hm_pos : 0 < m := lt_min (lt_min hu hv) (by linarith)
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / m)
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hinv : 1 / ((n : ℝ) + 1) ≤ m := by
      rw [div_le_iff₀ hn_pos]
      have h1 : 1 < m * (n : ℝ) := (div_lt_iff₀' hm_pos).mp hn
      nlinarith
    refine ⟨n, ?_, ?_, ?_⟩
    · exact hinv.trans ((min_le_left _ _).trans (min_le_left _ _))
    · exact hinv.trans ((min_le_left _ _).trans (min_le_right _ _))
    · have h3 : 1 / ((n : ℝ) + 1) ≤ 1 - (u + v) := hinv.trans (min_le_right _ _)
      linarith
  · rintro ⟨n, hu, hv, huv⟩
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    exact ⟨by linarith, by linarith, by linarith⟩

/-- Every planar triangle interior `triangleSet v₀ v₁ v₂` is Borel measurable in `ℂ`. -/
theorem measurableSet_triangleSet (v₀ v₁ v₂ : ℂ) :
    MeasurableSet (triangleSet v₀ v₁ v₂) := by
  let f : ℝ × ℝ → ℂ := fun p ↦ v₀ + p.1 • (v₁ - v₀) + p.2 • (v₂ - v₀)
  have hf_cont : Continuous f := by
    dsimp [f]
    exact (continuous_const.add (continuous_fst.smul continuous_const)).add
      (continuous_snd.smul continuous_const)
  have heq : triangleSet v₀ v₁ v₂ = ⋃ n : ℕ, f '' stdSimplex2Compact n := by
    have h1 : triangleSet v₀ v₁ v₂ = f '' stdSimplex2 := by
      ext z
      simp only [mem_triangleSet_iff, stdSimplex2, mem_image, Prod.exists, mem_ofPred_eq, f]
      exact ⟨fun ⟨u, v, hu, hv, huv, hz⟩ ↦ ⟨u, v, ⟨hu, hv, huv⟩, hz.symm⟩,
        fun ⟨u, v, ⟨hu, hv, huv⟩, hz⟩ ↦ ⟨u, v, hu, hv, huv, hz.symm⟩⟩
    rw [h1, stdSimplex2_eq_iUnion, image_iUnion]
  rw [heq]
  exact MeasurableSet.iUnion fun n ↦ ((isCompact_stdSimplex2Compact n).image hf_cont).measurableSet

private lemma isOpen_stdSimplex2 : IsOpen stdSimplex2 :=
  (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_const continuous_snd).inter
      (isOpen_lt (continuous_fst.add continuous_snd) continuous_const))

private lemma measurableSet_stdSimplex2 : MeasurableSet stdSimplex2 :=
  isOpen_stdSimplex2.measurableSet

private lemma stdSimplex2_subset_Ioo_prod :
    stdSimplex2 ⊆ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := by
  intro ⟨u, v⟩ ⟨hu, hv, huv⟩
  exact ⟨⟨hu, by linarith⟩, ⟨hv, by linarith⟩⟩

private lemma volume_stdSimplex2_ne_top :
    (volume.prod volume) stdSimplex2 ≠ ⊤ :=
  ((measure_mono stdSimplex2_subset_Ioo_prod).trans_lt (by simp)).ne

private lemma volume_real_stdSimplex2 : volume.real stdSimplex2 = 1 / 2 := by
  have hint : Integrable (stdSimplex2.indicator (fun _ : ℝ × ℝ ↦ (1 : ℝ)))
      (volume.prod volume) := by
    rw [integrable_indicator_iff measurableSet_stdSimplex2]
    exact integrableOn_const (hs := volume_stdSimplex2_ne_top)
  have hreal : volume.real stdSimplex2 =
      ∫ p : ℝ × ℝ, stdSimplex2.indicator (fun _ : ℝ × ℝ ↦ (1 : ℝ)) p ∂(volume.prod volume) := by
    rw [← Measure.volume_eq_prod, integral_indicator_const (1 : ℝ) measurableSet_stdSimplex2,
      smul_eq_mul, mul_one]
  rw [hreal, MeasureTheory.integral_prod _ hint]
  have hinner : ∀ u : ℝ,
      (∫ v : ℝ, stdSimplex2.indicator (fun _ : ℝ × ℝ ↦ (1 : ℝ)) (u, v)) =
        (Ioo (0 : ℝ) 1).indicator (fun t : ℝ ↦ 1 - t) u := by
    intro u
    by_cases hu : u ∈ Ioo (0 : ℝ) 1
    · rw [Set.indicator_of_mem hu]
      have hsec : (fun v : ℝ ↦ stdSimplex2.indicator (fun _ : ℝ × ℝ ↦ (1 : ℝ)) (u, v)) =
          (Ioo (0 : ℝ) (1 - u)).indicator (fun _ : ℝ ↦ (1 : ℝ)) := by
        ext v
        by_cases hv : v ∈ Ioo (0 : ℝ) (1 - u)
        · have hmem : (u, v) ∈ stdSimplex2 := ⟨hu.1, hv.1, by linarith [hv.2]⟩
          rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hv]
        · have hnmem : (u, v) ∉ stdSimplex2 := by
            rintro ⟨_, hv1, huv⟩
            exact hv ⟨hv1, by linarith⟩
          rw [Set.indicator_of_notMem hnmem, Set.indicator_of_notMem hv]
      rw [hsec, integral_indicator_const (1 : ℝ) measurableSet_Ioo, Real.volume_real_Ioo,
        max_eq_left (by linarith [hu.2]), smul_eq_mul, mul_one]
      ring
    · rw [Set.indicator_of_notMem hu]
      have hzero : (fun v : ℝ ↦ stdSimplex2.indicator (fun _ : ℝ × ℝ ↦ (1 : ℝ)) (u, v)) = 0 := by
        ext v
        have hnmem : (u, v) ∉ stdSimplex2 := by
          rintro ⟨hu1, hv1, huv⟩
          exact hu ⟨hu1, by linarith⟩
        simp [hnmem]
      simp [hzero]
  simp_rw [hinner]
  rw [integral_indicator measurableSet_Ioo, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one]
  have hsub : (∫ u in (0 : ℝ)..1, (1 - u)) =
      (∫ _u in (0 : ℝ)..1, (1 : ℝ)) - (∫ u in (0 : ℝ)..1, u) :=
    intervalIntegral.integral_sub intervalIntegrable_const
      (continuous_id.intervalIntegrable 0 1)
  rw [hsub, intervalIntegral.integral_const, integral_id]
  norm_num

private lemma volume_stdSimplex2 : volume stdSimplex2 = ENNReal.ofReal (1 / 2) := by
  have hfin : volume stdSimplex2 ≠ ⊤ := by
    rw [Measure.volume_eq_prod]
    exact volume_stdSimplex2_ne_top
  rw [← ENNReal.ofReal_toReal hfin]
  exact congrArg ENNReal.ofReal volume_real_stdSimplex2

private def triangleComplexMap (e₁ e₂ : ℂ) : ℂ →ₗ[ℝ] ℂ where
  toFun z := z.re • e₁ + z.im • e₂
  map_add' z w := by
    simp only [Complex.add_re, Complex.add_im, Complex.real_smul]
    push_cast; ring
  map_smul' c z := by
    simp only [RingHom.id_apply, Complex.real_smul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    push_cast; ring

private lemma triangleComplexMap_apply (e₁ e₂ z : ℂ) :
    triangleComplexMap e₁ e₂ z = z.re • e₁ + z.im • e₂ := by rfl

private lemma det_triangleComplexMap (e₁ e₂ : ℂ) :
    LinearMap.det (triangleComplexMap e₁ e₂) = cross2D e₁ e₂ := by
  let M : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then e₁.re else e₂.re)
      else (if j = 0 then e₁.im else e₂.im)
  have hlin : triangleComplexMap e₁ e₂ =
      Matrix.toLin Complex.basisOneI Complex.basisOneI M := by
    apply Complex.basisOneI.ext
    intro i
    fin_cases i <;>
      (apply Complex.ext <;>
        simp [M, Matrix.toLin_apply, triangleComplexMap_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two, Complex.real_smul])
  rw [hlin, LinearMap.det_toLin, Matrix.det_fin_two, cross2D_apply]
  simp only [M, Matrix.of_apply, ↓reduceIte, one_ne_zero]
  ring

private lemma image_complexSimplex_eq (v₀ v₁ v₂ : ℂ) :
    (fun z ↦ z - v₀) '' triangleSet v₀ v₁ v₂ =
      triangleComplexMap (v₁ - v₀) (v₂ - v₀) ''
        (Complex.measurableEquivRealProd ⁻¹' stdSimplex2) := by
  ext w
  simp only [mem_image, mem_triangleSet_iff, mem_preimage, Complex.measurableEquivRealProd_apply,
    stdSimplex2, mem_ofPred_eq, triangleComplexMap_apply]
  constructor
  · rintro ⟨z, ⟨u, v, hu, hv, huv, rfl⟩, rfl⟩
    refine ⟨⟨u, v⟩, ⟨hu, hv, huv⟩, ?_⟩
    simp only [Complex.real_smul]
    ring
  · rintro ⟨z, ⟨hu, hv, huv⟩, rfl⟩
    refine ⟨v₀ + z.re • (v₁ - v₀) + z.im • (v₂ - v₀),
      ⟨z.re, z.im, hu, hv, huv, rfl⟩, ?_⟩
    simp only [Complex.real_smul]
    ring

/-- Exact Lebesgue measure of `triangleSet v₀ v₁ v₂` in `ℝ≥0∞`. -/
theorem volume_triangleSet (v₀ v₁ v₂ : ℂ) :
    volume (triangleSet v₀ v₁ v₂) =
      ENNReal.ofReal (|cross2D (v₁ - v₀) (v₂ - v₀)| / 2) := by
  have hpre_sub : (fun z ↦ z - v₀) '' triangleSet v₀ v₁ v₂ =
      (fun z ↦ z + v₀) ⁻¹' triangleSet v₀ v₁ v₂ := by
    ext z; simp [sub_eq_add_neg]
  have htrans : volume ((fun z ↦ z - v₀) '' triangleSet v₀ v₁ v₂) =
      volume (triangleSet v₀ v₁ v₂) := by
    rw [hpre_sub]
    exact MeasureTheory.measure_preimage_add_right volume v₀ (triangleSet v₀ v₁ v₂)
  rw [← htrans, image_complexSimplex_eq, MeasureTheory.Measure.addHaar_image_linearMap,
    det_triangleComplexMap,
    Complex.volume_preserving_equiv_real_prod.measure_preimage
      measurableSet_stdSimplex2.nullMeasurableSet,
    volume_stdSimplex2, ← ENNReal.ofReal_mul (abs_nonneg _), mul_one_div]

/-- Exact Lebesgue real area of `triangleSet v₀ v₁ v₂`, equal to
`|cross2D (v₁ - v₀) (v₂ - v₀)| / 2`. -/
theorem volume_real_triangleSet (v₀ v₁ v₂ : ℂ) :
    volume.real (triangleSet v₀ v₁ v₂) = |cross2D (v₁ - v₀) (v₂ - v₀)| / 2 := by
  rw [Measure.real, volume_triangleSet, ENNReal.toReal_ofReal (by positivity)]

/-- Finite measure property of every planar triangle `triangleSet v₀ v₁ v₂`. -/
theorem measure_triangleSet_ne_top (v₀ v₁ v₂ : ℂ) :
    volume (triangleSet v₀ v₁ v₂) ≠ ⊤ := by
  rw [volume_triangleSet]
  exact ENNReal.ofReal_ne_top

/-- Convexity containment: if all three vertices lie in `Metric.ball c R`, then
`triangleSet v₀ v₁ v₂ ⊆ Metric.ball c R`. -/
theorem triangleSet_sub_ball {v₀ v₁ v₂ c : ℂ} {R : ℝ}
    (h₀ : v₀ ∈ Metric.ball c R) (h₁ : v₁ ∈ Metric.ball c R) (h₂ : v₂ ∈ Metric.ball c R) :
    triangleSet v₀ v₁ v₂ ⊆ Metric.ball c R := by
  rintro z ⟨u, v, hu, hv, huv, rfl⟩
  rw [Metric.mem_ball, dist_eq_norm] at h₀ h₁ h₂ ⊢
  have hw0 : 0 < 1 - u - v := by linarith
  have hdecomp : v₀ + u • (v₁ - v₀) + v • (v₂ - v₀) - c =
      (1 - u - v) • (v₀ - c) + u • (v₁ - c) + v • (v₂ - c) := by
    simp only [Complex.real_smul]; push_cast; ring
  rw [hdecomp]
  calc ‖(1 - u - v) • (v₀ - c) + u • (v₁ - c) + v • (v₂ - c)‖
      ≤ ‖(1 - u - v) • (v₀ - c) + u • (v₁ - c)‖ + ‖v • (v₂ - c)‖ := norm_add_le _ _
    _ ≤ ‖(1 - u - v) • (v₀ - c)‖ + ‖u • (v₁ - c)‖ + ‖v • (v₂ - c)‖ := by
          linarith [norm_add_le ((1 - u - v) • (v₀ - c)) (u • (v₁ - c))]
    _ = (1 - u - v) * ‖v₀ - c‖ + u * ‖v₁ - c‖ + v * ‖v₂ - c‖ := by
          rw [norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg hw0.le,
            Real.norm_of_nonneg hu.le, Real.norm_of_nonneg hv.le]
    _ < (1 - u - v) * R + u * R + v * R := by
          have t0 := mul_lt_mul_of_pos_left h₀ hw0
          have t1 := mul_lt_mul_of_pos_left h₁ hu
          have t2 := mul_lt_mul_of_pos_left h₂ hv
          linarith
    _ = R := by ring

/-- Strict interior ball containment when one vertex lies strictly inside `Metric.ball c R`
and the remaining two vertices lie in `Metric.closedBall c R`. -/
theorem triangleSet_sub_ball_of_le {v₀ v₁ v₂ c : ℂ} {R : ℝ}
    (h₀ : v₀ ∈ Metric.ball c R) (h₁ : ‖v₁ - c‖ ≤ R) (h₂ : ‖v₂ - c‖ ≤ R) :
    triangleSet v₀ v₁ v₂ ⊆ Metric.ball c R := by
  rintro z ⟨u, v, hu, hv, huv, rfl⟩
  rw [Metric.mem_ball, dist_eq_norm] at h₀ ⊢
  have hw0 : 0 < 1 - u - v := by linarith
  have hdecomp : v₀ + u • (v₁ - v₀) + v • (v₂ - v₀) - c =
      (1 - u - v) • (v₀ - c) + u • (v₁ - c) + v • (v₂ - c) := by
    simp only [Complex.real_smul]; push_cast; ring
  rw [hdecomp]
  calc ‖(1 - u - v) • (v₀ - c) + u • (v₁ - c) + v • (v₂ - c)‖
      ≤ ‖(1 - u - v) • (v₀ - c)‖ + ‖u • (v₁ - c)‖ + ‖v • (v₂ - c)‖ := by
          linarith [norm_add_le ((1 - u - v) • (v₀ - c) + u • (v₁ - c)) (v • (v₂ - c)),
            norm_add_le ((1 - u - v) • (v₀ - c)) (u • (v₁ - c))]
    _ = (1 - u - v) * ‖v₀ - c‖ + u * ‖v₁ - c‖ + v * ‖v₂ - c‖ := by
          rw [norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg hw0.le,
            Real.norm_of_nonneg hu.le, Real.norm_of_nonneg hv.le]
    _ < (1 - u - v) * R + u * R + v * R := by
          have t0 := mul_lt_mul_of_pos_left h₀ hw0
          have t1 := mul_le_mul_of_nonneg_left h₁ hu.le
          have t2 := mul_le_mul_of_nonneg_left h₂ hv.le
          linarith
    _ = R := by ring

/-- Product `(M + 1) × (M + 1)` Gauss–Legendre triangle dilation quadrature node obtained by
translating `v₀` to the origin and applying radial dilation along the opposite segment
`(1 - β)(v₁ - v₀) + β(v₂ - v₀)` (`paper_resub.tex`, Section 3.3). -/
def triangleDilationNode (M : ℕ) (v₀ v₁ v₂ : ℂ) (l i : Fin (M + 1)) : ℂ :=
  let α := Quadrature.gaussLegendreUnitNodes M l
  let β := Quadrature.gaussLegendreUnitNodes M i
  v₀ + α • ((1 - β) • (v₁ - v₀) + β • (v₂ - v₀))

theorem triangleDilationNode_def (M : ℕ) (v₀ v₁ v₂ : ℂ) (l i : Fin (M + 1)) :
    triangleDilationNode M v₀ v₁ v₂ l i =
      v₀ + (Quadrature.gaussLegendreUnitNodes M l : ℝ) •
        ((1 - Quadrature.gaussLegendreUnitNodes M i) • (v₁ - v₀) +
          (Quadrature.gaussLegendreUnitNodes M i : ℝ) • (v₂ - v₀)) := by rfl

/-- Evaluation formula for `triangleDilationNode`. -/
@[simp, grind =]
theorem triangleDilationNode_apply (M : ℕ) (v₀ v₁ v₂ : ℂ) (l i : Fin (M + 1)) :
    triangleDilationNode M v₀ v₁ v₂ l i =
      v₀ + (Quadrature.gaussLegendreUnitNodes M l : ℝ) •
        ((1 - Quadrature.gaussLegendreUnitNodes M i) • (v₁ - v₀) +
          (Quadrature.gaussLegendreUnitNodes M i : ℝ) • (v₂ - v₀)) := by rfl

/-- Relation between `triangleDilationNode` and translated `dilationArealNode` along the
opposite edge segment. -/
theorem triangleDilationNode_eq_add_dilationArealNode (M : ℕ) (v₀ v₁ v₂ : ℂ)
    (l i : Fin (M + 1)) :
    triangleDilationNode M v₀ v₁ v₂ l i =
      v₀ + dilationArealNode M
        (fun k ↦ (1 - Quadrature.gaussLegendreUnitNodes M k) • (v₁ - v₀) +
          (Quadrature.gaussLegendreUnitNodes M k : ℝ) • (v₂ - v₀)) l i := by
  rw [triangleDilationNode_apply, dilationArealNode_apply]

/-- Every Gauss–Legendre triangle dilation node lies strictly inside `triangleSet v₀ v₁ v₂`. -/
theorem triangleDilationNode_mem_triangleSet (M : ℕ) (v₀ v₁ v₂ : ℂ) (l i : Fin (M + 1)) :
    triangleDilationNode M v₀ v₁ v₂ l i ∈ triangleSet v₀ v₁ v₂ := by
  set α := Quadrature.gaussLegendreUnitNodes M l
  set β := Quadrature.gaussLegendreUnitNodes M i
  have hα := Quadrature.gaussLegendreUnitNodes_mem_Ioo M l
  have hβ := Quadrature.gaussLegendreUnitNodes_mem_Ioo M i
  refine ⟨α * (1 - β), α * β, mul_pos hα.1 (by linarith [hβ.2]), mul_pos hα.1 hβ.1,
    by linarith [hα.2], ?_⟩
  rw [triangleDilationNode_apply]
  simp only [Complex.real_smul]; push_cast; ring

/-- Product `(M + 1) × (M + 1)` Gauss–Legendre triangle dilation quadrature weight
`α_l * w_l * w_i * cross2D (v₁ - v₀) (v₂ - v₀)` obtained by applying Eq. `(12)` to the opposite
side segment `(1 - β)(v₁ - v₀) + β(v₂ - v₀)` (`paper_resub.tex`, Section 3.3). -/
def triangleDilationWeight (M : ℕ) (v₀ v₁ v₂ : ℂ) (l i : Fin (M + 1)) : ℝ :=
  Quadrature.gaussLegendreUnitNodes M l * (Quadrature.gaussLegendreUnitRule M).weights l *
    (Quadrature.gaussLegendreUnitRule M).weights i * cross2D (v₁ - v₀) (v₂ - v₀)

theorem triangleDilationWeight_def (M : ℕ) (v₀ v₁ v₂ : ℂ) (l i : Fin (M + 1)) :
    triangleDilationWeight M v₀ v₁ v₂ l i =
      Quadrature.gaussLegendreUnitNodes M l * (Quadrature.gaussLegendreUnitRule M).weights l *
        (Quadrature.gaussLegendreUnitRule M).weights i * cross2D (v₁ - v₀) (v₂ - v₀) := by rfl

/-- Evaluation formula for `triangleDilationWeight`. -/
@[simp, grind =]
theorem triangleDilationWeight_apply (M : ℕ) (v₀ v₁ v₂ : ℂ) (l i : Fin (M + 1)) :
    triangleDilationWeight M v₀ v₁ v₂ l i =
      Quadrature.gaussLegendreUnitNodes M l * (Quadrature.gaussLegendreUnitRule M).weights l *
        (Quadrature.gaussLegendreUnitRule M).weights i * cross2D (v₁ - v₀) (v₂ - v₀) := by rfl

/-- Relation between `triangleDilationWeight` and `dilationArealWeight` applied to the
Gauss–Legendre boundary rule on the opposite segment `(1 - β)(v₁ - v₀) + β(v₂ - v₀)`. -/
theorem triangleDilationWeight_eq_dilationArealWeight (M : ℕ) (v₀ v₁ v₂ : ℂ)
    (l i : Fin (M + 1)) :
    triangleDilationWeight M v₀ v₁ v₂ l i =
      dilationArealWeight M
        (fun k ↦ (1 - Quadrature.gaussLegendreUnitNodes M k) • (v₁ - v₀) +
          (Quadrature.gaussLegendreUnitNodes M k : ℝ) • (v₂ - v₀))
        (fun k ↦ (Quadrature.gaussLegendreUnitRule M).weights k • (v₂ - v₁)) l i := by
  rw [triangleDilationWeight_apply, dilationArealWeight_apply]
  set β : ℝ := Quadrature.gaussLegendreUnitNodes M i
  set w : ℝ := (Quadrature.gaussLegendreUnitRule M).weights i
  have hv : v₂ - v₁ = (v₂ - v₀) - (v₁ - v₀) := by ring
  rw [hv]
  have hcross : cross2D ((1 - β) • (v₁ - v₀) + β • (v₂ - v₀))
      (w • ((v₂ - v₀) - (v₁ - v₀))) = w * cross2D (v₁ - v₀) (v₂ - v₀) := by
    simp only [cross2D_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    ring
  rw [hcross]
  ring

/-- Real-valued `(M + 1) × (M + 1)` triangle dilation areal quadrature rule. -/
def triangleDilationQuadR (M : ℕ) (v₀ v₁ v₂ : ℂ) (f : ℂ → ℝ) : ℝ :=
  ∑ l : Fin (M + 1), ∑ i : Fin (M + 1),
    triangleDilationWeight M v₀ v₁ v₂ l i * f (triangleDilationNode M v₀ v₁ v₂ l i)

theorem triangleDilationQuadR_def (M : ℕ) (v₀ v₁ v₂ : ℂ) (f : ℂ → ℝ) :
    triangleDilationQuadR M v₀ v₁ v₂ f =
      ∑ l : Fin (M + 1), ∑ i : Fin (M + 1),
        triangleDilationWeight M v₀ v₁ v₂ l i * f (triangleDilationNode M v₀ v₁ v₂ l i) := by rfl

/-- Evaluation formula for `triangleDilationQuadR`. -/
@[simp, grind =]
theorem triangleDilationQuadR_apply (M : ℕ) (v₀ v₁ v₂ : ℂ) (f : ℂ → ℝ) :
    triangleDilationQuadR M v₀ v₁ v₂ f =
      ∑ l : Fin (M + 1), ∑ i : Fin (M + 1),
        triangleDilationWeight M v₀ v₁ v₂ l i * f (triangleDilationNode M v₀ v₁ v₂ l i) := by rfl

/-- Complex-valued `(M + 1) × (M + 1)` triangle dilation areal quadrature rule. -/
def triangleDilationQuad (M : ℕ) (v₀ v₁ v₂ : ℂ) (f : ℂ → ℂ) : ℂ :=
  ∑ l : Fin (M + 1), ∑ i : Fin (M + 1),
    (triangleDilationWeight M v₀ v₁ v₂ l i : ℂ) * f (triangleDilationNode M v₀ v₁ v₂ l i)

theorem triangleDilationQuad_def (M : ℕ) (v₀ v₁ v₂ : ℂ) (f : ℂ → ℂ) :
    triangleDilationQuad M v₀ v₁ v₂ f =
      ∑ l : Fin (M + 1), ∑ i : Fin (M + 1),
        (triangleDilationWeight M v₀ v₁ v₂ l i : ℂ) * f (triangleDilationNode M v₀ v₁ v₂ l i) :=
  by rfl

/-- Evaluation formula for `triangleDilationQuad`. -/
@[simp, grind =]
theorem triangleDilationQuad_apply (M : ℕ) (v₀ v₁ v₂ : ℂ) (f : ℂ → ℂ) :
    triangleDilationQuad M v₀ v₁ v₂ f =
      ∑ l : Fin (M + 1), ∑ i : Fin (M + 1),
        (triangleDilationWeight M v₀ v₁ v₂ l i : ℂ) * f (triangleDilationNode M v₀ v₁ v₂ l i) :=
  by rfl

/-- **Exactness for constants**: `triangleDilationQuadR M v₀ v₁ v₂ (fun _ ↦ 1)` recovers the exact
signed triangle area `(1 / 2) * cross2D (v₁ - v₀) (v₂ - v₀)` for every order `M`. -/
theorem triangleDilationQuadR_const_one (M : ℕ) (v₀ v₁ v₂ : ℂ) :
    triangleDilationQuadR M v₀ v₁ v₂ (fun _ ↦ 1) =
      (1 / 2 : ℝ) * cross2D (v₁ - v₀) (v₂ - v₀) := by
  rw [triangleDilationQuadR_apply]
  have hsum_w : ∑ i : Fin (M + 1), (Quadrature.gaussLegendreUnitRule M).weights i = 1 :=
    (Quadrature.isExactOfDegree_gaussLegendreUnitRule M).sum_weights
  have hsum_aw : ∑ l : Fin (M + 1),
      Quadrature.gaussLegendreUnitNodes M l * (Quadrature.gaussLegendreUnitRule M).weights l =
      1 / 2 := by
    have hex := Quadrature.isExactOfDegree_gaussLegendreUnitRule M Polynomial.X
      (by simp)
    simp only [Quadrature.UnitRule.eval_apply, Quadrature.gaussLegendreUnitRule_nodes,
      Polynomial.eval_X, smul_eq_mul, integral_id] at hex
    have heq : ∑ l : Fin (M + 1),
        Quadrature.gaussLegendreUnitNodes M l * (Quadrature.gaussLegendreUnitRule M).weights l =
        ∑ l : Fin (M + 1),
          (Quadrature.gaussLegendreUnitRule M).weights l *
            Quadrature.gaussLegendreUnitNodes M l :=
      Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
    rw [heq, hex]
    norm_num
  have hprod : ((∑ l : Fin (M + 1), Quadrature.gaussLegendreUnitNodes M l *
      (Quadrature.gaussLegendreUnitRule M).weights l) *
      ∑ i : Fin (M + 1), (Quadrature.gaussLegendreUnitRule M).weights i) *
      cross2D (v₁ - v₀) (v₂ - v₀) =
      ∑ l : Fin (M + 1), ∑ i : Fin (M + 1),
        Quadrature.gaussLegendreUnitNodes M l * (Quadrature.gaussLegendreUnitRule M).weights l *
          (Quadrature.gaussLegendreUnitRule M).weights i * cross2D (v₁ - v₀) (v₂ - v₀) := by
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
  simp only [triangleDilationWeight_apply, mul_one]
  rw [← hprod, hsum_aw, hsum_w]
  ring

private noncomputable def duffyTriangleMap (v₀ v₁ v₂ p : ℂ) : ℂ :=
  v₀ + (p.re * (1 - p.im)) • (v₁ - v₀) + (p.re * p.im) • (v₂ - v₀)

private lemma duffyTriangleMap_eq_smul (v₀ v₁ v₂ p : ℂ) :
    duffyTriangleMap v₀ v₁ v₂ p =
      v₀ + p.re • ((1 - p.im) • (v₁ - v₀) + p.im • (v₂ - v₀)) := by
  simp only [duffyTriangleMap, Complex.real_smul]
  push_cast
  ring

private noncomputable def duffyUnitSquare : Set ℂ :=
  Complex.measurableEquivRealProd ⁻¹' (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1)

private lemma isOpen_duffyUnitSquare : IsOpen duffyUnitSquare := by
  have heq : duffyUnitSquare =
      (fun p : ℂ ↦ (p.re, p.im)) ⁻¹' (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) := rfl
  rw [heq]
  exact (isOpen_Ioo.prod isOpen_Ioo).preimage (Complex.continuous_re.prodMk Complex.continuous_im)

private lemma image_duffyTriangleMap (v₀ v₁ v₂ : ℂ) :
    duffyTriangleMap v₀ v₁ v₂ '' duffyUnitSquare = triangleSet v₀ v₁ v₂ := by
  ext z
  simp only [mem_image, duffyUnitSquare, mem_preimage, Complex.measurableEquivRealProd_apply,
    Set.mem_prod, Set.mem_Ioo, mem_triangleSet_iff]
  constructor
  · rintro ⟨p, ⟨⟨hα0, hα1⟩, ⟨hβ0, hβ1⟩⟩, rfl⟩
    refine ⟨p.re * (1 - p.im), p.re * p.im, mul_pos hα0 (by linarith), mul_pos hα0 hβ0,
      by linarith, ?_⟩
    rfl
  · rintro ⟨u, v, hu, hv, huv, rfl⟩
    have huv_pos : 0 < u + v := by linarith
    refine ⟨⟨u + v, v / (u + v)⟩, ⟨⟨huv_pos, huv⟩,
      ⟨div_pos hv huv_pos, (div_lt_one huv_pos).mpr (by linarith)⟩⟩, ?_⟩
    simp only [duffyTriangleMap]
    have h1 : (u + v) * (1 - v / (u + v)) = u := by field_simp [huv_pos.ne']; ring
    have h2 : (u + v) * (v / (u + v)) = v := by field_simp [huv_pos.ne']
    rw [h1, h2]

private lemma injOn_duffyTriangleMap {v₀ v₁ v₂ : ℂ} (hne : cross2D (v₁ - v₀) (v₂ - v₀) ≠ 0) :
    InjOn (duffyTriangleMap v₀ v₁ v₂) duffyUnitSquare := by
  intro p hp q hq heq
  simp only [duffyUnitSquare, mem_preimage, Complex.measurableEquivRealProd_apply,
    Set.mem_prod, Set.mem_Ioo] at hp hq
  set e₁ : ℂ := v₁ - v₀
  set e₂ : ℂ := v₂ - v₀
  set du : ℝ := p.re * (1 - p.im) - q.re * (1 - q.im)
  set dv : ℝ := p.re * p.im - q.re * q.im
  have hdiff : du • e₁ + dv • e₂ = 0 := by
    have h0 : duffyTriangleMap v₀ v₁ v₂ p - duffyTriangleMap v₀ v₁ v₂ q = 0 := sub_eq_zero.mpr heq
    have h1 : duffyTriangleMap v₀ v₁ v₂ p - duffyTriangleMap v₀ v₁ v₂ q = du • e₁ + dv • e₂ := by
      simp only [duffyTriangleMap, du, dv, e₁, e₂, Complex.real_smul]
      push_cast
      ring
    rwa [h1] at h0
  have hdu : du = 0 := by
    have hc : cross2D (du • e₁ + dv • e₂) e₂ = 0 := by rw [hdiff, cross2D_apply]; simp
    have hexp : cross2D (du • e₁ + dv • e₂) e₂ = du * cross2D e₁ e₂ := by
      simp only [cross2D_apply, Complex.add_re, Complex.add_im, Complex.real_smul,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      ring
    rw [hexp] at hc
    exact (mul_eq_zero.mp hc).resolve_right hne
  have hdv : dv = 0 := by
    have hc : cross2D e₁ (du • e₁ + dv • e₂) = 0 := by rw [hdiff, cross2D_apply]; simp
    have hexp : cross2D e₁ (du • e₁ + dv • e₂) = dv * cross2D e₁ e₂ := by
      simp only [cross2D_apply, Complex.add_re, Complex.add_im, Complex.real_smul,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      ring
    rw [hexp] at hc
    exact (mul_eq_zero.mp hc).resolve_right hne
  have hu_eq : p.re * (1 - p.im) = q.re * (1 - q.im) := sub_eq_zero.mp hdu
  have hv_eq : p.re * p.im = q.re * q.im := sub_eq_zero.mp hdv
  have hre_eq : p.re = q.re := by linarith
  have him_eq : p.im = q.im := by
    have hmul : p.re * p.im = p.re * q.im := by rwa [← hre_eq] at hv_eq
    exact mul_left_cancel₀ hp.1.1.ne' hmul
  exact Complex.ext hre_eq him_eq

private noncomputable def duffyDerivCLM (v₀ v₁ v₂ p : ℂ) : ℂ →L[ℝ] ℂ :=
  (((1 - p.im) • Complex.reCLM - p.re • Complex.imCLM).smulRight (v₁ - v₀)) +
    ((p.im • Complex.reCLM + p.re • Complex.imCLM).smulRight (v₂ - v₀))

private lemma hasFDerivAt_duffyTriangleMap (v₀ v₁ v₂ p : ℂ) :
    HasFDerivAt (duffyTriangleMap v₀ v₁ v₂) (duffyDerivCLM v₀ v₁ v₂ p) p := by
  have hu : HasFDerivAt (fun q : ℂ ↦ q.re * (1 - q.im))
      ((1 - p.im) • Complex.reCLM - p.re • Complex.imCLM) p := by
    rw [show (1 - p.im) • Complex.reCLM - p.re • Complex.imCLM =
        Complex.reCLM p • (-Complex.imCLM) + (1 - p.im) • Complex.reCLM by ext v; simp; ring]
    exact (Complex.reCLM.hasFDerivAt (x := p)).mul
      ((Complex.imCLM.hasFDerivAt (x := p)).const_sub 1)
  have hv : HasFDerivAt (fun q : ℂ ↦ q.re * q.im)
      (p.im • Complex.reCLM + p.re • Complex.imCLM) p := by
    rw [show p.im • Complex.reCLM + p.re • Complex.imCLM =
        Complex.reCLM p • Complex.imCLM + Complex.imCLM p • Complex.reCLM by ext v; simp; ring]
    exact (Complex.reCLM.hasFDerivAt (x := p)).mul (Complex.imCLM.hasFDerivAt (x := p))
  have heq : duffyTriangleMap v₀ v₁ v₂ =
      fun q ↦ (v₀ + (q.re * (1 - q.im)) • (v₁ - v₀)) + (q.re * q.im) • (v₂ - v₀) := rfl
  rw [heq]
  exact ((hu.smul_const (v₁ - v₀)).const_add v₀).add (hv.smul_const (v₂ - v₀))

private lemma det_duffyDerivCLM (v₀ v₁ v₂ p : ℂ) :
    (duffyDerivCLM v₀ v₁ v₂ p).det = p.re * cross2D (v₁ - v₀) (v₂ - v₀) := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![1 - p.im, -p.re; p.im, p.re]
  have hcomp : (duffyDerivCLM v₀ v₁ v₂ p).toLinearMap =
      (triangleComplexMap (v₁ - v₀) (v₂ - v₀)).comp
        (Matrix.toLin Complex.basisOneI Complex.basisOneI M) := by
    apply Complex.basisOneI.ext
    intro i
    fin_cases i <;>
      simp [duffyDerivCLM, triangleComplexMap_apply, M, Matrix.toLin_apply, Matrix.mulVec,
        dotProduct, Fin.sum_univ_two, Complex.real_smul]
  change LinearMap.det (duffyDerivCLM v₀ v₁ v₂ p).toLinearMap = _
  rw [hcomp, LinearMap.det_comp, det_triangleComplexMap, LinearMap.det_toLin, Matrix.det_fin_two]
  simp only [M, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  ring

private lemma natDegree_C_add_C_mul_X_le (c₀ c₁ : ℝ) :
    (Polynomial.C c₀ + Polynomial.C c₁ * Polynomial.X).natDegree ≤ 1 := by
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · simp only [Polynomial.natDegree_C, zero_le]
  · exact (Polynomial.natDegree_mul_le).trans
      (by simp only [Polynomial.natDegree_C, Polynomial.natDegree_X, zero_add, le_refl])

private lemma monomial_poly_alpha_exact (M a b : ℕ) (v₀ v₁ v₂ : ℂ) (β : ℝ)
    (hab : a + b ≤ 2 * M) :
    (∫ α in (0 : ℝ)..1, α * (duffyTriangleMap v₀ v₁ v₂ ⟨α, β⟩).re ^ a *
        (duffyTriangleMap v₀ v₁ v₂ ⟨α, β⟩).im ^ b) =
      ∑ l : Fin (M + 1),
        Quadrature.gaussLegendreUnitNodes M l * (Quadrature.gaussLegendreUnitRule M).weights l *
          ((duffyTriangleMap v₀ v₁ v₂ ⟨Quadrature.gaussLegendreUnitNodes M l, β⟩).re ^ a *
            (duffyTriangleMap v₀ v₁ v₂ ⟨Quadrature.gaussLegendreUnitNodes M l, β⟩).im ^ b) := by
  set d : ℂ := (1 - β) • (v₁ - v₀) + β • (v₂ - v₀)
  let P : ℝ[X] := Polynomial.C v₀.re + Polynomial.C d.re * Polynomial.X
  let Q : ℝ[X] := Polynomial.C v₀.im + Polynomial.C d.im * Polynomial.X
  let R : ℝ[X] := Polynomial.X * P ^ a * Q ^ b
  have hP_deg : P.natDegree ≤ 1 := natDegree_C_add_C_mul_X_le _ _
  have hQ_deg : Q.natDegree ≤ 1 := natDegree_C_add_C_mul_X_le _ _
  have hR_deg : R.natDegree ≤ 2 * M + 1 := by
    have hPa : (P ^ a).natDegree ≤ a := (Polynomial.natDegree_pow_le).trans (by nlinarith)
    have hQb : (Q ^ b).natDegree ≤ b := (Polynomial.natDegree_pow_le).trans (by nlinarith)
    have h1 : (Polynomial.X * P ^ a).natDegree ≤ 1 + (P ^ a).natDegree :=
      (Polynomial.natDegree_mul_le).trans
        (by simp only [Polynomial.natDegree_X, le_refl])
    have h2 : R.natDegree ≤ (Polynomial.X * P ^ a).natDegree + (Q ^ b).natDegree :=
      Polynomial.natDegree_mul_le
    omega
  have hR_eval : ∀ α : ℝ,
      R.eval α = α * (duffyTriangleMap v₀ v₁ v₂ ⟨α, β⟩).re ^ a *
        (duffyTriangleMap v₀ v₁ v₂ ⟨α, β⟩).im ^ b := fun α ↦ by
    have hmap : duffyTriangleMap v₀ v₁ v₂ ⟨α, β⟩ = v₀ + α • d :=
      duffyTriangleMap_eq_smul v₀ v₁ v₂ ⟨α, β⟩
    rw [hmap]
    simp only [R, P, Q, d, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_X, Complex.add_re, Complex.add_im, Complex.real_smul,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      add_zero]
    ring
  have hex := (Quadrature.isExactOfDegree_gaussLegendreUnitRule M R hR_deg).symm
  simp_rw [Quadrature.UnitRule.eval_apply, Quadrature.gaussLegendreUnitRule_nodes, smul_eq_mul,
    hR_eval] at hex
  rw [hex]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  ring

private lemma monomial_poly_beta_exact (M a b : ℕ) (v₀ v₁ v₂ : ℂ) (α : ℝ)
    (hab : a + b ≤ 2 * M) :
    (∫ β in (0 : ℝ)..1,
        (duffyTriangleMap v₀ v₁ v₂ ⟨α, β⟩).re ^ a *
          (duffyTriangleMap v₀ v₁ v₂ ⟨α, β⟩).im ^ b) =
      ∑ i : Fin (M + 1),
        (Quadrature.gaussLegendreUnitRule M).weights i *
          ((duffyTriangleMap v₀ v₁ v₂ ⟨α, Quadrature.gaussLegendreUnitNodes M i⟩).re ^ a *
            (duffyTriangleMap v₀ v₁ v₂ ⟨α, Quadrature.gaussLegendreUnitNodes M i⟩).im ^ b) := by
  set e₁ : ℂ := v₁ - v₀
  set e₂ : ℂ := v₂ - v₀
  let P : ℝ[X] := Polynomial.C (v₀.re + α * e₁.re) +
    Polynomial.C (α * (e₂.re - e₁.re)) * Polynomial.X
  let Q : ℝ[X] := Polynomial.C (v₀.im + α * e₁.im) +
    Polynomial.C (α * (e₂.im - e₁.im)) * Polynomial.X
  let R : ℝ[X] := P ^ a * Q ^ b
  have hP_deg : P.natDegree ≤ 1 := natDegree_C_add_C_mul_X_le _ _
  have hQ_deg : Q.natDegree ≤ 1 := natDegree_C_add_C_mul_X_le _ _
  have hR_deg : R.natDegree ≤ 2 * M + 1 := by
    have hPa : (P ^ a).natDegree ≤ a := (Polynomial.natDegree_pow_le).trans (by nlinarith)
    have hQb : (Q ^ b).natDegree ≤ b := (Polynomial.natDegree_pow_le).trans (by nlinarith)
    have h2 : R.natDegree ≤ (P ^ a).natDegree + (Q ^ b).natDegree := Polynomial.natDegree_mul_le
    omega
  have hR_eval : ∀ β : ℝ,
      R.eval β = (duffyTriangleMap v₀ v₁ v₂ ⟨α, β⟩).re ^ a *
        (duffyTriangleMap v₀ v₁ v₂ ⟨α, β⟩).im ^ b := fun β ↦ by
    have hre : (duffyTriangleMap v₀ v₁ v₂ ⟨α, β⟩).re = P.eval β := by
      simp only [P, duffyTriangleMap, e₁, e₂, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X, Complex.add_re, Complex.real_smul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, zero_mul, sub_zero]
      ring
    have him : (duffyTriangleMap v₀ v₁ v₂ ⟨α, β⟩).im = Q.eval β := by
      simp only [Q, duffyTriangleMap, e₁, e₂, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X, Complex.add_im, Complex.real_smul, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.sub_im, zero_mul, add_zero]
      ring
    rw [hre, him]
    simp only [R, Polynomial.eval_mul, Polynomial.eval_pow]
  have hex := (Quadrature.isExactOfDegree_gaussLegendreUnitRule M R hR_deg).symm
  simp_rw [Quadrature.UnitRule.eval_apply, Quadrature.gaussLegendreUnitRule_nodes, smul_eq_mul,
    hR_eval] at hex
  exact hex

private lemma intervalIntegrable_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self _ _)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma intervalIntegral_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hf_s : ∀ j ∈ s, IntervalIntegrable (f j) volume a b :=
      fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simp_rw [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add (hf i (Finset.mem_insert_self _ _))
      (intervalIntegrable_sum s f a b hf_s), ih hf_s]

/-- **Polynomial exactness of triangle dilation quadrature** (`paper_resub.tex`, Section 3.3): for
any positively oriented triangle (`0 ≤ cross2D (v₁ - v₀) (v₂ - v₀)`), the `(M + 1) × (M + 1)`
product Gauss–Legendre dilation rule integrates every monomial `z.re ^ a * z.im ^ b` of total
degree `a + b ≤ 2 * M` over `triangleSet v₀ v₁ v₂` with zero error. -/
theorem triangleDilationQuadR_monomial_exact {M a b : ℕ} {v₀ v₁ v₂ : ℂ}
    (hor : 0 ≤ cross2D (v₁ - v₀) (v₂ - v₀)) (hab : a + b ≤ 2 * M) :
    (∫ z in triangleSet v₀ v₁ v₂, z.re ^ a * z.im ^ b) =
      triangleDilationQuadR M v₀ v₁ v₂ (fun z ↦ z.re ^ a * z.im ^ b) := by
  rcases eq_or_lt_of_le hor with hzero | hpos
  · have hvol : volume (triangleSet v₀ v₁ v₂) = 0 := by
      rw [volume_triangleSet, ← hzero, abs_zero, zero_div, ENNReal.ofReal_zero]
    rw [Measure.restrict_eq_zero.mpr hvol, integral_zero_measure]
    simp only [triangleDilationQuadR_apply, triangleDilationWeight_apply, ← hzero, mul_zero,
      zero_mul, Finset.sum_const_zero]
  · let g : ℂ → ℝ := fun z ↦ z.re ^ a * z.im ^ b
    have hcov := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume
      isOpen_duffyUnitSquare.measurableSet
      (fun p _ ↦ (hasFDerivAt_duffyTriangleMap v₀ v₁ v₂ p).hasFDerivWithinAt)
      (injOn_duffyTriangleMap hpos.ne') g
    rw [image_duffyTriangleMap] at hcov
    have hS_eq :
        ∫ p in duffyUnitSquare, |(duffyDerivCLM v₀ v₁ v₂ p).det| •
          g (duffyTriangleMap v₀ v₁ v₂ p) =
        ∫ p in duffyUnitSquare,
          (p.re * cross2D (v₁ - v₀) (v₂ - v₀)) * g (duffyTriangleMap v₀ v₁ v₂ p) := by
      refine setIntegral_congr_fun isOpen_duffyUnitSquare.measurableSet fun p hp ↦ ?_
      simp only [duffyUnitSquare, mem_preimage, Complex.measurableEquivRealProd_apply,
        Set.mem_prod, Set.mem_Ioo] at hp
      rw [det_duffyDerivCLM, abs_of_pos (mul_pos hp.1.1 hpos), smul_eq_mul]
    let hfun : ℝ × ℝ → ℝ := fun q ↦
      cross2D (v₁ - v₀) (v₂ - v₀) * (q.1 * g (duffyTriangleMap v₀ v₁ v₂ ⟨q.1, q.2⟩))
    have hpre : ∫ p in duffyUnitSquare,
          (p.re * cross2D (v₁ - v₀) (v₂ - v₀)) * g (duffyTriangleMap v₀ v₁ v₂ p) =
        ∫ q in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1, hfun q := by
      have hmb := Complex.volume_preserving_equiv_real_prod.setIntegral_preimage_emb
        Complex.measurableEquivRealProd.measurableEmbedding hfun
        (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1)
      rw [← hmb]
      refine setIntegral_congr_fun isOpen_duffyUnitSquare.measurableSet fun p _ ↦ ?_
      simp only [hfun, Complex.measurableEquivRealProd_apply]
      have hp_eta : (⟨p.re, p.im⟩ : ℂ) = p := Complex.eta p
      rw [hp_eta]
      ring
    have hcont : Continuous hfun := by
      have hduf : Continuous fun q : ℝ × ℝ ↦ duffyTriangleMap v₀ v₁ v₂ ⟨q.1, q.2⟩ := by
        simp only [duffyTriangleMap]
        exact (continuous_const.add ((continuous_fst.mul (continuous_const.sub continuous_snd)).smul
          continuous_const)).add ((continuous_fst.mul continuous_snd).smul continuous_const)
      have hg_cont : Continuous g := (Complex.continuous_re.pow a).mul (Complex.continuous_im.pow b)
      exact continuous_const.mul (continuous_fst.mul (hg_cont.comp hduf))
    have hint : IntegrableOn hfun (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1)
        (volume.prod volume) := by
      have hbox : IntegrableOn hfun (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
          (volume.prod volume) :=
        hcont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
      exact hbox.mono_set (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
    have hfub := MeasureTheory.setIntegral_prod hfun hint
    rw [← Measure.volume_eq_prod] at hfub
    have hstep1 : ∫ q in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1, hfun q =
        cross2D (v₁ - v₀) (v₂ - v₀) *
          ∫ α in Set.Ioo (0 : ℝ) 1, α *
            ∫ β in Set.Ioo (0 : ℝ) 1, g (duffyTriangleMap v₀ v₁ v₂ ⟨α, β⟩) := by
      rw [hfub]
      have hinner : ∀ α : ℝ,
          (∫ β in Set.Ioo (0 : ℝ) 1, hfun (α, β)) =
            cross2D (v₁ - v₀) (v₂ - v₀) *
              (α * ∫ β in Set.Ioo (0 : ℝ) 1, g (duffyTriangleMap v₀ v₁ v₂ ⟨α, β⟩)) := by
        intro α
        simp only [hfun]
        rw [integral_const_mul, integral_const_mul]
      simp_rw [hinner, integral_const_mul]
    have hinner_eq : ∀ α : ℝ,
        (∫ β in Set.Ioo (0 : ℝ) 1, g (duffyTriangleMap v₀ v₁ v₂ ⟨α, β⟩)) =
          ∑ i : Fin (M + 1), (Quadrature.gaussLegendreUnitRule M).weights i *
            g (duffyTriangleMap v₀ v₁ v₂ ⟨α, Quadrature.gaussLegendreUnitNodes M i⟩) := by
      intro α
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le zero_le_one]
      exact monomial_poly_beta_exact M a b v₀ v₁ v₂ α hab
    have houter_eq : (∫ α in Set.Ioo (0 : ℝ) 1, α *
          ∑ i : Fin (M + 1), (Quadrature.gaussLegendreUnitRule M).weights i *
            g (duffyTriangleMap v₀ v₁ v₂ ⟨α, Quadrature.gaussLegendreUnitNodes M i⟩)) =
        ∑ i : Fin (M + 1), (Quadrature.gaussLegendreUnitRule M).weights i *
          ∑ l : Fin (M + 1),
            Quadrature.gaussLegendreUnitNodes M l *
              (Quadrature.gaussLegendreUnitRule M).weights l *
                g (duffyTriangleMap v₀ v₁ v₂
                  ⟨Quadrature.gaussLegendreUnitNodes M l,
                   Quadrature.gaussLegendreUnitNodes M i⟩) := by
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le zero_le_one]
      have hsum_fn : (fun α : ℝ ↦ α * ∑ i : Fin (M + 1),
          (Quadrature.gaussLegendreUnitRule M).weights i *
            g (duffyTriangleMap v₀ v₁ v₂ ⟨α, Quadrature.gaussLegendreUnitNodes M i⟩)) =
          fun α : ℝ ↦ ∑ i : Fin (M + 1),
            (Quadrature.gaussLegendreUnitRule M).weights i *
              (α * g (duffyTriangleMap v₀ v₁ v₂ ⟨α, Quadrature.gaussLegendreUnitNodes M i⟩)) := by
        ext α
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      rw [hsum_fn]
      have hint_term : ∀ i ∈ (Finset.univ : Finset (Fin (M + 1))),
          IntervalIntegrable (fun α : ℝ ↦ (Quadrature.gaussLegendreUnitRule M).weights i *
            (α * g (duffyTriangleMap v₀ v₁ v₂ ⟨α, Quadrature.gaussLegendreUnitNodes M i⟩)))
            volume 0 1 := by
        intro i _
        have hc : Continuous fun α : ℝ ↦ (Quadrature.gaussLegendreUnitRule M).weights i *
            (α * g (duffyTriangleMap v₀ v₁ v₂ ⟨α, Quadrature.gaussLegendreUnitNodes M i⟩)) := by
          have hduf : Continuous fun α : ℝ ↦
              duffyTriangleMap v₀ v₁ v₂ ⟨α, Quadrature.gaussLegendreUnitNodes M i⟩ := by
            rw [show (fun α : ℝ ↦ duffyTriangleMap v₀ v₁ v₂
                ⟨α, Quadrature.gaussLegendreUnitNodes M i⟩) =
                fun α : ℝ ↦ v₀ + α • ((1 - Quadrature.gaussLegendreUnitNodes M i) • (v₁ - v₀) +
                  Quadrature.gaussLegendreUnitNodes M i • (v₂ - v₀)) from
              funext fun α ↦ duffyTriangleMap_eq_smul v₀ v₁ v₂ ⟨α, _⟩]
            exact continuous_const.add (continuous_id.smul continuous_const)
          have hg_c : Continuous g :=
            (Complex.continuous_re.pow a).mul (Complex.continuous_im.pow b)
          exact continuous_const.mul (continuous_id.mul (hg_c.comp hduf))
        exact hc.intervalIntegrable 0 1
      rw [intervalIntegral_sum _ _ _ _ hint_term]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [intervalIntegral.integral_const_mul]
      congr 1
      have hma := monomial_poly_alpha_exact M a b v₀ v₁ v₂
        (Quadrature.gaussLegendreUnitNodes M i) hab
      simpa only [g, mul_assoc] using hma
    rw [hcov, hS_eq, hpre, hstep1]
    simp_rw [hinner_eq]
    rw [houter_eq, triangleDilationQuadR_apply, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hnode : duffyTriangleMap v₀ v₁ v₂
        ⟨Quadrature.gaussLegendreUnitNodes M l, Quadrature.gaussLegendreUnitNodes M i⟩ =
        triangleDilationNode M v₀ v₁ v₂ l i := by
      rw [duffyTriangleMap_eq_smul, triangleDilationNode_apply]
    rw [hnode, triangleDilationWeight_apply]
    dsimp only [g]
    ring

/-- Flattened `(M + 1) * (M + 1)` triangle dilation quadrature nodes. -/
def triangleDilationFlatNode (M : ℕ) (v₀ v₁ v₂ : ℂ) (j : Fin ((M + 1) * (M + 1))) : ℂ :=
  let p := finProdFinEquiv.symm j
  triangleDilationNode M v₀ v₁ v₂ p.1 p.2

/-- Flattened `(M + 1) * (M + 1)` triangle dilation quadrature weights. -/
def triangleDilationFlatWeight (M : ℕ) (v₀ v₁ v₂ : ℂ) (j : Fin ((M + 1) * (M + 1))) : ℝ :=
  let p := finProdFinEquiv.symm j
  triangleDilationWeight M v₀ v₁ v₂ p.1 p.2

/-- Direct Fresnel sum `fresnelDirectSum` on the flattened triangle dilation quadrature rule
coincides with `(1 / (I * lam * z)) * triangleDilationQuad`. -/
theorem fresnelDirectSum_triangleDilation_eq (M : ℕ) (lam z : ℝ) (v₀ v₁ v₂ ζ : ℂ) :
    fresnelDirectSum lam z (triangleDilationFlatNode M v₀ v₁ v₂)
        (triangleDilationFlatWeight M v₀ v₁ v₂) ζ =
      (1 / (Complex.I * lam * z)) *
        triangleDilationQuad M v₀ v₁ v₂ (fun x ↦ fresnelKernel lam z ζ x) := by
  rw [fresnelDirectSum_apply, triangleDilationQuad_apply]
  congr 1
  rw [← Fintype.sum_prod_type', ← finProdFinEquiv.sum_comp]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [triangleDilationFlatNode, triangleDilationFlatWeight, mul_comm]

end Papers.arxiv_2010_05978
