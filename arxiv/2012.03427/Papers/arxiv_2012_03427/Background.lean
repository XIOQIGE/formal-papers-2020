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

public import PaperLib.Geometry.Convex.JohnUniqueness
public import PaperLib.Geometry.Convex.NonSymmetricJohn

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Trace
import TauCeti.Analysis.Convex.Caratheodory
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Topology.Algebra.Module.Determinant

/-!
# Minimal-Volume Enclosing (Löwner) Ellipsoid and John's Inclusion Theorem

This module formalizes the minimal-volume enclosing ellipsoid (the Löwner ellipsoid) of a convex
body in a finite-dimensional real inner product space, its existence and uniqueness, its John-type
contact-point decomposition, and the Section 2 Background Theorem of Zhou Lu's note
`arXiv:2012.03427` under standard Lean axioms.

## Main declarations

- **Affine Löwner position**: `Papers.arxiv_2012_03427.IsAffineLoewnerPosition`,
  `Papers.arxiv_2012_03427.isAffineLoewnerPosition_def`,
  `Papers.arxiv_2012_03427.isAffineLoewnerPosition_iff`,
  `Papers.arxiv_2012_03427.isAffineLoewnerPosition_closedBall_one`,
  `Papers.arxiv_2012_03427.not_isAffineLoewnerPosition_closedBall_two`.
- **Minimal-volume enclosing ellipsoid**:
  `Papers.arxiv_2012_03427.IsMinimalVolumeEnclosingEllipsoid`,
  `Papers.arxiv_2012_03427.isMinimalVolumeEnclosingEllipsoid_def`,
  `Papers.arxiv_2012_03427.isMinimalVolumeEnclosingEllipsoid_iff`,
  `Papers.arxiv_2012_03427.isMinimalVolumeEnclosingEllipsoid_closedBall`,
  `Papers.arxiv_2012_03427.not_isMinimalVolumeEnclosingEllipsoid_closedBall_two`,
  `Papers.arxiv_2012_03427.isMinimalVolumeEnclosingEllipsoid_iff_exists_affineLoewnerPosition`.
- **Contact set & decomposition**: `Papers.arxiv_2012_03427.loewnerContactSet`,
  `Papers.arxiv_2012_03427.loewnerContactSet_def`,
  `Papers.arxiv_2012_03427.mem_loewnerContactSet_iff`,
  `Papers.arxiv_2012_03427.isCompact_loewnerContactSet`,
  `Papers.arxiv_2012_03427.IsAffineLoewnerPosition.exists_contact_inner_apply_add_nonneg`,
  `Papers.arxiv_2012_03427.IsAffineLoewnerPosition.exists_sum_rankOne_eq_id_and_sum_eq_zero`.
- **Existence, uniqueness, and sandwiching**:
  `Papers.arxiv_2012_03427.existsUnique_isMinimalVolumeEnclosingEllipsoid`,
  `Papers.arxiv_2012_03427.IsAffineLoewnerPosition.closedBall_inv_finrank_subset`,
  `Papers.arxiv_2012_03427.isMinimalVolumeEnclosingEllipsoid_inclusion`,
  `Papers.arxiv_2012_03427.existsUnique_isMinimalVolumeEnclosingEllipsoid_euclidean`,
  `Papers.arxiv_2012_03427.loewner_ellipsoid_inclusion_euclidean`,
  `Papers.arxiv_2012_03427.loewner_ellipsoid_sandwich_euclidean`.

## Source correspondence

Corresponds to `main.tex`, Section 2 (Background), the John/Löwner
ellipsoid sandwiching theorem ($x + \frac{1}{d} T B_d \subset X \subset x + T B_d$):
- General finite-dimensional inner product space formulation:
  `existsUnique_isMinimalVolumeEnclosingEllipsoid`, `isMinimalVolumeEnclosingEllipsoid_inclusion`.
- Specialization to `EuclideanSpace ℝ (Fin d)`:
  `existsUnique_isMinimalVolumeEnclosingEllipsoid_euclidean`,
  `loewner_ellipsoid_inclusion_euclidean`, `loewner_ellipsoid_sandwich_euclidean`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter InnerProductSpace MeasureTheory Metric Module Set Topology
open scoped InnerProductSpace Pointwise RealInnerProductSpace

namespace Papers.arxiv_2012_03427

/-! ### Private affine and volume helpers -/

private def affineEquivOfLinearEquivAdd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E ≃ₗ[ℝ] E) (c : E) : E ≃ᵃ[ℝ] E :=
  T.toAffineEquiv.trans (AffineEquiv.constVAdd ℝ E c)

private theorem affineEquivOfLinearEquivAdd_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (T : E ≃ₗ[ℝ] E) (c x : E) :
    affineEquivOfLinearEquivAdd T c x = T x + c :=
  add_comm c (T x)

private theorem affineEquiv_apply_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    (e : E ≃ᵃ[ℝ] E) (x : E) : e x = e.linear x + e 0 := by
  have h := e.map_vadd 0 x
  simpa [vadd_eq_add] using h

private theorem volumeReal_image_affineEquiv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (f : E ≃ᵃ[ℝ] E) (A : Set E) :
    volume.real (f '' A) = |(f.linear : E →ₗ[ℝ] E).det| * volume.real A := by
  have heq : f '' A = f 0 +ᵥ (f.linear '' A) := by
    ext y
    simp only [mem_image, mem_vadd_set, vadd_eq_add]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨f.linear x, ⟨x, hx, rfl⟩,
        by rw [← hxy, affineEquiv_apply_eq f x, add_comm]⟩,
      fun ⟨_, ⟨x, hx, rfl⟩, hxy⟩ ↦ ⟨x, hx,
        by rw [← hxy, affineEquiv_apply_eq f x, add_comm]⟩⟩
  rw [heq, measureReal_def, measure_vadd]
  change (volume ((f.linear : E →ₗ[ℝ] E) '' A)).toReal =
    |(f.linear : E →ₗ[ℝ] E).det| * volume.real A
  rw [volume.addHaar_image_linearMap (f.linear : E →ₗ[ℝ] E),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _), ← measureReal_def]

/-! ### Affine Löwner position -/

section AffineLoewnerPositionBasic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A subset `K` of a real normed space `E` is in *affine Löwner position* if `K` is contained in
the closed unit ball `Metric.closedBall (0 : E) 1` and the unit ball has minimal volume among all
ellipsoids containing `K`, equivalently `|A.det| ≤ 1` for every continuous affine map
`x ↦ A x + b` sending `K` into `closedBall 0 1`. -/
def IsAffineLoewnerPosition (K : Set E) : Prop :=
  K ⊆ closedBall (0 : E) 1 ∧
    ∀ (A : E →L[ℝ] E) (b : E), (∀ x ∈ K, A x + b ∈ closedBall (0 : E) 1) → |A.det| ≤ 1

/-- Definitional equality for `IsAffineLoewnerPosition`. -/
theorem isAffineLoewnerPosition_def (K : Set E) :
    IsAffineLoewnerPosition K =
      (K ⊆ closedBall (0 : E) 1 ∧
        ∀ (A : E →L[ℝ] E) (b : E), (∀ x ∈ K, A x + b ∈ closedBall (0 : E) 1) → |A.det| ≤ 1) :=
  rfl

/-- Characterization of `IsAffineLoewnerPosition`. -/
@[simp, grind =]
theorem isAffineLoewnerPosition_iff {K : Set E} :
    IsAffineLoewnerPosition K ↔
      K ⊆ closedBall (0 : E) 1 ∧
        ∀ (A : E →L[ℝ] E) (b : E), (∀ x ∈ K, A x + b ∈ closedBall (0 : E) 1) → |A.det| ≤ 1 :=
  Iff.rfl

/-- A set in affine Löwner position is contained in `closedBall 0 1`. -/
theorem IsAffineLoewnerPosition.subset_closedBall {K : Set E} (hK : IsAffineLoewnerPosition K) :
    K ⊆ closedBall (0 : E) 1 :=
  hK.1

/-- An affine map sending a set in affine Löwner position into `closedBall 0 1` has
`|A.det| ≤ 1`. -/
theorem IsAffineLoewnerPosition.abs_det_le_one {K : Set E} (hK : IsAffineLoewnerPosition K)
    {A : E →L[ℝ] E} {b : E} (h : ∀ x ∈ K, A x + b ∈ closedBall (0 : E) 1) : |A.det| ≤ 1 :=
  hK.2 A b h

/-- Every set in affine Löwner position is bounded. -/
theorem IsAffineLoewnerPosition.isBounded {K : Set E} (hK : IsAffineLoewnerPosition K) :
    Bornology.IsBounded K :=
  isBounded_closedBall.subset hK.subset_closedBall

/-- Negative witness: in any nontrivial normed space, `closedBall (0 : E) 2` is not in affine
Löwner position because it is not contained in `closedBall (0 : E) 1`. -/
theorem not_isAffineLoewnerPosition_closedBall_two [Nontrivial E] :
    ¬ IsAffineLoewnerPosition (closedBall (0 : E) 2) := by
  intro h
  obtain ⟨u, hu⟩ := exists_norm_eq (E := E) one_pos.le
  have hu2 : (2 : ℝ) • u ∈ closedBall (0 : E) 2 := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity), hu, mul_one]
  have hu1 := mem_closedBall_zero_iff.1 (h.subset_closedBall hu2)
  rw [norm_smul, Real.norm_of_nonneg (by positivity), hu, mul_one] at hu1
  norm_num at hu1

end AffineLoewnerPositionBasic

section AffineLoewnerPositionFiniteDim

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Positive witness: the closed unit ball `Metric.closedBall (0 : E) 1` is in affine Löwner
position. -/
theorem isAffineLoewnerPosition_closedBall_one :
    IsAffineLoewnerPosition (closedBall (0 : E) 1) := by
  refine ⟨Subset.rfl, fun A b hmaps ↦ ?_⟩
  have hnorm : ‖A‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_of_unit_norm zero_le_one fun x hx ↦ ?_
    have h1 : ‖A x + b‖ ≤ 1 :=
      mem_closedBall_zero_iff.1 (hmaps x (mem_closedBall_zero_iff.2 hx.le))
    have h2 : ‖A (-x) + b‖ ≤ 1 :=
      mem_closedBall_zero_iff.1 (hmaps (-x) (by rw [mem_closedBall_zero_iff, norm_neg, hx]))
    have hsub := norm_sub_le (A x + b) (A (-x) + b)
    rw [show (A x + b) - (A (-x) + b) = (2 : ℝ) • A x by rw [map_neg, two_smul]; abel,
      norm_smul, Real.norm_of_nonneg (by positivity)] at hsub
    linarith
  exact A.abs_det_le_opNorm_pow.trans ((pow_le_pow_left₀ (norm_nonneg A) hnorm _).trans_eq
    (one_pow _))

/-- Negative witness: in a nontrivial finite-dimensional space, `∅` is not in affine Löwner
position. -/
theorem not_isAffineLoewnerPosition_empty [Nontrivial E] :
    ¬ IsAffineLoewnerPosition (∅ : Set E) := by
  intro h
  have hdet := h.abs_det_le_one (A := (2 : ℝ) • ContinuousLinearMap.id ℝ E) (b := 0)
    (fun _ hx ↦ False.elim hx)
  rw [ContinuousLinearMap.det_smul, ContinuousLinearMap.det_id, mul_one,
    abs_of_nonneg (pow_nonneg (by norm_num) _)] at hdet
  have hlt : (1 : ℝ) < (2 : ℝ) ^ finrank ℝ E :=
    one_lt_pow₀ (by norm_num) (finrank_pos (R := ℝ) (M := E)).ne'
  linarith

/-- Negative witness: in a nontrivial finite-dimensional space, `closedBall (0 : E) (1 / 2)` is
not in affine Löwner position. -/
theorem not_isAffineLoewnerPosition_closedBall_half [Nontrivial E] :
    ¬ IsAffineLoewnerPosition (closedBall (0 : E) (1 / 2)) := by
  intro h
  have hdet := h.abs_det_le_one (A := (2 : ℝ) • ContinuousLinearMap.id ℝ E) (b := 0) fun x hx ↦ by
    rw [mem_closedBall_zero_iff] at hx ⊢
    simp only [_root_.smul_apply, ContinuousLinearMap.id_apply, add_zero,
      norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith
  rw [ContinuousLinearMap.det_smul, ContinuousLinearMap.det_id, mul_one,
    abs_of_nonneg (pow_nonneg (by norm_num) _)] at hdet
  have hlt : (1 : ℝ) < (2 : ℝ) ^ finrank ℝ E :=
    one_lt_pow₀ (by norm_num) (finrank_pos (R := ℝ) (M := E)).ne'
  linarith

private theorem abs_det_linearIsometryEquiv (U : E ≃ₗᵢ[ℝ] E) :
    |(U.toContinuousLinearEquiv : E →L[ℝ] E).det| = 1 := by
  have hle (V : E ≃ₗᵢ[ℝ] E) : |(V.toContinuousLinearEquiv : E →L[ℝ] E).det| ≤ 1 := by
    have hop : ‖(V.toContinuousLinearEquiv : E →L[ℝ] E)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp [V.norm_map]
    exact (V.toContinuousLinearEquiv : E →L[ℝ] E).abs_det_le_opNorm_pow.trans
      ((pow_le_pow_left₀ (norm_nonneg _) hop _).trans_eq (one_pow _))
  have hmul : (U.toContinuousLinearEquiv : E →L[ℝ] E).det *
      (U.symm.toContinuousLinearEquiv : E →L[ℝ] E).det = 1 := by
    change LinearMap.det _ * LinearMap.det _ = 1
    rw [← LinearMap.det_comp, show ((U.toContinuousLinearEquiv : E →L[ℝ] E) : E →ₗ[ℝ] E).comp
        ((U.symm.toContinuousLinearEquiv : E →L[ℝ] E) : E →ₗ[ℝ] E) = LinearMap.id by ext x; simp,
      LinearMap.det_id]
  have habs : |(U.toContinuousLinearEquiv : E →L[ℝ] E).det| *
      |(U.symm.toContinuousLinearEquiv : E →L[ℝ] E).det| = 1 := by rw [← abs_mul, hmul, abs_one]
  nlinarith [hle U, hle U.symm, abs_nonneg (U.toContinuousLinearEquiv : E →L[ℝ] E).det,
    abs_nonneg (U.symm.toContinuousLinearEquiv : E →L[ℝ] E).det]

/-- Linear isometry equivalences preserve affine Löwner position. -/
@[grind =]
theorem isAffineLoewnerPosition_image_linearIsometryEquiv_iff (U : E ≃ₗᵢ[ℝ] E) (K : Set E) :
    IsAffineLoewnerPosition (U '' K) ↔ IsAffineLoewnerPosition K := by
  have himg (V : E ≃ₗᵢ[ℝ] E) {A : Set E} (hA : IsAffineLoewnerPosition A) :
      IsAffineLoewnerPosition (V '' A) := by
    refine ⟨?_, fun S v hmaps ↦ ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      rw [mem_closedBall_zero_iff, V.norm_map]
      exact mem_closedBall_zero_iff.1 (hA.subset_closedBall hx)
    · set S' : E →L[ℝ] E := S.comp (V.toContinuousLinearEquiv : E →L[ℝ] E)
      have hmaps' : ∀ x ∈ A, S' x + v ∈ closedBall (0 : E) 1 := fun x hx ↦
        hmaps (V x) ⟨x, hx, rfl⟩
      have hdet := hA.abs_det_le_one hmaps'
      have hcomp : S'.det = S.det * (V.toContinuousLinearEquiv : E →L[ℝ] E).det :=
        LinearMap.det_comp _ _
      rwa [hcomp, abs_mul, abs_det_linearIsometryEquiv V, mul_one] at hdet
  refine ⟨fun h ↦ ?_, himg U⟩
  have h' := himg U.symm h
  rwa [← image_comp, show (U.symm : E → E) ∘ U = id by ext x; simp, image_id] at h'

end AffineLoewnerPositionFiniteDim

/-! ### Minimal-volume enclosing ellipsoids (`IsMinimalVolumeEnclosingEllipsoid`) -/

section MinimalVolumeEnclosingEllipsoid

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- `S` is a **minimal-volume enclosing ellipsoid** (Löwner ellipsoid) of `X` if `S` is an affine
ellipsoid containing `X` whose real Lebesgue volume is no greater than that of any other affine
ellipsoid containing `X`. -/
def IsMinimalVolumeEnclosingEllipsoid (X S : Set E) : Prop :=
  Convex.IsEllipsoid S ∧ X ⊆ S ∧
    ∀ S', Convex.IsEllipsoid S' → X ⊆ S' → volume.real S ≤ volume.real S'

/-- Definitional equality for `IsMinimalVolumeEnclosingEllipsoid`. -/
theorem isMinimalVolumeEnclosingEllipsoid_def (X S : Set E) :
    IsMinimalVolumeEnclosingEllipsoid X S =
      (Convex.IsEllipsoid S ∧ X ⊆ S ∧
        ∀ S', Convex.IsEllipsoid S' → X ⊆ S' → volume.real S ≤ volume.real S') :=
  rfl

/-- Characterization of `IsMinimalVolumeEnclosingEllipsoid`. -/
@[simp, grind =]
theorem isMinimalVolumeEnclosingEllipsoid_iff {X S : Set E} :
    IsMinimalVolumeEnclosingEllipsoid X S ↔
      Convex.IsEllipsoid S ∧ X ⊆ S ∧
        ∀ S', Convex.IsEllipsoid S' → X ⊆ S' → volume.real S ≤ volume.real S' :=
  Iff.rfl

/-- Every minimal-volume enclosing ellipsoid is an affine ellipsoid. -/
theorem IsMinimalVolumeEnclosingEllipsoid.isEllipsoid {X S : Set E}
    (h : IsMinimalVolumeEnclosingEllipsoid X S) : Convex.IsEllipsoid S :=
  h.1

/-- Every minimal-volume enclosing ellipsoid of `X` contains `X`. -/
theorem IsMinimalVolumeEnclosingEllipsoid.subset {X S : Set E}
    (h : IsMinimalVolumeEnclosingEllipsoid X S) : X ⊆ S :=
  h.2.1

/-- A minimal-volume enclosing ellipsoid of `X` has volume at most that of any enclosing
ellipsoid. -/
theorem IsMinimalVolumeEnclosingEllipsoid.volumeReal_le {X S S' : Set E}
    (h : IsMinimalVolumeEnclosingEllipsoid X S) (hS' : Convex.IsEllipsoid S') (hXS' : X ⊆ S') :
    volume.real S ≤ volume.real S' :=
  h.2.2 S' hS' hXS'

/-- Positive witness: every closed ball of positive radius is its own minimal-volume enclosing
ellipsoid. -/
theorem isMinimalVolumeEnclosingEllipsoid_closedBall (c : E) {r : ℝ} (hr : 0 < r) :
    IsMinimalVolumeEnclosingEllipsoid (closedBall c r) (closedBall c r) :=
  ⟨Convex.isEllipsoid_closedBall c hr, Subset.rfl, fun _ hS' hsub ↦
    measureReal_mono hsub (hS'.measure_ne_top volume)⟩

/-- Positive witness: the closed unit ball is its own minimal-volume enclosing ellipsoid. -/
theorem isMinimalVolumeEnclosingEllipsoid_closedBall_one :
    IsMinimalVolumeEnclosingEllipsoid (closedBall (0 : E) 1) (closedBall (0 : E) 1) :=
  isMinimalVolumeEnclosingEllipsoid_closedBall 0 one_pos

/-- Negative witness: in a nontrivial space, `closedBall (0 : E) 2` is not a minimal-volume
enclosing ellipsoid of `closedBall (0 : E) 1`. -/
theorem not_isMinimalVolumeEnclosingEllipsoid_closedBall_two [Nontrivial E] :
    ¬ IsMinimalVolumeEnclosingEllipsoid (closedBall (0 : E) 1) (closedBall (0 : E) 2) := by
  intro h
  have hle := h.volumeReal_le Convex.isEllipsoid_closedBall_one Subset.rfl
  have h2 : closedBall (0 : E) 2 = (2 : ℝ) • closedBall (0 : E) 1 := by
    ext y
    simp only [mem_closedBall_zero_iff, mem_smul_set]
    constructor
    · intro hy
      refine ⟨(2 : ℝ)⁻¹ • y, ?_, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg (by positivity)]; linarith
      · rw [smul_smul]; norm_num
    · rintro ⟨x, hx, rfl⟩
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]; linarith
  have hvol2 : volume.real (closedBall (0 : E) 2) =
      (2 : ℝ) ^ finrank ℝ E * volume.real (closedBall (0 : E) 1) := by
    rw [h2, measureReal_def, Measure.addHaar_smul_of_nonneg volume (by norm_num : (0 : ℝ) ≤ 2),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ← measureReal_def]
  have hpos : 0 < volume.real (closedBall (0 : E) 1) :=
    Convex.isEllipsoid_closedBall_one.measureReal_pos volume
  have hpow : (1 : ℝ) < (2 : ℝ) ^ finrank ℝ E :=
    one_lt_pow₀ (by norm_num) (finrank_pos (R := ℝ) (M := E)).ne'
  rw [hvol2] at hle
  nlinarith

/-- Minimal-volume enclosing ellipsoids are equivariant under affine equivalences. -/
@[grind =]
theorem isMinimalVolumeEnclosingEllipsoid_image_affineEquiv_iff (f : E ≃ᵃ[ℝ] E)
    (X S : Set E) :
    IsMinimalVolumeEnclosingEllipsoid (f '' X) (f '' S) ↔
      IsMinimalVolumeEnclosingEllipsoid X S := by
  have hdet_pos (g : E ≃ᵃ[ℝ] E) : 0 < |(g.linear : E →ₗ[ℝ] E).det| :=
    abs_pos.2 g.linear.isUnit_det'.ne_zero
  have himg (g : E ≃ᵃ[ℝ] E) {A B : Set E} (h : IsMinimalVolumeEnclosingEllipsoid A B) :
      IsMinimalVolumeEnclosingEllipsoid (g '' A) (g '' B) := by
    refine ⟨h.isEllipsoid.image_affineEquiv g, image_mono h.subset, fun S' hS' hAS' ↦ ?_⟩
    have hpre : A ⊆ g.symm '' S' := by
      intro x hx
      exact ⟨g x, hAS' ⟨x, hx, rfl⟩, g.symm_apply_apply x⟩
    have hle := h.volumeReal_le (hS'.image_affineEquiv g.symm) hpre
    have hS'_eq : S' = g '' (g.symm '' S') := by
      ext y
      simp only [mem_image]
      exact ⟨fun hy ↦ ⟨g.symm y, ⟨y, hy, rfl⟩, g.apply_symm_apply y⟩,
        by rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; rwa [g.apply_symm_apply]⟩
    rw [volumeReal_image_affineEquiv g B]
    conv_rhs => rw [hS'_eq, volumeReal_image_affineEquiv g (g.symm '' S')]
    exact mul_le_mul_of_nonneg_left hle (hdet_pos g).le
  refine ⟨fun h ↦ ?_, himg f⟩
  simpa [← image_comp] using himg f.symm h

/-- **Affine Löwner position equivalence.** `S` is a minimal-volume enclosing ellipsoid of `X` if
and only if an affine equivalence `e` places `e '' X` in affine Löwner position and satisfies
`S = e.symm '' closedBall 0 1`. -/
theorem isMinimalVolumeEnclosingEllipsoid_iff_exists_affineLoewnerPosition (X S : Set E) :
    IsMinimalVolumeEnclosingEllipsoid X S ↔
      ∃ e : E ≃ᵃ[ℝ] E, IsAffineLoewnerPosition (e '' X) ∧ S = e.symm '' closedBall (0 : E) 1 := by
  have hball_pos : 0 < volume.real (closedBall (0 : E) 1) :=
    Convex.isEllipsoid_closedBall_one.measureReal_pos volume
  constructor
  · rintro ⟨⟨f, rfl⟩, hfX, hmin⟩
    refine ⟨f.symm, ⟨?_, fun A b hmaps ↦ ?_⟩, by simp⟩
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨z, hz, hzx⟩ := hfX hx
      rwa [← hzx, f.symm_apply_apply]
    · by_cases hA0 : A.det = 0
      · simp [hA0]
      let Aeq : E ≃ₗ[ℝ] E := (A : E →ₗ[ℝ] E).equivOfDetNeZero hA0
      let h : E ≃ᵃ[ℝ] E := affineEquivOfLinearEquivAdd Aeq b
      let g : E ≃ᵃ[ℝ] E := h.symm.trans f
      have hgX : X ⊆ g '' closedBall (0 : E) 1 := by
        intro x hx
        have hmem : h (f.symm x) ∈ closedBall (0 : E) 1 := by
          rw [affineEquivOfLinearEquivAdd_apply]
          exact hmaps (f.symm x) ⟨x, hx, rfl⟩
        refine ⟨h (f.symm x), hmem, ?_⟩
        change f (h.symm (h (f.symm x))) = x
        rw [h.symm_apply_apply, f.apply_symm_apply]
      have hvol := hmin (g '' closedBall (0 : E) 1) ⟨g, rfl⟩ hgX
      rw [volumeReal_image_affineEquiv f, volumeReal_image_affineEquiv g] at hvol
      have hmul_le := (mul_le_mul_iff_left₀ hball_pos).1 hvol
      have hg_det : (g.linear : E →ₗ[ℝ] E).det =
          (f.linear : E →ₗ[ℝ] E).det * (Aeq.symm : E →ₗ[ℝ] E).det :=
        LinearMap.det_comp _ _
      have hA_inv : (Aeq.symm : E →ₗ[ℝ] E).det * A.det = 1 := by
        change (Aeq.symm : E →ₗ[ℝ] E).det * (Aeq : E →ₗ[ℝ] E).det = 1
        rw [← LinearMap.det_comp, show (Aeq.symm : E →ₗ[ℝ] E).comp (Aeq : E →ₗ[ℝ] E) =
          LinearMap.id by ext x; simp, LinearMap.det_id]
      have hf_pos : 0 < |(f.linear : E →ₗ[ℝ] E).det| := abs_pos.2 f.linear.isUnit_det'.ne_zero
      rw [hg_det, abs_mul] at hmul_le
      have h1 : 1 ≤ |(Aeq.symm : E →ₗ[ℝ] E).det| := (le_mul_iff_one_le_right hf_pos).1 hmul_le
      have hAabs : |(Aeq.symm : E →ₗ[ℝ] E).det| * |A.det| = 1 := by rw [← abs_mul, hA_inv, abs_one]
      have hA_pos : 0 < |A.det| := abs_pos.2 hA0
      nlinarith
  · rintro ⟨e, he, rfl⟩
    refine ⟨⟨e.symm, rfl⟩, fun x hx ↦ ?_, fun S' hS' hXf ↦ ?_⟩
    · exact ⟨e x, he.subset_closedBall ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩
    · obtain ⟨f, rfl⟩ := hS'
      let g : E ≃ᵃ[ℝ] E := e.symm.trans f.symm
      have hg_maps :
          ∀ y ∈ e '' X, (g.linear.toContinuousLinearMap) y + g 0 ∈ closedBall (0 : E) 1 := by
        rintro y ⟨x, hx, rfl⟩
        have hx' : f.symm x ∈ closedBall (0 : E) 1 := by
          obtain ⟨z, hz, hzx⟩ := hXf hx
          rwa [← hzx, f.symm_apply_apply]
        have heq : g.linear.toContinuousLinearMap (e x) + g 0 = f.symm x := by
          change (g.linear (e x) + g 0) = f.symm x
          rw [← affineEquiv_apply_eq g (e x)]
          change f.symm (e.symm (e x)) = f.symm x
          rw [e.symm_apply_apply]
        rwa [heq]
      have hdet : |(g.linear : E →ₗ[ℝ] E).det| ≤ 1 := by
        simpa [ContinuousLinearMap.det] using he.abs_det_le_one hg_maps
      have hg_det : (g.linear : E →ₗ[ℝ] E).det =
          (f.symm.linear : E →ₗ[ℝ] E).det * (e.symm.linear : E →ₗ[ℝ] E).det :=
        LinearMap.det_comp _ _
      have hf_mul : |(f.symm.linear : E →ₗ[ℝ] E).det| * |(f.linear : E →ₗ[ℝ] E).det| = 1 := by
        rw [← abs_mul, ← LinearMap.det_comp, show (f.symm.linear : E →ₗ[ℝ] E).comp
          (f.linear : E →ₗ[ℝ] E) = LinearMap.id by ext x; simp, LinearMap.det_id, abs_one]
      have hf_pos : 0 < |(f.linear : E →ₗ[ℝ] E).det| := abs_pos.2 f.linear.isUnit_det'.ne_zero
      rw [hg_det, abs_mul] at hdet
      have he_le : |(e.symm.linear : E →ₗ[ℝ] E).det| ≤ |(f.linear : E →ₗ[ℝ] E).det| := by
        calc |(e.symm.linear : E →ₗ[ℝ] E).det|
            = |(f.linear : E →ₗ[ℝ] E).det| *
                (|(f.symm.linear : E →ₗ[ℝ] E).det| * |(e.symm.linear : E →ₗ[ℝ] E).det|) := by
              rw [← mul_assoc, mul_comm |(f.linear : E →ₗ[ℝ] E).det|, hf_mul, one_mul]
          _ ≤ |(f.linear : E →ₗ[ℝ] E).det| * 1 := mul_le_mul_of_nonneg_left hdet hf_pos.le
          _ = |(f.linear : E →ₗ[ℝ] E).det| := mul_one _
      rw [volumeReal_image_affineEquiv e.symm, volumeReal_image_affineEquiv f]
      exact mul_le_mul_of_nonneg_right he_le hball_pos.le

/-- `closedBall 0 1` is a minimal-volume enclosing ellipsoid of `K` if and only if `K` is in
affine Löwner position. -/
@[grind =]
theorem isMinimalVolumeEnclosingEllipsoid_closedBall_one_iff (K : Set E) :
    IsMinimalVolumeEnclosingEllipsoid K (closedBall (0 : E) 1) ↔ IsAffineLoewnerPosition K := by
  rw [isMinimalVolumeEnclosingEllipsoid_iff_exists_affineLoewnerPosition]
  constructor
  · rintro ⟨e, he, hB⟩
    have he0 : e.symm 0 = 0 := by
      have h' : (AffineEquiv.refl ℝ E) '' closedBall (0 : E) 1 =
          e.symm '' closedBall (0 : E) 1 := by simpa using hB
      exact (Convex.IsEllipsoid.affineEquiv_zero_eq h').symm
    have he_lin : ∀ x, e.symm x = e.symm.linear x := fun x ↦ by
      simpa [he0] using affineEquiv_apply_eq e.symm x
    have hiso : ∀ x, ‖e.symm.linear x‖ = ‖x‖ := by
      have himg : e.symm.linear '' closedBall (0 : E) 1 = closedBall (0 : E) 1 := by
        have h' : e.symm.linear '' closedBall (0 : E) 1 = e.symm '' closedBall (0 : E) 1 := by
          congr 1; ext x; exact (he_lin x).symm
        exact h'.trans hB.symm
      have hnorm_le (x : E) : ‖e.symm.linear x‖ ≤ ‖x‖ := by
        by_cases hx : x = 0
        · simp [hx]
        have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx
        have hmem : e.symm.linear (‖x‖⁻¹ • x) ∈ closedBall (0 : E) 1 :=
          himg ▸ ⟨‖x‖⁻¹ • x, mem_closedBall_zero_iff.2 (by
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hxpos.le),
              inv_mul_cancel₀ hxpos.ne']), rfl⟩
        rw [mem_closedBall_zero_iff, map_smul, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.2 hxpos.le), inv_mul_le_one₀ hxpos] at hmem
        exact hmem
      have hnorm_ge (x : E) : ‖x‖ ≤ ‖e.symm.linear x‖ := by
        by_cases hx : e.symm.linear x = 0
        · have : x = 0 := e.symm.linear.injective (by simpa using hx)
          simp [this]
        have hxpos : 0 < ‖e.symm.linear x‖ := norm_pos_iff.2 hx
        have hmem :
            ‖e.symm.linear x‖⁻¹ • e.symm.linear x ∈ e.symm.linear '' closedBall (0 : E) 1 := by
          rw [himg, mem_closedBall_zero_iff, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.2 hxpos.le), inv_mul_cancel₀ hxpos.ne']
        obtain ⟨y, hy, hyx⟩ := hmem
        have : e.symm.linear (‖e.symm.linear x‖⁻¹ • x) = e.symm.linear y := by
          rw [map_smul, hyx]
        rw [← e.symm.linear.injective this, mem_closedBall_zero_iff, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.2 hxpos.le), inv_mul_le_one₀ hxpos] at hy
        exact hy
      exact fun x ↦ le_antisymm (hnorm_le x) (hnorm_ge x)
    let U : E ≃ₗᵢ[ℝ] E := { e.symm.linear with norm_map' := hiso }
    have hK : K = U '' (e '' K) := by
      ext y
      simp only [mem_image, LinearIsometryEquiv.coe_mk, U]
      constructor
      · intro hy
        refine ⟨e y, ⟨y, hy, rfl⟩, ?_⟩
        change e.symm.linear (e y) = y
        rw [← he_lin, e.symm_apply_apply]
      · rintro ⟨z, ⟨x, hx, rfl⟩, rfl⟩
        change e.symm.linear (e x) ∈ K
        rwa [← he_lin, e.symm_apply_apply]
    rw [hK, isAffineLoewnerPosition_image_linearIsometryEquiv_iff]
    exact he
  · intro hK
    exact ⟨AffineEquiv.refl ℝ E, by simpa using hK, by simp⟩

end MinimalVolumeEnclosingEllipsoid

/-! ### Löwner contact set -/

section ContactSet

variable {E : Type*} [NormedAddCommGroup E]

/-- The contact set of `K` with the unit ball: `{u : E | ‖u‖ = 1 ∧ u ∈ K}`. When `K` is in affine
Löwner position, these are the points where `K` touches the boundary of the minimal-volume
enclosing closed unit ball. -/
def loewnerContactSet (K : Set E) : Set E :=
  {u : E | ‖u‖ = 1 ∧ u ∈ K}

/-- Definitional equality for `loewnerContactSet`. -/
theorem loewnerContactSet_def (K : Set E) :
    loewnerContactSet K = {u : E | ‖u‖ = 1 ∧ u ∈ K} :=
  rfl

/-- Membership characterization of `loewnerContactSet`. -/
@[simp, grind =]
theorem mem_loewnerContactSet_iff {K : Set E} {u : E} :
    u ∈ loewnerContactSet K ↔ ‖u‖ = 1 ∧ u ∈ K :=
  Iff.rfl

/-- Every point of `loewnerContactSet K` lies on the unit sphere. -/
theorem loewnerContactSet_subset_sphere (K : Set E) :
    loewnerContactSet K ⊆ sphere (0 : E) 1 :=
  fun _ hu ↦ mem_sphere_zero_iff_norm.2 hu.1

/-- Every point of `loewnerContactSet K` belongs to `K`. -/
theorem loewnerContactSet_subset (K : Set E) : loewnerContactSet K ⊆ K :=
  fun _ hu ↦ hu.2

/-- For any compact set `K`, `loewnerContactSet K` is compact. -/
theorem isCompact_loewnerContactSet {K : Set E} (hK_comp : IsCompact K) :
    IsCompact (loewnerContactSet K) := by
  rw [show loewnerContactSet K = K ∩ sphere (0 : E) 1 by ext u; simp [and_comm]]
  exact hK_comp.inter_right isClosed_sphere

/-- In a finite-dimensional real normed space, `loewnerContactSet K` is compact whenever `K` is
closed. -/
theorem isCompact_loewnerContactSet_of_isClosed [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Set E} (hK_closed : IsClosed K) : IsCompact (loewnerContactSet K) := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  rw [show loewnerContactSet K = sphere (0 : E) 1 ∩ K by ext u; simp]
  exact (isCompact_sphere (0 : E) 1).inter_right hK_closed

/-- Positive witness: the Löwner contact set of `closedBall 0 1` is the entire unit sphere. -/
@[simp, grind =]
theorem loewnerContactSet_closedBall_one :
    loewnerContactSet (closedBall (0 : E) 1) = sphere (0 : E) 1 := by
  ext u
  simp only [mem_loewnerContactSet_iff, mem_sphere_zero_iff_norm, mem_closedBall_zero_iff]
  exact ⟨And.left, fun hu ↦ ⟨hu, hu.le⟩⟩

/-- Negative witness: the Löwner contact set of `closedBall 0 (1 / 2)` is empty. -/
@[grind =]
theorem loewnerContactSet_closedBall_half :
    loewnerContactSet (closedBall (0 : E) (1 / 2)) = ∅ := by
  ext u
  simp only [mem_loewnerContactSet_iff, mem_closedBall_zero_iff, mem_empty_iff_false, iff_false,
    not_and]
  intro hu hle
  linarith

end ContactSet

/-! ### Existence and uniqueness of the minimal-volume enclosing ellipsoid -/

section Existence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Existence of affine Löwner position.** Every bounded set `X` with nonempty interior in a
finite-dimensional real normed space can be placed into affine Löwner position by an affine
equivalence `e : E ≃ᵃ[ℝ] E`. -/
theorem exists_affineEquiv_isAffineLoewnerPosition {X : Set E} (hX_bd : Bornology.IsBounded X)
    (hX_int : (interior X).Nonempty) : ∃ e : E ≃ᵃ[ℝ] E, IsAffineLoewnerPosition (e '' X) := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have : ProperSpace (E →L[ℝ] E) := FiniteDimensional.proper ℝ _
  set ℬ : Set ((E →L[ℝ] E) × E) := {p | ∀ x ∈ X, p.1 x + p.2 ∈ closedBall (0 : E) 1}
  obtain ⟨R, hR⟩ := hX_bd.subset_closedBall 0
  set B : ℝ := max R 1
  have hB_pos : 0 < B := lt_of_lt_of_le one_pos (le_max_right R 1)
  have hp₀ : (B⁻¹ • ContinuousLinearMap.id ℝ E, (0 : E)) ∈ ℬ := fun x hx ↦ by
    rw [mem_closedBall_zero_iff, _root_.smul_apply, ContinuousLinearMap.id_apply,
      add_zero, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hB_pos.le)]
    exact (inv_mul_le_one₀ hB_pos).2
      ((mem_closedBall_zero_iff.1 (hR hx)).trans (le_max_left R 1))
  have hℬ_closed : IsClosed ℬ := by
    rw [show ℬ = ⋂ x ∈ X, {p : (E →L[ℝ] E) × E | p.1 x + p.2 ∈ closedBall (0 : E) 1} by
      ext p; simp [ℬ]]
    exact isClosed_biInter fun x _ ↦ isClosed_closedBall.preimage
      (((ContinuousLinearMap.apply ℝ E x).continuous.comp continuous_fst).add continuous_snd)
  obtain ⟨c, hc⟩ := hX_int
  obtain ⟨r', hr', hball⟩ := Metric.isOpen_iff.1 isOpen_interior c hc
  set r : ℝ := r' / 2 with hr_def
  have hr : 0 < r := half_pos hr'
  have hball_sub : closedBall c r ⊆ X := fun y hy ↦ interior_subset <| hball <| by
    rw [mem_ball]
    rw [mem_closedBall] at hy
    linarith [hr_def]
  have hc_mem : c ∈ X := hball_sub (mem_closedBall_self hr.le)
  have hℬ_sub : ℬ ⊆ closedBall (0 : (E →L[ℝ] E) × E) (max r⁻¹ (1 + r⁻¹ * ‖c‖)) := by
    rintro ⟨A, b⟩ hp
    rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff]
    have hA_norm : ‖A‖ ≤ r⁻¹ := by
      refine ContinuousLinearMap.opNorm_le_of_unit_norm (inv_nonneg.2 hr.le) fun u hu ↦ ?_
      have hplus : c + r • u ∈ X := hball_sub <| by
        rw [mem_closedBall, dist_self_add_left, norm_smul, Real.norm_of_nonneg hr.le, hu, mul_one]
      have hminus : c - r • u ∈ X := hball_sub <| by
        rw [mem_closedBall, dist_self_sub_left, norm_smul, Real.norm_of_nonneg hr.le, hu, mul_one]
      have h1 : ‖A (c + r • u) + b‖ ≤ 1 := mem_closedBall_zero_iff.1 (hp _ hplus)
      have h2 : ‖A (c - r • u) + b‖ ≤ 1 := mem_closedBall_zero_iff.1 (hp _ hminus)
      have hsub := norm_sub_le (A (c + r • u) + b) (A (c - r • u) + b)
      rw [show (A (c + r • u) + b) - (A (c - r • u) + b) = (2 * r) • A u by
          rw [map_add, map_sub, map_smul, mul_smul, two_smul]; module,
        norm_smul, Real.norm_of_nonneg (by positivity)] at hsub
      have hrA : r * ‖A u‖ ≤ 1 := by linarith
      rwa [← one_div, le_div_iff₀' hr]
    have hb_norm : ‖b‖ ≤ 1 + r⁻¹ * ‖c‖ := by
      have h1 : ‖A c + b‖ ≤ 1 := mem_closedBall_zero_iff.1 (hp c hc_mem)
      have h2 : ‖b‖ ≤ ‖A c + b‖ + ‖A c‖ := by
        calc ‖b‖ = ‖(A c + b) - A c‖ := by rw [add_sub_cancel_left]
          _ ≤ ‖A c + b‖ + ‖A c‖ := norm_sub_le _ _
      have hAc : ‖A c‖ ≤ r⁻¹ * ‖c‖ :=
        (A.le_opNorm c).trans (mul_le_mul_of_nonneg_right hA_norm (norm_nonneg c))
      linarith
    exact ⟨hA_norm.trans (le_max_left _ _), hb_norm.trans (le_max_right _ _)⟩
  obtain ⟨⟨A₀, b₀⟩, hA₀b₀, hmax⟩ :=
    ((isCompact_closedBall _ _).of_isClosed_subset hℬ_closed hℬ_sub).exists_isMaxOn ⟨_, hp₀⟩
      ((ContinuousLinearMap.continuous_det.comp continuous_fst).abs.continuousOn)
  have hpos : 0 < |A₀.det| := by
    have hle : |(B⁻¹ • ContinuousLinearMap.id ℝ E).det| ≤ |A₀.det| := hmax hp₀
    rw [ContinuousLinearMap.det_smul, ContinuousLinearMap.det_id, mul_one,
      abs_of_nonneg (pow_nonneg (inv_nonneg.2 hB_pos.le) _)] at hle
    exact (pow_pos (inv_pos.2 hB_pos) _).trans_le hle
  let Aeq : E ≃L[ℝ] E := A₀.toContinuousLinearEquivOfDetNeZero (abs_pos.1 hpos)
  let e : E ≃ᵃ[ℝ] E := Aeq.toAffineEquiv.trans (AffineEquiv.constVAdd ℝ E b₀)
  have he_apply (x : E) : e x = A₀ x + b₀ := add_comm b₀ (A₀ x)
  refine ⟨e, fun _ ⟨x, hx, hxy⟩ ↦ ?_, fun A b hmaps ↦ ?_⟩
  · rw [← hxy, he_apply]
    exact hA₀b₀ x hx
  · have hcomp_mem : (A.comp A₀, A b₀ + b) ∈ ℬ := fun x hx ↦ by
      have hmem := hmaps (e x) ⟨x, hx, rfl⟩
      simpa only [ContinuousLinearMap.comp_apply, he_apply, map_add, add_assoc] using hmem
    have hle : |(A.comp A₀).det| ≤ |A₀.det| := hmax hcomp_mem
    rw [show (A.comp A₀).det = A.det * A₀.det from LinearMap.det_comp _ _, abs_mul] at hle
    exact (mul_le_iff_le_one_left hpos).1 hle

end Existence

section Uniqueness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Existence of a minimal-volume enclosing ellipsoid.** Every bounded set `X` with nonempty
interior in a finite-dimensional real inner product space admits a minimal-volume enclosing
ellipsoid. -/
theorem exists_isMinimalVolumeEnclosingEllipsoid [MeasurableSpace E] [BorelSpace E] {X : Set E}
    (hX_bd : Bornology.IsBounded X) (hX_int : (interior X).Nonempty) :
    ∃ S, IsMinimalVolumeEnclosingEllipsoid X S := by
  obtain ⟨e, he⟩ := exists_affineEquiv_isAffineLoewnerPosition hX_bd hX_int
  exact ⟨e.symm '' closedBall (0 : E) 1,
    (isMinimalVolumeEnclosingEllipsoid_iff_exists_affineLoewnerPosition X _).2 ⟨e, he, rfl⟩⟩

/-- Right polar-decomposition helper: for any linear equivalence `A : E ≃ₗ[ℝ] E`, there exist an
orthonormal basis `b : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E`, positive eigenvalues `μ`, a
symmetric linear map `P : E →ₗ[ℝ] E` diagonalized in `b` with `P (b i) = μ i • b i`, and a
linear isometry equivalence `V : E ≃ₗᵢ[ℝ] E` such that `A x = V (P x)` and
`∏ i, μ i = |(A : E →ₗ[ℝ] E).det|`. -/
private theorem exists_linearIsometryEquiv_comp_pos_diag (A : E ≃ₗ[ℝ] E) :
    ∃ (b : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E) (μ : Fin (finrank ℝ E) → ℝ)
      (P : E →ₗ[ℝ] E) (V : E ≃ₗᵢ[ℝ] E),
      (∀ i, 0 < μ i) ∧ (∀ i, P (b i) = μ i • b i) ∧
      (∀ x, A x = V (P x)) ∧ (∏ i, μ i) = |(A : E →ₗ[ℝ] E).det| := by
  let Aₗ : E →ₗ[ℝ] E := A
  let Q : E →ₗ[ℝ] E := Aₗ.adjoint ∘ₗ Aₗ
  have hQ_symm : Q.IsSymmetric := fun x y ↦ by
    simp only [Q, LinearMap.coe_comp, Function.comp_apply]
    rw [Aₗ.adjoint_inner_right, ← Aₗ.adjoint_inner_left]
  have hQ_pos : ∀ x ≠ 0, 0 < ⟪x, Q x⟫_ℝ := fun x hx ↦ by
    simp only [Q, LinearMap.coe_comp, Function.comp_apply]
    rw [Aₗ.adjoint_inner_right, real_inner_self_eq_norm_sq]
    exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr
      (show Aₗ x ≠ 0 from fun h ↦ hx (A.injective (by simpa [Aₗ] using h))))
  let b := hQ_symm.eigenvectorBasis rfl
  let lam := hQ_symm.eigenvalues rfl
  have hlam_pos : ∀ i, 0 < lam i := fun i ↦
    eigenvalue_pos_of_pos (hQ_symm.hasEigenvalue_eigenvalues rfl i) hQ_pos
  let μ : Fin (finrank ℝ E) → ℝ := fun i ↦ √(lam i)
  have hμ_pos : ∀ i, 0 < μ i := fun i ↦ Real.sqrt_pos.2 (hlam_pos i)
  let P : E →ₗ[ℝ] E := ∑ i, μ i • ((rankOne ℝ (b i) (b i) : E →L[ℝ] E) : E →ₗ[ℝ] E)
  let Pinv : E →ₗ[ℝ] E := ∑ i, (μ i)⁻¹ • ((rankOne ℝ (b i) (b i) : E →L[ℝ] E) : E →ₗ[ℝ] E)
  have hP_b (j : Fin (finrank ℝ E)) : P (b j) = μ j • b j := by
    simp only [P, LinearMap.sum_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
      rankOne_apply]
    rw [Finset.sum_eq_single j]
    · simp [b.orthonormal.1 j]
    · intro i _ hij; simp [b.orthonormal.2 hij]
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
  have hPinv_b (j : Fin (finrank ℝ E)) : Pinv (b j) = (μ j)⁻¹ • b j := by
    simp only [Pinv, LinearMap.sum_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
      rankOne_apply]
    rw [Finset.sum_eq_single j]
    · simp [b.orthonormal.1 j]
    · intro i _ hij; simp [b.orthonormal.2 hij]
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
  have hP_Pinv : P ∘ₗ Pinv = LinearMap.id := by
    refine b.toBasis.ext fun j ↦ ?_
    simp [hPinv_b j, hP_b j, smul_smul, (hμ_pos j).ne']
  have hPinv_P : Pinv ∘ₗ P = LinearMap.id := by
    refine b.toBasis.ext fun j ↦ ?_
    simp [hP_b j, hPinv_b j, smul_smul, (hμ_pos j).ne']
  have hP_sq : P ∘ₗ P = Q := by
    refine b.toBasis.ext fun j ↦ ?_
    have hQb : Q (b j) = lam j • b j := hQ_symm.apply_eigenvectorBasis rfl j
    simp only [LinearMap.coe_comp, Function.comp_apply, OrthonormalBasis.coe_toBasis,
      hP_b j, map_smul, smul_smul, hQb]
    rw [Real.mul_self_sqrt (hlam_pos j).le]
  have hP_symm : P.IsSymmetric := by
    refine LinearMap.isSymmetric_sum _ fun i _ ↦ ?_
    intro x y
    simp only [LinearMap.smul_apply, ContinuousLinearMap.coe_coe, rankOne_apply,
      inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    rw [real_inner_comm (b i) x]
    ring
  let Vₗ : E →ₗ[ℝ] E := Aₗ ∘ₗ Pinv
  have hV_norm (y : E) : ‖Vₗ y‖ = ‖y‖ := by
    have hsq : ‖Vₗ y‖ ^ 2 = ‖y‖ ^ 2 := by
      calc ‖Vₗ y‖ ^ 2 = ⟪Aₗ (Pinv y), Aₗ (Pinv y)⟫_ℝ := by
            rw [real_inner_self_eq_norm_sq]; rfl
        _ = ⟪Pinv y, Q (Pinv y)⟫_ℝ := by
            rw [← Aₗ.adjoint_inner_right]; rfl
        _ = ⟪Pinv y, P (P (Pinv y))⟫_ℝ := by
            have := LinearMap.congr_fun hP_sq (Pinv y)
            simpa using congrArg (fun z ↦ ⟪Pinv y, z⟫_ℝ) this.symm
        _ = ⟪Pinv y, P y⟫_ℝ := by
            have := LinearMap.congr_fun hP_Pinv y
            simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_apply] at this
            rw [this]
        _ = ⟪P (Pinv y), y⟫_ℝ := (hP_symm (Pinv y) y).symm
        _ = ⟪y, y⟫_ℝ := by
            have := LinearMap.congr_fun hP_Pinv y
            simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_apply] at this
            rw [this]
        _ = ‖y‖ ^ 2 := real_inner_self_eq_norm_sq y
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq
  have hV_inj : Function.Injective Vₗ :=
    (injective_iff_map_eq_zero Vₗ).2 fun y hy ↦ by
      have := hV_norm y
      rw [hy, norm_zero] at this
      exact norm_eq_zero.1 this.symm
  let Veq : E ≃ₗ[ℝ] E := LinearEquiv.ofInjectiveEndo Vₗ hV_inj
  let V : E ≃ₗᵢ[ℝ] E := { Veq with norm_map' := hV_norm }
  have hAVP (x : E) : A x = V (P x) := by
    change Aₗ x = Vₗ (P x)
    have := LinearMap.congr_fun hPinv_P x
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_apply] at this
    change Aₗ x = Aₗ (Pinv (P x))
    rw [this]
  have hP_det : P.det = ∏ i, μ i := by
    rw [← LinearMap.det_toMatrix b.toBasis]
    have hmat : LinearMap.toMatrix b.toBasis b.toBasis P = Matrix.diagonal μ := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [LinearMap.toMatrix_apply, hP_b i]
      · simp [hij, LinearMap.toMatrix_apply, hP_b j]
    rw [hmat, Matrix.det_diagonal]
  have hV_det : |(V.toLinearEquiv : E →ₗ[ℝ] E).det| = 1 :=
    abs_det_linearIsometryEquiv V
  have hdet : ∏ i, μ i = |(A : E →ₗ[ℝ] E).det| := by
    have hAVP_lin : (A : E →ₗ[ℝ] E) = (V.toLinearEquiv : E →ₗ[ℝ] E) ∘ₗ P := by
      ext x; exact hAVP x
    rw [← hP_det, hAVP_lin, LinearMap.det_comp, abs_mul, hV_det, one_mul,
      abs_of_pos (hP_det ▸ Finset.prod_pos fun i _ ↦ hμ_pos i)]
  exact ⟨b, μ, P, V, hμ_pos, hP_b, hAVP, hdet⟩

/-- **Uniqueness of the minimal-volume enclosing ellipsoid.** Any two minimal-volume enclosing
ellipsoids of a set `X` with nonempty interior in a finite-dimensional real inner product space
coincide. -/
theorem IsMinimalVolumeEnclosingEllipsoid.eq_of_isMinimalVolumeEnclosingEllipsoid
    [MeasurableSpace E] [BorelSpace E] {X S₁ S₂ : Set E} (hX_int : (interior X).Nonempty)
    (h₁ : IsMinimalVolumeEnclosingEllipsoid X S₁)
    (h₂ : IsMinimalVolumeEnclosingEllipsoid X S₂) : S₁ = S₂ := by
  rcases subsingleton_or_nontrivial E with hsub | hnontriv
  · obtain ⟨x₁, hx₁⟩ := h₁.isEllipsoid.nonempty
    obtain ⟨x₂, hx₂⟩ := h₂.isEllipsoid.nonempty
    ext y
    exact ⟨fun _ ↦ (Subsingleton.elim y x₂) ▸ hx₂, fun _ ↦ (Subsingleton.elim y x₁) ▸ hx₁⟩
  obtain ⟨e₁, he₁, rfl⟩ :=
    (isMinimalVolumeEnclosingEllipsoid_iff_exists_affineLoewnerPosition X S₁).1 h₁
  let K : Set E := e₁ '' X
  let S₂' : Set E := e₁ '' S₂
  have hK_int : (interior K).Nonempty := by
    obtain ⟨p, hp⟩ := hX_int
    let h : E ≃ₜ E := e₁.toContinuousAffineEquiv.toHomeomorph
    exact ⟨h p, h.image_interior X ▸ ⟨p, hp, rfl⟩⟩
  have h₂' : IsMinimalVolumeEnclosingEllipsoid K S₂' :=
    (isMinimalVolumeEnclosingEllipsoid_image_affineEquiv_iff e₁ X S₂).2 h₂
  suffices h : closedBall (0 : E) 1 = S₂' by
    calc e₁.symm '' closedBall (0 : E) 1 = e₁.symm '' S₂' := by rw [h]
      _ = S₂ := by simp [S₂', ← image_comp]
  have h₁' : IsMinimalVolumeEnclosingEllipsoid K (closedBall (0 : E) 1) :=
    (isMinimalVolumeEnclosingEllipsoid_closedBall_one_iff K).2 he₁
  have hvol_eq : volume.real S₂' = volume.real (closedBall (0 : E) 1) :=
    le_antisymm (h₂'.volumeReal_le h₁'.isEllipsoid h₁'.subset)
      (h₁'.volumeReal_le h₂'.isEllipsoid h₂'.subset)
  obtain ⟨e₂, he₂, hS₂'⟩ :=
    (isMinimalVolumeEnclosingEllipsoid_iff_exists_affineLoewnerPosition K S₂').1 h₂'
  let A : E ≃ₗ[ℝ] E := e₂.linear
  let b₀ : E := e₂ 0
  have he₂_eq (x : E) : e₂ x = A x + b₀ := affineEquiv_apply_eq e₂ x
  have hdet_eq : |(A : E →ₗ[ℝ] E).det| = 1 := by
    have hball_pos : 0 < volume.real (closedBall (0 : E) 1) :=
      Convex.isEllipsoid_closedBall_one.measureReal_pos volume
    have hsymm_det : |(e₂.symm.linear : E →ₗ[ℝ] E).det| = 1 := by
      have hv := hvol_eq
      rw [hS₂', volumeReal_image_affineEquiv e₂.symm] at hv
      exact mul_right_cancel₀ hball_pos.ne' (hv.trans (one_mul _).symm)
    have hmul : (A : E →ₗ[ℝ] E).det * (e₂.symm.linear : E →ₗ[ℝ] E).det = 1 := by
      rw [← LinearMap.det_comp, show (A : E →ₗ[ℝ] E).comp
        (e₂.symm.linear : E →ₗ[ℝ] E) = LinearMap.id by ext x; simp [A], LinearMap.det_id]
    have habs := congrArg abs hmul
    rw [abs_mul, hsymm_det, mul_one, abs_one] at habs
    exact habs
  obtain ⟨b, μ, P, V, hμ_pos, hP_b, hAVP, hμ_prod⟩ := exists_linearIsometryEquiv_comp_pos_diag A
  have hμ_prod_one : ∏ i, μ i = 1 := hμ_prod.trans hdet_eq
  let c : E := V.symm b₀
  have hK_norm {x : E} (hx : x ∈ K) : ‖x‖ ≤ 1 :=
    mem_closedBall_zero_iff.1 (he₁.subset_closedBall hx)
  have hKP_norm {x : E} (hx : x ∈ K) : ‖P x + c‖ ≤ 1 := by
    have he₂x : ‖e₂ x‖ ≤ 1 := mem_closedBall_zero_iff.1 (he₂.subset_closedBall ⟨x, hx, rfl⟩)
    have hVeq : e₂ x = V (P x + c) := by
      rw [he₂_eq, hAVP, map_add]
      congr 1
      exact (V.apply_symm_apply b₀).symm
    rwa [hVeq, V.norm_map] at he₂x
  -- Step A: show `P = id`, i.e., `μ i = 1` for all `i`.
  let M : E →L[ℝ] E := ((1 / 2 : ℝ) • (LinearMap.id + P)).toContinuousLinearMap
  have hM_maps : ∀ x ∈ K, M x + (1 / 2 : ℝ) • c ∈ closedBall (0 : E) 1 := by
    intro x hx
    rw [mem_closedBall_zero_iff]
    have hsum : M x + (1 / 2 : ℝ) • c = (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (P x + c) := by
      simp only [M, LinearMap.coe_toContinuousLinearMap', LinearMap.smul_apply, LinearMap.add_apply,
        LinearMap.id_apply, smul_add]
      abel
    rw [hsum]
    calc ‖(1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (P x + c)‖
        ≤ ‖(1 / 2 : ℝ) • x‖ + ‖(1 / 2 : ℝ) • (P x + c)‖ := norm_add_le _ _
      _ = (1 / 2 : ℝ) * ‖x‖ + (1 / 2 : ℝ) * ‖P x + c‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
      _ ≤ (1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * 1 := by gcongr; exacts [hK_norm hx, hKP_norm hx]
      _ = 1 := by norm_num
  have hM_det : |M.det| ≤ 1 := he₁.abs_det_le_one hM_maps
  have hM_det_eq : M.det = ∏ i, ((1 + μ i) / 2) := by
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b.toBasis]
    have hmat : LinearMap.toMatrix b.toBasis b.toBasis (M : E →ₗ[ℝ] E) =
        Matrix.diagonal fun i ↦ (1 + μ i) / 2 := by
      ext i j
      have hMj : (M : E →ₗ[ℝ] E) (b j) = ((1 + μ j) / 2) • b j := by
        change (1 / 2 : ℝ) • (b j + P (b j)) = ((1 + μ j) / 2) • b j
        rw [hP_b j]
        module
      by_cases hij : i = j
      · subst hij; simp [LinearMap.toMatrix_apply, hMj]
      · simp [hij, LinearMap.toMatrix_apply, hMj]
    rw [hmat, Matrix.det_diagonal]
  have hM_pos : 0 < M.det := hM_det_eq ▸ Finset.prod_pos fun i _ ↦ by linarith [hμ_pos i]
  rw [hM_det_eq, abs_of_pos (hM_det_eq ▸ hM_pos)] at hM_det
  have hsqrt_le (i : Fin (finrank ℝ E)) : √(μ i) ≤ (1 + μ i) / 2 := by
    have hsq : (√(μ i)) ^ 2 ≤ ((1 + μ i) / 2) ^ 2 := by
      rw [Real.sq_sqrt (hμ_pos i).le]
      nlinarith [sq_nonneg (1 - μ i)]
    nlinarith [Real.sqrt_nonneg (μ i), hμ_pos i]
  have hsqrt_prod : ∏ i, √(μ i) = 1 := by
    rw [← Real.sqrt_prod Finset.univ fun i _ ↦ (hμ_pos i).le, hμ_prod_one, Real.sqrt_one]
  have hμ_eq_one : ∀ i, μ i = 1 := by
    intro i
    by_contra hne
    have hlt_i : √(μ i) < (1 + μ i) / 2 := by
      refine lt_of_le_of_ne (hsqrt_le i) fun heq ↦ hne ?_
      have hsq := congrArg (· ^ 2) heq
      rw [Real.sq_sqrt (hμ_pos i).le] at hsq
      nlinarith [sq_nonneg (μ i - 1)]
    have hprod_lt := Finset.prod_lt_prod₀ (s := Finset.univ)
      (fun j _ ↦ Real.sqrt_pos.2 (hμ_pos j)) (fun j _ ↦ hsqrt_le j) ⟨i, Finset.mem_univ i, hlt_i⟩
    linarith
  have hP_id : P = LinearMap.id := by
    refine b.toBasis.ext fun i ↦ ?_
    simp [hP_b i, hμ_eq_one i]
  -- Step B: show `c = 0`.
  have hc_zero : c = 0 := by
    by_contra hc_ne
    have hpar (x : E) (hx : x ∈ K) :
        ‖x + (1 / 2 : ℝ) • c‖ ^ 2 ≤ 1 - ‖(1 / 2 : ℝ) • c‖ ^ 2 := by
      have hlaw := parallelogram_law_with_norm ℝ (x + (1 / 2 : ℝ) • c) ((1 / 2 : ℝ) • c)
      have hadd : (x + (1 / 2 : ℝ) • c) + (1 / 2 : ℝ) • c = x + c := by module
      have hsub : (x + (1 / 2 : ℝ) • c) - (1 / 2 : ℝ) • c = x := by module
      rw [hadd, hsub, sq, sq, sq, sq] at hlaw
      have h1 : ‖x‖ ^ 2 ≤ 1 := by nlinarith [hK_norm hx, norm_nonneg x]
      have h2 : ‖x + c‖ ^ 2 ≤ 1 := by
        have hxPc : P x + c = x + c := by rw [hP_id, LinearMap.id_apply]
        have := hKP_norm hx
        rw [hxPc] at this
        nlinarith [norm_nonneg (x + c)]
      linarith
    obtain ⟨p, hp⟩ := hK_int
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior p hp
    obtain ⟨u, hu⟩ := exists_norm_eq (E := E) one_pos.le
    have hpK : p ∈ K := interior_subset hp
    have hpuK : p + (ε / 2) • u ∈ K := interior_subset <| hball <| by
      rw [mem_ball, dist_self_add_left, norm_smul, Real.norm_of_nonneg (by positivity), hu, mul_one]
      linarith
    have hx₀_pos : ∃ x₀ ∈ K, 0 < ‖x₀ + (1 / 2 : ℝ) • c‖ := by
      by_cases hp0 : p + (1 / 2 : ℝ) • c = 0
      · refine ⟨p + (ε / 2) • u, hpuK, norm_pos_iff.2 fun hq0 ↦ ?_⟩
        have hdiff : (ε / 2) • u = 0 := by
          calc (ε / 2) • u = (p + (ε / 2) • u + (1 / 2 : ℝ) • c) - (p + (1 / 2 : ℝ) • c) := by
                abel
            _ = 0 := by rw [hp0, hq0, sub_zero]
        have hnorm0 := congrArg norm hdiff
        rw [norm_smul, Real.norm_of_nonneg (by positivity), hu, mul_one, norm_zero] at hnorm0
        linarith
      · exact ⟨p, hpK, norm_pos_iff.2 hp0⟩
    obtain ⟨x₀, hx₀, hx₀_pos⟩ := hx₀_pos
    have hpos_r2 : 0 < 1 - ‖(1 / 2 : ℝ) • c‖ ^ 2 := lt_of_lt_of_le (sq_pos_of_pos hx₀_pos)
      (hpar x₀ hx₀)
    set r : ℝ := √(1 - ‖(1 / 2 : ℝ) • c‖ ^ 2) with hr_def
    have hr_pos : 0 < r := Real.sqrt_pos.2 hpos_r2
    have hr_sq : r ^ 2 = 1 - ‖(1 / 2 : ℝ) • c‖ ^ 2 := Real.sq_sqrt hpos_r2.le
    have hc_half_pos : 0 < ‖(1 / 2 : ℝ) • c‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      exact mul_pos (by norm_num) (norm_pos_iff.2 hc_ne)
    have hr_lt_one : r < 1 := by
      nlinarith [sq_pos_of_pos hc_half_pos]
    have hmaps : ∀ x ∈ K,
        (r⁻¹ • ContinuousLinearMap.id ℝ E) x + r⁻¹ • ((1 / 2 : ℝ) • c) ∈
          closedBall (0 : E) 1 := by
      intro x hx
      rw [mem_closedBall_zero_iff, _root_.smul_apply, ContinuousLinearMap.id_apply,
        ← smul_add, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr_pos.le)]
      have hnorm_r : ‖x + (1 / 2 : ℝ) • c‖ ≤ r := by
        nlinarith [hpar x hx, norm_nonneg (x + (1 / 2 : ℝ) • c)]
      rw [inv_mul_le_iff₀ hr_pos, mul_one]
      exact hnorm_r
    have hdet := he₁.abs_det_le_one hmaps
    rw [ContinuousLinearMap.det_smul, ContinuousLinearMap.det_id, mul_one,
      abs_of_nonneg (pow_nonneg (inv_nonneg.2 hr_pos.le) _)] at hdet
    have hinv_gt : 1 < r⁻¹ := (one_lt_inv₀ hr_pos).2 hr_lt_one
    have hpow_gt : 1 < r⁻¹ ^ finrank ℝ E :=
      one_lt_pow₀ hinv_gt (finrank_pos (R := ℝ) (M := E)).ne'
    linarith
  have he₂_iso (x : E) : e₂ x = V x := by
    rw [he₂_eq, hAVP, hP_id, LinearMap.id_apply]
    have hb₀ : b₀ = 0 := by
      have := congrArg V hc_zero
      simpa [c] using this
    rw [hb₀, add_zero]
  have he₂_symm_iso (y : E) : e₂.symm y = V.symm y := by
    apply e₂.injective
    rw [e₂.apply_symm_apply, he₂_iso, V.apply_symm_apply]
  rw [hS₂']
  ext y
  simp only [mem_image, mem_closedBall_zero_iff]
  constructor
  · intro hy
    refine ⟨V y, by rwa [V.norm_map], ?_⟩
    rw [he₂_symm_iso, V.symm_apply_apply]
  · rintro ⟨x, hx, rfl⟩
    rwa [he₂_symm_iso, V.symm.norm_map]

/-- **Existence and uniqueness of the minimal-volume enclosing ellipsoid.** Every convex body
in a finite-dimensional real inner product space admits a unique minimal-volume enclosing
ellipsoid. -/
theorem existsUnique_isMinimalVolumeEnclosingEllipsoid [MeasurableSpace E] [BorelSpace E]
    {X : Set E} (hX : Convex.IsConvexBody X) :
    ∃! S, IsMinimalVolumeEnclosingEllipsoid X S := by
  obtain ⟨S, hS⟩ := exists_isMinimalVolumeEnclosingEllipsoid hX.isBounded hX.nonempty_interior
  exact ⟨S, hS, fun S' hS' ↦ hS'.eq_of_isMinimalVolumeEnclosingEllipsoid hX.nonempty_interior hS⟩

end Uniqueness

/-! ### First-order optimality and John decomposition on `loewnerContactSet` -/

section LoewnerDecomposition

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- If a continuous function `φ : E → ℝ` is strictly negative on `loewnerContactSet K` for a
compact set `K ⊆ closedBall 0 1`, then there exist `s > 0` and `r > 0` such that `φ u < -s` on
`loewnerContactSet K` and `‖x‖ ≤ 1 - r` for every `x ∈ K` with `-s ≤ φ x`. -/
private theorem exists_norm_gap {K : Set E} (hK_comp : IsCompact K)
    (hK : IsAffineLoewnerPosition K) {φ : E → ℝ} (hφ : Continuous φ)
    (hneg : ∀ u ∈ loewnerContactSet K, φ u < 0) :
    ∃ s r : ℝ, 0 < s ∧ 0 < r ∧ ∀ x ∈ K, -s ≤ φ x → ‖x‖ ≤ 1 - r := by
  obtain ⟨s, hs, hsC⟩ : ∃ s : ℝ, 0 < s ∧ ∀ u ∈ loewnerContactSet K, φ u < -s := by
    rcases (loewnerContactSet K).eq_empty_or_nonempty with hC₀ | hCne
    · exact ⟨1, one_pos, fun u hu ↦ by simp [hC₀] at hu⟩
    · obtain ⟨u₀, hu₀, hmax⟩ := (isCompact_loewnerContactSet hK_comp).exists_isMaxOn hCne
        hφ.continuousOn
      exact ⟨-φ u₀ / 2, by linarith [hneg u₀ hu₀], fun u hu ↦ by
        have : φ u ≤ φ u₀ := hmax hu; linarith [hneg u₀ hu₀]⟩
  set K' : Set E := K ∩ {x | -s ≤ φ x}
  have hK' : IsCompact K' := hK_comp.inter_right (isClosed_le continuous_const hφ)
  rcases K'.eq_empty_or_nonempty with hK'₀ | hK'ne
  · exact ⟨s, 1 / 2, hs, by norm_num, fun x hx hφx ↦ by
      have : x ∈ K' := ⟨hx, hφx⟩; simp [hK'₀] at this⟩
  · obtain ⟨x₀, ⟨hx₀K, hx₀φ⟩, hmax⟩ := hK'.exists_isMaxOn hK'ne continuous_norm.continuousOn
    have hx₀_le : ‖x₀‖ ≤ 1 := mem_closedBall_zero_iff.1 (hK.subset_closedBall hx₀K)
    have hx₀_lt : ‖x₀‖ < 1 := lt_of_le_of_ne hx₀_le fun heq ↦ by
      have hx₀C : x₀ ∈ loewnerContactSet K := ⟨heq, hx₀K⟩
      have : -s ≤ φ x₀ := hx₀φ
      linarith [hsC x₀ hx₀C]
    refine ⟨s, 1 - ‖x₀‖, hs, by linarith, fun x hx hφx ↦ ?_⟩
    have : ‖x‖ ≤ ‖x₀‖ := hmax ⟨hx, hφx⟩
    linarith

/-- **First-order optimality of affine Löwner position.** If a compact set `K` is in affine
Löwner position in a nontrivial finite-dimensional real inner product space, then for every
operator `H : E →L[ℝ] E` with `0 ≤ trace H` and every vector `v : E`, some contact point
`u ∈ loewnerContactSet K` satisfies `0 ≤ ⟪u, H u⟫ + ⟪v, u⟫`. -/
theorem IsAffineLoewnerPosition.exists_contact_inner_apply_add_nonneg [Nontrivial E] {K : Set E}
    (hK_comp : IsCompact K) (hK : IsAffineLoewnerPosition K)
    (H : E →L[ℝ] E) (hH : 0 ≤ LinearMap.trace ℝ E H) (v : E) :
    ∃ u ∈ loewnerContactSet K, 0 ≤ ⟪u, H u⟫_ℝ + ⟪v, u⟫_ℝ := by
  by_contra! hneg
  set φ : E → ℝ := fun x ↦ ⟪x, H x⟫_ℝ + ⟪v, x⟫_ℝ
  obtain ⟨s, r, hs, hr, hrK⟩ := exists_norm_gap hK_comp hK (by fun_prop : Continuous φ) hneg
  obtain ⟨P, hP⟩ := ContinuousLinearMap.exists_le_norm_det_id_sub_smul (-H)
  have hsmall (M L : ℝ) (hL : 0 < L) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ * M < L :=
    nhdsWithin_le_nhds (((continuous_id.mul continuous_const).tendsto' 0 0
      (zero_mul M)).eventually (gt_mem_nhds hL))
  obtain ⟨δ, ⟨⟨⟨⟨hδ₁, hδ₂⟩, hδ₃⟩, hδ₄⟩, hδ₅⟩, hδ⟩ :=
    ((((hsmall 1 1 one_pos).and (hsmall (s / 2) 1 one_pos)).and
      (hsmall (‖H‖ + ‖v‖ + s / 2) r hr)).and
      (hsmall ((‖H‖ + ‖v‖) ^ 2) s hs)).and
      (hsmall P (s / 2) (half_pos hs)) |>.and self_mem_nhdsWithin |>.exists
  replace hδ₁ : δ < 1 := by simpa using hδ₁
  set c : ℝ := 1 - δ * (s / 2) with hc_def
  have hc : 0 < c := by linarith
  set A : E →L[ℝ] E := c⁻¹ • (ContinuousLinearMap.id ℝ E + δ • H)
  set b : E := c⁻¹ • (δ • v)
  have hmaps : ∀ x ∈ K, A x + b ∈ closedBall (0 : E) 1 := by
    intro x hx
    have hx_norm : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.1 (hK.subset_closedBall hx)
    have hpert : ‖H x + v‖ ≤ ‖H‖ + ‖v‖ := by
      have hHx : ‖H x‖ ≤ ‖H‖ := by
        simpa only [mul_one] using (H.le_opNorm x).trans
          (mul_le_mul_of_nonneg_left hx_norm (norm_nonneg H))
      exact (norm_add_le _ _).trans (add_le_add hHx le_rfl)
    have hstep : ‖x + δ • (H x + v)‖ ≤ c := by
      by_cases hcase : φ x < -s
      · have hsq : ‖x + δ • (H x + v)‖ ^ 2 ≤ c ^ 2 := by
          rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg hδ.le, mul_pow]
          have hφ_eq : ⟪x, H x + v⟫_ℝ = φ x := by
            dsimp [φ]
            rw [inner_add_right, real_inner_comm x v]
          have h1 : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
          have h2 : δ ^ 2 * ‖H x + v‖ ^ 2 ≤ δ ^ 2 * (‖H‖ + ‖v‖) ^ 2 := by gcongr
          have h3 : 2 * δ * ⟪x, H x + v⟫_ℝ ≤ -2 * δ * s := by
            rw [hφ_eq]; nlinarith [mul_lt_mul_of_pos_left hcase hδ]
          have h4 : δ ^ 2 * (‖H‖ + ‖v‖) ^ 2 < δ * s := by
            nlinarith [mul_lt_mul_of_pos_left hδ₄ hδ]
          rw [hc_def]
          nlinarith [sq_nonneg (δ * (s / 2))]
        exact (pow_le_pow_iff_left₀ (norm_nonneg _) hc.le two_ne_zero).1 hsq
      · have htri : ‖x + δ • (H x + v)‖ ≤ ‖x‖ + δ * ‖H x + v‖ :=
          (norm_add_le _ _).trans (by rw [norm_smul, Real.norm_of_nonneg hδ.le])
        have hx_gap : ‖x‖ ≤ 1 - r := hrK x hx (not_lt.1 hcase)
        have hδ_le : δ * ‖H x + v‖ ≤ δ * (‖H‖ + ‖v‖) := by gcongr
        rw [hc_def]
        linarith
    rw [mem_closedBall_zero_iff]
    have hAxb : A x + b = c⁻¹ • (x + δ • (H x + v)) := by
      simp only [A, b, _root_.smul_apply, _root_.add_apply,
        ContinuousLinearMap.id_apply, smul_add]
      module
    rw [hAxb, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hc.le), inv_mul_le_iff₀ hc, mul_one]
    exact hstep
  have hdet := hK.abs_det_le_one hmaps
  rw [ContinuousLinearMap.det_smul, abs_mul, abs_of_nonneg (pow_nonneg (inv_nonneg.2 hc.le) _),
    inv_pow, inv_mul_le_one₀ (pow_pos hc _)] at hdet
  have hraw : 1 - δ * LinearMap.trace ℝ E (-H) - P * δ ^ 2 ≤
      |(ContinuousLinearMap.id ℝ E - δ • (-H)).det| := by
    simpa [RCLike.re_to_real] using hP δ ⟨hδ.le, hδ₁.le⟩
  rw [show LinearMap.trace ℝ E (-H) = -LinearMap.trace ℝ E H from
      map_neg (LinearMap.trace ℝ E) (H : E →ₗ[ℝ] E),
    show ContinuousLinearMap.id ℝ E - δ • (-H) = ContinuousLinearMap.id ℝ E + δ • H by
      simp [sub_neg_eq_add]] at hraw
  have hcn : c ^ finrank ℝ E ≤ c :=
    pow_le_of_le_one hc.le (by nlinarith [hc_def]) (finrank_pos (R := ℝ) (M := E)).ne'
  nlinarith [hc_def, mul_lt_mul_of_pos_left hδ₅ hδ, mul_nonneg hδ.le hH]

/-- Every compact set in affine Löwner position in a nontrivial finite-dimensional real inner
product space has at least one contact point. -/
theorem IsAffineLoewnerPosition.loewnerContactSet_nonempty [Nontrivial E] {K : Set E}
    (hK_comp : IsCompact K) (hK : IsAffineLoewnerPosition K) :
    (loewnerContactSet K).Nonempty := by
  obtain ⟨u, hu, hnonneg⟩ := hK.exists_contact_inner_apply_add_nonneg hK_comp 0 (by simp) 0
  exact ⟨u, hu⟩

/-- In orthonormal-basis coordinates, `((n⁻¹) • I, 0)` lies in the convex hull of the pairs
`((⟪b p.1, u⟫ * ⟪u, b p.2⟫), u)` over contact points `u ∈ loewnerContactSet K`. -/
private theorem inv_finrank_smul_zero_mem_convexHull [Nontrivial E] {K : Set E}
    (hK_comp : IsCompact K) (hK : IsAffineLoewnerPosition K)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) :
    ((finrank ℝ E : ℝ)⁻¹ • (fun p : ι × ι ↦ ⟪b p.1, b p.2⟫_ℝ), (0 : E)) ∈
      convexHull ℝ ((fun u : E ↦ (fun p : ι × ι ↦ ⟪b p.1, u⟫_ℝ * ⟪u, b p.2⟫_ℝ, u)) ''
        loewnerContactSet K) := by
  classical
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  set n := finrank ℝ E
  set M : E → (ι × ι → ℝ) × E := fun u ↦ (fun p : ι × ι ↦ ⟪b p.1, u⟫_ℝ * ⟪u, b p.2⟫_ℝ, u)
  set I₀ : ι × ι → ℝ := fun p ↦ ⟪b p.1, b p.2⟫_ℝ
  have hQ : IsCompact (convexHull ℝ (M '' loewnerContactSet K)) :=
    ((isCompact_loewnerContactSet hK_comp).image (by fun_prop : Continuous M)).convexHull
  by_contra hx
  obtain ⟨f, t, hft, hfQ⟩ :=
    geometric_hahn_banach_point_closed (convex_convexHull ℝ _) hQ.isClosed hx
  set f₁ : (ι × ι → ℝ) →L[ℝ] ℝ := f.comp (ContinuousLinearMap.inl ℝ (ι × ι → ℝ) E)
  set f₂ : E →L[ℝ] ℝ := f.comp (ContinuousLinearMap.inr ℝ (ι × ι → ℝ) E)
  have hf_split (A : ι × ι → ℝ) (y : E) : f (A, y) = f₁ A + f₂ y := by
    conv_lhs => rw [show (A, y) = (A, 0) + (0, y) by simp]
    rw [map_add]; rfl
  set e : ι × ι → ι × ι → ℝ := fun p q ↦ if p = q then 1 else 0
  have hf₁ (A : ι × ι → ℝ) : f₁ A = ∑ p, A p * f₁ (e p) := by
    simpa [smul_eq_mul] using (f₁ : (ι × ι → ℝ) →ₗ[ℝ] ℝ).pi_apply_eq_sum_univ A
  set v₀ : E := (InnerProductSpace.toDual ℝ E).symm f₂
  have hf₂ (y : E) : f₂ y = ⟪v₀, y⟫_ℝ := by
    change f₂ y = (InnerProductSpace.toDual ℝ E) v₀ y; simp [v₀]
  let H : E →L[ℝ] E :=
    t • ContinuousLinearMap.id ℝ E - ∑ p, f₁ (e p) • rankOne ℝ (b p.2) (b p.1)
  have hHu (u : E) (hu : ‖u‖ = 1) : ⟪u, H u⟫_ℝ + ⟪-v₀, u⟫_ℝ = t - f (M u) := by
    rw [hf_split, hf₁, hf₂]
    simp only [H, _root_.sub_apply, _root_.smul_apply,
      ContinuousLinearMap.id_apply, _root_.sum_apply, rankOne_apply, inner_sub_right,
      inner_smul_right, inner_sum, inner_neg_left, real_inner_self_eq_norm_sq, hu, one_pow,
      mul_one]
    rw [show ∑ p : ι × ι, f₁ (e p) * (⟪b p.1, u⟫_ℝ * ⟪u, b p.2⟫_ℝ) =
        ∑ p : ι × ι, (M u).1 p * f₁ (e p) from Finset.sum_congr rfl fun p _ ↦ by dsimp [M]; ring]
    ring
  have htr : LinearMap.trace ℝ E H = t * n - f₁ I₀ := by
    have hθ : LinearMap.trace ℝ E H =
        ((LinearMap.trace ℝ E).comp (ContinuousLinearMap.coeLM ℝ)) H := rfl
    rw [hf₁ I₀, hθ]; simp [H, trace_rankOne, I₀, n, mul_comm]
  have hfI : f ((n : ℝ)⁻¹ • I₀, (0 : E)) = (n : ℝ)⁻¹ * f₁ I₀ := by
    rw [hf_split, map_smul, smul_eq_mul, map_zero, add_zero]
  rw [hfI, inv_mul_lt_iff₀ (Nat.cast_pos.2 (finrank_pos (R := ℝ) (M := E)))] at hft
  obtain ⟨u, hu, hnonneg⟩ :=
    hK.exists_contact_inner_apply_add_nonneg hK_comp H (by linarith) (-v₀)
  linarith [hfQ (M u) (subset_convexHull ℝ _ ⟨u, hu, rfl⟩), hHu u hu.1]

/-- **John's theorem (Löwner contact-point decomposition).** For any compact set `K` in affine
Löwner position in a finite-dimensional real inner product space `E`, there exist finitely many
contact points `u i ∈ loewnerContactSet K` and strictly positive weights `c i` such that
`∑ i, c i = finrank ℝ E`, `∑ i, c i • rankOne ℝ (u i) (u i) = id`, and `∑ i, c i • u i = 0`. -/
theorem IsAffineLoewnerPosition.exists_sum_rankOne_eq_id_and_sum_eq_zero {K : Set E}
    (hK_comp : IsCompact K) (hK : IsAffineLoewnerPosition K) :
    ∃ (m : ℕ) (u : Fin m → E) (c : Fin m → ℝ),
      (∀ i, u i ∈ loewnerContactSet K) ∧
      (∀ i, 0 < c i) ∧
      ∑ i, c i = finrank ℝ E ∧
      ∑ i, c i • rankOne ℝ (u i) (u i) = ContinuousLinearMap.id ℝ E ∧
      ∑ i, c i • u i = 0 := by
  classical
  rcases subsingleton_or_nontrivial E with hE | hE
  · refine ⟨0, Fin.elim0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0,
      by simp [finrank_zero_of_subsingleton], by ext x; exact Subsingleton.elim _ _, by simp⟩
  set n := finrank ℝ E
  have hn : 0 < n := finrank_pos
  let b := stdOrthonormalBasis ℝ E
  obtain ⟨ι, _, z, w, hzs, -, hw₀, hw₁, hwz⟩ :=
    eq_pos_convex_span_of_mem_convexHull (inv_finrank_smul_zero_mem_convexHull hK_comp hK b)
  choose u hu hMu using fun i ↦ hzs (mem_range_self i)
  let σ := Fintype.equivFin ι
  refine ⟨Fintype.card ι, u ∘ σ.symm, fun j ↦ n * w (σ.symm j),
    fun j ↦ hu (σ.symm j), fun j ↦ mul_pos (Nat.cast_pos.2 hn) (hw₀ (σ.symm j)), ?_, ?_, ?_⟩
  · rw [σ.symm.sum_comp (fun i ↦ (n : ℝ) * w i), ← Finset.mul_sum, hw₁, mul_one]
  · simp only [Function.comp_apply]
    rw [σ.symm.sum_comp (fun i ↦ ((n : ℝ) * w i) • rankOne ℝ (u i) (u i))]
    apply ContinuousLinearMap.coe_injective
    refine b.toBasis.ext fun k ↦ ext_inner_left_basis b.toBasis fun j ↦ ?_
    have hjk := congrFun (congrArg Prod.fst hwz) (j, k)
    simp only [Prod.fst_sum, Prod.smul_fst, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      ← hMu] at hjk
    simp only [OrthonormalBasis.coe_toBasis, ContinuousLinearMap.coe_coe,
      _root_.sum_apply, _root_.smul_apply, rankOne_apply,
      ContinuousLinearMap.id_apply, inner_sum, inner_smul_right]
    calc ∑ i, (n : ℝ) * w i * (⟪u i, b k⟫_ℝ * ⟪b j, u i⟫_ℝ)
        = n * ∑ i, w i * (⟪b j, u i⟫_ℝ * ⟪u i, b k⟫_ℝ) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ⟪b j, b k⟫_ℝ := by rw [hjk, mul_inv_cancel_left₀ (Nat.cast_ne_zero.2 hn.ne')]
  · simp only [Function.comp_apply]
    rw [σ.symm.sum_comp (fun i ↦ ((n : ℝ) * w i) • u i)]
    have hsnd := congrArg Prod.snd hwz
    simp only [Prod.snd_sum, Prod.smul_snd, ← hMu] at hsnd
    calc ∑ i, ((n : ℝ) * w i) • u i = (n : ℝ) • ∑ i, w i • u i := by
          rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ ↦ mul_smul _ _ _
      _ = 0 := by rw [hsnd, smul_zero]

end LoewnerDecomposition

/-! ### Inner ball inclusion and Section 2 Background Theorems -/

section BackgroundTheorem

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Inner ball inclusion in affine Löwner position.** For any convex body `K` in affine Löwner
position in a nontrivial `n`-dimensional real inner product space,
`closedBall 0 (n : ℝ)⁻¹ ⊆ K`. -/
theorem IsAffineLoewnerPosition.closedBall_inv_finrank_subset [Nontrivial E] {K : Set E}
    (hK : Convex.IsConvexBody K) (hK_loewner : IsAffineLoewnerPosition K) :
    closedBall (0 : E) ((finrank ℝ E : ℝ)⁻¹) ⊆ K := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  set n := finrank ℝ E
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (finrank_pos (R := ℝ) (M := E))
  obtain ⟨m, u, c, hu, hc, hcsum, hid, hzero⟩ :=
    hK_loewner.exists_sum_rankOne_eq_id_and_sum_eq_zero hK.isCompact
  have hexists_dir (w : E) (hw : ‖w‖ = 1) : ∃ i, (n : ℝ)⁻¹ ≤ ⟪u i, w⟫_ℝ := by
    have hsum_zero : ∑ i, c i * ⟪u i, w⟫_ℝ = 0 := by
      simpa only [sum_inner, inner_smul_left, RCLike.conj_to_real, inner_zero_left] using
        congrArg (fun z : E ↦ ⟪z, w⟫_ℝ) hzero
    have hsum_sq : ∑ i, c i * (⟪u i, w⟫_ℝ) ^ 2 = 1 := by
      have h := congrArg (fun A : E →L[ℝ] E ↦ ⟪w, A w⟫_ℝ) hid
      simp only [_root_.sum_apply, _root_.smul_apply, rankOne_apply,
        ContinuousLinearMap.id_apply, inner_sum, inner_smul_right, real_inner_self_eq_norm_sq,
        hw, one_pow] at h
      calc ∑ i, c i * (⟪u i, w⟫_ℝ) ^ 2
          = ∑ i, c i * (⟪u i, w⟫_ℝ * ⟪w, u i⟫_ℝ) := Finset.sum_congr rfl fun i _ ↦ by
            rw [real_inner_comm (u i) w, sq]
        _ = 1 := h
    have hid_sum : ∑ i, c i * ((n : ℝ)⁻¹ - ⟪u i, w⟫_ℝ) * (1 + ⟪u i, w⟫_ℝ) = 0 := by
      have hexp : ∑ i, c i * ((n : ℝ)⁻¹ - ⟪u i, w⟫_ℝ) * (1 + ⟪u i, w⟫_ℝ) =
          (n : ℝ)⁻¹ * (∑ i, c i) + ((n : ℝ)⁻¹ - 1) * (∑ i, c i * ⟪u i, w⟫_ℝ) -
            ∑ i, c i * (⟪u i, w⟫_ℝ) ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hexp, hcsum, hsum_zero, hsum_sq, inv_mul_cancel₀ hn_pos.ne', mul_zero, add_zero, sub_self]
    by_contra! hlt
    have hterm_nonneg (i : Fin m) :
        0 ≤ c i * ((n : ℝ)⁻¹ - ⟪u i, w⟫_ℝ) * (1 + ⟪u i, w⟫_ℝ) := by
      have hcs : |⟪u i, w⟫_ℝ| ≤ 1 := by
        simpa only [(hu i).1, hw, mul_one] using abs_real_inner_le_norm (u i) w
      have h1 : -1 ≤ ⟪u i, w⟫_ℝ := (abs_le.1 hcs).1
      exact mul_nonneg (mul_nonneg (hc i).le (sub_nonneg.2 (hlt i).le)) (by linarith)
    have hall_zero : ∀ i ∈ (Finset.univ : Finset (Fin m)),
        c i * ((n : ℝ)⁻¹ - ⟪u i, w⟫_ℝ) * (1 + ⟪u i, w⟫_ℝ) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hterm_nonneg i).1 hid_sum
    have hneg_one (i : Fin m) : ⟪u i, w⟫_ℝ = -1 := by
      have hi := hall_zero i (Finset.mem_univ i)
      have hpos_left : 0 < c i * ((n : ℝ)⁻¹ - ⟪u i, w⟫_ℝ) :=
        mul_pos (hc i) (sub_pos.2 (hlt i))
      have h0 : 1 + ⟪u i, w⟫_ℝ = 0 := (mul_eq_zero.1 hi).resolve_left hpos_left.ne'
      linarith
    have hcontra : (0 : ℝ) = -n := by
      calc (0 : ℝ) = ∑ i, c i * ⟪u i, w⟫_ℝ := hsum_zero.symm
        _ = ∑ i, c i * (-1 : ℝ) := Finset.sum_congr rfl fun i _ ↦ by rw [hneg_one i]
        _ = -(∑ i, c i) := by rw [← Finset.sum_mul]; ring
        _ = -n := by rw [hcsum]
    linarith
  intro y hy
  rw [mem_closedBall_zero_iff] at hy
  by_contra hyK
  obtain ⟨f, t, hft, hfy⟩ := geometric_hahn_banach_closed_point hK.convex hK.isClosed hyK
  set w₀ : E := (InnerProductSpace.toDual ℝ E).symm f
  have hfw (x : E) : f x = ⟪x, w₀⟫_ℝ := by
    rw [real_inner_comm]
    change f x = (InnerProductSpace.toDual ℝ E) w₀ x
    simp [w₀]
  have hw₀_pos : 0 < ‖w₀‖ := norm_pos_iff.2 fun hw₀0 ↦ by
    obtain ⟨x₀, hx₀⟩ := hK.nonempty
    have h1 := hft x₀ hx₀
    rw [hfw, hw₀0, inner_zero_right] at h1
    rw [hfw, hw₀0, inner_zero_right] at hfy
    linarith
  set w : E := ‖w₀‖⁻¹ • w₀
  have hw_norm : ‖w‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hw₀_pos.le), inv_mul_cancel₀ hw₀_pos.ne']
  obtain ⟨i, hi⟩ := hexists_dir w hw_norm
  have hlt_ui : ⟪u i, w₀⟫_ℝ < ⟪y, w₀⟫_ℝ :=
    lt_trans (hfw (u i) ▸ hft (u i) (hu i).2) (hfw y ▸ hfy)
  have hlt_w : ⟪u i, w⟫_ℝ < ⟪y, w⟫_ℝ := by
    rw [inner_smul_right, inner_smul_right]
    exact mul_lt_mul_of_pos_left hlt_ui (inv_pos.2 hw₀_pos)
  have hyw_le : ⟪y, w⟫_ℝ ≤ (n : ℝ)⁻¹ := by
    calc ⟪y, w⟫_ℝ ≤ ‖y‖ * ‖w‖ := real_inner_le_norm y w
      _ ≤ (n : ℝ)⁻¹ * 1 := mul_le_mul hy hw_norm.le (norm_nonneg _) (inv_nonneg.2 hn_pos.le)
      _ = (n : ℝ)⁻¹ := mul_one _
  linarith

/-- **John–Löwner ellipsoid inclusion (general inner product spaces).** Given any convex body `X`
in a nontrivial `d`-dimensional real inner product space `E`, if `x + T B_1` (`x : E`,
`T : E ≃L[ℝ] E`) is the minimal-volume enclosing ellipsoid of `X`, then
`x + (1 / d) • T B_1 ⊆ X ⊆ x + T B_1`. -/
theorem isMinimalVolumeEnclosingEllipsoid_inclusion [Nontrivial E] [MeasurableSpace E]
    [BorelSpace E] {X : Set E} (hX : Convex.IsConvexBody X) (x : E) (T : E ≃L[ℝ] E)
    (hmin : IsMinimalVolumeEnclosingEllipsoid X (x +ᵥ ((T : E → E) '' closedBall (0 : E) 1))) :
    x +ᵥ (((finrank ℝ E : ℝ)⁻¹) • ((T : E → E) '' closedBall (0 : E) 1)) ⊆ X ∧
      X ⊆ x +ᵥ ((T : E → E) '' closedBall (0 : E) 1) := by
  refine ⟨?_, hmin.subset⟩
  let f : E ≃ᵃ[ℝ] E := T.toLinearEquiv.toAffineEquiv.trans (AffineEquiv.constVAdd ℝ E x)
  have hf_apply (y : E) : f y = x +ᵥ T y := by
    simp [f, vadd_eq_add]
  have hf_ball : f '' closedBall (0 : E) 1 = x +ᵥ ((T : E → E) '' closedBall (0 : E) 1) := by
    ext z
    simp only [mem_image, mem_vadd_set, hf_apply]
    exact ⟨fun ⟨y, hy, hyz⟩ ↦ ⟨T y, ⟨y, hy, rfl⟩, hyz⟩,
      fun ⟨_, ⟨y, hy, rfl⟩, hyz⟩ ↦ ⟨y, hy, hyz⟩⟩
  let e : E ≃ᵃ[ℝ] E := f.symm
  have hmin' : IsMinimalVolumeEnclosingEllipsoid (e '' X) (closedBall (0 : E) 1) := by
    have h1 := (isMinimalVolumeEnclosingEllipsoid_image_affineEquiv_iff e X
      (x +ᵥ ((T : E → E) '' closedBall (0 : E) 1))).2 hmin
    have himg : e '' (x +ᵥ ((T : E → E) '' closedBall (0 : E) 1)) = closedBall (0 : E) 1 := by
      rw [← hf_ball]
      simp [e, ← image_comp]
    rwa [himg] at h1
  have hloewner : IsAffineLoewnerPosition (e '' X) :=
    (isMinimalVolumeEnclosingEllipsoid_closedBall_one_iff (e '' X)).1 hmin'
  have hincl : closedBall (0 : E) ((finrank ℝ E : ℝ)⁻¹) ⊆ e '' X :=
    hloewner.closedBall_inv_finrank_subset (hX.image_affineEquiv e)
  have hfin_pos : (0 : ℝ) < (finrank ℝ E : ℝ)⁻¹ :=
    inv_pos.2 (Nat.cast_pos.2 (finrank_pos (R := ℝ) (M := E)))
  have hinner_eq : x +ᵥ (((finrank ℝ E : ℝ)⁻¹) • ((T : E → E) '' closedBall (0 : E) 1)) =
      f '' closedBall (0 : E) ((finrank ℝ E : ℝ)⁻¹) := by
    ext z
    simp only [mem_vadd_set, mem_smul_set, mem_image, mem_closedBall_zero_iff, hf_apply]
    constructor
    · rintro ⟨_, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
      refine ⟨(finrank ℝ E : ℝ)⁻¹ • y, ?_, by rw [map_smul]⟩
      rw [norm_smul, Real.norm_of_nonneg hfin_pos.le]
      exact mul_le_of_le_one_right hfin_pos.le hy
    · rintro ⟨w, hw, rfl⟩
      have hn_pos : (0 : ℝ) < finrank ℝ E := Nat.cast_pos.2 (finrank_pos (R := ℝ) (M := E))
      refine ⟨(finrank ℝ E : ℝ)⁻¹ • T ((finrank ℝ E : ℝ) • w),
        ⟨T ((finrank ℝ E : ℝ) • w), ⟨(finrank ℝ E : ℝ) • w, ?_, rfl⟩, rfl⟩, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _)]
        calc (finrank ℝ E : ℝ) * ‖w‖ ≤ (finrank ℝ E : ℝ) * (finrank ℝ E : ℝ)⁻¹ :=
              mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg _)
          _ = 1 := mul_inv_cancel₀ hn_pos.ne'
      · rw [map_smul, smul_smul, inv_mul_cancel₀ hn_pos.ne', one_smul]
  rw [hinner_eq]
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨y, hyX, hyw⟩ := hincl hw
  have hfy : f (e y) = y := f.apply_symm_apply y
  rw [hyw] at hfy
  rwa [hfy]

/-- **Existence and uniqueness of the minimal-volume enclosing ellipsoid in `ℝ^d`.** Every
convex body `X ⊆ EuclideanSpace ℝ (Fin d)` admits a unique minimal-volume enclosing ellipsoid. -/
theorem existsUnique_isMinimalVolumeEnclosingEllipsoid_euclidean {d : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX : Convex.IsConvexBody X) :
    ∃! S, IsMinimalVolumeEnclosingEllipsoid X S :=
  existsUnique_isMinimalVolumeEnclosingEllipsoid hX

/-- **John–Löwner ellipsoid inclusion in `EuclideanSpace ℝ (Fin d)`.** Given any convex body
`X ⊆ EuclideanSpace ℝ (Fin d)` (`d ≥ 1`), if `x + T B_d` is the minimal-volume enclosing
ellipsoid of `X`, then `x + (1 / d) • T B_d ⊆ X ⊆ x + T B_d`. -/
theorem loewner_ellipsoid_inclusion_euclidean {d : ℕ} [NeZero d]
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX : Convex.IsConvexBody X)
    (x : EuclideanSpace ℝ (Fin d))
    (T : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (hmin : IsMinimalVolumeEnclosingEllipsoid X
      (x +ᵥ ((T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) ''
        closedBall (0 : EuclideanSpace ℝ (Fin d)) 1))) :
    x +ᵥ ((1 / (d : ℝ)) • ((T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) ''
      closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)) ⊆ X ∧
    X ⊆ x +ᵥ ((T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) ''
      closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := ⟨⟨0, EuclideanSpace.single
    ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩ 1, fun h ↦ by
      have := congrFun (congrArg WithLp.ofLp h) ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
      norm_num at this⟩⟩
  simpa only [finrank_euclideanSpace_fin, one_div] using
    isMinimalVolumeEnclosingEllipsoid_inclusion hX x T hmin

/-- **John–Löwner ellipsoid sandwiching in `EuclideanSpace ℝ (Fin d)`.** Every convex body
`X ⊆ EuclideanSpace ℝ (Fin d)` (`d ≥ 1`) admits a minimal-volume enclosing ellipsoid `x + T B_d`
(`x : EuclideanSpace ℝ (Fin d)`, `T : EuclideanSpace ℝ (Fin d) ≃L[ℝ] ...`) satisfying
`x + (1 / d) • T B_d ⊆ X ⊆ x + T B_d`. -/
theorem loewner_ellipsoid_sandwich_euclidean {d : ℕ} [NeZero d]
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX : Convex.IsConvexBody X) :
    ∃ (x : EuclideanSpace ℝ (Fin d))
      (T : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)),
      IsMinimalVolumeEnclosingEllipsoid X
        (x +ᵥ ((T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) ''
          closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)) ∧
      x +ᵥ ((1 / (d : ℝ)) • ((T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) ''
        closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)) ⊆ X ∧
      X ⊆ x +ᵥ ((T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) ''
        closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  obtain ⟨S, hS, -⟩ := existsUnique_isMinimalVolumeEnclosingEllipsoid_euclidean hX
  obtain ⟨T, x, hST⟩ := Convex.isEllipsoid_iff_exists_continuousLinearEquiv_add.1 hS.isEllipsoid
  have hS_eq : S = x +ᵥ ((T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) ''
      closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    rw [hST]
    ext y
    simp [mem_vadd_set, add_comm]
  rw [hS_eq] at hS
  obtain ⟨hinner, houter⟩ := loewner_ellipsoid_inclusion_euclidean hX x T hS
  exact ⟨x, T, hS, hinner, houter⟩

end BackgroundTheorem

end Papers.arxiv_2012_03427
