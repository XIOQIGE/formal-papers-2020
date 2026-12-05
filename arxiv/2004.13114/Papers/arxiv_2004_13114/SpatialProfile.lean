module

public import PaperLib.Probability.PointProcess.EuclideanPointConfig
public import PaperLib.Probability.StochasticGeometry.BooleanModel
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

import Mathlib.Algebra.Group.Pointwise.Set.Basic

/-!
# Spatial Profile Prediction Regions, Minkowski Ball Geometry, and $\tau$-Tolerance Coverage

Formalizes Section II of Kaushlendra Pandey and Abhishek Gupta, *"Coverage Improvement of Wireless
Sensor Networks via Spatial Profile Information"* (`arXiv:2004.13114v1`,
`CovImpCorrelationv12.2.tex`, lines 153–234):

- **Spatial profile bounds and prediction regions**: `IsSpatialProfileBounded`,
  `IsToleranceRadius`, `uncertaintyRegion`, `setPredictionRegion`, Lemma 1
  (`uncertaintyRegion_eq_closedBall`, `abs_sub_le_of_mem_closedBall`), and Lemma 2
  (`setPredictionRegion_eq_add_closedBall`, `exists_abs_sub_le_of_mem_add_closedBall`).
- **Minkowski sum, erosion, and 2D ball area**: `closedBall_zero_add_closedBall_zero`,
  `erosion`, `erosion_closedBall_zero`, `closedBall_inter_closedBall_nonempty_iff`,
  `closedBall_subset_closedBall_iff`, and `volume_real_closedBall_plane`.
- **$\tau$-tolerance sensed region and $k$-coverage**: `effectiveRadius`, `sensedRegion`,
  `sensedRegion_eq_exact_add_closedBall`, `IsToleranceCovered` (Definition 1),
  `coveringSensorCount`, and `IsExactKCovered` (Definition 2).

## Main declarations

- `Papers.arxiv_2004_13114.Plane`: Euclidean plane `EuclideanSpace ℝ (Fin 2)`.
- `Papers.arxiv_2004_13114.IsSpatialProfileBounded`,
  `Papers.arxiv_2004_13114.IsToleranceRadius`,
  `Papers.arxiv_2004_13114.uncertaintyRegion`,
  `Papers.arxiv_2004_13114.setPredictionRegion`.
- `Papers.arxiv_2004_13114.uncertaintyRegion_eq_closedBall`,
  `Papers.arxiv_2004_13114.abs_sub_le_of_mem_closedBall`,
  `Papers.arxiv_2004_13114.setPredictionRegion_eq_add_closedBall`,
  `Papers.arxiv_2004_13114.exists_abs_sub_le_of_mem_add_closedBall`.
- `Papers.arxiv_2004_13114.erosion`, `Papers.arxiv_2004_13114.erosion_closedBall_zero`,
  `Papers.arxiv_2004_13114.volume_real_closedBall_plane`.
- `Papers.arxiv_2004_13114.effectiveRadius`, `Papers.arxiv_2004_13114.sensedRegion`,
  `Papers.arxiv_2004_13114.sensedRegion_eq_exact_add_closedBall`,
  `Papers.arxiv_2004_13114.IsToleranceCovered`,
  `Papers.arxiv_2004_13114.coveringSensorCount`,
  `Papers.arxiv_2004_13114.IsExactKCovered`.

## Source correspondence

- `CovImpCorrelationv12.2.tex` (`arXiv:2004.13114v1`):
  - Notation (line 152) and Eq. (1) (lines 155–157): `Plane`, `erosion`, `mem_erosion_iff`.
  - Section II.A, Eq. (2) (lines 169–174): `IsSpatialProfileBounded`.
  - Section II.B, Remark 1 & Lemma 1, Eq. (3) (lines 177–200): `IsToleranceRadius`,
    `uncertaintyRegion`, `uncertaintyRegion_eq_closedBall`, `abs_sub_le_of_mem_closedBall`.
  - Section II.B, Lemma 2 (lines 202–215): `setPredictionRegion`,
    `setPredictionRegion_eq_add_closedBall`, `exists_abs_sub_le_of_mem_add_closedBall`.
  - Section II.C, Eq. (4) & Definitions 1–2 (lines 218–230): `effectiveRadius`, `sensedRegion`,
    `sensedRegion_eq_exact_add_closedBall`, `IsToleranceCovered`, `coveringSensorCount`,
    `IsExactKCovered`.

## Formalization notes

- In Lemma 1 (`CovImpCorrelationv12.2.tex:181–192`) and Lemma 2
  (`CovImpCorrelationv12.2.tex:202–208`), the displays write
  `{y : |Θ(y) - Θ(x)| < τ} = B(x, R(τ, w))` (and its union over `x ∈ A`) for an arbitrary field
  `Θ` satisfying `|Θ(x) - Θ(y)| ≤ f(‖x - y‖, w)`. For general `Θ` (e.g. `Θ ≡ 0`), only the
  inclusion `B(x, R(τ, w)) ⊆ {y : |Θ(y) - Θ(x)| ≤ τ}` holds, whereas exact equality holds for the
  profile-guaranteed uncertainty sets `uncertaintyRegion f w τ x = {y | f (dist y x) w ≤ τ}` and
  `setPredictionRegion f w τ A`. See `README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

open MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal Pointwise

namespace Papers.arxiv_2004_13114

/-- The two-dimensional Euclidean deployment plane `ℝ²`. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-! ### 1. Spatial Variation Profile and Prediction Regions (Lemmas 1 and 2) -/

section SpatialProfile

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Spatial variation bound `|Θ x - Θ y| ≤ f (dist x y) w` for an environmental field `Θ`
with tolerance function `f` and spatial variation parameter `w`. -/
def IsSpatialProfileBounded (Θ : E → ℝ) (f : ℝ → ℝ → ℝ) (w : ℝ) : Prop :=
  ∀ x y : E, |Θ x - Θ y| ≤ f (dist x y) w

theorem isSpatialProfileBounded_def (Θ : E → ℝ) (f : ℝ → ℝ → ℝ) (w : ℝ) :
    IsSpatialProfileBounded Θ f w ↔ ∀ x y : E, |Θ x - Θ y| ≤ f (dist x y) w :=
  Iff.rfl

/-- Compatibility between a tolerance function `f (·, w)` and its radial inverse `R (·, w)`:
for `0 ≤ d` and `0 ≤ τ`, `f d w ≤ τ ↔ d ≤ R τ w` and `0 ≤ R τ w`. -/
def IsToleranceRadius (f : ℝ → ℝ → ℝ) (R : ℝ → ℝ → ℝ) (w : ℝ) : Prop :=
  (∀ τ : ℝ, 0 ≤ τ → 0 ≤ R τ w) ∧
    ∀ d τ : ℝ, 0 ≤ d → 0 ≤ τ → (f d w ≤ τ ↔ d ≤ R τ w)

theorem isToleranceRadius_def (f : ℝ → ℝ → ℝ) (R : ℝ → ℝ → ℝ) (w : ℝ) :
    IsToleranceRadius f R w ↔
      (∀ τ : ℝ, 0 ≤ τ → 0 ≤ R τ w) ∧
        ∀ d τ : ℝ, 0 ≤ d → 0 ≤ τ → (f d w ≤ τ ↔ d ≤ R τ w) :=
  Iff.rfl

/-- The set of locations around `x` whose spatial profile uncertainty `f (dist y x) w` is within
tolerance `τ`. -/
@[expose] def uncertaintyRegion (f : ℝ → ℝ → ℝ) (w τ : ℝ) (x : E) : Set E :=
  {y : E | f (dist y x) w ≤ τ}

theorem uncertaintyRegion_def (f : ℝ → ℝ → ℝ) (w τ : ℝ) (x : E) :
    uncertaintyRegion f w τ x = {y : E | f (dist y x) w ≤ τ} :=
  rfl

@[simp, grind =]
theorem mem_uncertaintyRegion_iff {f : ℝ → ℝ → ℝ} {w τ : ℝ} {x y : E} :
    y ∈ uncertaintyRegion f w τ x ↔ f (dist y x) w ≤ τ :=
  Iff.rfl

/-- **Lemma 1 (radial characterization of uncertainty region).** When `R (·, w)` is the radial
inverse of `f (·, w)`, the `τ`-uncertainty region around `x` equals the closed ball
`Metric.closedBall x (R τ w)` for every `0 ≤ τ`. -/
theorem uncertaintyRegion_eq_closedBall {f R : ℝ → ℝ → ℝ} {w τ : ℝ}
    (hR : IsToleranceRadius f R w) (hτ : 0 ≤ τ) (x : E) :
    uncertaintyRegion f w τ x = Metric.closedBall x (R τ w) := by
  ext y
  simp only [mem_uncertaintyRegion_iff, Metric.mem_closedBall]
  exact hR.2 (dist y x) τ dist_nonneg hτ

/-- **Lemma 1 (guaranteed `τ`-accuracy on `closedBall x (R τ w)`).** If `Θ` satisfies the spatial
profile bound `f (·, w)` with radial inverse `R (·, w)`, then `|Θ y - Θ x| ≤ τ` for every
`y ∈ Metric.closedBall x (R τ w)`. -/
theorem abs_sub_le_of_mem_closedBall {Θ : E → ℝ} {f R : ℝ → ℝ → ℝ} {w τ : ℝ}
    (hΘ : IsSpatialProfileBounded Θ f w) (hR : IsToleranceRadius f R w) (hτ : 0 ≤ τ)
    {x y : E} (hy : y ∈ Metric.closedBall x (R τ w)) :
    |Θ y - Θ x| ≤ τ := by
  have hf : f (dist y x) w ≤ τ :=
    (uncertaintyRegion_eq_closedBall hR hτ x ▸ hy : y ∈ uncertaintyRegion f w τ x)
  exact (hΘ y x).trans hf

/-- The set of locations predictable within `τ` tolerance from knowledge of `Θ` on a set `A`. -/
@[expose] def setPredictionRegion (f : ℝ → ℝ → ℝ) (w τ : ℝ) (A : Set E) : Set E :=
  ⋃ x ∈ A, uncertaintyRegion f w τ x

theorem setPredictionRegion_def (f : ℝ → ℝ → ℝ) (w τ : ℝ) (A : Set E) :
    setPredictionRegion f w τ A = ⋃ x ∈ A, uncertaintyRegion f w τ x :=
  rfl

@[simp, grind =]
theorem mem_setPredictionRegion_iff {f : ℝ → ℝ → ℝ} {w τ : ℝ} {A : Set E} {y : E} :
    y ∈ setPredictionRegion f w τ A ↔ ∃ x ∈ A, f (dist y x) w ≤ τ := by
  simp [setPredictionRegion_def]

/-- Minkowski sum of a set `A` with a centered closed ball `Metric.closedBall 0 r` equals the
union of closed balls `Metric.closedBall x r` over `x ∈ A`. -/
theorem set_add_closedBall_zero_eq_iUnion (A : Set E) (r : ℝ) :
    A + Metric.closedBall (0 : E) r = ⋃ x ∈ A, Metric.closedBall x r := by
  ext y
  simp only [Set.mem_add, Metric.mem_closedBall, dist_zero_right, mem_iUnion, exists_prop]
  constructor
  · rintro ⟨x, hxA, z, hz, rfl⟩
    refine ⟨x, hxA, ?_⟩
    simpa [dist_eq_norm, add_sub_cancel_left] using hz
  · rintro ⟨x, hxA, hyx⟩
    refine ⟨x, hxA, y - x, ?_, add_sub_cancel x y⟩
    rwa [← dist_eq_norm]

/-- **Lemma 2 (Minkowski characterization of set prediction region).** When `Θ` is known on `A` and
`0 ≤ τ`, the `τ`-tolerance prediction region equals `A + Metric.closedBall 0 (R τ w)`. -/
theorem setPredictionRegion_eq_add_closedBall {f R : ℝ → ℝ → ℝ} {w τ : ℝ}
    (hR : IsToleranceRadius f R w) (hτ : 0 ≤ τ) (A : Set E) :
    setPredictionRegion f w τ A = A + Metric.closedBall (0 : E) (R τ w) := by
  rw [setPredictionRegion_def, set_add_closedBall_zero_eq_iUnion]
  refine iUnion₂_congr fun x _ ↦ uncertaintyRegion_eq_closedBall hR hτ x

/-- **Lemma 2 (guaranteed `τ`-accuracy on `A + Metric.closedBall 0 (R τ w)`).** Every point in
`A + Metric.closedBall 0 (R τ w)` lies within `τ` of `Θ x` for some `x ∈ A`. -/
theorem exists_abs_sub_le_of_mem_add_closedBall {Θ : E → ℝ} {f R : ℝ → ℝ → ℝ} {w τ : ℝ}
    (hΘ : IsSpatialProfileBounded Θ f w) (hR : IsToleranceRadius f R w) (hτ : 0 ≤ τ)
    {A : Set E} {y : E} (hy : y ∈ A + Metric.closedBall (0 : E) (R τ w)) :
    ∃ x ∈ A, |Θ y - Θ x| ≤ τ := by
  rw [set_add_closedBall_zero_eq_iUnion, mem_iUnion₂] at hy
  obtain ⟨x, hxA, hyx⟩ := hy
  exact ⟨x, hxA, abs_sub_le_of_mem_closedBall hΘ hR hτ hyx⟩

end SpatialProfile

/-! ### 2. Minkowski Sum, Erosion, and 2D Ball Area -/

section MinkowskiGeometry

/-- Minkowski sum of two centered closed balls of nonnegative radii `r₁, r₂` in a normed real
vector space is the centered closed ball of radius `r₁ + r₂`. -/
theorem closedBall_zero_add_closedBall_zero {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) :
    Metric.closedBall (0 : V) r₁ + Metric.closedBall 0 r₂ = Metric.closedBall 0 (r₁ + r₂) := by
  ext z
  simp only [Set.mem_add, Metric.mem_closedBall, dist_zero_right]
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact (norm_add_le x y).trans (add_le_add hx hy)
  · intro hz
    rcases eq_or_lt_of_le (add_nonneg hr₁ hr₂) with h0 | hpos
    · have hr₁0 : r₁ = 0 := by linarith
      have hr₂0 : r₂ = 0 := by linarith
      have hz0 : z = 0 := norm_le_zero_iff.mp (h0 ▸ hz)
      subst hz0
      exact ⟨0, by simp [hr₁0], 0, by simp [hr₂0], add_zero 0⟩
    · refine ⟨(r₁ / (r₁ + r₂)) • z, ?_, (r₂ / (r₁ + r₂)) • z, ?_, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr₁ hpos.le), div_mul_eq_mul_div,
          div_le_iff₀ hpos]
        nlinarith [norm_nonneg z]
      · rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr₂ hpos.le), div_mul_eq_mul_div,
          div_le_iff₀ hpos]
        nlinarith [norm_nonneg z]
      · rw [← add_smul, ← add_div, div_self hpos.ne', one_smul]

/-- Morphological Minkowski difference (erosion) `A ⊖ B = (Aᶜ + B)ᶜ`. -/
@[expose] def erosion {G : Type*} [Add G] (A B : Set G) : Set G :=
  (Aᶜ + B)ᶜ

theorem erosion_def {G : Type*} [Add G] (A B : Set G) :
    erosion A B = (Aᶜ + B)ᶜ :=
  rfl

/-- Membership characterization of Minkowski erosion on an additive group:
`x ∈ erosion A B` if and only if `x - b ∈ A` for every `b ∈ B`. -/
@[simp, grind =]
theorem mem_erosion_iff {G : Type*} [AddGroup G] {A B : Set G} {x : G} :
    x ∈ erosion A B ↔ ∀ b ∈ B, x - b ∈ A := by
  simp only [erosion_def, mem_compl_iff, Set.mem_add, not_exists, not_and]
  constructor
  · intro h b hb
    by_contra hx
    exact h (x - b) hx b hb (sub_add_cancel x b)
  · intro h a ha b hb hab
    have hax : a = x - b := eq_sub_of_add_eq hab
    exact ha (hax ▸ h b hb)

/-- On an additive group with symmetric structuring element `-B = B`, `x ∈ erosion A B` if and
only if the translate `x +ᵥ B` is contained in `A`. -/
theorem mem_erosion_iff_vadd_subset {G : Type*} [AddGroup G] {A B : Set G}
    (hB : -B = B) {x : G} :
    x ∈ erosion A B ↔ x +ᵥ B ⊆ A := by
  rw [mem_erosion_iff]
  constructor
  · intro h y hy
    rcases mem_vadd_set.mp hy with ⟨b, hb, rfl⟩
    have hneg : -b ∈ B := by
      rw [← hB]
      exact Set.neg_mem_neg.mpr hb
    simpa [vadd_eq_add, sub_neg_eq_add] using h (-b) hneg
  · intro h b hb
    have hneg : -b ∈ B := by
      rw [← hB]
      exact Set.neg_mem_neg.mpr hb
    have hmem : x +ᵥ (-b) ∈ x +ᵥ B := vadd_mem_vadd_set hneg
    simpa [vadd_eq_add, sub_eq_add_neg] using h hmem

/-- Erosion of `Metric.closedBall 0 R` by `Metric.closedBall 0 r` (`0 ≤ r`) in a nontrivial normed
real vector space: equals `Metric.closedBall 0 (R - r)` when `r ≤ R` (in particular for `r < R`),
and `∅` when `R < r`. -/
theorem erosion_closedBall_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Nontrivial V]
    (R : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    erosion (Metric.closedBall (0 : V) R) (Metric.closedBall 0 r) =
      if r ≤ R then Metric.closedBall 0 (R - r) else ∅ := by
  ext x
  simp only [mem_erosion_iff, Metric.mem_closedBall, dist_zero_right]
  split_ifs with hrR
  · simp only [Metric.mem_closedBall, dist_zero_right]
    constructor
    · intro h
      rcases eq_or_lt_of_le (norm_nonneg x) with hx0 | hxpos
      · rw [← hx0]
        linarith
      · set b : V := (-(r / ‖x‖)) • x
        have hb : ‖b‖ ≤ r := by
          rw [norm_smul, Real.norm_of_nonpos (Left.neg_nonpos_iff.mpr (div_nonneg hr hxpos.le)),
            neg_neg, div_mul_cancel₀ r hxpos.ne']
        have hxb := h b hb
        have hdiff : x - b = (1 + r / ‖x‖) • x := by
          dsimp [b]
          rw [neg_smul, sub_neg_eq_add, add_smul, one_smul]
        have hpos : 0 < 1 + r / ‖x‖ := by positivity
        rw [hdiff, norm_smul, Real.norm_of_nonneg hpos.le, add_mul, one_mul,
          div_mul_cancel₀ r hxpos.ne'] at hxb
        linarith
    · intro hx b hb
      exact (norm_sub_le x b).trans (by linarith)
  · push Not at hrR
    simp only [mem_empty_iff_false, iff_false, not_forall]
    rcases eq_or_lt_of_le (norm_nonneg x) with hx0 | hxpos
    · obtain ⟨v, hv⟩ := exists_ne (0 : V)
      have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      set b : V := (r / ‖v‖) • v
      refine ⟨b, ?_, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr hvpos.le), div_mul_cancel₀ r hvpos.ne']
      · have hxzero : x = 0 := norm_eq_zero.mp hx0.symm
        rw [hxzero, zero_sub, norm_neg, norm_smul,
          Real.norm_of_nonneg (div_nonneg hr hvpos.le), div_mul_cancel₀ r hvpos.ne']
        exact not_le_of_gt hrR
    · set b : V := (-(r / ‖x‖)) • x
      refine ⟨b, ?_, ?_⟩
      · rw [norm_smul, Real.norm_of_nonpos (Left.neg_nonpos_iff.mpr (div_nonneg hr hxpos.le)),
          neg_neg, div_mul_cancel₀ r hxpos.ne']
      · have hdiff : x - b = (1 + r / ‖x‖) • x := by
          dsimp [b]
          rw [neg_smul, sub_neg_eq_add, add_smul, one_smul]
        have hpos : 0 < 1 + r / ‖x‖ := by positivity
        rw [hdiff, norm_smul, Real.norm_of_nonneg hpos.le, add_mul, one_mul,
          div_mul_cancel₀ r hxpos.ne']
        linarith [norm_nonneg x]

/-- Two closed balls `Metric.closedBall x R` and `Metric.closedBall 0 r` (`0 ≤ R, 0 ≤ r`) in a
normed real vector space intersect if and only if `x ∈ Metric.closedBall 0 (R + r)`. -/
theorem closedBall_inter_closedBall_nonempty_iff {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {R r : ℝ} (hR : 0 ≤ R) (hr : 0 ≤ r) (x : V) :
    (Metric.closedBall x R ∩ Metric.closedBall 0 r).Nonempty ↔
      x ∈ Metric.closedBall 0 (R + r) := by
  have hsymm : (-Metric.closedBall (0 : V) R : Set V) = Metric.closedBall 0 R := by
    ext z; simp
  have hvadd : x +ᵥ Metric.closedBall (0 : V) R = Metric.closedBall x R := by
    ext z; simp [dist_eq_norm, norm_sub_rev]
  have hhit : (Metric.closedBall x R ∩ Metric.closedBall 0 r).Nonempty ↔
      x ∈ Metric.closedBall (0 : V) r - Metric.closedBall 0 R := by
    rw [← hvadd, ← hittingLocus_vadd (Metric.closedBall (0 : V) R) (Metric.closedBall (0 : V) r),
      mem_hittingLocus_iff]
  rw [hhit, sub_eq_add_neg, hsymm, closedBall_zero_add_closedBall_zero hr hR, add_comm]

/-- Containment `Metric.closedBall 0 r ⊆ Metric.closedBall x R` holds if and only if
`x ∈ erosion (Metric.closedBall 0 R) (Metric.closedBall 0 r)`. -/
theorem closedBall_subset_closedBall_iff {V : Type*} [NormedAddCommGroup V]
    (R r : ℝ) (x : V) :
    Metric.closedBall 0 r ⊆ Metric.closedBall x R ↔
      x ∈ erosion (Metric.closedBall (0 : V) R) (Metric.closedBall 0 r) := by
  have hsymm : (-Metric.closedBall (0 : V) r : Set V) = Metric.closedBall 0 r := by
    ext z; simp
  have hsub : Metric.closedBall 0 r ⊆ Metric.closedBall x R ↔
      x +ᵥ Metric.closedBall (0 : V) r ⊆ Metric.closedBall 0 R := by
    simp only [Set.subset_def, Metric.mem_closedBall, dist_zero_right, mem_vadd_set, vadd_eq_add,
      forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    constructor
    · intro h z hz
      have h1 := h (-z) (by rwa [norm_neg])
      rw [dist_eq_norm, neg_sub_left, norm_neg] at h1
      simpa [add_comm] using h1
    · intro h y hy
      have h1 := h (-y) (by rwa [norm_neg])
      rw [← sub_eq_add_neg, norm_sub_rev, ← dist_eq_norm] at h1
      exact h1
  rw [hsub, ← mem_erosion_iff_vadd_subset hsymm]

/-- Real Lebesgue area of a closed ball `Metric.closedBall x r` of radius `0 ≤ r` in `Plane`. -/
theorem volume_real_closedBall_plane (x : Plane) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (Metric.closedBall x r) = Real.pi * r ^ 2 := by
  have hvol : volume (Metric.closedBall x r) = ENNReal.ofReal r ^ 2 * ENNReal.ofReal Real.pi := by
    rw [Measure.addHaar_closedBall_eq_addHaar_ball, EuclideanSpace.volume_ball_fin_two]
  rw [measureReal_def, hvol, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr, ENNReal.toReal_ofReal Real.pi_pos.le, mul_comm]

/-- Extended Lebesgue area of a closed ball `Metric.closedBall x r` of radius `0 ≤ r` in `Plane`. -/
theorem volume_closedBall_plane (x : Plane) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.closedBall x r) = ENNReal.ofReal (Real.pi * r ^ 2) := by
  have hne : volume (Metric.closedBall x r) ≠ ∞ := measure_closedBall_lt_top.ne
  rw [← ofReal_measureReal hne, volume_real_closedBall_plane x hr]

end MinkowskiGeometry

/-! ### 3. $\tau$-Tolerance Sensed Region and Coverage Definitions (Section II.C) -/

section SensedRegion

/-- Effective $\tau$-tolerance sensing radius `R_S(τ) = R_S + R(τ, w)`. -/
@[expose] def effectiveRadius (R_S R_tol : ℝ) : ℝ :=
  R_S + R_tol

theorem effectiveRadius_def (R_S R_tol : ℝ) :
    effectiveRadius R_S R_tol = R_S + R_tol :=
  rfl

/-- The $\tau$-tolerance sensed region `ξ̃(ω) = ⋃_{x ∈ ω} (x + B(0, R_eff))` of a sensor point
configuration `ω : PointConfig Plane`. -/
@[expose] def sensedRegion (R_eff : ℝ) (ω : PointConfig Plane) : Set Plane :=
  ⋃ x ∈ ω.pts, x +ᵥ Metric.closedBall (0 : Plane) R_eff

theorem sensedRegion_def (R_eff : ℝ) (ω : PointConfig Plane) :
    sensedRegion R_eff ω = ⋃ x ∈ ω.pts, x +ᵥ Metric.closedBall (0 : Plane) R_eff :=
  rfl

/-- Bridge between `sensedRegion R_eff ω` and `ProbabilityTheory.germGrainSet` of `ω.toMeasure`. -/
theorem sensedRegion_eq_germGrainSet (R_eff : ℝ) (ω : PointConfig Plane) :
    sensedRegion R_eff ω =
      germGrainSet (fun x : Plane ↦ x +ᵥ Metric.closedBall (0 : Plane) R_eff) ω.toMeasure := by
  have hsupp : ω.toMeasure.support = ω.pts := by
    ext x
    rw [Measure.mem_support_iff_forall]
    constructor
    · intro hall
      by_contra hx
      let S := ω.pts ∩ Metric.ball x 1
      have hfin : S.Finite := ω.finite_inter Metric.isBounded_ball
      have hopen : IsOpen (Metric.ball x 1 \ S) := Metric.isOpen_ball.sdiff hfin.isClosed
      have hmem : x ∈ Metric.ball x 1 \ S := ⟨Metric.mem_ball_self zero_lt_one, fun h ↦ hx h.1⟩
      have hdisj : ω.pts ∩ (Metric.ball x 1 \ S) = ∅ := by
        ext y; simp [S]
      have hzero : ω.toMeasure (Metric.ball x 1 \ S) = 0 := by
        rw [ω.toMeasure_apply hopen.measurableSet, hdisj, encard_empty, ENat.toENNReal_zero]
      exact (hall (Metric.ball x 1 \ S) (hopen.mem_nhds hmem)).ne' hzero
    · intro hx U hU
      have hle : ω.toMeasure {x} ≤ ω.toMeasure U :=
        measure_mono (singleton_subset_iff.mpr (mem_of_mem_nhds hU))
      rw [ω.toMeasure_singleton_apply, indicator_of_mem hx, Pi.one_apply] at hle
      exact zero_lt_one.trans_le hle
  rw [sensedRegion_def, germGrainSet_def, hsupp]

/-- Decomposition `ξ̃(ω) = ξ(ω) + B(0, R(τ, w))` for `0 ≤ R_S` and `0 ≤ R_tol` (Eq. (4)). -/
theorem sensedRegion_eq_exact_add_closedBall {R_S R_tol : ℝ} (hS : 0 ≤ R_S) (hT : 0 ≤ R_tol)
    (ω : PointConfig Plane) :
    sensedRegion (effectiveRadius R_S R_tol) ω =
      sensedRegion R_S ω + Metric.closedBall (0 : Plane) R_tol := by
  ext z
  simp only [sensedRegion_def, effectiveRadius_def, mem_iUnion, exists_prop, mem_vadd_set,
    vadd_eq_add, Set.mem_add]
  constructor
  · rintro ⟨x, hxω, u, hu, rfl⟩
    rw [← closedBall_zero_add_closedBall_zero hS hT] at hu
    rcases Set.mem_add.mp hu with ⟨u₁, hu₁, u₂, hu₂, rfl⟩
    exact ⟨x + u₁, ⟨x, hxω, u₁, hu₁, rfl⟩, u₂, hu₂, by abel⟩
  · rintro ⟨_, ⟨x, hxω, u₁, hu₁, rfl⟩, u₂, hu₂, rfl⟩
    refine ⟨x, hxω, u₁ + u₂, ?_, by abel⟩
    rw [← closedBall_zero_add_closedBall_zero hS hT]
    exact Set.add_mem_add hu₁ hu₂

/-- **Definition 1 ($\tau$-tolerance covered point).** A point `z ∈ Plane` is `ξ̃`-covered if it
falls in the $\tau$-tolerance sensing zone of at least one sensor (`z ∈ sensedRegion R_eff ω`). -/
def IsToleranceCovered (R_eff : ℝ) (ω : PointConfig Plane) (z : Plane) : Prop :=
  z ∈ sensedRegion R_eff ω

theorem isToleranceCovered_def (R_eff : ℝ) (ω : PointConfig Plane) (z : Plane) :
    IsToleranceCovered R_eff ω z ↔ z ∈ sensedRegion R_eff ω :=
  Iff.rfl

/-- Number of sensors in `ω` whose $\tau$-tolerance sensing zone `x + B(0, R_eff)` contains `z`,
expressed via symmetric ball duality as `windowCount (Metric.closedBall z R_eff) ω`. -/
@[expose] def coveringSensorCount (R_eff : ℝ) (ω : PointConfig Plane) (z : Plane) : ℕ :=
  windowCount (Metric.closedBall z R_eff) ω

theorem coveringSensorCount_def (R_eff : ℝ) (ω : PointConfig Plane) (z : Plane) :
    coveringSensorCount R_eff ω z = windowCount (Metric.closedBall z R_eff) ω :=
  rfl

/-- **Definition 2 ($\tau$-tolerance covered by exactly `k` sensors).** A point `z ∈ Plane` is
`ξ̃`-covered by exactly `k` sensors if `coveringSensorCount R_eff ω z = k`. -/
def IsExactKCovered (R_eff : ℝ) (k : ℕ) (ω : PointConfig Plane) (z : Plane) : Prop :=
  coveringSensorCount R_eff ω z = k

theorem isExactKCovered_def (R_eff : ℝ) (k : ℕ) (ω : PointConfig Plane) (z : Plane) :
    IsExactKCovered R_eff k ω z ↔ coveringSensorCount R_eff ω z = k :=
  Iff.rfl

/-- A point `z` is `ξ̃`-covered if and only if at least one sensor covers `z`. -/
theorem isToleranceCovered_iff_one_le_coveringSensorCount (R_eff : ℝ) (ω : PointConfig Plane)
    (z : Plane) :
    IsToleranceCovered R_eff ω z ↔ 1 ≤ coveringSensorCount R_eff ω z := by
  have hset : ω.pts ∩ Metric.closedBall z R_eff =
      {x ∈ ω.pts | z ∈ x +ᵥ Metric.closedBall (0 : Plane) R_eff} := by
    ext x
    simp only [mem_inter_iff, Metric.mem_closedBall, mem_ofPred_eq, mem_vadd_set, vadd_eq_add,
      dist_eq_norm]
    constructor
    · rintro ⟨hx, hxz⟩
      refine ⟨hx, z - x, ?_, add_sub_cancel x z⟩
      rw [sub_zero, norm_sub_rev]
      exact hxz
    · rintro ⟨hx, u, hu, hxu⟩
      refine ⟨hx, ?_⟩
      have hux : u = z - x := eq_sub_of_add_eq' hxu
      rw [norm_sub_rev, ← hux]
      simpa using hu
  rw [isToleranceCovered_def, sensedRegion_def, coveringSensorCount_def, windowCount_apply,
    hset, Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero]
  have hfin : {x ∈ ω.pts | z ∈ x +ᵥ Metric.closedBall (0 : Plane) R_eff}.Finite := by
    rw [← hset]
    exact ω.finite_inter Metric.isBounded_closedBall
  rw [Set.ncard_pos hfin]
  simp [Set.Nonempty]

end SensedRegion

end Papers.arxiv_2004_13114
