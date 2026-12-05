module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bolin Gao, Lacra Pavel, "Continuous-Time
   Convergence Rates in Potential and Monotone Games", arXiv:2011.10682v3,
   https://arxiv.org/abs/2011.10682, DOI: https://doi.org/10.1137/20m1381873. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.ConjugateSmoothness
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2011_10682.MirrorBregmanAndSteepness

import PaperLib.Optimization.GameTheory.RegularizedMatrixGame
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Canonical Mirror Regularizer Examples: Euclidean Projection and Entropic Softmax

This module specializes the general theory of `Papers.arxiv_2011_10682.MirrorRegularizer` and
`Papers.arxiv_2011_10682.MirrorBregmanAndSteepness` to the two canonical regularizer families
used in continuous-time game dynamics, together with infinite- and finite-dimensional steepness
separation witnesses:

1. **Euclidean projection**: `euclideanRegularizer` (`ϑ(x) = (1 / 2) * ‖x‖ ^ 2`) is a
   `1`-strongly convex mirror regularizer on every nonempty compact convex subset `Ω`, induces the
   scaled convex metric projection `P (ε⁻¹ • z)` (`isConvexProj_mirrorMap_euclideanRegularizer`,
   `mirrorMap_euclideanRegularizer_eq_proj`), is surjective onto `Ω` in Hilbert spaces
   (`range_mirrorMap_euclideanRegularizer`), and is non-steep whenever `intrinsicFrontier ℝ Ω`
   and `intrinsicInterior ℝ Ω` are nonempty (`isNonSteepRegularizerOn_euclideanRegularizer`).
2. **Steep vs. non-steep separation witnesses**: on any nontrivial real Hilbert space `E`,
   `exists_nontrivial_isNonSteepRegularizerOn` and `exists_nontrivial_isSteepRegularizerOn` exhibit
   compact convex domains with nonempty relative frontier carrying `1`-strongly convex non-steep
   and steep mirror regularizers.
3. **Negative entropy and softmax**: on any nonempty finite action type `A`, `negEntropyRegularizer`
   (`ϑ(x) = ∑ a, x a * log (x a)`) is a `1`-strongly convex mirror regularizer on
   `euclideanSimplex A` (`isMirrorRegularizerOn_negEntropyRegularizer`), is steep
   (`isSteepRegularizerOn_negEntropyRegularizer`), induces the logit mirror map `softmaxMap`
   (`mirrorMap_negEntropyRegularizer_eq_softmaxMap`), and generates the Kullback–Leibler
   divergence on the simplex interior (`bregmanDivergence_negEntropyRegularizer_eq_kl`).

## Main declarations

- `Papers.arxiv_2011_10682.euclideanRegularizer`,
  `Papers.arxiv_2011_10682.isMirrorRegularizerOn_euclideanRegularizer`,
  `Papers.arxiv_2011_10682.bregmanDivergence_euclideanRegularizer`,
  `Papers.arxiv_2011_10682.isMinOn_norm_sub_sq_mirrorMap_euclideanRegularizer`,
  `Papers.arxiv_2011_10682.isConvexProj_mirrorMap_euclideanRegularizer`,
  `Papers.arxiv_2011_10682.mirrorMap_euclideanRegularizer_eq_proj`,
  `Papers.arxiv_2011_10682.range_mirrorMap_euclideanRegularizer`,
  `Papers.arxiv_2011_10682.isNonSteepRegularizerOn_euclideanRegularizer`: Euclidean quadratic
  regularizer and scaled metric projection.
- `Papers.arxiv_2011_10682.exists_nontrivial_isNonSteepRegularizerOn`,
  `Papers.arxiv_2011_10682.exists_nontrivial_isSteepRegularizerOn`: nontrivial Hilbert-space
  witnesses separating non-steep and steep mirror regularizers.
- `Papers.arxiv_2011_10682.euclideanSimplex`,
  `Papers.arxiv_2011_10682.negEntropyRegularizer`,
  `Papers.arxiv_2011_10682.softmaxMap`,
  `Papers.arxiv_2011_10682.isMirrorRegularizerOn_negEntropyRegularizer`,
  `Papers.arxiv_2011_10682.mem_intrinsicInterior_euclideanSimplex_iff`,
  `Papers.arxiv_2011_10682.isSteepRegularizerOn_negEntropyRegularizer`,
  `Papers.arxiv_2011_10682.mirrorMap_negEntropyRegularizer_eq_softmaxMap`,
  `Papers.arxiv_2011_10682.bregmanDivergence_negEntropyRegularizer_eq_kl`: negative Shannon
  entropy, probability simplex relative interior, steepness, softmax mirror map, and KL Bregman
  divergence.

## Source correspondence

Anchored to `Continuous_Time_Rates_In_Potential_Monotone_Game.tex`:

- Example 1: `euclideanRegularizer`, `isMirrorRegularizerOn_euclideanRegularizer`,
  `range_mirrorMap_euclideanRegularizer`, `isNonSteepRegularizerOn_euclideanRegularizer`,
  `isConvexProj_mirrorMap_euclideanRegularizer`, `mirrorMap_euclideanRegularizer_eq_proj`.
- Example 2: `euclideanSimplex`, `negEntropyRegularizer`, `softmaxMap`,
  `isMirrorRegularizerOn_negEntropyRegularizer`, `mem_intrinsicInterior_euclideanSimplex_iff`,
  `isSteepRegularizerOn_negEntropyRegularizer`, `mirrorMap_negEntropyRegularizer_eq_softmaxMap`,
  `bregmanDivergence_negEntropyRegularizer_eq_kl`.
- Lemma 8.1 (steep/non-steep separation witnesses):
  `exists_nontrivial_isNonSteepRegularizerOn`, `exists_nontrivial_isSteepRegularizerOn`.

## Formalization notes

None (see `Papers.arxiv_2011_10682.MirrorBregmanAndSteepness` for Note 1).
-/

@[expose] public section

namespace Papers.arxiv_2011_10682

open Filter GameTheory Set
open scoped Topology

/-! ### Section 5: Euclidean Projection, Negative Entropy, Softmax, and Steepness Witnesses -/

section EuclideanProjectionDefs

variable {E : Type*} [NormedAddCommGroup E]

/-- Standard Euclidean regularizer `ϑ(x) = (1 / 2) * ‖x‖ ^ 2`. -/
noncomputable def euclideanRegularizer (x : E) : ℝ :=
  (1 / 2 : ℝ) * ‖x‖ ^ 2

/-- Definitional equality for `Papers.arxiv_2011_10682.euclideanRegularizer`. -/
theorem euclideanRegularizer_def :
    euclideanRegularizer (E := E) = fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 := rfl

@[simp, grind =]
theorem euclideanRegularizer_apply (x : E) :
    euclideanRegularizer x = (1 / 2 : ℝ) * ‖x‖ ^ 2 := rfl

/-- `euclideanRegularizer` is continuous on `E`. -/
theorem continuous_euclideanRegularizer : Continuous (euclideanRegularizer (E := E)) := by
  rw [euclideanRegularizer_def]; fun_prop

end EuclideanProjectionDefs

section EuclideanProjectionExample

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `euclideanRegularizer` is `1`-strongly convex on every convex subset `Ω : Set E`. -/
theorem strongConvexOn_euclideanRegularizer {Ω : Set E} (hΩ : Convex ℝ Ω) :
    StrongConvexOn Ω 1 (euclideanRegularizer (E := E)) :=
  strongConvexOn_half_norm_sq hΩ

/-- On any nonempty compact convex set `Ω`, `euclideanRegularizer` is a `1`-strongly convex mirror
regularizer. -/
theorem isMirrorRegularizerOn_euclideanRegularizer {Ω : Set E} (hne : Ω.Nonempty)
    (hcomp : IsCompact Ω) (hconv : Convex ℝ Ω) :
    IsMirrorRegularizerOn Ω 1 euclideanRegularizer :=
  IsMirrorRegularizerOn.of_continuousOn hne hcomp hconv one_pos
    continuous_euclideanRegularizer.continuousOn (strongConvexOn_euclideanRegularizer hconv)

/-- `bregmanDivergence` of `euclideanRegularizer` is `(1 / 2) * ‖x - y‖ ^ 2`. -/
theorem bregmanDivergence_euclideanRegularizer (x y : E) :
    bregmanDivergence (euclideanRegularizer (E := E)) x y = (1 / 2 : ℝ) * ‖x - y‖ ^ 2 :=
  bregmanDivergence_half_norm_sq x y

/-- `mirrorMap Ω ε euclideanRegularizer z` minimizes `y ↦ ‖y - ε⁻¹ • z‖ ^ 2` over `Ω`. -/
theorem isMinOn_norm_sub_sq_mirrorMap_euclideanRegularizer {Ω : Set E} (hne : Ω.Nonempty)
    (hcomp : IsCompact Ω) (hconv : Convex ℝ Ω) {ε : ℝ} (hε : 0 < ε) (z : E) :
    IsMinOn (fun y ↦ ‖y - ε⁻¹ • z‖ ^ 2) Ω (mirrorMap Ω ε euclideanRegularizer z) := by
  have hreg := isMirrorRegularizerOn_euclideanRegularizer hne hcomp hconv
  intro y hy
  have hmax := isMaxOn_mirrorMap hreg hε z hy
  change inner ℝ y z - ε * ((1 / 2 : ℝ) * ‖y‖ ^ 2) ≤
    inner ℝ (mirrorMap Ω ε euclideanRegularizer z) z -
      ε * ((1 / 2 : ℝ) * ‖mirrorMap Ω ε euclideanRegularizer z‖ ^ 2) at hmax
  have hid : ∀ w : E, ‖w - ε⁻¹ • z‖ ^ 2 =
      ‖w‖ ^ 2 - 2 * ε⁻¹ * inner ℝ w z + ‖ε⁻¹ • z‖ ^ 2 := fun w ↦ by
    rw [norm_sub_sq_real, real_inner_smul_right]; ring
  change ‖mirrorMap Ω ε euclideanRegularizer z - ε⁻¹ • z‖ ^ 2 ≤ ‖y - ε⁻¹ • z‖ ^ 2
  rw [hid, hid]
  have hm := mul_le_mul_of_nonneg_left
    (by linarith : ε * ‖mirrorMap Ω ε euclideanRegularizer z‖ ^ 2 -
        2 * inner ℝ (mirrorMap Ω ε euclideanRegularizer z) z ≤
      ε * ‖y‖ ^ 2 - 2 * inner ℝ y z) (inv_nonneg.mpr hε.le)
  have h1 : ε⁻¹ * (ε * ‖mirrorMap Ω ε euclideanRegularizer z‖ ^ 2 -
      2 * inner ℝ (mirrorMap Ω ε euclideanRegularizer z) z) =
    ‖mirrorMap Ω ε euclideanRegularizer z‖ ^ 2 -
      2 * ε⁻¹ * inner ℝ (mirrorMap Ω ε euclideanRegularizer z) z := by
    field_simp [hε.ne']
  have h2 : ε⁻¹ * (ε * ‖y‖ ^ 2 - 2 * inner ℝ y z) = ‖y‖ ^ 2 - 2 * ε⁻¹ * inner ℝ y z := by
    field_simp [hε.ne']
  linarith

/-- Scaled Euclidean mirror map as a convex metric projection: for `0 < ε`,
`w ↦ mirrorMap Ω ε euclideanRegularizer (ε • w)` satisfies `TauCeti.IsConvexProj Ω`. -/
theorem isConvexProj_mirrorMap_euclideanRegularizer {Ω : Set E} (hne : Ω.Nonempty)
    (hcomp : IsCompact Ω) (hconv : Convex ℝ Ω) {ε : ℝ} (hε : 0 < ε) :
    TauCeti.IsConvexProj Ω (fun w ↦ mirrorMap Ω ε euclideanRegularizer (ε • w)) := by
  have hreg := isMirrorRegularizerOn_euclideanRegularizer hne hcomp hconv
  intro w
  set p := mirrorMap Ω ε euclideanRegularizer (ε • w)
  refine ⟨mirrorMap_mem hreg hε (ε • w), fun y hy ↦ ?_⟩
  have hvi := inner_sub_mirrorMap_le hreg hε (ε • w) hy
  simp only [euclideanRegularizer_apply, real_inner_smul_right] at hvi
  have hnorm : ‖y‖ ^ 2 - ‖p‖ ^ 2 - ‖y - p‖ ^ 2 = 2 * inner ℝ p (y - p) := by
    have hs := norm_sub_sq_real y p
    rw [real_inner_comm] at hs
    rw [inner_sub_right, real_inner_self_eq_norm_sq]
    linarith
  have hm : ε * inner ℝ (y - p) w ≤ ε * inner ℝ p (y - p) := by
    have hcalc : ε * ((1 / 2 : ℝ) * ‖y‖ ^ 2 - (1 / 2 : ℝ) * ‖p‖ ^ 2) -
        (ε * 1 / 2) * ‖y - p‖ ^ 2 = (ε / 2) * (‖y‖ ^ 2 - ‖p‖ ^ 2 - ‖y - p‖ ^ 2) := by ring
    rw [hcalc, hnorm] at hvi; linarith
  have hw : inner ℝ (y - p) w ≤ inner ℝ p (y - p) := le_of_mul_le_mul_left hm hε
  change inner ℝ (w - p) (y - p) ≤ 0
  rw [inner_sub_left, real_inner_comm (y - p) w]
  linarith

/-- Whenever `P` is a convex metric projection onto `Ω` and `0 < ε`,
`mirrorMap Ω ε euclideanRegularizer z = P (ε⁻¹ • z)`. -/
theorem mirrorMap_euclideanRegularizer_eq_proj {Ω : Set E} (hne : Ω.Nonempty)
    (hcomp : IsCompact Ω) (hconv : Convex ℝ Ω) {ε : ℝ} (hε : 0 < ε)
    {P : E → E} (hP : TauCeti.IsConvexProj Ω P) (z : E) :
    mirrorMap Ω ε euclideanRegularizer z = P (ε⁻¹ • z) := by
  have hproj := isConvexProj_mirrorMap_euclideanRegularizer hne hcomp hconv hε
  have heq := congrFun (hproj.unique hP) (ε⁻¹ • z)
  simpa [smul_inv_smul₀ hε.ne'] using heq

end EuclideanProjectionExample

section EuclideanProjectionHilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- `HasGradientAt` for `euclideanRegularizer`: its Riesz gradient at `x` is `x`. -/
theorem hasGradientAt_euclideanRegularizer (x : E) :
    HasGradientAt euclideanRegularizer x x :=
  hasGradientAt_iff_hasFDerivAt.mpr (hasFDerivAt_half_norm_sq x)

/-- Global differentiability of `euclideanRegularizer` at `x`. -/
theorem differentiableAt_euclideanRegularizer (x : E) :
    DifferentiableAt ℝ euclideanRegularizer x :=
  (hasGradientAt_euclideanRegularizer x).differentiableAt

@[simp, grind =]
theorem gradient_euclideanRegularizer (x : E) :
    gradient euclideanRegularizer x = x :=
  (hasGradientAt_euclideanRegularizer x).gradient

/-- Surjectivity of the Euclidean mirror map onto `Ω`. -/
theorem range_mirrorMap_euclideanRegularizer {Ω : Set E} (hne : Ω.Nonempty)
    (hcomp : IsCompact Ω) (hconv : Convex ℝ Ω) {ε : ℝ} (hε : 0 < ε) :
    Set.range (mirrorMap Ω ε euclideanRegularizer) = Ω :=
  range_mirrorMap_eq_of_differentiableOn
    (isMirrorRegularizerOn_euclideanRegularizer hne hcomp hconv) hε
    fun x _ ↦ differentiableAt_euclideanRegularizer x

/-- On any convex set `Ω` with nonempty relative interior and nonempty relative frontier,
`euclideanRegularizer` is non-steep. -/
theorem isNonSteepRegularizerOn_euclideanRegularizer_of_intrinsicInterior_nonempty
    {Ω : Set E} (hconv : Convex ℝ Ω) (hint : (intrinsicInterior ℝ Ω).Nonempty)
    (hfr : (intrinsicFrontier ℝ Ω).Nonempty) :
    IsNonSteepRegularizerOn Ω euclideanRegularizer := by
  rw [isNonSteepRegularizerOn_iff, isSteepRegularizerOn_iff]
  rintro ⟨_, hsteep⟩
  obtain ⟨x₁, hx₁⟩ := hint
  obtain ⟨x₀, hx₀⟩ := hfr
  let tk : ℕ → ℝ := fun k ↦ ((k : ℝ) + 2)⁻¹
  let u : ℕ → E := fun k ↦ (1 - tk k) • x₀ + tk k • x₁
  have htk_Ioo : ∀ k : ℕ, tk k ∈ Ioo (0 : ℝ) 1 := fun k ↦ by
    have hk2 : (1 : ℝ) < (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    exact ⟨inv_pos.mpr (zero_lt_one.trans hk2), inv_lt_one_of_one_lt₀ hk2⟩
  have hu_int : ∀ k : ℕ, u k ∈ intrinsicInterior ℝ Ω := fun k ↦
    hconv.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior
      hx₁ (intrinsicFrontier_subset_intrinsicClosure hx₀)
      ⟨tk k, 1 - tk k, (htk_Ioo k).1, sub_pos.mpr (htk_Ioo k).2, by ring, by dsimp only [u]; abel⟩
  have htk_zero : Tendsto tk atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
  have hu_lim : Tendsto u atTop (𝓝 x₀) := by
    have hlim : Tendsto (fun k ↦ (1 - tk k) • x₀ + tk k • x₁) atTop
        (𝓝 ((1 - (0 : ℝ)) • x₀ + (0 : ℝ) • x₁)) :=
      ((tendsto_const_nhds.sub htk_zero).smul_const x₀).add (htk_zero.smul_const x₁)
    simpa [u] using hlim
  have hdiv := hsteep x₀ hx₀ u hu_int hu_lim
  simp only [gradient_euclideanRegularizer] at hdiv
  have hconv_proj : Tendsto
      (fun k ↦ ‖(vectorSpan ℝ Ω).topologicalClosure.starProjection (u k)‖) atTop
      (𝓝 ‖(vectorSpan ℝ Ω).topologicalClosure.starProjection x₀‖) :=
    (continuous_norm.comp (vectorSpan ℝ Ω).topologicalClosure.starProjection.continuous).tendsto
      x₀ |>.comp hu_lim
  exact not_tendsto_atTop_of_tendsto_nhds hconv_proj hdiv

/-- Nontrivial witness for `IsNonSteepRegularizerOn`: on any nontrivial real Hilbert space `E`,
there exist a nonempty compact convex set `Ω` with nonempty relative boundary and a `1`-strongly
convex mirror regularizer `ϑ` satisfying `IsNonSteepRegularizerOn Ω ϑ`. -/
theorem exists_nontrivial_isNonSteepRegularizerOn [Nontrivial E] :
    ∃ (Ω : Set E) (ϑ : E → ℝ),
      (intrinsicFrontier ℝ Ω).Nonempty ∧ IsMirrorRegularizerOn Ω 1 ϑ ∧
        IsNonSteepRegularizerOn Ω ϑ := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  set e : E := ‖v‖⁻¹ • v
  have he : ‖e‖ = 1 := norm_smul_inv_norm hv
  let φ : ℝ →ᵃⁱ[ℝ] E := (LinearIsometry.toSpanSingleton ℝ E he).toAffineIsometry
  let Ω : Set E := φ '' Set.Icc (0 : ℝ) 1
  have hΩ_seg : Ω = segment ℝ (0 : E) e := by
    ext x; simp only [Ω, mem_image, segment_eq_image ℝ (0 : E) e, smul_zero, zero_add]; rfl
  have hint_Icc := intrinsicInterior_of_interior_nonempty
    (show (interior (Set.Icc (0 : ℝ) 1)).Nonempty by
      rw [interior_Icc]; exact ⟨1 / 2, by norm_num, by norm_num⟩)
  have hint_Ω : (intrinsicInterior ℝ Ω).Nonempty := by
    rw [AffineIsometry.intrinsicInterior_image, hint_Icc.1, interior_Icc]
    exact ⟨φ (1 / 2), mem_image_of_mem φ ⟨by norm_num, by norm_num⟩⟩
  have hfr_Ω : (intrinsicFrontier ℝ Ω).Nonempty := by
    rw [AffineIsometry.intrinsicFrontier_image, hint_Icc.2, frontier_Icc zero_le_one]
    exact ⟨φ 0, mem_image_of_mem φ (Or.inl rfl)⟩
  refine ⟨Ω, euclideanRegularizer, hfr_Ω, ?_,
    isNonSteepRegularizerOn_euclideanRegularizer_of_intrinsicInterior_nonempty
      (hΩ_seg ▸ convex_segment 0 e) hint_Ω hfr_Ω⟩
  rw [hΩ_seg]
  exact isMirrorRegularizerOn_euclideanRegularizer ⟨0, left_mem_segment ℝ 0 e⟩
    isCompact_segment (convex_segment 0 e)

/-- Nontrivial witness for `IsSteepRegularizerOn`: on any nontrivial real Hilbert space `E`, there
exist a nonempty compact convex set `Ω` with nonempty relative boundary and a `1`-strongly convex
mirror regularizer `ϑ` satisfying `IsSteepRegularizerOn Ω ϑ`. -/
theorem exists_nontrivial_isSteepRegularizerOn [Nontrivial E] :
    ∃ (Ω : Set E) (ϑ : E → ℝ),
      (intrinsicFrontier ℝ Ω).Nonempty ∧ IsMirrorRegularizerOn Ω 1 ϑ ∧
        IsSteepRegularizerOn Ω ϑ := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  set e : E := ‖v‖⁻¹ • v
  have he : ‖e‖ = 1 := norm_smul_inv_norm hv
  let φ : ℝ →ᵃⁱ[ℝ] E := (LinearIsometry.toSpanSingleton ℝ E he).toAffineIsometry
  let Ω : Set E := φ '' Set.Icc (0 : ℝ) 1
  have hΩ_seg : Ω = segment ℝ (0 : E) e := by
    ext x; simp only [Ω, mem_image, segment_eq_image ℝ (0 : E) e, smul_zero, zero_add]; rfl
  let f : ℝ → ℝ := fun t ↦ t * Real.log t + (1 - t) * Real.log (1 - t)
  let ϑ : E → ℝ := fun x ↦ f (inner ℝ x e) + (1 / 2 : ℝ) * ‖x‖ ^ 2
  have hint_Icc := intrinsicInterior_of_interior_nonempty
    (show (interior (Set.Icc (0 : ℝ) 1)).Nonempty by
      rw [interior_Icc]; exact ⟨1 / 2, by norm_num, by norm_num⟩)
  have hfr_eq : intrinsicFrontier ℝ Ω = φ '' {0, 1} := by
    rw [AffineIsometry.intrinsicFrontier_image, hint_Icc.2, frontier_Icc zero_le_one]
  have hint_eq : intrinsicInterior ℝ Ω = φ '' Set.Ioo (0 : ℝ) 1 := by
    rw [AffineIsometry.intrinsicInterior_image, hint_Icc.1, interior_Icc]
  have hcont_ϑ : Continuous ϑ := by
    have h1 : Continuous (fun x : E ↦ inner ℝ x e) := by
      have heq : (fun x : E ↦ inner ℝ x e) = innerSL ℝ e := by ext x; simp [real_inner_comm]
      rw [heq]; exact (innerSL ℝ e).continuous
    exact ((Real.continuous_mul_log.comp h1).add
      (Real.continuous_mul_log.comp (continuous_const.sub h1))).add (by fun_prop)
  have hf_conv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) f := by
    have hc1 : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun t : ℝ ↦ t * Real.log t) :=
      Real.convexOn_mul_log.subset Icc_subset_Ici_self (convex_Icc 0 1)
    let aff : ℝ →ᵃ[ℝ] ℝ := AffineMap.lineMap (1 : ℝ) 0
    have haff : ∀ t : ℝ, aff t = 1 - t := fun t ↦ by
      simp [aff, AffineMap.lineMap_apply_module, sub_eq_neg_add, add_comm]
    have hc2 : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun t : ℝ ↦ (1 - t) * Real.log (1 - t)) := by
      have hcomp := (Real.convexOn_mul_log.comp_affineMap aff).subset
        (fun t ht ↦ by simp only [mem_preimage, mem_Ici, haff]; linarith [ht.2]) (convex_Icc 0 1)
      have hfun : (fun x : ℝ ↦ x * Real.log x) ∘ ⇑aff = fun t : ℝ ↦ (1 - t) * Real.log (1 - t) :=
        funext fun t ↦ by simp [haff t]
      exact hfun ▸ hcomp
    exact hc1.add hc2
  have hsc_ϑ : StrongConvexOn Ω 1 ϑ := by
    rw [strongConvexOn_iff_convex]
    have hmaps : ∀ x ∈ Ω, inner ℝ x e ∈ Set.Icc (0 : ℝ) 1 := by
      rintro _ ⟨t, ht, rfl⟩
      change inner ℝ (t • e) e ∈ Set.Icc 0 1
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, he, one_pow, mul_one]; exact ht
    have hfun : (fun x : E ↦ ϑ x - 1 / 2 * ‖x‖ ^ 2) = fun x : E ↦ f (inner ℝ x e) := by
      ext x; simp [ϑ]
    rw [hfun]
    refine ⟨hΩ_seg ▸ convex_segment 0 e, fun x hx y hy a b ha hb hab ↦ ?_⟩
    simpa only [inner_add_left, real_inner_smul_left, smul_eq_mul] using
      hf_conv.2 (hmaps x hx) (hmaps y hy) ha hb hab
  have hreg : IsMirrorRegularizerOn Ω 1 ϑ :=
    IsMirrorRegularizerOn.of_continuousOn (hΩ_seg ▸ ⟨0, left_mem_segment ℝ 0 e⟩)
      (hΩ_seg ▸ isCompact_segment) (hΩ_seg ▸ convex_segment 0 e) one_pos
      hcont_ϑ.continuousOn hsc_ϑ
  have hgrad_ϑ : ∀ x : E, inner ℝ x e ∈ Set.Ioo (0 : ℝ) 1 →
      HasGradientAt ϑ ((Real.log (inner ℝ x e) - Real.log (1 - inner ℝ x e)) • e + x) x := by
    intro x hx
    set t := inner ℝ x e
    have hf_deriv : HasDerivAt f (Real.log t - Real.log (1 - t)) t := by
      have h1 := Real.hasDerivAt_mul_log hx.1.ne'
      have hsub : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t :=
        (hasDerivAt_id t).const_sub (1 : ℝ)
      have h2 := (Real.hasDerivAt_mul_log (sub_pos.mpr hx.2).ne').comp t hsub
      have ha := h1.add h2
      have hfn : ((fun s ↦ s * Real.log s) + (fun s ↦ s * Real.log s) ∘ fun s ↦ 1 - s) = f := by
        ext s; simp [f]
      rw [hfn] at ha
      convert ha using 1; ring
    have hinner_fd : HasFDerivAt (fun y : E ↦ inner ℝ y e) (InnerProductSpace.toDual ℝ E e) x := by
      have heq : (fun y : E ↦ inner ℝ y e) = InnerProductSpace.toDual ℝ E e := by
        ext y; simp [real_inner_comm]
      rw [heq]; exact (InnerProductSpace.toDual ℝ E e).hasFDerivAt
    have hcomp_fd : HasFDerivAt (fun y : E ↦ f (inner ℝ y e))
        ((Real.log t - Real.log (1 - t)) • InnerProductSpace.toDual ℝ E e) x := by
      simpa only [Function.comp_def] using hf_deriv.comp_hasFDerivAt x hinner_fd
    rw [hasGradientAt_iff_hasFDerivAt, map_add, map_smul]
    exact hcomp_fd.add (hasFDerivAt_half_norm_sq x)
  have he_span : e ∈ (vectorSpan ℝ Ω).topologicalClosure := by
    refine Submodule.le_topologicalClosure _ ?_
    have h0 : (0 : E) ∈ Ω := ⟨0, left_mem_Icc.mpr zero_le_one, by change (0 : ℝ) • e = 0; simp⟩
    have h1 : e ∈ Ω := ⟨1, right_mem_Icc.mpr zero_le_one, by change (1 : ℝ) • e = e; simp⟩
    simpa using vsub_mem_vectorSpan ℝ h1 h0
  refine ⟨Ω, ϑ, ⟨φ 0, by rw [hfr_eq]; exact mem_image_of_mem φ (Or.inl rfl)⟩, hreg, ?_⟩
  rw [isSteepRegularizerOn_iff]
  refine ⟨fun x hx ↦ ?_, fun x₀ hx₀ u hu_int hu_lim ↦ ?_⟩
  · rw [hint_eq] at hx
    obtain ⟨t, ht, rfl⟩ := hx
    have hte : inner ℝ (φ t) e = t := by
      change inner ℝ (t • e) e = t
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, he, one_pow, mul_one]
    exact (hgrad_ϑ (φ t) (by rw [hte]; exact ht)).differentiableAt
  · set P := (vectorSpan ℝ Ω).topologicalClosure.starProjection
    let tk : ℕ → ℝ := fun k ↦ inner ℝ (u k) e
    have htk_Ioo : ∀ k : ℕ, tk k ∈ Set.Ioo (0 : ℝ) 1 := fun k ↦ by
      obtain ⟨t, ht, htu⟩ := hint_eq ▸ hu_int k
      have hte : tk k = t := by
        dsimp only [tk]; rw [← htu]
        change inner ℝ (t • e) e = t
        rw [real_inner_smul_left, real_inner_self_eq_norm_sq, he, one_pow, mul_one]
      rw [hte]; exact ht
    have hnorm_ge : ∀ k : ℕ, |Real.log (tk k) - Real.log (1 - tk k) + tk k| ≤
        ‖P (gradient ϑ (u k))‖ := fun k ↦ by
      have hg : gradient ϑ (u k) = (Real.log (tk k) - Real.log (1 - tk k)) • e + u k :=
        (hgrad_ϑ (u k) (htk_Ioo k)).gradient
      have north : inner ℝ (gradient ϑ (u k) - P (gradient ϑ (u k))) e = 0 :=
        Submodule.starProjection_inner_eq_zero _ _ he_span
      have hinner_eq : inner ℝ (P (gradient ϑ (u k))) e =
          Real.log (tk k) - Real.log (1 - tk k) + tk k := by
        rw [inner_sub_left, sub_eq_zero] at north
        rw [← north, hg, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he,
          one_pow, mul_one]
      calc |Real.log (tk k) - Real.log (1 - tk k) + tk k|
          = |inner ℝ (P (gradient ϑ (u k))) e| := by rw [hinner_eq]
        _ ≤ ‖P (gradient ϑ (u k))‖ * ‖e‖ := abs_real_inner_le_norm _ _
        _ = ‖P (gradient ϑ (u k))‖ := by rw [he, mul_one]
    have htk_lim : Tendsto tk atTop (𝓝 (inner ℝ x₀ e)) := by
      have heq : tk = fun k ↦ (innerSL ℝ e) (u k) := by ext k; simp [tk, real_inner_comm]
      have hl : Tendsto (fun k ↦ (innerSL ℝ e) (u k)) atTop (𝓝 ((innerSL ℝ e) x₀)) :=
        (innerSL ℝ e).continuous.tendsto x₀ |>.comp hu_lim
      rw [heq]; simpa [real_inner_comm] using hl
    rw [hfr_eq] at hx₀
    obtain ⟨s, hs, rfl⟩ := hx₀
    have hse : inner ℝ (φ s) e = s := by
      change inner ℝ (s • e) e = s
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, he, one_pow, mul_one]
    rw [hse] at htk_lim
    refine tendsto_atTop_mono hnorm_ge ?_
    rcases mem_insert_iff.mp hs with rfl | hs1
    · have ht_gt : Tendsto tk atTop (𝓝[>] 0) :=
        tendsto_nhdsWithin_iff.mpr ⟨htk_lim, Eventually.of_forall fun k ↦ (htk_Ioo k).1⟩
      have hlog0 : Tendsto (fun k ↦ -Real.log (tk k)) atTop atTop :=
        tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp ht_gt)
      have hrem : Tendsto (fun k ↦ Real.log (1 - tk k) - tk k) atTop (𝓝 (Real.log 1 - 0)) := by
        have h1 : Tendsto (fun k ↦ 1 - tk k) atTop (𝓝 (1 - 0)) := tendsto_const_nhds.sub htk_lim
        rw [sub_zero] at h1
        exact ((Real.continuousAt_log one_ne_zero).tendsto.comp h1).sub htk_lim
      exact tendsto_atTop_mono (fun k ↦ neg_le_abs _)
        ((hlog0.atTop_add hrem).congr fun k ↦ by ring)
    · rw [mem_singleton_iff.mp hs1] at htk_lim
      have h1_lim : Tendsto (fun k ↦ 1 - tk k) atTop (𝓝 (1 - 1)) := tendsto_const_nhds.sub htk_lim
      rw [sub_self] at h1_lim
      have h1_gt : Tendsto (fun k ↦ 1 - tk k) atTop (𝓝[>] 0) :=
        tendsto_nhdsWithin_iff.mpr ⟨h1_lim,
          Eventually.of_forall fun k ↦ sub_pos.mpr (htk_Ioo k).2⟩
      have hlog1 : Tendsto (fun k ↦ -Real.log (1 - tk k)) atTop atTop :=
        tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp h1_gt)
      have hrem : Tendsto (fun k ↦ Real.log (tk k) + tk k) atTop (𝓝 (Real.log 1 + 1)) :=
        ((Real.continuousAt_log one_ne_zero).tendsto.comp htk_lim).add htk_lim
      exact tendsto_atTop_mono (fun k ↦ le_abs_self _)
        ((hlog1.atTop_add hrem).congr fun k ↦ by ring)

end EuclideanProjectionHilbert

section EuclideanProjectionFiniteDimensional

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- In finite dimensions, `euclideanRegularizer` is non-steep on every convex set `Ω` whose
relative boundary `intrinsicFrontier ℝ Ω` is nonempty. -/
theorem isNonSteepRegularizerOn_euclideanRegularizer {Ω : Set E} (hconv : Convex ℝ Ω)
    (hfr : (intrinsicFrontier ℝ Ω).Nonempty) :
    IsNonSteepRegularizerOn Ω euclideanRegularizer := by
  have hne : Ω.Nonempty :=
    intrinsicClosure_nonempty.mp (hfr.mono intrinsicFrontier_subset_intrinsicClosure)
  exact isNonSteepRegularizerOn_euclideanRegularizer_of_intrinsicInterior_nonempty hconv
    (hne.intrinsicInterior hconv) hfr

end EuclideanProjectionFiniteDimensional

section SoftmaxEntropyExample

/-- Standard probability simplex embedded in `EuclideanSpace ℝ A`. -/
def euclideanSimplex (A : Type*) [Fintype A] : Set (EuclideanSpace ℝ A) :=
  {x | (∀ a, 0 ≤ x a) ∧ ∑ a, x a = 1}

/-- Definitional equality for `Papers.arxiv_2011_10682.euclideanSimplex`. -/
theorem euclideanSimplex_def (A : Type*) [Fintype A] :
    euclideanSimplex A = {x | (∀ a, 0 ≤ x a) ∧ ∑ a, x a = 1} := rfl

section SoftmaxEntropyOps

variable {A : Type*} [Fintype A]

@[simp, grind =]
theorem mem_euclideanSimplex_iff {x : EuclideanSpace ℝ A} :
    x ∈ euclideanSimplex A ↔ (∀ a, 0 ≤ x a) ∧ ∑ a, x a = 1 :=
  Iff.rfl

/-- Unshifted negative Shannon entropy regularizer `ϑ(x) = ∑ a, x a * log (x a)` on
`EuclideanSpace ℝ A` (`0 * log 0 = 0`). -/
noncomputable def negEntropyRegularizer (x : EuclideanSpace ℝ A) : ℝ :=
  ∑ a, x a * Real.log (x a)

/-- Definitional equality for `Papers.arxiv_2011_10682.negEntropyRegularizer`. -/
theorem negEntropyRegularizer_def (x : EuclideanSpace ℝ A) :
    negEntropyRegularizer x = ∑ a, x a * Real.log (x a) := rfl

@[simp, grind =]
theorem negEntropyRegularizer_apply (x : EuclideanSpace ℝ A) :
    negEntropyRegularizer x = ∑ a, x a * Real.log (x a) := rfl

/-- Softmax (logit) mirror map `C_ε(z)_a = exp(ε⁻¹ * z_a) * (∑ b, exp(ε⁻¹ * z_b))⁻¹` on
`EuclideanSpace ℝ A`. -/
noncomputable def softmaxMap (ε : ℝ) (z : EuclideanSpace ℝ A) : EuclideanSpace ℝ A :=
  WithLp.toLp 2 (fun a ↦ Real.exp (ε⁻¹ * z a) * (∑ b, Real.exp (ε⁻¹ * z b))⁻¹)

/-- Definitional equality for `Papers.arxiv_2011_10682.softmaxMap`. -/
theorem softmaxMap_def (ε : ℝ) (z : EuclideanSpace ℝ A) :
    softmaxMap ε z =
      WithLp.toLp 2 (fun a ↦ Real.exp (ε⁻¹ * z a) * (∑ b, Real.exp (ε⁻¹ * z b))⁻¹) := rfl

@[simp, grind =]
theorem softmaxMap_apply (ε : ℝ) (z : EuclideanSpace ℝ A) (a : A) :
    softmaxMap ε z a = Real.exp (ε⁻¹ * z a) * (∑ b, Real.exp (ε⁻¹ * z b))⁻¹ := rfl

private lemma norm_sq_le_l1NormVec_sq (v : EuclideanSpace ℝ A) :
    ‖v‖ ^ 2 ≤ l1NormVec (WithLp.ofLp v) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, l1NormVec_apply, sq (∑ a : A, |v a|), Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  rw [Real.norm_eq_abs, sq, Finset.mul_sum]
  exact Finset.single_le_sum (fun b _ ↦ mul_nonneg (abs_nonneg (v a)) (abs_nonneg (v b)))
    (Finset.mem_univ a)

/-- Riesz gradient of `negEntropyRegularizer` at any vector `x` with nowhere-vanishing coordinates:
`HasGradientAt negEntropyRegularizer (WithLp.toLp 2 (fun a ↦ log (x a) + 1)) x`. -/
theorem hasGradientAt_negEntropyRegularizer {x : EuclideanSpace ℝ A} (hx : ∀ a, x a ≠ 0) :
    HasGradientAt negEntropyRegularizer (WithLp.toLp 2 (fun a ↦ Real.log (x a) + 1)) x := by
  have hterm : ∀ a ∈ (Finset.univ : Finset A),
      HasFDerivAt (fun y : EuclideanSpace ℝ A ↦ y a * Real.log (y a))
        ((Real.log (x a) + 1) • (EuclideanSpace.proj a : EuclideanSpace ℝ A →L[ℝ] ℝ)) x :=
    fun a _ ↦
      ((Real.hasDerivAt_mul_log (hx a)).comp_hasFDerivAt x
        (EuclideanSpace.proj a : EuclideanSpace ℝ A →L[ℝ] ℝ).hasFDerivAt).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
  have hsum := HasFDerivAt.fun_sum hterm
  rw [hasGradientAt_iff_hasFDerivAt]
  convert hsum using 1
  · ext w; simp [negEntropyRegularizer_apply]
  · ext w
    rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [mul_comm]

/-- On a nonempty finite action set `A`, `negEntropyRegularizer` is a `1`-strongly convex mirror
regularizer on `euclideanSimplex A`. -/
theorem isMirrorRegularizerOn_negEntropyRegularizer [Nonempty A] :
    IsMirrorRegularizerOn (euclideanSimplex A) 1 negEntropyRegularizer := by
  have hne : (euclideanSimplex A).Nonempty :=
    ⟨WithLp.toLp 2 (fun _ : A ↦ (Fintype.card A : ℝ)⁻¹),
      ProbabilityTheory.isProbDist_iff.mp isProbDist_uniform⟩
  have hcomp : IsCompact (euclideanSimplex A) := by
    have himg : euclideanSimplex A =
        (fun p : A → ℝ ↦ WithLp.toLp 2 p) '' {p : A → ℝ | ProbabilityTheory.IsProbDist p} := by
      ext x
      simp only [mem_euclideanSimplex_iff, mem_image, mem_ofPred_eq,
        ProbabilityTheory.isProbDist_iff]
      exact ⟨fun hx ↦ ⟨WithLp.ofLp x, hx, rfl⟩, by rintro ⟨p, hp, rfl⟩; exact hp⟩
    rw [himg]
    exact isCompact_isProbDist.image (PiLp.continuous_toLp 2 (fun _ : A ↦ ℝ))
  have hconv : Convex ℝ (euclideanSimplex A) := by
    intro x hx y hy a b ha hb hab
    refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), ?_⟩
    simp_rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hx.2, hy.2, mul_one, hab]
  have hcont : Continuous (negEntropyRegularizer (A := A)) := by
    rw [funext negEntropyRegularizer_def]
    exact continuous_finsetSum _ fun a _ ↦
      Real.continuous_mul_log.comp (PiLp.continuous_apply 2 (fun _ : A ↦ ℝ) a)
  have hsc : StrongConvexOn (euclideanSimplex A) 1 negEntropyRegularizer := by
    refine ⟨hconv, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hpx : ProbabilityTheory.IsProbDist (WithLp.ofLp x) :=
      ProbabilityTheory.isProbDist_iff.mpr hx
    have hpy : ProbabilityTheory.IsProbDist (WithLp.ofLp y) :=
      ProbabilityTheory.isProbDist_iff.mpr hy
    have hpin := isStronglyConvexWrt_l1NormVec_shiftedNegEntropy.2 hpx hpy ha hb hab
    have hnorm := norm_sq_le_l1NormVec_sq (x - y)
    have hquad : a * b * (1 / 2 * ‖x - y‖ ^ 2) ≤
        a * b * (1 / 2 * l1NormVec (WithLp.ofLp x - WithLp.ofLp y) ^ 2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnorm (by norm_num)) (mul_nonneg ha hb)
    have hshift : ∀ z : EuclideanSpace ℝ A,
        shiftedNegEntropy (WithLp.ofLp z) = negEntropyRegularizer z + Real.log (Fintype.card A) :=
      fun _ ↦ rfl
    change negEntropyRegularizer (a • x + b • y) ≤
      a * negEntropyRegularizer x + b * negEntropyRegularizer y - a * b * (1 / 2 * ‖x - y‖ ^ 2)
    change shiftedNegEntropy (WithLp.ofLp (a • x + b • y)) ≤ _ at hpin
    rw [hshift, hshift, hshift] at hpin
    have hlog_eq : a * Real.log (Fintype.card A) + b * Real.log (Fintype.card A) =
        Real.log (Fintype.card A) := by
      rw [← add_mul, hab, one_mul]
    linarith
  exact IsMirrorRegularizerOn.of_continuousOn hne hcomp hconv one_pos hcont.continuousOn hsc

/-- Relative interior of `euclideanSimplex A`: a vector `x : EuclideanSpace ℝ A` lies in
`intrinsicInterior ℝ (euclideanSimplex A)` iff `∀ a, 0 < x a` and `∑ a, x a = 1`. -/
theorem mem_intrinsicInterior_euclideanSimplex_iff {x : EuclideanSpace ℝ A} :
    x ∈ intrinsicInterior ℝ (euclideanSimplex A) ↔ (∀ a, 0 < x a) ∧ ∑ a, x a = 1 := by
  classical
  refine ⟨fun hx ↦ ?_, fun ⟨hpos, hsum⟩ ↦ ?_⟩
  · have hx_mem := mem_euclideanSimplex_iff.mp (intrinsicInterior_subset hx)
    refine ⟨fun a ↦ lt_of_le_of_ne (hx_mem.1 a) fun h0 ↦ ?_, hx_mem.2⟩
    let g : EuclideanSpace ℝ A →ᵃ[ℝ] ℝ := (EuclideanSpace.projₗ a).toAffineMap
    have hg_nn : ∀ y ∈ euclideanSimplex A, 0 ≤ g y :=
      fun y hy ↦ (mem_euclideanSimplex_iff.mp hy).1 a
    have hgx : g x = 0 := h0.symm
    have hsingle : EuclideanSpace.single a (1 : ℝ) ∈ euclideanSimplex A := by
      rw [mem_euclideanSimplex_iff]
      refine ⟨fun b ↦ ?_, by simp [EuclideanSpace.single]⟩
      by_cases hba : b = a <;> simp [EuclideanSpace.single, hba]
    have hzero := TauCeti.eq_zero_of_nonneg_of_mem_intrinsicInterior hg_nn hx hgx hsingle
    change EuclideanSpace.single a (1 : ℝ) a = 0 at hzero
    simp [EuclideanSpace.single] at hzero
  · have hx_mem : x ∈ euclideanSimplex A := ⟨fun a ↦ (hpos a).le, hsum⟩
    rw [TauCeti.mem_intrinsicInterior_iff_eventually]
    refine ⟨subset_affineSpan ℝ _ hx_mem, ?_⟩
    have hopen : IsOpen {y : EuclideanSpace ℝ A | ∀ a, 0 < y a} := by
      have heq : {y : EuclideanSpace ℝ A | ∀ a, 0 < y a} =
          ⋂ a : A, (fun y : EuclideanSpace ℝ A ↦ y a) ⁻¹' Set.Ioi 0 := by ext y; simp
      rw [heq]
      exact isOpen_iInter_of_finite fun a ↦
        isOpen_Ioi.preimage (PiLp.continuous_apply 2 (fun _ : A ↦ ℝ) a)
    let sumL : EuclideanSpace ℝ A →ₗ[ℝ] ℝ := ∑ a : A, EuclideanSpace.projₗ a
    have hker : vectorSpan ℝ (euclideanSimplex A) ≤ LinearMap.ker sumL := by
      rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨u, hu, w, hw, rfl⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker, sumL, LinearMap.sum_apply, vsub_eq_sub,
        map_sub]
      change (∑ a, u a) - (∑ a, w a) = 0
      rw [(mem_euclideanSimplex_iff.mp hu).2, (mem_euclideanSimplex_iff.mp hw).2, sub_self]
    filter_upwards [hopen.mem_nhds hpos] with y hy hy_aff
    have hvsub : y - x ∈ vectorSpan ℝ (euclideanSimplex A) := by
      rw [← direction_affineSpan]
      exact AffineSubspace.vsub_mem_direction hy_aff (subset_affineSpan ℝ _ hx_mem)
    have hsum_diff : (∑ a, y a) - (∑ a, x a) = 0 := by
      have hk := hker hvsub
      simpa [sumL, Finset.sum_sub_distrib] using hk
    exact ⟨fun a ↦ (hy a).le, by linarith⟩

/-- On a nonempty finite action set `A`, `negEntropyRegularizer` is steep on
`euclideanSimplex A`. -/
theorem isSteepRegularizerOn_negEntropyRegularizer [Nonempty A] :
    IsSteepRegularizerOn (euclideanSimplex A) negEntropyRegularizer := by
  classical
  rw [isSteepRegularizerOn_iff]
  refine ⟨fun x hx ↦ ?_, fun x₀ hx₀ u hu_int hu_lim ↦ ?_⟩
  · have hpos := (mem_intrinsicInterior_euclideanSimplex_iff.mp hx).1
    exact (hasGradientAt_negEntropyRegularizer fun a ↦ (hpos a).ne').differentiableAt
  · have hclosed := isMirrorRegularizerOn_negEntropyRegularizer (A := A).isClosed
    rw [← hclosed.sdiff_intrinsicInterior] at hx₀
    obtain ⟨hx₀_mem, hx₀_not⟩ := hx₀
    rw [mem_euclideanSimplex_iff] at hx₀_mem
    rw [mem_intrinsicInterior_euclideanSimplex_iff] at hx₀_not
    have hex0 : ∃ a₀ : A, x₀ a₀ = 0 := by
      by_contra hall; push Not at hall
      exact hx₀_not ⟨fun a ↦ lt_of_le_of_ne (hx₀_mem.1 a) (hall a).symm, hx₀_mem.2⟩
    obtain ⟨a₀, ha₀⟩ := hex0
    have hex1 : ∃ a₁ : A, 0 < x₀ a₁ := by
      by_contra hall; push Not at hall
      linarith [hx₀_mem.2, Finset.sum_nonpos (s := Finset.univ) fun a _ ↦ hall a]
    obtain ⟨a₁, ha₁⟩ := hex1
    have hsingle_mem : ∀ a : A, EuclideanSpace.single a (1 : ℝ) ∈ euclideanSimplex A := fun a ↦
      ⟨fun b ↦ by by_cases hba : b = a <;> simp [EuclideanSpace.single, hba],
        by simp [EuclideanSpace.single]⟩
    set v : EuclideanSpace ℝ A := EuclideanSpace.single a₁ 1 - EuclideanSpace.single a₀ 1
    have hv_span : v ∈ (vectorSpan ℝ (euclideanSimplex A)).topologicalClosure :=
      Submodule.le_topologicalClosure _
        (vsub_mem_vectorSpan ℝ (hsingle_mem a₁) (hsingle_mem a₀))
    have ha₁_ne : a₁ ≠ a₀ := fun h ↦ by subst h; linarith
    have hv_ne : v ≠ 0 := fun h0 ↦ by
      have hc := congrArg (fun w : EuclideanSpace ℝ A ↦ w a₁) h0
      simp [v, EuclideanSpace.single, ha₁_ne] at hc
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    set P := (vectorSpan ℝ (euclideanSimplex A)).topologicalClosure.starProjection
    have hbound : ∀ k : ℕ, ‖v‖⁻¹ * (Real.log (u k a₁) - Real.log (u k a₀)) ≤
        ‖P (gradient negEntropyRegularizer (u k))‖ := fun k ↦ by
      have hu_pos := (mem_intrinsicInterior_euclideanSimplex_iff.mp (hu_int k)).1
      have hg := (hasGradientAt_negEntropyRegularizer fun a ↦ (hu_pos a).ne').gradient
      have horth := Submodule.starProjection_inner_eq_zero
        (K := (vectorSpan ℝ (euclideanSimplex A)).topologicalClosure)
        (gradient negEntropyRegularizer (u k)) v hv_span
      rw [inner_sub_left, sub_eq_zero] at horth
      have hinner : inner ℝ (P (gradient negEntropyRegularizer (u k))) v =
          Real.log (u k a₁) - Real.log (u k a₀) := by
        rw [← horth, hg, inner_sub_right, EuclideanSpace.inner_single_right,
          EuclideanSpace.inner_single_right]
        simp [sub_eq_add_neg]
      have hcs : Real.log (u k a₁) - Real.log (u k a₀) ≤
          ‖v‖ * ‖P (gradient negEntropyRegularizer (u k))‖ := by
        rw [← hinner, mul_comm]; exact real_inner_le_norm _ _
      exact (inv_mul_le_iff₀ hv_pos).mpr hcs
    have hu_coord : ∀ a : A, Tendsto (fun k ↦ u k a) atTop (𝓝 (x₀ a)) := fun a ↦
      (PiLp.continuous_apply 2 (fun _ : A ↦ ℝ) a).tendsto x₀ |>.comp hu_lim
    have hlog_a₁ : Tendsto (fun k ↦ Real.log (u k a₁)) atTop (𝓝 (Real.log (x₀ a₁))) :=
      (Real.continuousAt_log ha₁.ne').tendsto.comp (hu_coord a₁)
    have hu_a₀_gt : Tendsto (fun k ↦ u k a₀) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨ha₀ ▸ hu_coord a₀,
        Eventually.of_forall fun k ↦
          (mem_intrinsicInterior_euclideanSimplex_iff.mp (hu_int k)).1 a₀⟩
    have hlog_a₀ : Tendsto (fun k ↦ -Real.log (u k a₀)) atTop atTop :=
      tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hu_a₀_gt)
    have hdiff_div : Tendsto (fun k ↦ Real.log (u k a₁) - Real.log (u k a₀)) atTop atTop :=
      (hlog_a₀.atTop_add hlog_a₁).congr fun k ↦ by ring
    exact tendsto_atTop_mono hbound (Tendsto.const_mul_atTop (inv_pos.mpr hv_pos) hdiff_div)

/-- Exact closed-form softmax formula for the entropic mirror map on `euclideanSimplex A`: for
`0 < ε`, `mirrorMap (euclideanSimplex A) ε negEntropyRegularizer z = softmaxMap ε z`. -/
theorem mirrorMap_negEntropyRegularizer_eq_softmaxMap [Nonempty A] {ε : ℝ} (hε : 0 < ε)
    (z : EuclideanSpace ℝ A) :
    mirrorMap (euclideanSimplex A) ε negEntropyRegularizer z = softmaxMap ε z := by
  set Z : ℝ := ∑ b : A, Real.exp (ε⁻¹ * z b)
  obtain ⟨a₀⟩ := ‹Nonempty A›
  have hZ_pos : 0 < Z := Finset.sum_pos (fun b _ ↦ Real.exp_pos _) ⟨a₀, Finset.mem_univ a₀⟩
  have hs_pos : ∀ a : A, 0 < softmaxMap ε z a := fun a ↦
    mul_pos (Real.exp_pos _) (inv_pos.mpr hZ_pos)
  have hs_sum : ∑ a, softmaxMap ε z a = 1 := by
    simp_rw [softmaxMap_apply, ← Finset.sum_mul]; exact mul_inv_cancel₀ hZ_pos.ne'
  have hs_mem : softmaxMap ε z ∈ euclideanSimplex A := ⟨fun a ↦ (hs_pos a).le, hs_sum⟩
  have hga := hasGradientAt_negEntropyRegularizer (x := softmaxMap ε z) fun a ↦ (hs_pos a).ne'
  refine (mirrorMap_eq_iff_kkt isMirrorRegularizerOn_negEntropyRegularizer hε
    hs_mem hga.differentiableAt).mpr fun y hy ↦ ?_
  rw [hga.gradient]
  have hcoord : ∀ a : A, (z - ε • WithLp.toLp 2 (fun b ↦ Real.log (softmaxMap ε z b) + 1)) a =
      ε * (Real.log Z - 1) := fun a ↦ by
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, softmaxMap_apply]
    rw [Real.log_mul (Real.exp_pos _).ne' (inv_pos.mpr hZ_pos).ne', Real.log_exp, Real.log_inv]
    have hεz : ε * (ε⁻¹ * z a) = z a := mul_inv_cancel_left₀ hε.ne' (z a)
    linarith
  rw [PiLp.inner_apply]
  have hsum_zero : ∑ a : A, inner ℝ
      ((z - ε • WithLp.toLp 2 (fun b ↦ Real.log (softmaxMap ε z b) + 1)) a)
      ((y - softmaxMap ε z) a) = 0 := by
    have heq : ∀ a : A,
        inner ℝ ((z - ε • WithLp.toLp 2 (fun b ↦ Real.log (softmaxMap ε z b) + 1)) a)
          ((y - softmaxMap ε z) a) = (ε * (Real.log Z - 1)) * (y a - softmaxMap ε z a) :=
      fun a ↦ by rw [hcoord a, PiLp.sub_apply, Real.inner_apply, mul_comm]
    simp_rw [heq, ← Finset.mul_sum, Finset.sum_sub_distrib,
      (mem_euclideanSimplex_iff.mp hy).2, hs_sum, sub_self, mul_zero]
  exact hsum_zero.le

/-- Kullback–Leibler divergence identity for `negEntropyRegularizer`: for `x ∈ euclideanSimplex A`
and `y ∈ intrinsicInterior ℝ (euclideanSimplex A)`,
`bregmanDivergence negEntropyRegularizer x y = ∑ a, x a * log (x a / y a)`. -/
theorem bregmanDivergence_negEntropyRegularizer_eq_kl
    {x y : EuclideanSpace ℝ A} (hx : x ∈ euclideanSimplex A)
    (hy : y ∈ intrinsicInterior ℝ (euclideanSimplex A)) :
    bregmanDivergence negEntropyRegularizer x y = ∑ a, x a * Real.log (x a / y a) := by
  obtain ⟨hy_pos, hy_sum⟩ := mem_intrinsicInterior_euclideanSimplex_iff.mp hy
  have hx_sum := (mem_euclideanSimplex_iff.mp hx).2
  have hga := hasGradientAt_negEntropyRegularizer fun a ↦ (hy_pos a).ne'
  rw [bregmanDivergence_eq_inner_gradient hga.differentiableAt x, hga.gradient,
    negEntropyRegularizer_apply, negEntropyRegularizer_apply, PiLp.inner_apply]
  have hinner : ∑ a : A, inner ℝ (WithLp.toLp 2 (fun b ↦ Real.log (y b) + 1) a) ((x - y) a) =
      (∑ a, (x a * Real.log (y a) - y a * Real.log (y a))) + ((∑ a, x a) - (∑ a, y a)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [PiLp.sub_apply, Real.inner_apply]; ring
  rw [hinner, hx_sum, hy_sum, sub_self, add_zero, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases hxa : x a = 0
  · simp [hxa]
  · rw [Real.log_div hxa (hy_pos a).ne']; ring

end SoftmaxEntropyOps

end SoftmaxEntropyExample

end Papers.arxiv_2011_10682

end
