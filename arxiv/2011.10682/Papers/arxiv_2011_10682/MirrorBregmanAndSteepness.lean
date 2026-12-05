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

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Papers.arxiv_2011_10682.MirrorRegularizer

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Dual-Primal Bregman Divergence Identities, Steepness, and Range Geometry

This module formalizes dual-primal Bregman divergence identities and steep versus non-steep mirror
regularizer boundary geometry from the Appendix of Gao and Pavel (`arXiv:2011.10682v3`):

1. General strict-convexity positivity and diagonal characterization of `bregmanDivergence`.
2. Dual-primal Bregman divergence formulas and bounds for `mirrorConj`, including unconditional
   boundary comparison and exact equality at differentiable relative-interior points.
3. Steep (`IsSteepRegularizerOn`) and non-steep (`IsNonSteepRegularizerOn`) regularizers, sharp
   range characterizations of `mirrorMap`, and the Note 1 counterexample to unguarded non-steep
   surjectivity.

## Main declarations

- `Papers.arxiv_2011_10682.bregmanDivergence_nonneg_of_convexOn`,
  `Papers.arxiv_2011_10682.bregmanDivergence_pos_of_strictConvexOn`,
  `Papers.arxiv_2011_10682.bregmanDivergence_eq_zero_iff_of_strictConvexOn`,
  `Papers.arxiv_2011_10682.bregmanDivergence_mirrorConj_eq`,
  `Papers.arxiv_2011_10682.half_mul_norm_mirrorMap_sub_sq_le_bregmanDivergence_mirrorConj`,
  `Papers.arxiv_2011_10682.mul_bregmanDivergence_mirrorMap_le_bregmanDivergence_mirrorConj`,
  `Papers.arxiv_2011_10682.bregmanDivergence_mirrorConj_eq_mul_bregmanDivergence`: primal and
  dual-primal Bregman divergence identities and bounds.
- `Papers.arxiv_2011_10682.IsSteepRegularizerOn`,
  `Papers.arxiv_2011_10682.IsNonSteepRegularizerOn`,
  `Papers.arxiv_2011_10682.range_mirrorMap_eq_subdiffDomain`,
  `Papers.arxiv_2011_10682.range_mirrorMap_eq_of_differentiableOn`,
  `Papers.arxiv_2011_10682.range_mirrorMap_eq_intrinsicInterior_of_isSteepRegularizerOn`:
  steepness predicates and sharp range theorems.
- `Papers.arxiv_2011_10682.partiallySteepEntropyQuad`,
  `Papers.arxiv_2011_10682.erratum_lemma_8_1_iv_nonsteep_not_surjective`,
  `Papers.arxiv_2011_10682.range_mirrorMap_partiallySteepEntropyQuad`: boundary non-surjectivity
  counterexample for partially steep regularizers.

## Source correspondence

Anchored to `Continuous_Time_Rates_In_Potential_Monotone_Game.tex`:

- Lemma 8.2 (parts `(i)` and `(ii)`):
  `bregmanDivergence_nonneg_of_convexOn`, `bregmanDivergence_pos_of_strictConvexOn`,
  `bregmanDivergence_eq_zero_iff_of_strictConvexOn`, `bregmanDivergence_mirrorConj_eq`,
  `half_mul_norm_mirrorMap_sub_sq_le_bregmanDivergence_mirrorConj`,
  `mul_bregmanDivergence_mirrorMap_le_bregmanDivergence_mirrorConj`,
  `bregmanDivergence_mirrorConj_eq_mul_bregmanDivergence`.
- Lemma 8.1 (part `(iv)`, lines 287 & 708):
  `IsSteepRegularizerOn`, `IsNonSteepRegularizerOn`, `range_mirrorMap_eq_subdiffDomain`,
  `range_mirrorMap_eq_of_differentiableOn`,
  `range_mirrorMap_eq_intrinsicInterior_of_isSteepRegularizerOn`,
  `erratum_lemma_8_1_iv_nonsteep_not_surjective`.

## Formalization notes

- **Formalization Note 1 (Lemma 8.1(iv), lines 287 & 708)**: The Appendix claims
  that `C^p_ε` is surjective onto `Ω^p` whenever `ψ^p_ε` is non-steep, where line 287 defines
  non-steep simply as the negation of steepness (`¬ IsSteepRegularizerOn`). On multi-faceted or
  multi-endpoint compact convex sets, a regularizer can blow up on one boundary face while
  remaining smooth on another boundary face: it is therefore non-steep, yet `C^p_ε` omits the
  steep boundary face and fails to be surjective onto `Ω^p`. Specifically, for `Ω = [0, 1] ⊂ ℝ`
  and `partiallySteepEntropyQuad x = x * log x + (1 / 2) * x ^ 2` (`0 * log 0 = 0`), `ϑ` is a
  `1`-strongly convex continuous mirror regularizer differentiable on `(0, 1)`, is non-steep
  because `ϑ'(1 - 1 / (k + 2)) → 2` at the right boundary point `1`, and has exact mirror-map
  range `(0, 1]` omitting `0 ∈ [0, 1]` (`erratum_lemma_8_1_iv_nonsteep_not_surjective`,
  `range_mirrorMap_partiallySteepEntropyQuad`). The sharp unconditional range identity is
  `Set.range (mirrorMap Ω ε ϑ) = {x ∈ Ω | ∃ z, ∀ y ∈ Ω, inner ℝ (y - x) z ≤ ϑ y - ϑ x}`
  (`range_mirrorMap_eq_subdiffDomain`), which equals `Ω` whenever `ϑ` is differentiable at all
  points of `Ω` (`range_mirrorMap_eq_of_differentiableOn`) and equals `intrinsicInterior ℝ Ω`
  whenever `ϑ` is steep in finite dimensions
  (`range_mirrorMap_eq_intrinsicInterior_of_isSteepRegularizerOn`).
-/

@[expose] public section

namespace Papers.arxiv_2011_10682

open Filter Set
open scoped Topology

/-! ### Section 3: Primal and Dual-Primal Bregman Divergence Identities -/

section GeneralBregmanPositivity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Nonnegativity of `bregmanDivergence h x y` when `h` is convex on `Ω`, `x, y ∈ Ω`, and `h` is
Fréchet differentiable at the anchor `y`. -/
theorem bregmanDivergence_nonneg_of_convexOn {Ω : Set E} {h : E → ℝ}
    (hconv : ConvexOn ℝ Ω h) {x y : E} (hx : x ∈ Ω) (hy : y ∈ Ω)
    (hy_diff : DifferentiableAt ℝ h y) :
    0 ≤ bregmanDivergence h x y := by
  simpa using half_mul_norm_sub_sq_le_bregmanDivergence_of_strongConvexOn
    (strongConvexOn_zero.mpr hconv) hx hy hy_diff

/-- Strict off-diagonal positivity of `bregmanDivergence h x y` when `h` is strictly convex on `Ω`,
`x, y ∈ Ω`, `x ≠ y`, and `h` is Fréchet differentiable at `y`. -/
theorem bregmanDivergence_pos_of_strictConvexOn {Ω : Set E} {h : E → ℝ}
    (hstrict : StrictConvexOn ℝ Ω h) {x y : E} (hx : x ∈ Ω) (hy : y ∈ Ω) (hxy : x ≠ y)
    (hy_diff : DifferentiableAt ℝ h y) :
    0 < bregmanDivergence h x y := by
  set m := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hsum : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  have hm : m ∈ Ω := hstrict.1 hx hy hhalf.le hhalf.le hsum
  have hmid : h m < (1 / 2 : ℝ) * h x + (1 / 2 : ℝ) * h y := by
    simpa only [smul_eq_mul] using hstrict.2 hx hy hxy hhalf hhalf hsum
  have hnn := bregmanDivergence_nonneg_of_convexOn hstrict.convexOn hm hy hy_diff
  have hmy : m - y = (1 / 2 : ℝ) • (x - y) := by
    calc (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y - y
        = (1 / 2 : ℝ) • x - (1 - 1 / 2 : ℝ) • y := by rw [sub_smul, one_smul]; abel
      _ = (1 / 2 : ℝ) • (x - y) := by norm_num [smul_sub]
  rw [bregmanDivergence_def, hmy, map_smul, smul_eq_mul] at hnn
  rw [bregmanDivergence_def]
  linarith

/-- For strictly convex `h` on `Ω` differentiable at `y ∈ Ω` and any `x ∈ Ω`,
`bregmanDivergence h x y = 0` if and only if `x = y`. -/
theorem bregmanDivergence_eq_zero_iff_of_strictConvexOn {Ω : Set E} {h : E → ℝ}
    (hstrict : StrictConvexOn ℝ Ω h) {x y : E} (hx : x ∈ Ω) (hy : y ∈ Ω)
    (hy_diff : DifferentiableAt ℝ h y) :
    bregmanDivergence h x y = 0 ↔ x = y := by
  refine ⟨fun h0 ↦ by_contra fun hne ↦ ?_, by rintro rfl; exact bregmanDivergence_self h x⟩
  exact (bregmanDivergence_pos_of_strictConvexOn hstrict hx hy hne hy_diff).ne' h0

end GeneralBregmanPositivity

section DualPrimalBregman

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Exact dual Bregman expression for `mirrorConj Ω ε ϑ`: for all `z, zStar : E`, with
`x = mirrorMap Ω ε ϑ z` and `xStar = mirrorMap Ω ε ϑ zStar`,
`bregmanDivergence (mirrorConj Ω ε ϑ) z zStar = ε * (ϑ xStar - ϑ x) - ⟪xStar - x, z⟫`. -/
theorem bregmanDivergence_mirrorConj_eq {Ω : Set E} {ρ ε : ℝ} {ϑ : E → ℝ}
    (hϑ : IsMirrorRegularizerOn Ω ρ ϑ) (hε : 0 < ε) (z zStar : E) :
    bregmanDivergence (mirrorConj Ω ε ϑ) z zStar =
      ε * (ϑ (mirrorMap Ω ε ϑ zStar) - ϑ (mirrorMap Ω ε ϑ z)) -
        inner ℝ (mirrorMap Ω ε ϑ zStar - mirrorMap Ω ε ϑ z) z := by
  rw [bregmanDivergence_eq_inner_gradient (differentiable_mirrorConj hϑ hε zStar) z,
    gradient_mirrorConj hϑ hε zStar, mirrorConj_eq hϑ hε z, mirrorConj_eq hϑ hε zStar,
    inner_sub_right, inner_sub_left]
  ring

/-- Quadratic primal lower bound on the dual Bregman divergence:
`(ε * ρ / 2) * ‖mirrorMap Ω ε ϑ z - mirrorMap Ω ε ϑ zStar‖ ^ 2 ≤
  bregmanDivergence (mirrorConj Ω ε ϑ) z zStar`. -/
theorem half_mul_norm_mirrorMap_sub_sq_le_bregmanDivergence_mirrorConj
    {Ω : Set E} {ρ ε : ℝ} {ϑ : E → ℝ}
    (hϑ : IsMirrorRegularizerOn Ω ρ ϑ) (hε : 0 < ε) (z zStar : E) :
    (ε * ρ / 2) * ‖mirrorMap Ω ε ϑ z - mirrorMap Ω ε ϑ zStar‖ ^ 2 ≤
      bregmanDivergence (mirrorConj Ω ε ϑ) z zStar := by
  have hvi := inner_sub_mirrorMap_le hϑ hε z (mirrorMap_mem hϑ hε zStar)
  rw [norm_sub_rev (mirrorMap Ω ε ϑ zStar) (mirrorMap Ω ε ϑ z)] at hvi
  rw [bregmanDivergence_mirrorConj_eq hϑ hε z zStar]
  linarith

/-- Nonnegativity of `bregmanDivergence (mirrorConj Ω ε ϑ) z zStar`. -/
theorem bregmanDivergence_mirrorConj_nonneg {Ω : Set E} {ρ ε : ℝ} {ϑ : E → ℝ}
    (hϑ : IsMirrorRegularizerOn Ω ρ ϑ) (hε : 0 < ε) (z zStar : E) :
    0 ≤ bregmanDivergence (mirrorConj Ω ε ϑ) z zStar :=
  le_trans (mul_nonneg (div_nonneg (mul_pos hε hϑ.rho_pos).le zero_le_two) (sq_nonneg _))
    (half_mul_norm_mirrorMap_sub_sq_le_bregmanDivergence_mirrorConj hϑ hε z zStar)

/-- `bregmanDivergence (mirrorConj Ω ε ϑ) z zStar = 0` iff `mirrorMap Ω ε ϑ z =
mirrorMap Ω ε ϑ zStar`. -/
theorem bregmanDivergence_mirrorConj_eq_zero_iff {Ω : Set E} {ρ ε : ℝ} {ϑ : E → ℝ}
    (hϑ : IsMirrorRegularizerOn Ω ρ ϑ) (hε : 0 < ε) {z zStar : E} :
    bregmanDivergence (mirrorConj Ω ε ϑ) z zStar = 0 ↔
      mirrorMap Ω ε ϑ z = mirrorMap Ω ε ϑ zStar := by
  refine ⟨fun h0 ↦ ?_, fun heq ↦ ?_⟩
  · have hle := half_mul_norm_mirrorMap_sub_sq_le_bregmanDivergence_mirrorConj hϑ hε z zStar
    rw [h0] at hle
    have hpos : 0 < ε * ρ / 2 := div_pos (mul_pos hε hϑ.rho_pos) two_pos
    have hsq : ‖mirrorMap Ω ε ϑ z - mirrorMap Ω ε ϑ zStar‖ ^ 2 = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hle hpos) (sq_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  · rw [bregmanDivergence_mirrorConj_eq hϑ hε z zStar, heq]
    simp

/-- Vanishing of `bregmanDivergence (mirrorConj Ω ε ϑ) z zStar` forces equal mirror-map images. -/
theorem mirrorMap_eq_of_bregmanDivergence_mirrorConj_eq_zero {Ω : Set E} {ρ ε : ℝ} {ϑ : E → ℝ}
    (hϑ : IsMirrorRegularizerOn Ω ρ ϑ) (hε : 0 < ε) {z zStar : E}
    (h0 : bregmanDivergence (mirrorConj Ω ε ϑ) z zStar = 0) :
    mirrorMap Ω ε ϑ z = mirrorMap Ω ε ϑ zStar :=
  (bregmanDivergence_mirrorConj_eq_zero_iff hϑ hε).mp h0

/-- Exact dual-minus-primal Bregman gap at a differentiable mirror-map point: for `x =
mirrorMap Ω ε ϑ z` and `xStar = mirrorMap Ω ε ϑ zStar`, if `ϑ` is differentiable at `x`, then
`bregmanDivergence (mirrorConj Ω ε ϑ) z zStar - ε * bregmanDivergence ϑ xStar x =
  -⟪z - ε • gradient ϑ x, xStar - x⟫`. -/
theorem bregmanDivergence_mirrorConj_sub_mul_bregmanDivergence {Ω : Set E} {ρ ε : ℝ} {ϑ : E → ℝ}
    (hϑ : IsMirrorRegularizerOn Ω ρ ϑ) (hε : 0 < ε) {z : E}
    (hdiff : DifferentiableAt ℝ ϑ (mirrorMap Ω ε ϑ z)) (zStar : E) :
    bregmanDivergence (mirrorConj Ω ε ϑ) z zStar -
      ε * bregmanDivergence ϑ (mirrorMap Ω ε ϑ zStar) (mirrorMap Ω ε ϑ z) =
        -inner ℝ (z - ε • gradient ϑ (mirrorMap Ω ε ϑ z))
          (mirrorMap Ω ε ϑ zStar - mirrorMap Ω ε ϑ z) := by
  have h1 : inner ℝ (z - ε • gradient ϑ (mirrorMap Ω ε ϑ z))
      (mirrorMap Ω ε ϑ zStar - mirrorMap Ω ε ϑ z) =
      inner ℝ (mirrorMap Ω ε ϑ zStar - mirrorMap Ω ε ϑ z) z -
        ε * inner ℝ (gradient ϑ (mirrorMap Ω ε ϑ z))
          (mirrorMap Ω ε ϑ zStar - mirrorMap Ω ε ϑ z) := by
    rw [inner_sub_left, real_inner_smul_left, real_inner_comm _ z]
  rw [bregmanDivergence_mirrorConj_eq hϑ hε z zStar,
    bregmanDivergence_eq_inner_gradient hdiff (mirrorMap Ω ε ϑ zStar), h1]
  ring

/-- Unconditional dual-primal Bregman comparison (valid even when `mirrorMap Ω ε ϑ z` lies on the
boundary of `Ω`): if `ϑ` is Fréchet differentiable at `mirrorMap Ω ε ϑ z`, then
`ε * bregmanDivergence ϑ (mirrorMap Ω ε ϑ zStar) (mirrorMap Ω ε ϑ z) ≤
  bregmanDivergence (mirrorConj Ω ε ϑ) z zStar` for all `zStar : E`. -/
theorem mul_bregmanDivergence_mirrorMap_le_bregmanDivergence_mirrorConj
    {Ω : Set E} {ρ ε : ℝ} {ϑ : E → ℝ}
    (hϑ : IsMirrorRegularizerOn Ω ρ ϑ) (hε : 0 < ε) {z : E}
    (hdiff : DifferentiableAt ℝ ϑ (mirrorMap Ω ε ϑ z)) (zStar : E) :
    ε * bregmanDivergence ϑ (mirrorMap Ω ε ϑ zStar) (mirrorMap Ω ε ϑ z) ≤
      bregmanDivergence (mirrorConj Ω ε ϑ) z zStar := by
  have hkkt := (mirrorMap_eq_iff_kkt hϑ hε (mirrorMap_mem hϑ hε z) hdiff).mp rfl
    (mirrorMap Ω ε ϑ zStar) (mirrorMap_mem hϑ hε zStar)
  linarith [bregmanDivergence_mirrorConj_sub_mul_bregmanDivergence hϑ hε hdiff zStar]

/-- Tangent-orthogonality of the normal-cone residual `z - ε • gradient ϑ (mirrorMap Ω ε ϑ z)`
when `mirrorMap Ω ε ϑ z ∈ intrinsicInterior ℝ Ω`: it vanishes against `y - mirrorMap Ω ε ϑ z` for
every `y ∈ Ω`. -/
theorem inner_sub_smul_gradient_mirrorMap_eq_zero_of_mem_intrinsicInterior
    {Ω : Set E} {ρ ε : ℝ} {ϑ : E → ℝ}
    (hϑ : IsMirrorRegularizerOn Ω ρ ϑ) (hε : 0 < ε) {z : E}
    (hint : mirrorMap Ω ε ϑ z ∈ intrinsicInterior ℝ Ω)
    (hdiff : DifferentiableAt ℝ ϑ (mirrorMap Ω ε ϑ z)) {y : E} (hy : y ∈ Ω) :
    inner ℝ (z - ε • gradient ϑ (mirrorMap Ω ε ϑ z)) (y - mirrorMap Ω ε ϑ z) = 0 := by
  set x := mirrorMap Ω ε ϑ z
  set n := z - ε • gradient ϑ x
  let g : E →ᵃ[ℝ] ℝ :=
    { toFun := fun w ↦ -inner ℝ n (w - x)
      linear := (InnerProductSpace.toDual ℝ E (-n)).toLinearMap
      map_vadd' := fun p v ↦ by
        simp [vadd_eq_add, add_sub_assoc, inner_add_right, real_inner_comm]
        ring }
  have hg_nonneg : ∀ w ∈ Ω, 0 ≤ g w := fun w hw ↦ by
    have hkkt := (mirrorMap_eq_iff_kkt hϑ hε (mirrorMap_mem hϑ hε z) hdiff).mp rfl w hw
    change 0 ≤ -inner ℝ n (w - x); linarith
  have hgx : g x = 0 := by simp [g]
  exact neg_eq_zero.mp (TauCeti.eq_zero_of_nonneg_of_mem_intrinsicInterior hg_nonneg hint hgx hy)

/-- Relative-interior dual-primal Bregman identity: when `mirrorMap Ω ε ϑ z ∈ intrinsicInterior ℝ Ω`
and `ϑ` is Fréchet differentiable at `mirrorMap Ω ε ϑ z`,
`bregmanDivergence (mirrorConj Ω ε ϑ) z zStar =
  ε * bregmanDivergence ϑ (mirrorMap Ω ε ϑ zStar) (mirrorMap Ω ε ϑ z)` for all `zStar : E`. -/
theorem bregmanDivergence_mirrorConj_eq_mul_bregmanDivergence
    {Ω : Set E} {ρ ε : ℝ} {ϑ : E → ℝ}
    (hϑ : IsMirrorRegularizerOn Ω ρ ϑ) (hε : 0 < ε) {z : E}
    (hint : mirrorMap Ω ε ϑ z ∈ intrinsicInterior ℝ Ω)
    (hdiff : DifferentiableAt ℝ ϑ (mirrorMap Ω ε ϑ z)) (zStar : E) :
    bregmanDivergence (mirrorConj Ω ε ϑ) z zStar =
      ε * bregmanDivergence ϑ (mirrorMap Ω ε ϑ zStar) (mirrorMap Ω ε ϑ z) := by
  have hgap := bregmanDivergence_mirrorConj_sub_mul_bregmanDivergence hϑ hε hdiff zStar
  rw [inner_sub_smul_gradient_mirrorMap_eq_zero_of_mem_intrinsicInterior hϑ hε hint hdiff
    (mirrorMap_mem hϑ hε zStar), neg_zero] at hgap
  linarith

/-- Gradient of `z ↦ bregmanDivergence (mirrorConj Ω ε ϑ) z zStar` with respect to its first
argument `z`: `HasGradientAt (...) (mirrorMap Ω ε ϑ z - mirrorMap Ω ε ϑ zStar) z`. -/
theorem hasGradientAt_bregmanDivergence_mirrorConj {Ω : Set E} {ρ ε : ℝ} {ϑ : E → ℝ}
    (hϑ : IsMirrorRegularizerOn Ω ρ ϑ) (hε : 0 < ε) (z zStar : E) :
    HasGradientAt (fun w ↦ bregmanDivergence (mirrorConj Ω ε ϑ) w zStar)
      (mirrorMap Ω ε ϑ z - mirrorMap Ω ε ϑ zStar) z := by
  have hfun : (fun w ↦ bregmanDivergence (mirrorConj Ω ε ϑ) w zStar) =
      fun w ↦ (mirrorConj Ω ε ϑ w - InnerProductSpace.toDual ℝ E (mirrorMap Ω ε ϑ zStar) w) +
        (InnerProductSpace.toDual ℝ E (mirrorMap Ω ε ϑ zStar) zStar -
          mirrorConj Ω ε ϑ zStar) := by
    ext w
    rw [bregmanDivergence_eq_inner_gradient (differentiable_mirrorConj hϑ hε zStar) w,
      gradient_mirrorConj hϑ hε zStar]
    simp only [InnerProductSpace.toDual_apply_apply, inner_sub_right, real_inner_comm]
    ring
  rw [hfun, hasGradientAt_iff_hasFDerivAt, map_sub]
  exact ((hasFDerivAt_mirrorConj hϑ hε z).sub
    (InnerProductSpace.toDual ℝ E (mirrorMap Ω ε ϑ zStar)).hasFDerivAt).add_const _

end DualPrimalBregman

/-! ### Section 4: Steep vs Non-Steep Regularizers, Sharp Range, and Note 1 -/

section SteepRegularizerAndRange

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Steep regularizer predicate on `Ω : Set E`: `ϑ` is Fréchet differentiable at every point of
`intrinsicInterior ℝ Ω`, and for every sequence `u : ℕ → E` in `intrinsicInterior ℝ Ω` converging
to `x₀ ∈ intrinsicFrontier ℝ Ω`, the norm of the orthogonal projection of `gradient ϑ (u k)` onto
the closed tangent space `(vectorSpan ℝ Ω).topologicalClosure` diverges to `+∞`. -/
def IsSteepRegularizerOn (Ω : Set E) (ϑ : E → ℝ) : Prop :=
  (∀ x ∈ intrinsicInterior ℝ Ω, DifferentiableAt ℝ ϑ x) ∧
    ∀ x₀ ∈ intrinsicFrontier ℝ Ω, ∀ u : ℕ → E,
      (∀ k, u k ∈ intrinsicInterior ℝ Ω) →
        Tendsto u atTop (𝓝 x₀) →
          Tendsto
            (fun k ↦ ‖(vectorSpan ℝ Ω).topologicalClosure.starProjection (gradient ϑ (u k))‖)
            atTop atTop

/-- Definitional equality for `Papers.arxiv_2011_10682.IsSteepRegularizerOn`. -/
theorem isSteepRegularizerOn_def (Ω : Set E) (ϑ : E → ℝ) :
    IsSteepRegularizerOn Ω ϑ =
      ((∀ x ∈ intrinsicInterior ℝ Ω, DifferentiableAt ℝ ϑ x) ∧
        ∀ x₀ ∈ intrinsicFrontier ℝ Ω, ∀ u : ℕ → E,
          (∀ k, u k ∈ intrinsicInterior ℝ Ω) →
            Tendsto u atTop (𝓝 x₀) →
              Tendsto
                (fun k ↦ ‖(vectorSpan ℝ Ω).topologicalClosure.starProjection (gradient ϑ (u k))‖)
                atTop atTop) := rfl

@[simp, grind =]
theorem isSteepRegularizerOn_iff {Ω : Set E} {ϑ : E → ℝ} :
    IsSteepRegularizerOn Ω ϑ ↔
      (∀ x ∈ intrinsicInterior ℝ Ω, DifferentiableAt ℝ ϑ x) ∧
        ∀ x₀ ∈ intrinsicFrontier ℝ Ω, ∀ u : ℕ → E,
          (∀ k, u k ∈ intrinsicInterior ℝ Ω) →
            Tendsto u atTop (𝓝 x₀) →
              Tendsto
                (fun k ↦ ‖(vectorSpan ℝ Ω).topologicalClosure.starProjection (gradient ϑ (u k))‖)
                atTop atTop := Iff.rfl

/-- Non-steep regularizer predicate on `Ω`: the negation `¬ IsSteepRegularizerOn Ω ϑ`. -/
def IsNonSteepRegularizerOn (Ω : Set E) (ϑ : E → ℝ) : Prop :=
  ¬ IsSteepRegularizerOn Ω ϑ

/-- Definitional equality for `Papers.arxiv_2011_10682.IsNonSteepRegularizerOn`. -/
theorem isNonSteepRegularizerOn_def (Ω : Set E) (ϑ : E → ℝ) :
    IsNonSteepRegularizerOn Ω ϑ = ¬ IsSteepRegularizerOn Ω ϑ := rfl

@[simp, grind =]
theorem isNonSteepRegularizerOn_iff {Ω : Set E} {ϑ : E → ℝ} :
    IsNonSteepRegularizerOn Ω ϑ ↔ ¬ IsSteepRegularizerOn Ω ϑ := Iff.rfl

private lemma vectorSpan_eq_top_of_interior_nonempty {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {Ω : Set F} (hΩ : (interior Ω).Nonempty) :
    vectorSpan ℝ Ω = ⊤ := by
  obtain ⟨x₀, hx₀⟩ := hΩ
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hx₀)
  refine eq_top_iff.mpr fun v _ ↦ ?_
  by_cases hv : v = 0
  · rw [hv]; exact zero_mem _
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    set t : ℝ := r / (2 * ‖v‖)
    have ht_pos : 0 < t := div_pos hr (mul_pos two_pos hv_pos)
    have hmem : x₀ + t • v ∈ Ω := interior_subset <| hball <| by
      rw [Metric.mem_ball, dist_self_add_left, norm_smul, Real.norm_of_nonneg ht_pos.le]
      have heq : r / (2 * ‖v‖) * ‖v‖ = r / 2 := by field_simp [hv_pos.ne']
      rw [heq]; linarith
    have htv : t • v ∈ vectorSpan ℝ Ω := by
      simpa [vsub_eq_sub] using vsub_mem_vectorSpan ℝ hmem (interior_subset hx₀)
    simpa [inv_smul_smul₀ ht_pos.ne'] using Submodule.smul_mem (vectorSpan ℝ Ω) t⁻¹ htv

/-- When `Ω` has nonempty topological interior, `vectorSpan ℝ Ω = ⊤`, so steepness reduces to
`‖gradient ϑ (u k)‖ → +∞` without projecting onto a proper subspace. -/
theorem isSteepRegularizerOn_iff_of_interior_nonempty {Ω : Set E} {ϑ : E → ℝ}
    (hΩ : (interior Ω).Nonempty) :
    IsSteepRegularizerOn Ω ϑ ↔
      (∀ x ∈ intrinsicInterior ℝ Ω, DifferentiableAt ℝ ϑ x) ∧
        ∀ x₀ ∈ intrinsicFrontier ℝ Ω, ∀ u : ℕ → E,
          (∀ k, u k ∈ intrinsicInterior ℝ Ω) →
            Tendsto u atTop (𝓝 x₀) →
              Tendsto (fun k ↦ ‖gradient ϑ (u k)‖) atTop atTop := by
  have htop : (vectorSpan ℝ Ω).topologicalClosure = ⊤ :=
    top_unique (by
      rw [vectorSpan_eq_top_of_interior_nonempty hΩ]; exact Submodule.le_topologicalClosure ⊤)
  have hproj : ∀ w : E, (vectorSpan ℝ Ω).topologicalClosure.starProjection w = w := fun w ↦
    Submodule.eq_starProjection_of_mem_of_inner_eq_zero (htop ▸ trivial) (by simp)
  rw [isSteepRegularizerOn_iff]
  simp_rw [hproj]

/-- Sharp subdifferential-domain characterization of the mirror-map range: for any mirror
regularizer `ϑ` on `Ω` and `0 < ε`, `Set.range (mirrorMap Ω ε ϑ)` is the set of `x ∈ Ω` admitting
`z : E` such that `⟪y - x, z⟫ ≤ ϑ y - ϑ x` for all `y ∈ Ω`. -/
theorem range_mirrorMap_eq_subdiffDomain {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {Ω : Set F} {ρ ε : ℝ} {ϑ : F → ℝ}
    (hϑ : IsMirrorRegularizerOn Ω ρ ϑ) (hε : 0 < ε) :
    Set.range (mirrorMap Ω ε ϑ) = {x ∈ Ω | ∃ z : F, ∀ y ∈ Ω, inner ℝ (y - x) z ≤ ϑ y - ϑ x} := by
  ext x
  simp only [mem_range, mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨z, rfl⟩
    refine ⟨mirrorMap_mem hϑ hε z, ε⁻¹ • z, fun y hy ↦ ?_⟩
    have hmax : inner ℝ y z - ε * ϑ y ≤
        inner ℝ (mirrorMap Ω ε ϑ z) z - ε * ϑ (mirrorMap Ω ε ϑ z) :=
      isMaxOn_mirrorMap hϑ hε z hy
    rw [real_inner_smul_right, inner_sub_left]
    have hm := mul_le_mul_of_nonneg_left
      (by linarith : inner ℝ y z - inner ℝ (mirrorMap Ω ε ϑ z) z ≤
        ε * (ϑ y - ϑ (mirrorMap Ω ε ϑ z))) (inv_nonneg.mpr hε.le)
    rwa [inv_mul_cancel_left₀ hε.ne'] at hm
  · rintro ⟨hx, z₀, hz₀⟩
    refine ⟨ε • z₀, (mirrorMap_eq_iff hϑ hε).mpr ⟨hx, fun y hy ↦ ?_⟩⟩
    have hm := mul_le_mul_of_nonneg_left (hz₀ y hy) hε.le
    rw [inner_sub_left] at hm
    change inner ℝ y (ε • z₀) - ε * ϑ y ≤ inner ℝ x (ε • z₀) - ε * ϑ x
    rw [real_inner_smul_right, real_inner_smul_right]
    linarith

/-- Every mirror-map output lies in `Ω`: `Set.range (mirrorMap Ω ε ϑ) ⊆ Ω`. -/
theorem range_mirrorMap_subset {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Ω : Set F} {ρ ε : ℝ} {ϑ : F → ℝ}
    (hϑ : IsMirrorRegularizerOn Ω ρ ϑ) (hε : 0 < ε) :
    Set.range (mirrorMap Ω ε ϑ) ⊆ Ω := by
  rintro _ ⟨z, rfl⟩
  exact mirrorMap_mem hϑ hε z

/-- Every point `x ∈ Ω` where `ϑ` is Fréchet differentiable lies in `Set.range (mirrorMap Ω ε ϑ)`.
-/
theorem subset_range_mirrorMap_of_differentiableAt {Ω : Set E} {ρ ε : ℝ} {ϑ : E → ℝ}
    (hϑ : IsMirrorRegularizerOn Ω ρ ϑ) (hε : 0 < ε) :
    {x ∈ Ω | DifferentiableAt ℝ ϑ x} ⊆ Set.range (mirrorMap Ω ε ϑ) :=
  fun x ⟨hx, hdiff⟩ ↦ ⟨ε • gradient ϑ x, mirrorMap_smul_gradient hϑ hε hx hdiff⟩

/-- Smooth non-steep surjectivity: if `ϑ` is Fréchet differentiable at every point of `Ω`, then
`Set.range (mirrorMap Ω ε ϑ) = Ω`. -/
theorem range_mirrorMap_eq_of_differentiableOn {Ω : Set E} {ρ ε : ℝ} {ϑ : E → ℝ}
    (hϑ : IsMirrorRegularizerOn Ω ρ ϑ) (hε : 0 < ε)
    (hdiff : ∀ x ∈ Ω, DifferentiableAt ℝ ϑ x) :
    Set.range (mirrorMap Ω ε ϑ) = Ω :=
  Subset.antisymm (range_mirrorMap_subset hϑ hε)
    (fun x hx ↦ subset_range_mirrorMap_of_differentiableAt hϑ hε ⟨hx, hdiff x hx⟩)

/-- Relative-interior inclusion: if `ϑ` is Fréchet differentiable on `intrinsicInterior ℝ Ω`, then
`intrinsicInterior ℝ Ω ⊆ Set.range (mirrorMap Ω ε ϑ)`. -/
theorem intrinsicInterior_subset_range_mirrorMap {Ω : Set E} {ρ ε : ℝ} {ϑ : E → ℝ}
    (hϑ : IsMirrorRegularizerOn Ω ρ ϑ) (hε : 0 < ε)
    (hdiff : ∀ x ∈ intrinsicInterior ℝ Ω, DifferentiableAt ℝ ϑ x) :
    intrinsicInterior ℝ Ω ⊆ Set.range (mirrorMap Ω ε ϑ) :=
  fun x hx ↦ subset_range_mirrorMap_of_differentiableAt hϑ hε
    ⟨intrinsicInterior_subset hx, hdiff x hx⟩

end SteepRegularizerAndRange

section SteepRangeFiniteDimensional

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- In finite dimensions, `vectorSpan ℝ Ω` is closed, so `IsSteepRegularizerOn` projects directly
onto `vectorSpan ℝ Ω` via `(vectorSpan ℝ Ω).starProjection`. -/
theorem isSteepRegularizerOn_iff_starProjection {Ω : Set E} {ϑ : E → ℝ} :
    IsSteepRegularizerOn Ω ϑ ↔
      (∀ x ∈ intrinsicInterior ℝ Ω, DifferentiableAt ℝ ϑ x) ∧
        ∀ x₀ ∈ intrinsicFrontier ℝ Ω, ∀ u : ℕ → E,
          (∀ k, u k ∈ intrinsicInterior ℝ Ω) →
            Tendsto u atTop (𝓝 x₀) →
              Tendsto (fun k ↦ ‖(vectorSpan ℝ Ω).starProjection (gradient ϑ (u k))‖)
                atTop atTop := by
  have hproj : ∀ w : E, (vectorSpan ℝ Ω).topologicalClosure.starProjection w =
      (vectorSpan ℝ Ω).starProjection w := fun w ↦ by
    have hmem : (vectorSpan ℝ Ω).starProjection w ∈ (vectorSpan ℝ Ω).topologicalClosure :=
      Submodule.le_topologicalClosure _ (Submodule.starProjection_apply_mem _ w)
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem fun v hv ↦ ?_
    have hv' : v ∈ vectorSpan ℝ Ω := (vectorSpan ℝ Ω).topologicalClosure_eq_self ▸ hv
    exact Submodule.starProjection_inner_eq_zero w v hv'
  rw [isSteepRegularizerOn_iff]
  simp_rw [hproj]

/-- Steep mirror-map range theorem: in a finite-dimensional real Hilbert space, if `ϑ` is a steep
mirror regularizer on `Ω` and `0 < ε`, then
`Set.range (mirrorMap Ω ε ϑ) = intrinsicInterior ℝ Ω`. -/
theorem range_mirrorMap_eq_intrinsicInterior_of_isSteepRegularizerOn {Ω : Set E} {ρ ε : ℝ}
    {ϑ : E → ℝ} (hϑ : IsMirrorRegularizerOn Ω ρ ϑ) (hε : 0 < ε)
    (hsteep : IsSteepRegularizerOn Ω ϑ) :
    Set.range (mirrorMap Ω ε ϑ) = intrinsicInterior ℝ Ω := by
  refine Subset.antisymm ?_ (intrinsicInterior_subset_range_mirrorMap hϑ hε hsteep.1)
  rintro x₀ ⟨z, hzx₀⟩
  have hx₀ : x₀ ∈ Ω := hzx₀ ▸ mirrorMap_mem hϑ hε z
  by_contra hx₀_not
  have hx₀_fr : x₀ ∈ intrinsicFrontier ℝ Ω := by
    rw [← hϑ.isClosed.sdiff_intrinsicInterior]; exact ⟨hx₀, hx₀_not⟩
  obtain ⟨x₁, hx₁_int⟩ := hϑ.nonempty.intrinsicInterior hϑ.convex
  let V : Submodule ℝ E := vectorSpan ℝ Ω
  let b := stdOrthonormalBasis ℝ V
  have hdir_pos : ∀ i, (b i : E) ∈ (affineSpan ℝ Ω).direction := fun i ↦ by
    rw [direction_affineSpan]; exact (b i).2
  have hdir_neg : ∀ i, -(b i : E) ∈ (affineSpan ℝ Ω).direction := fun i ↦
    Submodule.neg_mem _ (hdir_pos i)
  have hev_all : ∀ᶠ r : ℝ in 𝓝 0, ∀ i,
      x₁ + r • (b i : E) ∈ Ω ∧ x₁ - r • (b i : E) ∈ Ω := by
    rw [eventually_all]
    intro i
    filter_upwards [TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hx₁_int (hdir_pos i),
      TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hx₁_int (hdir_neg i)] with r h1 h2
    exact ⟨h1, by simpa [sub_eq_add_neg] using h2⟩
  obtain ⟨δ, hδ_mem, hδ_pos⟩ :=
    (((hev_all.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi 0)))).exists
  replace hδ_pos : 0 < δ := mem_Ioi.1 hδ_pos
  have hgrad_le : ∀ q ∈ Ω, ∀ t ∈ Ioo (0 : ℝ) 1,
      inner ℝ (gradient ϑ ((1 - t) • x₀ + t • x₁)) (q - x₁) ≤
        ϑ q - ϑ x₀ - ε⁻¹ * inner ℝ (x₁ - x₀) z := by
    intro q hq t ht
    set xt : E := (1 - t) • x₀ + t • x₁
    set yt : E := (1 - t) • x₀ + t • q
    have hxt_int : xt ∈ intrinsicInterior ℝ Ω :=
      hϑ.convex.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior
        hx₁_int (subset_intrinsicClosure hx₀)
        ⟨t, 1 - t, ht.1, sub_pos.mpr ht.2, by ring, by dsimp only [xt]; abel⟩
    have hxt : xt ∈ Ω := intrinsicInterior_subset hxt_int
    have hyt : yt ∈ Ω := hϑ.convex hx₀ hq (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
    have hdiff_xt : DifferentiableAt ℝ ϑ xt := hsteep.1 xt hxt_int
    have hbreg := bregmanDivergence_nonneg_of_convexOn hϑ.convexOn hyt hxt hdiff_xt
    rw [bregmanDivergence_eq_inner_gradient hdiff_xt yt,
      show yt - xt = t • (q - x₁) by dsimp only [yt, xt]; module,
      real_inner_smul_right] at hbreg
    have hconv_yt : ϑ yt ≤ (1 - t) * ϑ x₀ + t * ϑ q := by
      simpa only [smul_eq_mul] using
        hϑ.convexOn.2 hx₀ hq (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
    have hmax_x₀ : inner ℝ xt z - ε * ϑ xt ≤ inner ℝ x₀ z - ε * ϑ x₀ := by
      rw [← hzx₀]; exact isMaxOn_mirrorMap hϑ hε z hxt
    have hxt_sub : inner ℝ xt z - inner ℝ x₀ z = t * inner ℝ (x₁ - x₀) z := by
      rw [← inner_sub_left, show xt - x₀ = t • (x₁ - x₀) by dsimp only [xt]; module,
        real_inner_smul_left]
    have hlow_xt : ϑ x₀ + t * (ε⁻¹ * inner ℝ (x₁ - x₀) z) ≤ ϑ xt := by
      have hm := mul_le_mul_of_nonneg_left
        (by linarith : t * inner ℝ (x₁ - x₀) z ≤ ε * (ϑ xt - ϑ x₀)) (inv_nonneg.mpr hε.le)
      rw [inv_mul_cancel_left₀ hε.ne'] at hm
      linarith
    exact le_of_mul_le_mul_left
      (by linarith : t * inner ℝ (gradient ϑ xt) (q - x₁) ≤
        t * (ϑ q - ϑ x₀ - ε⁻¹ * inner ℝ (x₁ - x₀) z)) ht.1
  let M : Fin (Module.finrank ℝ V) → ℝ := fun i ↦
    max ((ϑ (x₁ + δ • (b i : E)) - ϑ x₀ - ε⁻¹ * inner ℝ (x₁ - x₀) z) / δ)
      ((ϑ (x₁ - δ • (b i : E)) - ϑ x₀ - ε⁻¹ * inner ℝ (x₁ - x₀) z) / δ)
  have hproj_le : ∀ t ∈ Ioo (0 : ℝ) 1,
      ‖(vectorSpan ℝ Ω).topologicalClosure.starProjection
        (gradient ϑ ((1 - t) • x₀ + t • x₁))‖ ≤ ∑ i, M i := by
    intro t ht
    set g := gradient ϑ ((1 - t) • x₀ + t • x₁)
    have hproj_eq : V.topologicalClosure.starProjection g = V.starProjection g :=
      Submodule.eq_starProjection_of_mem_of_inner_eq_zero
        (Submodule.le_topologicalClosure _ (Submodule.starProjection_apply_mem V g))
        fun w hw ↦ Submodule.starProjection_inner_eq_zero g w (V.topologicalClosure_eq_self ▸ hw)
    rw [hproj_eq, b.starProjection_eq_sum_rankOne]
    simp only [sum_apply, InnerProductSpace.rankOne_apply]
    calc ‖∑ i, inner ℝ (b i : E) g • (b i : E)‖
        ≤ ∑ i, ‖inner ℝ (b i : E) g • (b i : E)‖ := norm_sum_le _ _
      _ = ∑ i, |inner ℝ g (b i : E)| := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs, real_inner_comm, Submodule.norm_coe,
            b.orthonormal.1 i, mul_one]
      _ ≤ ∑ i, M i := by
          refine Finset.sum_le_sum fun i _ ↦ abs_le.mpr ⟨?_, ?_⟩
          · have hm := hgrad_le (x₁ - δ • (b i : E)) (hδ_mem i).2 t ht
            rw [show x₁ - δ • (b i : E) - x₁ = -(δ • (b i : E)) by abel,
              inner_neg_right, real_inner_smul_right] at hm
            have hdiv : -(inner ℝ g (b i : E)) ≤ M i :=
              (le_div_iff₀' hδ_pos).mpr (by linarith) |>.trans (le_max_right _ _)
            linarith
          · have hm := hgrad_le (x₁ + δ • (b i : E)) (hδ_mem i).1 t ht
            rw [add_sub_cancel_left, real_inner_smul_right] at hm
            exact (le_div_iff₀' hδ_pos).mpr hm |>.trans (le_max_left _ _)
  let tk : ℕ → ℝ := fun k ↦ ((k : ℝ) + 2)⁻¹
  let u : ℕ → E := fun k ↦ (1 - tk k) • x₀ + tk k • x₁
  have htk_Ioo : ∀ k : ℕ, tk k ∈ Ioo (0 : ℝ) 1 := fun k ↦ by
    have hk2 : (1 : ℝ) < (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    exact ⟨inv_pos.mpr (zero_lt_one.trans hk2), inv_lt_one_of_one_lt₀ hk2⟩
  have hu_int : ∀ k : ℕ, u k ∈ intrinsicInterior ℝ Ω := fun k ↦
    hϑ.convex.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior
      hx₁_int (subset_intrinsicClosure hx₀)
      ⟨tk k, 1 - tk k, (htk_Ioo k).1, sub_pos.mpr (htk_Ioo k).2, by ring, by dsimp only [u]; abel⟩
  have htk_zero : Tendsto tk atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
  have hu_lim : Tendsto u atTop (𝓝 x₀) := by
    have hlim : Tendsto (fun k ↦ (1 - tk k) • x₀ + tk k • x₁) atTop
        (𝓝 ((1 - (0 : ℝ)) • x₀ + (0 : ℝ) • x₁)) :=
      ((tendsto_const_nhds.sub htk_zero).smul_const x₀).add (htk_zero.smul_const x₁)
    simpa [u] using hlim
  have hdiv := hsteep.2 x₀ hx₀_fr u hu_int hu_lim
  obtain ⟨K, hK⟩ := (tendsto_atTop.mp hdiv ((∑ i, M i) + 1)).exists
  linarith [hproj_le (tk K) (htk_Ioo K)]

end SteepRangeFiniteDimensional

section ErratumACounterexample

/-- When `Ω` has nonempty topological interior, `intrinsicInterior ℝ Ω = interior Ω` and
`intrinsicFrontier ℝ Ω = frontier Ω`. -/
theorem intrinsicInterior_of_interior_nonempty {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {Ω : Set F} (hΩ : (interior Ω).Nonempty) :
    intrinsicInterior ℝ Ω = interior Ω ∧ intrinsicFrontier ℝ Ω = frontier Ω := by
  obtain ⟨x₀, hx₀⟩ := hΩ
  have hspan : affineSpan ℝ Ω = ⊤ :=
    (AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ F F
      ⟨x₀, interior_subset hx₀⟩).mpr (vectorSpan_eq_top_of_interior_nonempty ⟨x₀, hx₀⟩)
  let e : (⊤ : AffineSubspace ℝ F) ≃ₜ F :=
    { toFun := Subtype.val, invFun := fun y ↦ ⟨y, trivial⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      continuous_toFun := continuous_subtype_val,
      continuous_invFun := continuous_id.subtype_mk _ }
  constructor
  · rw [intrinsicInterior, hspan]
    change e '' interior (e ⁻¹' Ω) = interior Ω
    rw [← e.preimage_interior, e.image_preimage]
  · rw [intrinsicFrontier, hspan]
    change e '' frontier (e ⁻¹' Ω) = frontier Ω
    rw [← e.preimage_frontier, e.image_preimage]

/-- Partially steep entropy-plus-quadratic regularizer `x ↦ x * log x + (1 / 2) * x ^ 2` on `ℝ`
(with Mathlib's `0 * log 0 = 0`), used to refute unguarded non-steep surjectivity on `[0, 1]`. -/
noncomputable def partiallySteepEntropyQuad (x : ℝ) : ℝ :=
  x * Real.log x + (1 / 2 : ℝ) * x ^ 2

/-- Definitional equality for `Papers.arxiv_2011_10682.partiallySteepEntropyQuad`. -/
theorem partiallySteepEntropyQuad_def (x : ℝ) :
    partiallySteepEntropyQuad x = x * Real.log x + (1 / 2 : ℝ) * x ^ 2 := rfl

@[simp, grind =]
theorem partiallySteepEntropyQuad_apply (x : ℝ) :
    partiallySteepEntropyQuad x = x * Real.log x + (1 / 2 : ℝ) * x ^ 2 := rfl

private lemma hasDerivAt_partiallySteepEntropyQuad {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt partiallySteepEntropyQuad (Real.log x + 1 + x) x := by
  have h1 := Real.hasDerivAt_mul_log hx
  have h2 : HasDerivAt (fun y : ℝ ↦ (1 / 2 : ℝ) * y ^ 2) x x := by
    convert (hasDerivAt_pow 2 x).const_mul (1 / 2 : ℝ) using 1; ring
  exact h1.add h2

/-- `partiallySteepEntropyQuad` is a `1`-strongly convex mirror regularizer on `[0, 1]`. -/
theorem isMirrorRegularizerOn_partiallySteepEntropyQuad :
    IsMirrorRegularizerOn (Set.Icc (0 : ℝ) 1) 1 partiallySteepEntropyQuad := by
  have hcont : Continuous partiallySteepEntropyQuad := Real.continuous_mul_log.add (by fun_prop)
  have hsc : StrongConvexOn (Set.Icc (0 : ℝ) 1) 1 partiallySteepEntropyQuad := by
    rw [strongConvexOn_iff_convex]
    have hfun : (fun x : ℝ ↦ partiallySteepEntropyQuad x - 1 / 2 * ‖x‖ ^ 2) =
        fun x : ℝ ↦ x * Real.log x := by
      ext x; simp [partiallySteepEntropyQuad_apply]
    rw [hfun]
    exact Real.convexOn_mul_log.subset Icc_subset_Ici_self (convex_Icc 0 1)
  exact IsMirrorRegularizerOn.of_continuousOn ⟨0, left_mem_Icc.mpr zero_le_one⟩
    isCompact_Icc (convex_Icc 0 1) one_pos hcont.continuousOn hsc

/-- **Formalization Note 1 counterexample**: `partiallySteepEntropyQuad` on `[0, 1]` satisfies
`IsMirrorRegularizerOn (Set.Icc 0 1) 1`, is Fréchet differentiable on
`intrinsicInterior ℝ (Set.Icc 0 1)`, and satisfies `IsNonSteepRegularizerOn (Set.Icc 0 1)`, yet for
every `ε > 0` the boundary point `0 ∈ Set.Icc 0 1` is omitted from `Set.range (mirrorMap ...)`. -/
theorem erratum_lemma_8_1_iv_nonsteep_not_surjective :
    IsMirrorRegularizerOn (Set.Icc (0 : ℝ) 1) 1 partiallySteepEntropyQuad ∧
      (∀ x ∈ intrinsicInterior ℝ (Set.Icc (0 : ℝ) 1),
        DifferentiableAt ℝ partiallySteepEntropyQuad x) ∧
      IsNonSteepRegularizerOn (Set.Icc (0 : ℝ) 1) partiallySteepEntropyQuad ∧
      ∀ ε > 0, (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧
        (0 : ℝ) ∉ Set.range (mirrorMap (Set.Icc (0 : ℝ) 1) ε partiallySteepEntropyQuad) := by
  have hint_nonempty : (interior (Set.Icc (0 : ℝ) 1)).Nonempty := by
    rw [interior_Icc]; exact ⟨1 / 2, by norm_num, by norm_num⟩
  obtain ⟨hint_eq, hfr_eq⟩ := intrinsicInterior_of_interior_nonempty hint_nonempty
  rw [interior_Icc] at hint_eq
  rw [frontier_Icc zero_le_one] at hfr_eq
  refine ⟨isMirrorRegularizerOn_partiallySteepEntropyQuad, ?_, ?_, ?_⟩
  · intro x hx
    rw [hint_eq] at hx
    exact (hasDerivAt_partiallySteepEntropyQuad hx.1.ne').differentiableAt
  · rw [isNonSteepRegularizerOn_iff, isSteepRegularizerOn_iff_of_interior_nonempty hint_nonempty]
    rintro ⟨_, hsteep⟩
    have h1_fr : (1 : ℝ) ∈ intrinsicFrontier ℝ (Set.Icc (0 : ℝ) 1) := by
      rw [hfr_eq]; exact Or.inr rfl
    let u : ℕ → ℝ := fun k ↦ 1 - ((k : ℝ) + 2)⁻¹
    have hu_Ioo : ∀ k : ℕ, u k ∈ Ioo (0 : ℝ) 1 := fun k ↦ by
      have hk2 : (1 : ℝ) < (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      exact ⟨sub_pos.mpr (inv_lt_one_of_one_lt₀ hk2),
        sub_lt_self 1 (inv_pos.mpr (zero_lt_one.trans hk2))⟩
    have hu_int : ∀ k : ℕ, u k ∈ intrinsicInterior ℝ (Set.Icc (0 : ℝ) 1) := by
      rw [hint_eq]; exact hu_Ioo
    have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
    have hu_lim : Tendsto u atTop (𝓝 1) := by
      have hl : Tendsto (fun k : ℕ ↦ 1 - ((k : ℝ) + 2)⁻¹) atTop (𝓝 (1 - (0 : ℝ))) :=
        tendsto_const_nhds.sub hinv
      simpa [u] using hl
    have hdiv := hsteep 1 h1_fr u hu_int hu_lim
    have hgrad_u : ∀ k : ℕ,
        ‖gradient partiallySteepEntropyQuad (u k)‖ = |Real.log (u k) + 1 + u k| := fun k ↦ by
      have hga : HasGradientAt partiallySteepEntropyQuad (Real.log (u k) + 1 + u k) (u k) :=
        (hasDerivAt_partiallySteepEntropyQuad (hu_Ioo k).1.ne').hasGradientAt'
      rw [hga.gradient, Real.norm_eq_abs]
    have hconv_norm : Tendsto (fun k ↦ ‖gradient partiallySteepEntropyQuad (u k)‖) atTop
        (𝓝 |Real.log 1 + 1 + 1|) := by
      simp_rw [hgrad_u]
      exact continuous_abs.continuousAt.tendsto.comp
        ((((Real.continuousAt_log one_ne_zero).tendsto.comp hu_lim).add tendsto_const_nhds).add
          hu_lim)
    exact not_tendsto_atTop_of_tendsto_nhds hconv_norm hdiv
  · intro ε hε
    refine ⟨left_mem_Icc.mpr zero_le_one, fun hmem ↦ ?_⟩
    rw [range_mirrorMap_eq_subdiffDomain isMirrorRegularizerOn_partiallySteepEntropyQuad hε] at hmem
    obtain ⟨_, z, hz⟩ := hmem
    set y : ℝ := min (1 / 2) (Real.exp (z - 1))
    have hy_pos : 0 < y := lt_min (by norm_num) (Real.exp_pos _)
    have hy_Icc : y ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨hy_pos.le, (min_le_left _ _).trans (by norm_num)⟩
    have hlog_y : Real.log y ≤ z - 1 :=
      (Real.log_le_log hy_pos (min_le_right _ _)).trans_eq (Real.log_exp _)
    have hsub := hz y hy_Icc
    simp only [partiallySteepEntropyQuad_apply, Real.inner_apply, sub_zero, Real.log_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero] at hsub
    have hsum_lt : Real.log y + (1 / 2 : ℝ) * y < z := by
      linarith [min_le_left (1 / 2) (Real.exp (z - 1))]
    have hm := mul_lt_mul_of_pos_left hsum_lt hy_pos
    linarith [show y * (Real.log y + (1 / 2 : ℝ) * y) = y * Real.log y + (1 / 2 : ℝ) * y ^ 2
      by ring, show y * z = z * y by ring]

/-- Exact half-open mirror-map range `Set.Ioc 0 1` for `partiallySteepEntropyQuad` on `[0, 1]`. -/
theorem range_mirrorMap_partiallySteepEntropyQuad {ε : ℝ} (hε : 0 < ε) :
    Set.range (mirrorMap (Set.Icc (0 : ℝ) 1) ε partiallySteepEntropyQuad) = Set.Ioc 0 1 := by
  refine Subset.antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · have hx_Icc := range_mirrorMap_subset isMirrorRegularizerOn_partiallySteepEntropyQuad hε hx
    have hx_ne : x ≠ 0 := by
      rintro rfl
      exact (erratum_lemma_8_1_iv_nonsteep_not_surjective.2.2.2 ε hε).2 hx
    exact ⟨lt_of_le_of_ne hx_Icc.1 hx_ne.symm, hx_Icc.2⟩
  · exact subset_range_mirrorMap_of_differentiableAt
      isMirrorRegularizerOn_partiallySteepEntropyQuad hε
      ⟨Ioc_subset_Icc_self hx, (hasDerivAt_partiallySteepEntropyQuad hx.1.ne').differentiableAt⟩

end ErratumACounterexample

end Papers.arxiv_2011_10682

end
