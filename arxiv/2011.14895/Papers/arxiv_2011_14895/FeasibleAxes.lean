module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Hinz, Sara van de Geer, "Deep ReLU
   Programming", arXiv:2011.14895, https://arxiv.org/abs/2011.14895. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Papers.arxiv_2011_14895.AlgPrimitives
public import Papers.arxiv_2011_14895.LocalRegularity

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Set.Finite.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Feasible Directions, Feasible Axes, and Region-Separating Axes

This module formalizes feasible directions, feasible axes at regular points and regular vertices,
cone decompositions, agreement of shared axes across compatible patterns, region-separating axes,
and the two-hidden-layer kink example from Peter Hinz and Sara van de Geer, *Deep ReLU Programming*
(`arXiv:2011.14895`), proved under standard Lean axioms.

## Main declarations

- `ReLUNetwork.feasibleDirections`, `ReLUNetwork.mem_feasibleDirections_iff_subjReluArgs`,
  `ReLUNetwork.mem_feasibleDirections_iff_inner_orientedNormalVec`,
  `ReLUNetwork.convex_feasibleDirections`,
  `ReLUNetwork.mem_feasibleDirections_of_mem_compatiblePatterns`: feasible directions `D̃_s(x)`,
  characterizations via subjective ReLU arguments and oriented normal vectors, convex cone
  structure, and sufficiency of compatibility at `x + v`.
- `ReLUNetwork.feasibleAxis`, `ReLUNetwork.feasibleAxes`,
  `ReLUNetwork.inner_feasibleAxis_orientedNormalVec`,
  `ReLUNetwork.feasibleAxis_unique_of_mem_span`,
  `ReLUNetwork.feasibleAxis_unique_of_isRegularVertex`,
  `ReLUNetwork.feasibleAxis_linearIndependent`, `ReLUNetwork.row_leftPinv_eq_feasibleAxis`:
  feasible axes `ã_{x,s,c}` at arbitrary regular points and regular vertices, dual-basis equations,
  uniqueness, linear independence, and identification with the rows of the full-rank left
  pseudoinverse of `orientedNormalMatrix`.
- `ReLUNetwork.mem_feasibleDirections_iff_decomp_of_isRegularPoint`,
  `ReLUNetwork.mem_feasibleDirections_iff_nonneg_sum`: orthogonal-kernel plus non-negative feasible
  axis cone decomposition at regular points and positive-span characterization at regular vertices.
- `ReLUNetwork.exists_compatiblePattern_eq_on_criticalIndices`,
  `ReLUNetwork.feasibleAxis_eq_of_eq_bit`,
  `ReLUNetwork.inner_feasibleAxis_gradient_eq_of_eq_bit`,
  `ReLUNetwork.regionSeparatingAxis`, `ReLUNetwork.regionSeparatingAxes`,
  `ReLUNetwork.regionSeparatingAxis_eq_feasibleAxis`,
  `ReLUNetwork.regionSeparatingAxes_eq_iUnion_feasibleAxes`,
  `ReLUNetwork.regionSeparatingAxis_injective`, `ReLUNetwork.ncard_regionSeparatingAxes`:
  agreement of feasible axes and directional gradients on shared critical activations, well-defined
  region-separating axes `A(x)`, and exact cardinality `|A(x)| = 2 n₀` at regular vertices.
- `exampleAxesNet`, `exampleAxesPoint`, `exampleAxesNet_reluArgs`,
  `exampleAxesNet_criticalIndices`, `exampleAxesNet_isRegularVertex`,
  `exampleAxesNet_regionSeparatingAxis_false_01`, `exampleAxesNet_regionSeparatingAxis_true_01`,
  `exampleAxesNet_regionSeparatingAxis_false_10`, `exampleAxesNet_regionSeparatingAxis_true_10`:
  explicit two-hidden-layer kink example computing all four region-separating axes at `(1, 0)`.

## Source correspondence

Formalizes `DRLProgramming.tex`:
- §2.7 (`sec:feasibleDirections`, `lem:feasibleFormulation`, `eq:feasibleAlternativeDef`) and §A.4
  (`app:feasibleDirections`, `cor:feasibleCompatible`): `ReLUNetwork.feasibleDirections`,
  `ReLUNetwork.mem_feasibleDirections_iff_subjReluArgs`,
  `ReLUNetwork.mem_feasibleDirections_iff_inner_orientedNormalVec`,
  `ReLUNetwork.convex_feasibleDirections`, `ReLUNetwork.smul_mem_feasibleDirections`,
  `ReLUNetwork.zero_mem_feasibleDirections`,
  `ReLUNetwork.mem_feasibleDirections_of_mem_compatiblePatterns`.
- §2.7.1 (`sec:feasibleAxes`, `eq:axisCondition`, `eq:feasAx`, `lem:positiveSpan`,
  `thm:identicalAxes`, `eq:feasibleRegionseparating`, `ex:axes`): `ReLUNetwork.feasibleAxis`,
  `ReLUNetwork.feasibleAxes`, `ReLUNetwork.inner_feasibleAxis_orientedNormalVec`,
  `ReLUNetwork.mem_feasibleDirections_iff_nonneg_sum`, `ReLUNetwork.feasibleAxis_eq_of_eq_bit`,
  `ReLUNetwork.regionSeparatingAxis`, `ReLUNetwork.regionSeparatingAxes`,
  `ReLUNetwork.regionSeparatingAxis_eq_feasibleAxis`, `ReLUNetwork.ncard_regionSeparatingAxes`,
  `exampleAxesNet`, `exampleAxesPoint`.
- §4.1.5 (`eq:feasibleRegionAlternative`):
  `ReLUNetwork.mem_feasibleDirections_iff_decomp_of_isRegularPoint`.
-/

public section

open Matrix

namespace Papers.arxiv_2011_14895

/-! ### Private Inner-Product and Metric Helpers -/

/-- The oriented sign multiplier `2 * (actVal b - 1 / 2)` equals `±1`, hence is nonzero. -/
private theorem orientSign_ne_zero (b : Bool) : 2 * (actVal b - 1 / 2) ≠ 0 := by
  cases b <;> norm_num

/-- Moving from `x` along `v` by `δ / (‖v‖ + 1)` stays inside `Metric.ball x δ` for `δ > 0`. -/
private theorem mem_ball_add_smul_div {m : ℕ} {x v : EuclideanSpace ℝ (Fin m)} {δ : ℝ}
    (hδ : 0 < δ) :
    x + (δ / (‖v‖ + 1)) • v ∈ Metric.ball x δ := by
  have hpos : 0 < δ / (‖v‖ + 1) := div_pos hδ (by positivity)
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hpos.le]
  have h1 : (δ / (‖v‖ + 1)) * ‖v‖ < (δ / (‖v‖ + 1)) * (‖v‖ + 1) :=
    mul_lt_mul_of_pos_left (lt_add_one ‖v‖) hpos
  have h2 : (δ / (‖v‖ + 1)) * (‖v‖ + 1) = δ := div_mul_cancel₀ δ (by positivity)
  linarith

/-- Two vectors in `Submodule.span ℝ S` that have identical inner products with every generator in
`S` are equal. -/
private theorem eq_of_mem_span_of_inner_eq {m : ℕ} {S : Set (EuclideanSpace ℝ (Fin m))}
    {a₁ a₂ : EuclideanSpace ℝ (Fin m)}
    (ha₁ : a₁ ∈ Submodule.span ℝ S) (ha₂ : a₂ ∈ Submodule.span ℝ S)
    (hinner : ∀ u ∈ S, inner ℝ a₁ u = inner ℝ a₂ u) :
    a₁ = a₂ := by
  have horth : ∀ w ∈ Submodule.span ℝ S, inner ℝ (a₁ - a₂) w = 0 := by
    intro w hw
    refine Submodule.span_induction ?_ (inner_zero_right _) ?_ ?_ hw
    · intro u hu; rw [inner_sub_left, hinner u hu, sub_self]
    · intro _ _ _ _ h1 h2; rw [inner_add_right, h1, h2, add_zero]
    · intro _ _ _ hu; rw [inner_smul_right, hu, mul_zero]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (horth (a₁ - a₂) (Submodule.sub_mem _ ha₁ ha₂)))

namespace ReLUNetwork

variable {L : ℕ} {n : Fin (L + 1) → ℕ}

/-- Projection helper extracting `IsVertex` from `IsRegularVertex`. -/
private theorem isVertex_of_isRegularVertex {f : ReLUNetwork n}
    {x : EuclideanSpace ℝ (Fin (n 0))} (hx : f.IsRegularVertex x) : f.IsVertex x :=
  ((f.isRegularVertex_def x).mp hx).1

/-- Projection helper extracting `IsRegularPoint` from `IsRegularVertex`. -/
private theorem isRegularPoint_of_isRegularVertex {f : ReLUNetwork n}
    {x : EuclideanSpace ℝ (Fin (n 0))} (hx : f.IsRegularVertex x) : f.IsRegularPoint x :=
  ((f.isRegularVertex_def x).mp hx).2

/-- Inner product with an oriented normal vector vanishes iff inner product with the underlying
normal vector vanishes. -/
private theorem inner_orientedNormalVec_eq_zero_iff (f : ReLUNetwork n) (s : ActivationPattern n)
    (l : Fin L) (j : Fin (n l.succ)) (v : EuclideanSpace ℝ (Fin (n 0))) :
    inner ℝ v (f.orientedNormalVec s l j) = 0 ↔ inner ℝ v (f.normalVec s l j) = 0 := by
  rw [f.inner_orientedNormalVec_eq, mul_eq_zero, or_iff_right_of_imp]
  exact fun h ↦ absurd h (orientSign_ne_zero (s l j))

/-- The span of oriented normal vectors on a neuron subset `S` equals the span of the unoriented
normal vectors on `S`. -/
private theorem span_orientedNormalVec_eq_span_normalVec (f : ReLUNetwork n)
    (s : ActivationPattern n) (S : Finset (NeuronIdx n)) :
    Submodule.span ℝ
        ((fun c : NeuronIdx n ↦ f.orientedNormalVec s c.1 c.2) '' (S : Set (NeuronIdx n))) =
      Submodule.span ℝ
        ((fun c : NeuronIdx n ↦ f.normalVec s c.1 c.2) '' (S : Set (NeuronIdx n))) := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨c, hc, rfl⟩
    dsimp only; rw [f.orientedNormalVec_eq_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, hc, rfl⟩)
  · rintro _ ⟨c, hc, rfl⟩
    dsimp only
    have hmem : f.orientedNormalVec s c.1 c.2 ∈ Submodule.span ℝ
        ((fun c : NeuronIdx n ↦ f.orientedNormalVec s c.1 c.2) '' (S : Set (NeuronIdx n))) :=
      Submodule.subset_span ⟨c, hc, rfl⟩
    cases hb : s c.1 c.2
    · rw [f.orientedNormalVec_of_false hb] at hmem
      exact neg_neg (f.normalVec s c.1 c.2) ▸ Submodule.neg_mem _ hmem
    · rwa [f.orientedNormalVec_of_true hb] at hmem

/-! ### Feasible Directions (`D̃_s(x)`) -/

/-- The set `D̃_s(x)` of feasible directions from `x` under activation pattern `s`: directions `v`
for which `s` remains compatible at `x + ε • v` for some `ε > 0`. -/
noncomputable def feasibleDirections (f : ReLUNetwork n) (s : ActivationPattern n)
    (x : EuclideanSpace ℝ (Fin (n 0))) : Set (EuclideanSpace ℝ (Fin (n 0))) :=
  {v | ∃ ε : ℝ, 0 < ε ∧ s ∈ f.compatiblePatterns (x + ε • v)}

/-- Definitional unfolding lemma for `ReLUNetwork.feasibleDirections`. -/
theorem feasibleDirections_def (f : ReLUNetwork n) (s : ActivationPattern n)
    (x : EuclideanSpace ℝ (Fin (n 0))) :
    f.feasibleDirections s x = {v | ∃ ε : ℝ, 0 < ε ∧ s ∈ f.compatiblePatterns (x + ε • v)} := by
  rfl

/-- Membership characterization for `ReLUNetwork.feasibleDirections`. -/
@[simp, grind =]
theorem mem_feasibleDirections_iff (f : ReLUNetwork n) (s : ActivationPattern n)
    (x v : EuclideanSpace ℝ (Fin (n 0))) :
    v ∈ f.feasibleDirections s x ↔ ∃ ε : ℝ, 0 < ε ∧ s ∈ f.compatiblePatterns (x + ε • v) := by
  exact Iff.rfl

/-- Characterization of feasible directions via subjective ReLU arguments on subjective critical
indices: for `s ∈ S^C(x)`, `v ∈ D̃_s(x)` iff `Ã_s(x + v)_c * (s_c - 1 / 2) ≥ 0` for all
`c ∈ C̃_s(x)`. -/
theorem mem_feasibleDirections_iff_subjReluArgs (f : ReLUNetwork n)
    {x : EuclideanSpace ℝ (Fin (n 0))} {s : ActivationPattern n}
    (hs : s ∈ f.compatiblePatterns x) (v : EuclideanSpace ℝ (Fin (n 0))) :
    v ∈ f.feasibleDirections s x ↔
      ∀ c ∈ f.subjCriticalIndices s x,
        0 ≤ f.subjReluArgs s (x + v) c.1 c.2 * (actVal (s c.1 c.2) - 1 / 2) := by
  constructor
  · rintro ⟨ε, hε, hcompat⟩ c hc
    have hcomp := (f.mem_compatiblePatterns_iff_subjReluArgs (x + ε • v) s).mp hcompat c.1 c.2
    have hscale : f.subjReluArgs s (x + ε • v) c.1 c.2 =
        ε * f.subjReluArgs s (x + v) c.1 c.2 := by
      rw [f.subjReluArgs_add_smul, f.subjReluArgs_eq_zero_of_mem_subjCriticalIndices hc, zero_add,
        f.subjReluArgs_add_eq_inner_of_mem_subjCriticalIndices hc]
    rw [hscale, mul_assoc] at hcomp
    exact nonneg_of_mul_nonneg_right hcomp hε
  · intro hcrit
    obtain ⟨δ, hδ, hconst⟩ := f.exists_ball_subjNoncritical_const s x
    let ε : ℝ := δ / (‖v‖ + 1)
    have hε : 0 < ε := div_pos hδ (by positivity)
    have hball : x + ε • v ∈ Metric.ball x δ := mem_ball_add_smul_div hδ
    refine ⟨ε, hε, (f.mem_compatiblePatterns_iff_subjReluArgs _ s).mpr fun l j ↦ ?_⟩
    by_cases hc : (⟨l, j⟩ : NeuronIdx n) ∈ f.subjCriticalIndices s x
    · have hscale : f.subjReluArgs s (x + ε • v) l j = ε * f.subjReluArgs s (x + v) l j := by
        rw [f.subjReluArgs_add_smul, f.subjReluArgs_eq_zero_of_mem_subjCriticalIndices hc, zero_add,
          f.subjReluArgs_add_eq_inner_of_mem_subjCriticalIndices hc]
      rw [hscale, mul_assoc]
      exact mul_nonneg hε.le (hcrit ⟨l, j⟩ hc)
    · have hH := hconst ⟨l, j⟩ hc (x + ε • v) hball
      have hcomp := (f.mem_subjCompatiblePatterns_iff x s).mp
        (f.compatiblePatterns_eq_subjCompatiblePatterns x ▸ hs)
      rw [← sign_mul_actVal_sub_half_nonneg_iff, ← subjHyperplanePattern_apply, hH]
      exact (isCompatible_iff _ _).mp hcomp l j

/-- Characterization of feasible directions via inner products with oriented normal vectors:
for `s ∈ S^C(x)`, `v ∈ D̃_s(x)` iff `⟨v, ũ_{s,c}⟩ ≥ 0` for all `c ∈ C̃_s(x)`. -/
theorem mem_feasibleDirections_iff_inner_orientedNormalVec (f : ReLUNetwork n)
    {x : EuclideanSpace ℝ (Fin (n 0))} {s : ActivationPattern n}
    (hs : s ∈ f.compatiblePatterns x) (v : EuclideanSpace ℝ (Fin (n 0))) :
    v ∈ f.feasibleDirections s x ↔
      ∀ c ∈ f.subjCriticalIndices s x, 0 ≤ inner ℝ v (f.orientedNormalVec s c.1 c.2) := by
  rw [f.mem_feasibleDirections_iff_subjReluArgs hs]
  refine forall₂_congr fun c hc ↦ ?_
  rw [f.subjReluArgs_add_eq_inner_of_mem_subjCriticalIndices hc, f.inner_orientedNormalVec_eq]
  constructor <;> intro h <;> linarith

/-- At a regular point `x`, `v ∈ D̃_s(x)` iff `⟨v, ũ_{s,c}⟩ ≥ 0` for all objective critical indices
`c ∈ C(x)`. -/
theorem mem_feasibleDirections_iff_inner_orientedNormalVec_of_isRegularPoint (f : ReLUNetwork n)
    {x : EuclideanSpace ℝ (Fin (n 0))} (hreg : f.IsRegularPoint x)
    {s : ActivationPattern n} (hs : s ∈ f.compatiblePatterns x)
    (v : EuclideanSpace ℝ (Fin (n 0))) :
    v ∈ f.feasibleDirections s x ↔
      ∀ c ∈ f.criticalIndices x, 0 ≤ inner ℝ v (f.orientedNormalVec s c.1 c.2) := by
  rw [f.mem_feasibleDirections_iff_inner_orientedNormalVec hs, hreg.criticalIndices_eq_subj hs]

/-- The zero direction is always feasible for any compatible pattern `s ∈ S^C(x)`. -/
theorem zero_mem_feasibleDirections (f : ReLUNetwork n) {x : EuclideanSpace ℝ (Fin (n 0))}
    {s : ActivationPattern n} (hs : s ∈ f.compatiblePatterns x) :
    0 ∈ f.feasibleDirections s x := by
  rw [f.mem_feasibleDirections_iff_inner_orientedNormalVec hs]; intro _ _; simp

/-- Feasible directions are closed under non-negative scalar multiplication. -/
theorem smul_mem_feasibleDirections (f : ReLUNetwork n) {x v : EuclideanSpace ℝ (Fin (n 0))}
    {s : ActivationPattern n} (hs : s ∈ f.compatiblePatterns x)
    {t : ℝ} (ht : 0 ≤ t) (hv : v ∈ f.feasibleDirections s x) :
    t • v ∈ f.feasibleDirections s x := by
  rw [f.mem_feasibleDirections_iff_inner_orientedNormalVec hs] at hv ⊢
  intro c hc; rw [inner_smul_left]; simp only [RCLike.conj_to_real]
  exact mul_nonneg ht (hv c hc)

/-- Feasible directions are closed under addition. -/
theorem add_mem_feasibleDirections (f : ReLUNetwork n) {x u v : EuclideanSpace ℝ (Fin (n 0))}
    {s : ActivationPattern n} (hs : s ∈ f.compatiblePatterns x)
    (hu : u ∈ f.feasibleDirections s x) (hv : v ∈ f.feasibleDirections s x) :
    u + v ∈ f.feasibleDirections s x := by
  rw [f.mem_feasibleDirections_iff_inner_orientedNormalVec hs] at hu hv ⊢
  intro c hc; rw [inner_add_left]; exact add_nonneg (hu c hc) (hv c hc)

/-- For every compatible pattern `s ∈ S^C(x)`, the set of feasible directions `D̃_s(x)` is convex
(and hence a convex cone). -/
theorem convex_feasibleDirections (f : ReLUNetwork n) {x : EuclideanSpace ℝ (Fin (n 0))}
    {s : ActivationPattern n} (hs : s ∈ f.compatiblePatterns x) :
    Convex ℝ (f.feasibleDirections s x) := fun _ hu _ hv _ _ ha hb _ ↦
  f.add_mem_feasibleDirections hs
    (f.smul_mem_feasibleDirections hs ha hu) (f.smul_mem_feasibleDirections hs hb hv)

/-- If `s` is compatible at both `x` and `x + v`, then `v` is a feasible direction at `x`. -/
theorem mem_feasibleDirections_of_mem_compatiblePatterns (f : ReLUNetwork n)
    {x v : EuclideanSpace ℝ (Fin (n 0))} {s : ActivationPattern n}
    (hs : s ∈ f.compatiblePatterns x) (hsv : s ∈ f.compatiblePatterns (x + v)) :
    v ∈ f.feasibleDirections s x :=
  (f.mem_feasibleDirections_iff_subjReluArgs hs v).mpr fun c _ ↦
    (f.mem_compatiblePatterns_iff_subjReluArgs (x + v) s).mp hsv c.1 c.2

/-- Any feasible direction `v ∈ D̃_s(x)` admits a positive step `ε > 0` such that `s` remains
compatible along the entire closed segment `[x, x + ε • v]`. -/
theorem exists_Icc_mem_compatiblePatterns_of_mem_feasibleDirections (f : ReLUNetwork n)
    {x v : EuclideanSpace ℝ (Fin (n 0))} {s : ActivationPattern n}
    (hs : s ∈ f.compatiblePatterns x) (hv : v ∈ f.feasibleDirections s x) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Set.Icc (0 : ℝ) ε, s ∈ f.compatiblePatterns (x + t • v) := by
  obtain ⟨ε, hε, hcompat⟩ := hv
  refine ⟨ε, hε, fun t ht ↦ ?_⟩
  have ha : 0 ≤ 1 - t / ε := sub_nonneg.mpr ((div_le_one hε).mpr ht.2)
  have hb : 0 ≤ t / ε := div_nonneg ht.1 hε.le
  have hab : (1 - t / ε) + t / ε = 1 := sub_add_cancel 1 (t / ε)
  have hcombo : (1 - t / ε) • x + (t / ε) • (x + ε • v) = x + t • v := by
    rw [smul_add, smul_smul, div_mul_cancel₀ t hε.ne', ← add_assoc, ← add_smul, hab, one_smul]
  have hmem := f.convex_affineRegion s
    ((f.mem_affineRegion_iff s x).mpr hs) ((f.mem_affineRegion_iff s _).mpr hcompat) ha hb hab
  rwa [hcombo, mem_affineRegion_iff] at hmem

/-! ### Feasible Axes for Regular Points and Regular Vertices -/

/-- At a regular point `x`, a vector lies in the critical kernel `Ker^C(x)` iff it is orthogonal to
all critical oriented normal vectors `ũ_{s,c}` for `c ∈ C(x)`. -/
theorem mem_criticalKernel_iff_forall_inner_orientedNormalVec (f : ReLUNetwork n)
    {x : EuclideanSpace ℝ (Fin (n 0))} (hreg : f.IsRegularPoint x)
    {s : ActivationPattern n} (hs : s ∈ f.compatiblePatterns x)
    (v : EuclideanSpace ℝ (Fin (n 0))) :
    v ∈ f.criticalKernel x ↔
      ∀ c ∈ f.criticalIndices x, inner ℝ v (f.orientedNormalVec s c.1 c.2) = 0 := by
  rw [f.criticalKernel_eq_subjCriticalKernel hs,
    f.mem_subjCriticalKernel_iff_forall_inner_eq_zero, hreg.criticalIndices_eq_subj hs]
  exact forall₂_congr fun c _ ↦ (f.inner_orientedNormalVec_eq_zero_iff s c.1 c.2 v).symm

/-- At a regular point `x`, the span of the critical oriented normal vectors equals the orthogonal
complement of `Ker^C(x)`, and is therefore independent of the compatible pattern `s ∈ S^C(x)`. -/
theorem span_orientedNormalVec_eq_orthogonal_criticalKernel (f : ReLUNetwork n)
    {x : EuclideanSpace ℝ (Fin (n 0))} (hreg : f.IsRegularPoint x)
    {s : ActivationPattern n} (hs : s ∈ f.compatiblePatterns x) :
    Submodule.span ℝ
        ((fun c : NeuronIdx n ↦ f.orientedNormalVec s c.1 c.2) ''
          (f.criticalIndices x : Set (NeuronIdx n))) =
      (f.criticalKernel x)ᗮ := by
  rw [f.span_orientedNormalVec_eq_span_normalVec, f.criticalKernel_eq_subjCriticalKernel hs,
    f.subjCriticalKernel_eq_orthogonal_span, hreg.criticalIndices_eq_subj hs,
    Submodule.orthogonal_orthogonal]

/-- Any injective enumeration of critical indices at a regular point produces a full-column-rank
`orientedNormalMatrix`. -/
theorem isFullColRank_orientedNormalMatrix_of_isRegularPoint (f : ReLUNetwork n)
    {x : EuclideanSpace ℝ (Fin (n 0))} (hreg : f.IsRegularPoint x)
    {s : ActivationPattern n} (hs : s ∈ f.compatiblePatterns x)
    {m : ℕ} {C : Fin m → NeuronIdx n} (hC_inj : Function.Injective C)
    (hC_sub : ∀ k, C k ∈ f.criticalIndices x) :
    IsFullColRank (f.orientedNormalMatrix s C) := by
  rw [isFullColRank_def]
  let g : Fin m → f.criticalIndices x := fun k ↦ ⟨C k, hC_sub k⟩
  have hg_inj : Function.Injective g := fun _ _ h ↦ hC_inj (congrArg Subtype.val h)
  have hcol : (fun j : Fin m ↦ WithLp.toLp 2 (fun i ↦ f.orientedNormalMatrix s C i j)) =
      (fun c : f.criticalIndices x ↦ f.orientedNormalVec s c.1.1 c.1.2) ∘ g := by
    funext j; ext i; simp [g]
  rw [hcol]
  exact (hreg.orientedNormalVec_linearIndependent hs).comp g hg_inj

/-- The column space of `orientedNormalMatrix s C` equals the span of the oriented normal vectors
indexed by `Set.range C`. -/
theorem colSubspace_orientedNormalMatrix_eq_span (f : ReLUNetwork n) (s : ActivationPattern n)
    {m : ℕ} (C : Fin m → NeuronIdx n) :
    Matrix.colSubspace (f.orientedNormalMatrix s C) =
      Submodule.span ℝ
        ((fun c : NeuronIdx n ↦ f.orientedNormalVec s c.1 c.2) '' Set.range C) := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · intro v hv
    rcases (Matrix.mem_colSubspace_iff (f.orientedNormalMatrix s C) v).mp hv with ⟨x, rfl⟩
    have hsum :
        WithLp.toLp 2 (f.orientedNormalMatrix s C *ᵥ x) =
          ∑ k : Fin m, x k • f.orientedNormalVec s (C k).1 (C k).2 := by
      ext r
      simp [Matrix.mulVec, dotProduct, mul_comm]
    rw [hsum]
    exact Submodule.sum_mem _ fun k _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨C k, ⟨k, rfl⟩, rfl⟩)
  · rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    have hcol :
        WithLp.toLp 2 (fun r ↦ f.orientedNormalMatrix s C r k) =
          f.orientedNormalVec s (C k).1 (C k).2 := by
      ext r; simp
    dsimp only
    rw [← hcol]
    exact col_mem_colSubspace (f.orientedNormalMatrix s C) k

/-- Existence of a dual vector in the span of critical oriented normal vectors at a regular
point. -/
private theorem exists_feasibleAxis_spec (f : ReLUNetwork n)
    {x : EuclideanSpace ℝ (Fin (n 0))} (hreg : f.IsRegularPoint x)
    {s : ActivationPattern n} (hs : s ∈ f.compatiblePatterns x)
    {c : NeuronIdx n} (hc : c ∈ f.criticalIndices x) :
    ∃ a : EuclideanSpace ℝ (Fin (n 0)),
      a ∈ Submodule.span ℝ
        ((fun c' : NeuronIdx n ↦ f.orientedNormalVec s c'.1 c'.2) ''
          (f.criticalIndices x : Set (NeuronIdx n))) ∧
      ∀ c' ∈ f.criticalIndices x,
        inner ℝ a (f.orientedNormalVec s c'.1 c'.2) = if c = c' then 1 else 0 := by
  classical
  let e : f.criticalIndices x ≃ Fin (f.criticalIndices x).card :=
    (Fintype.equivFin (f.criticalIndices x)).trans (finCongr (Fintype.card_coe _))
  let C : Fin (f.criticalIndices x).card → NeuronIdx n := fun k ↦ (e.symm k).1
  have hC_inj : Function.Injective C := fun _ _ h ↦ e.symm.injective (Subtype.ext h)
  have hC_range : Set.range C = (f.criticalIndices x : Set (NeuronIdx n)) := by
    ext c'; simp only [Set.mem_range, Finset.mem_coe, C]
    exact ⟨fun ⟨k, hk⟩ ↦ hk ▸ (e.symm k).2, fun hc' ↦ ⟨e ⟨c', hc'⟩, by simp⟩⟩
  let A := f.orientedNormalMatrix s C
  have hP : IsFullRankLeftPinv A ((Aᵀ * A)⁻¹ * Aᵀ) :=
    leftPinv_isFullRankLeftPinv
      (f.isFullColRank_orientedNormalMatrix_of_isRegularPoint hreg hs hC_inj fun k ↦ (e.symm k).2)
  let k : Fin (f.criticalIndices x).card := e ⟨c, hc⟩
  refine ⟨WithLp.toLp 2 (((Aᵀ * A)⁻¹ * Aᵀ) k), ?_, ?_⟩
  · have hmem := ((isFullRankLeftPinv_iff A _).mp hP).2 k
    rwa [f.colSubspace_orientedNormalMatrix_eq_span s C, hC_range] at hmem
  · intro c' hc'
    let k' : Fin (f.criticalIndices x).card := e ⟨c', hc'⟩
    have hCk' : C k' = c' := congrArg Subtype.val (e.symm_apply_apply ⟨c', hc'⟩)
    have hcol : WithLp.toLp 2 (fun r ↦ A r k') = f.orientedNormalVec s c'.1 c'.2 := by
      have hvec : f.orientedNormalVec s (C k').1 (C k').2 = f.orientedNormalVec s c'.1 c'.2 := by
        rw [hCk']
      rw [← hvec]; ext r; exact f.orientedNormalMatrix_apply s C r k'
    have hinner := hP.inner_row_col k k'
    rw [hcol] at hinner; rw [hinner]
    have hiff : k = k' ↔ c = c' := by simp [k, k', Subtype.ext_iff]
    simp [hiff]

/-- The feasible axis `ã_{x,s,c} ∈ ℝ^{n₀}` of a critical neuron `c ∈ C(x)` at a regular point `x`
under compatible activation pattern `s ∈ S^C(x)`: the unique vector in the span of the critical
oriented normal vectors `(ũ_{s,c'})_{c' ∈ C(x)}` satisfying `⟨ã_{x,s,c}, ũ_{s,c'}⟩ = δ_{c,c'}`
for all `c' ∈ C(x)` (defaulting to `0` outside the regular/compatible/critical domain). -/
noncomputable def feasibleAxis (f : ReLUNetwork n) (x : EuclideanSpace ℝ (Fin (n 0)))
    (s : ActivationPattern n) (c : NeuronIdx n) : EuclideanSpace ℝ (Fin (n 0)) := by
  classical
  exact if h : f.IsRegularPoint x ∧ s ∈ f.compatiblePatterns x ∧ c ∈ f.criticalIndices x then
    (f.exists_feasibleAxis_spec h.1 h.2.1 h.2.2).choose
  else 0

/-- At a regular point `x`, every feasible axis lies in the span of the critical oriented normal
vectors. -/
theorem feasibleAxis_mem_span (f : ReLUNetwork n) {x : EuclideanSpace ℝ (Fin (n 0))}
    (hreg : f.IsRegularPoint x) {s : ActivationPattern n} (hs : s ∈ f.compatiblePatterns x)
    {c : NeuronIdx n} (hc : c ∈ f.criticalIndices x) :
    f.feasibleAxis x s c ∈ Submodule.span ℝ
      ((fun c' : NeuronIdx n ↦ f.orientedNormalVec s c'.1 c'.2) ''
        (f.criticalIndices x : Set (NeuronIdx n))) := by
  classical
  rw [feasibleAxis, dite_eq_left_of_eq_true (eq_true ⟨hreg, hs, hc⟩)]
  exact (f.exists_feasibleAxis_spec hreg hs hc).choose_spec.1

/-- Dual-basis inner-product equations for feasible axes at a regular point:
`⟨ã_{x,s,c}, ũ_{s,c'}⟩ = 1` if `c = c'` and `0` otherwise, for all `c, c' ∈ C(x)`. -/
theorem inner_feasibleAxis_orientedNormalVec (f : ReLUNetwork n) {x : EuclideanSpace ℝ (Fin (n 0))}
    (hreg : f.IsRegularPoint x) {s : ActivationPattern n} (hs : s ∈ f.compatiblePatterns x)
    {c c' : NeuronIdx n} (hc : c ∈ f.criticalIndices x) (hc' : c' ∈ f.criticalIndices x) :
    inner ℝ (f.feasibleAxis x s c) (f.orientedNormalVec s c'.1 c'.2) =
      if c = c' then 1 else 0 := by
  classical
  rw [feasibleAxis, dite_eq_left_of_eq_true (eq_true ⟨hreg, hs, hc⟩)]
  exact (f.exists_feasibleAxis_spec hreg hs hc).choose_spec.2 c' hc'

/-- Every feasible axis of a critical neuron at a regular point is nonzero. -/
theorem feasibleAxis_ne_zero (f : ReLUNetwork n) {x : EuclideanSpace ℝ (Fin (n 0))}
    (hreg : f.IsRegularPoint x) {s : ActivationPattern n} (hs : s ∈ f.compatiblePatterns x)
    {c : NeuronIdx n} (hc : c ∈ f.criticalIndices x) :
    f.feasibleAxis x s c ≠ 0 := by
  intro h0
  have h1 := f.inner_feasibleAxis_orientedNormalVec hreg hs hc hc
  rw [h0, inner_zero_left] at h1; norm_num at h1

/-- Uniqueness of the feasible axis inside the span of critical oriented normal vectors at any
regular point. -/
theorem feasibleAxis_unique_of_mem_span (f : ReLUNetwork n) {x : EuclideanSpace ℝ (Fin (n 0))}
    (hreg : f.IsRegularPoint x) {s : ActivationPattern n} (hs : s ∈ f.compatiblePatterns x)
    {c : NeuronIdx n} (hc : c ∈ f.criticalIndices x) {a : EuclideanSpace ℝ (Fin (n 0))}
    (hmem : a ∈ Submodule.span ℝ
      ((fun c' : NeuronIdx n ↦ f.orientedNormalVec s c'.1 c'.2) ''
        (f.criticalIndices x : Set (NeuronIdx n))))
    (hinner : ∀ c' ∈ f.criticalIndices x,
      inner ℝ a (f.orientedNormalVec s c'.1 c'.2) = if c = c' then 1 else 0) :
    a = f.feasibleAxis x s c := by
  refine eq_of_mem_span_of_inner_eq hmem (f.feasibleAxis_mem_span hreg hs hc) ?_
  rintro _ ⟨c', hc', rfl⟩
  rw [hinner c' hc', f.inner_feasibleAxis_orientedNormalVec hreg hs hc hc']

/-- Global uniqueness of the feasible axis in all of `ℝ^{n₀}` at a regular vertex. -/
theorem feasibleAxis_unique_of_isRegularVertex (f : ReLUNetwork n)
    {x : EuclideanSpace ℝ (Fin (n 0))} (hx : f.IsRegularVertex x)
    {s : ActivationPattern n} (hs : s ∈ f.compatiblePatterns x)
    {c : NeuronIdx n} (hc : c ∈ f.criticalIndices x) {a : EuclideanSpace ℝ (Fin (n 0))}
    (hinner : ∀ c' ∈ f.criticalIndices x,
      inner ℝ a (f.orientedNormalVec s c'.1 c'.2) = if c = c' then 1 else 0) :
    a = f.feasibleAxis x s c := by
  have hreg := isRegularPoint_of_isRegularVertex hx
  have hker : a - f.feasibleAxis x s c ∈ f.criticalKernel x := by
    rw [f.mem_criticalKernel_iff_forall_inner_orientedNormalVec hreg hs]
    intro c' hc'
    rw [inner_sub_left, hinner c' hc', f.inner_feasibleAxis_orientedNormalVec hreg hs hc hc',
      sub_self]
  rw [(f.isVertex_iff_criticalKernel_eq_bot x).mp (isVertex_of_isRegularVertex hx),
    Submodule.mem_bot] at hker
  exact sub_eq_zero.mp hker

/-- The feasible axes `(ã_{x,s,c})_{c ∈ C(x)}` at a regular point are linearly independent. -/
theorem feasibleAxis_linearIndependent (f : ReLUNetwork n) {x : EuclideanSpace ℝ (Fin (n 0))}
    (hreg : f.IsRegularPoint x) {s : ActivationPattern n} (hs : s ∈ f.compatiblePatterns x) :
    LinearIndependent ℝ (fun c : f.criticalIndices x ↦ f.feasibleAxis x s c.1) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hinner : inner ℝ (∑ c : f.criticalIndices x, g c • f.feasibleAxis x s c.1)
      (f.orientedNormalVec s i.1.1 i.1.2) = 0 := by rw [hg, inner_zero_left]
  rw [sum_inner] at hinner
  have hterm : ∀ c : f.criticalIndices x,
      inner ℝ (g c • f.feasibleAxis x s c.1) (f.orientedNormalVec s i.1.1 i.1.2) =
        if c = i then g i else 0 := by
    intro c
    rw [inner_smul_left, RCLike.conj_to_real,
      f.inner_feasibleAxis_orientedNormalVec hreg hs c.2 i.2]
    by_cases hci : c = i
    · subst hci; simp
    · simp [hci, show c.1 ≠ i.1 from fun h ↦ hci (Subtype.ext h)]
  simp_rw [hterm] at hinner; simpa using hinner

/-- Every feasible axis `ã_{x,s,c}` for `c ∈ C(x)` is a feasible direction in `D̃_s(x)`. -/
theorem feasibleAxis_mem_feasibleDirections (f : ReLUNetwork n) {x : EuclideanSpace ℝ (Fin (n 0))}
    (hreg : f.IsRegularPoint x) {s : ActivationPattern n} (hs : s ∈ f.compatiblePatterns x)
    {c : NeuronIdx n} (hc : c ∈ f.criticalIndices x) :
    f.feasibleAxis x s c ∈ f.feasibleDirections s x := by
  rw [f.mem_feasibleDirections_iff_inner_orientedNormalVec_of_isRegularPoint hreg hs]
  intro c' hc'; rw [f.inner_feasibleAxis_orientedNormalVec hreg hs hc hc']; split_ifs <;> norm_num

/-- Bridge to `IsFullRankLeftPinv`: for any injective enumeration `C` of `C(x)` at a regular point
`x`, the `k`-th row of the full-rank left pseudoinverse `P` of `f.orientedNormalMatrix s C` is
precisely the feasible axis `f.feasibleAxis x s (C k)`. -/
theorem row_leftPinv_eq_feasibleAxis (f : ReLUNetwork n) {x : EuclideanSpace ℝ (Fin (n 0))}
    (hreg : f.IsRegularPoint x) {s : ActivationPattern n} (hs : s ∈ f.compatiblePatterns x)
    {m : ℕ} {C : Fin m → NeuronIdx n} (hC_inj : Function.Injective C)
    (hC_range : Set.range C = (f.criticalIndices x : Set (NeuronIdx n)))
    {P : Matrix (Fin m) (Fin (n 0)) ℝ}
    (hP : IsFullRankLeftPinv (f.orientedNormalMatrix s C) P) (k : Fin m) :
    WithLp.toLp 2 (P k) = f.feasibleAxis x s (C k) := by
  have hCk : C k ∈ f.criticalIndices x := by rw [← Finset.mem_coe, ← hC_range]; exact ⟨k, rfl⟩
  refine f.feasibleAxis_unique_of_mem_span hreg hs hCk ?_ ?_
  · have hmem := ((isFullRankLeftPinv_iff _ _).mp hP).2 k
    rwa [f.colSubspace_orientedNormalMatrix_eq_span s C, hC_range] at hmem
  · intro c' hc'
    obtain ⟨j, rfl⟩ : c' ∈ Set.range C := by rwa [hC_range]
    have hcol : WithLp.toLp 2 (fun r ↦ f.orientedNormalMatrix s C r j) =
        f.orientedNormalVec s (C j).1 (C j).2 := by ext r; simp
    have hinner := hP.inner_row_col k j
    rw [hcol] at hinner; rw [hinner]; simp [hC_inj.eq_iff]

/-- The set `Ã_s(x)` of feasible axes `{ã_{x,s,c} | c ∈ C(x)}` at `x` under activation pattern
`s`. -/
noncomputable def feasibleAxes (f : ReLUNetwork n) (x : EuclideanSpace ℝ (Fin (n 0)))
    (s : ActivationPattern n) : Set (EuclideanSpace ℝ (Fin (n 0))) :=
  (fun c ↦ f.feasibleAxis x s c) '' (f.criticalIndices x : Set (NeuronIdx n))

/-- Definitional unfolding lemma for `ReLUNetwork.feasibleAxes`. -/
theorem feasibleAxes_def (f : ReLUNetwork n) (x : EuclideanSpace ℝ (Fin (n 0)))
    (s : ActivationPattern n) :
    f.feasibleAxes x s =
      (fun c ↦ f.feasibleAxis x s c) '' (f.criticalIndices x : Set (NeuronIdx n)) := by rfl

/-- Membership characterization for `ReLUNetwork.feasibleAxes`. -/
@[simp, grind =]
theorem mem_feasibleAxes_iff (f : ReLUNetwork n) (x : EuclideanSpace ℝ (Fin (n 0)))
    (s : ActivationPattern n) (a : EuclideanSpace ℝ (Fin (n 0))) :
    a ∈ f.feasibleAxes x s ↔ ∃ c ∈ f.criticalIndices x, f.feasibleAxis x s c = a := by
  exact Iff.rfl

/-- At a regular point `x`, the set of feasible axes `Ã_s(x)` has cardinality `|C(x)|`. -/
theorem ncard_feasibleAxes_of_isRegularPoint (f : ReLUNetwork n)
    {x : EuclideanSpace ℝ (Fin (n 0))} (hreg : f.IsRegularPoint x)
    {s : ActivationPattern n} (hs : s ∈ f.compatiblePatterns x) :
    (f.feasibleAxes x s).ncard = (f.criticalIndices x).card := by
  have hrange : f.feasibleAxes x s =
      Set.range (fun c : f.criticalIndices x ↦ f.feasibleAxis x s c.1) := by
    ext a; simp [feasibleAxes]
  rw [hrange, Set.ncard_range_of_injective (f.feasibleAxis_linearIndependent hreg hs).injective,
    Nat.card_eq_fintype_card, Fintype.card_coe]

/-- At a regular vertex `x`, the set of feasible axes `Ã_s(x)` has cardinality `n₀`. -/
theorem ncard_feasibleAxes_of_isRegularVertex (f : ReLUNetwork n)
    {x : EuclideanSpace ℝ (Fin (n 0))} (hx : f.IsRegularVertex x)
    {s : ActivationPattern n} (hs : s ∈ f.compatiblePatterns x) :
    (f.feasibleAxes x s).ncard = n 0 := by
  rw [f.ncard_feasibleAxes_of_isRegularPoint (isRegularPoint_of_isRegularVertex hx) hs,
    hx.card_criticalIndices]

/-! ### Regular-Point Cone Decomposition and Positive Span at Regular Vertices -/

/-- Dual-basis evaluation of a critical-index sum against `ũ_{s,c'}` at a regular point. -/
private theorem sum_smul_feasibleAxis_inner (f : ReLUNetwork n)
    {x : EuclideanSpace ℝ (Fin (n 0))} (hreg : f.IsRegularPoint x)
    {s : ActivationPattern n} (hs : s ∈ f.compatiblePatterns x)
    (α : NeuronIdx n → ℝ) {c' : NeuronIdx n} (hc' : c' ∈ f.criticalIndices x) :
    inner ℝ (∑ c ∈ f.criticalIndices x, α c • f.feasibleAxis x s c)
        (f.orientedNormalVec s c'.1 c'.2) = α c' := by
  rw [sum_inner, Finset.sum_eq_single c']
  · rw [inner_smul_left, RCLike.conj_to_real,
      f.inner_feasibleAxis_orientedNormalVec hreg hs hc' hc']; simp
  · intro c hc hne
    rw [inner_smul_left, RCLike.conj_to_real,
      f.inner_feasibleAxis_orientedNormalVec hreg hs hc hc']; simp [hne]
  · intro hnot; exact absurd hc' hnot

/-- Subtracting the feasible-axis expansion of `v` with coefficients `⟨v, ũ_{s,c}⟩` yields a vector
in the critical kernel `Ker^C(x)` at any regular point `x`. -/
theorem sub_sum_feasibleAxis_mem_criticalKernel (f : ReLUNetwork n)
    {x : EuclideanSpace ℝ (Fin (n 0))} (hreg : f.IsRegularPoint x)
    {s : ActivationPattern n} (hs : s ∈ f.compatiblePatterns x)
    (v : EuclideanSpace ℝ (Fin (n 0))) :
    v - ∑ c ∈ f.criticalIndices x,
        inner ℝ v (f.orientedNormalVec s c.1 c.2) • f.feasibleAxis x s c ∈
      f.criticalKernel x := by
  rw [f.mem_criticalKernel_iff_forall_inner_orientedNormalVec hreg hs]
  intro c' hc'
  rw [inner_sub_left,
    f.sum_smul_feasibleAxis_inner hreg hs (fun c ↦ inner ℝ v (f.orientedNormalVec s c.1 c.2)) hc',
    sub_self]

/-- Regular-point decomposition of feasible directions: at any regular point `x` and compatible
`s ∈ S^C(x)`, `v ∈ D̃_s(x)` iff `v = vPerp + ∑_{c ∈ C(x)} α_c ã_{x,s,c}` with `vPerp ∈ Ker^C(x)`
and `α_c ≥ 0` for all `c ∈ C(x)`. -/
theorem mem_feasibleDirections_iff_decomp_of_isRegularPoint (f : ReLUNetwork n)
    {x : EuclideanSpace ℝ (Fin (n 0))} (hreg : f.IsRegularPoint x)
    {s : ActivationPattern n} (hs : s ∈ f.compatiblePatterns x)
    (v : EuclideanSpace ℝ (Fin (n 0))) :
    v ∈ f.feasibleDirections s x ↔
      ∃ vPerp : EuclideanSpace ℝ (Fin (n 0)),
        vPerp ∈ f.criticalKernel x ∧
        ∃ α : NeuronIdx n → ℝ,
          (∀ c ∈ f.criticalIndices x, 0 ≤ α c) ∧
          v = vPerp + ∑ c ∈ f.criticalIndices x, α c • f.feasibleAxis x s c := by
  rw [f.mem_feasibleDirections_iff_inner_orientedNormalVec_of_isRegularPoint hreg hs]
  constructor
  · intro hv
    let α : NeuronIdx n → ℝ := fun c ↦ inner ℝ v (f.orientedNormalVec s c.1 c.2)
    exact ⟨v - ∑ c ∈ f.criticalIndices x, α c • f.feasibleAxis x s c,
      f.sub_sum_feasibleAxis_mem_criticalKernel hreg hs v, α, fun c hc ↦ hv c hc,
      (sub_add_cancel _ _).symm⟩
  · rintro ⟨vPerp, hvPerp, α, hα, rfl⟩ c' hc'
    have horth :=
      (f.mem_criticalKernel_iff_forall_inner_orientedNormalVec hreg hs vPerp).mp hvPerp c' hc'
    rw [inner_add_left, horth, zero_add, f.sum_smul_feasibleAxis_inner hreg hs α hc']
    exact hα c' hc'

/-- At a regular vertex `x`, every vector `v ∈ ℝ^{n₀}` expands explicitly in the feasible-axis
basis as `v = ∑_{c ∈ C(x)} ⟨v, ũ_{s,c}⟩ • ã_{x,s,c}`. -/
theorem eq_sum_feasibleAxis_of_isRegularVertex (f : ReLUNetwork n)
    {x : EuclideanSpace ℝ (Fin (n 0))} (hx : f.IsRegularVertex x)
    {s : ActivationPattern n} (hs : s ∈ f.compatiblePatterns x)
    (v : EuclideanSpace ℝ (Fin (n 0))) :
    v = ∑ c ∈ f.criticalIndices x,
      inner ℝ v (f.orientedNormalVec s c.1 c.2) • f.feasibleAxis x s c := by
  have hmem := f.sub_sum_feasibleAxis_mem_criticalKernel (isRegularPoint_of_isRegularVertex hx) hs v
  rw [(f.isVertex_iff_criticalKernel_eq_bot x).mp (isVertex_of_isRegularVertex hx),
    Submodule.mem_bot] at hmem
  exact sub_eq_zero.mp hmem

/-- Any feasible-axis expansion of `v` at a regular point has unique coefficients
`α c = ⟨v, ũ_{s,c}⟩` for `c ∈ C(x)`. -/
theorem coeff_eq_inner_orientedNormalVec_of_eq_sum_feasibleAxis (f : ReLUNetwork n)
    {x : EuclideanSpace ℝ (Fin (n 0))} (hreg : f.IsRegularPoint x)
    {s : ActivationPattern n} (hs : s ∈ f.compatiblePatterns x)
    {v : EuclideanSpace ℝ (Fin (n 0))} {α : NeuronIdx n → ℝ}
    (hv : v = ∑ c ∈ f.criticalIndices x, α c • f.feasibleAxis x s c)
    {c' : NeuronIdx n} (hc' : c' ∈ f.criticalIndices x) :
    α c' = inner ℝ v (f.orientedNormalVec s c'.1 c'.2) := by
  rw [hv, f.sum_smul_feasibleAxis_inner hreg hs α hc']

/-- Positive-span characterization of feasible directions at a regular vertex: `v ∈ D̃_s(x)` iff
`v` is a non-negative linear combination of the feasible axes `(ã_{x,s,c})_{c ∈ C(x)}`. -/
theorem mem_feasibleDirections_iff_nonneg_sum (f : ReLUNetwork n)
    {x : EuclideanSpace ℝ (Fin (n 0))} (hx : f.IsRegularVertex x)
    {s : ActivationPattern n} (hs : s ∈ f.compatiblePatterns x)
    (v : EuclideanSpace ℝ (Fin (n 0))) :
    v ∈ f.feasibleDirections s x ↔
      ∃ α : NeuronIdx n → ℝ,
        (∀ c ∈ f.criticalIndices x, 0 ≤ α c) ∧
        v = ∑ c ∈ f.criticalIndices x, α c • f.feasibleAxis x s c := by
  rw [f.mem_feasibleDirections_iff_decomp_of_isRegularPoint (isRegularPoint_of_isRegularVertex hx)
      hs,
    (f.isVertex_iff_criticalKernel_eq_bot x).mp (isVertex_of_isRegularVertex hx)]
  constructor
  · rintro ⟨vPerp, hvPerp, α, hα, hv⟩
    rw [Submodule.mem_bot] at hvPerp; rw [hvPerp, zero_add] at hv; exact ⟨α, hα, hv⟩
  · rintro ⟨α, hα, hv⟩
    exact ⟨0, Submodule.zero_mem _, α, hα, by simpa using hv⟩

/-! ### Identical Shared Axes and Region-Separating Axes (`A(x)`) -/

/-- For any input `x` and any prescribed Boolean assignment `r` on critical neurons, there exists a
compatible activation pattern `s ∈ S^C(x)` agreeing with `r` on every `c ∈ C(x)`. -/
theorem exists_compatiblePattern_eq_on_criticalIndices (f : ReLUNetwork n)
    (x : EuclideanSpace ℝ (Fin (n 0))) (r : NeuronIdx n → Bool) :
    ∃ s ∈ f.compatiblePatterns x, ∀ c ∈ f.criticalIndices x, s c.1 c.2 = r c := by
  classical
  let s : ActivationPattern n :=
    fun l j ↦ if (⟨l, j⟩ : NeuronIdx n) ∈ f.criticalIndices x then r ⟨l, j⟩
      else f.activationPattern x l j
  refine ⟨s, ?_, fun c hc ↦ ?_⟩
  · rw [mem_compatiblePatterns_iff, isCompatible_iff]
    intro l j
    dsimp only [s]
    split_ifs with hc
    · rw [f.hyperplanePattern_eq_zero_of_mem_criticalIndices hc]; simp
    · exact (isCompatible_iff _ _).mp
        ((f.mem_compatiblePatterns_iff x _).mp (f.activationPattern_mem_compatiblePatterns x)) l j
  · rcases c with ⟨l, j⟩
    exact ite_eq_left_iff.mpr fun hnot ↦ absurd hc hnot

/-- For any critical neuron `c ∈ C(x)` and Boolean value `r`, there exists a compatible activation
pattern `s ∈ S^C(x)` with `s_c = r`. -/
theorem exists_compatiblePattern_at_criticalIndex (f : ReLUNetwork n)
    (x : EuclideanSpace ℝ (Fin (n 0))) {c : NeuronIdx n} (hc : c ∈ f.criticalIndices x)
    (r : Bool) :
    ∃ s ∈ f.compatiblePatterns x, s c.1 c.2 = r := by
  obtain ⟨s, hs, heq⟩ := f.exists_compatiblePattern_eq_on_criticalIndices x (fun _ ↦ r)
  exact ⟨s, hs, heq c hc⟩

/-- The number of compatible activation patterns at `x` is at least `2 ^ |C(x)|`. -/
theorem two_pow_card_criticalIndices_le_ncard_compatiblePatterns (f : ReLUNetwork n)
    (x : EuclideanSpace ℝ (Fin (n 0))) :
    2 ^ (f.criticalIndices x).card ≤ (f.compatiblePatterns x).ncard := by
  classical
  let φ : (f.criticalIndices x → Bool) → ActivationPattern n :=
    fun r l j ↦ if h : (⟨l, j⟩ : NeuronIdx n) ∈ f.criticalIndices x then r ⟨⟨l, j⟩, h⟩
      else f.activationPattern x l j
  have hφ_mem : ∀ r, φ r ∈ f.compatiblePatterns x := by
    intro r
    rw [mem_compatiblePatterns_iff, isCompatible_iff]
    intro l j; dsimp only [φ]
    by_cases hc : (⟨l, j⟩ : NeuronIdx n) ∈ f.criticalIndices x
    · rw [dite_eq_left_of_eq_true (eq_true hc),
        f.hyperplanePattern_eq_zero_of_mem_criticalIndices hc]; simp
    · rw [dite_eq_right_of_eq_false (eq_false hc)]
      exact (isCompatible_iff _ _).mp
        ((f.mem_compatiblePatterns_iff x _).mp (f.activationPattern_mem_compatiblePatterns x)) l j
  have hφ_inj : Function.Injective φ := by
    intro r₁ r₂ heq
    funext ⟨⟨l, j⟩, hlj⟩
    have h := congrFun (congrFun heq l) j
    dsimp only [φ] at h
    rwa [dite_eq_left_of_eq_true (eq_true hlj), dite_eq_left_of_eq_true (eq_true hlj)] at h
  have hsub : Set.range φ ⊆ f.compatiblePatterns x := by rintro _ ⟨r, rfl⟩; exact hφ_mem r
  have hcard : (Set.range φ).ncard = 2 ^ (f.criticalIndices x).card := by
    rw [Set.ncard_range_of_injective hφ_inj, Nat.card_eq_fintype_card, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_coe]
  rw [← hcard]
  exact Set.ncard_le_ncard hsub (Set.toFinite _)

/-- At a regular vertex `x`, there are at least `2 ^ n₀` compatible activation patterns. -/
theorem two_pow_inputDim_le_ncard_compatiblePatterns_of_isRegularVertex (f : ReLUNetwork n)
    {x : EuclideanSpace ℝ (Fin (n 0))} (hx : f.IsRegularVertex x) :
    2 ^ (n 0) ≤ (f.compatiblePatterns x).ncard := by
  rw [← hx.card_criticalIndices]
  exact f.two_pow_card_criticalIndices_le_ncard_compatiblePatterns x

/-- Moving a sufficiently small positive distance along the feasible axis `ã_{x,s,c}` enters a
point simultaneously compatible with both `s` and any compatible `s'` sharing `s_c = s'_c`. -/
theorem exists_pos_compatiblePatterns_both_of_feasibleAxis (f : ReLUNetwork n)
    {x : EuclideanSpace ℝ (Fin (n 0))} (hreg : f.IsRegularPoint x)
    {c : NeuronIdx n} (hc : c ∈ f.criticalIndices x)
    {s s' : ActivationPattern n} (hs : s ∈ f.compatiblePatterns x)
    (hs' : s' ∈ f.compatiblePatterns x) (hbit : s c.1 c.2 = s' c.1 c.2) :
    ∃ ε : ℝ, 0 < ε ∧
      s ∈ f.compatiblePatterns (x + ε • f.feasibleAxis x s c) ∧
      s' ∈ f.compatiblePatterns (x + ε • f.feasibleAxis x s c) := by
  let a := f.feasibleAxis x s c
  obtain ⟨δ, hδ, hconst⟩ := f.exists_ball_subjNoncritical_const s x
  let ε : ℝ := δ / (‖a‖ + 1)
  have hε : 0 < ε := div_pos hδ (by positivity)
  let y : EuclideanSpace ℝ (Fin (n 0)) := x + ε • a
  have hy_ball : y ∈ Metric.ball x δ := mem_ball_add_smul_div hδ
  have hH_ne : ∀ c' : NeuronIdx n, c' ≠ c →
      f.subjHyperplanePattern s y c'.1 c'.2 = f.subjHyperplanePattern s x c'.1 c'.2 := by
    intro c' hne
    by_cases hc' : c' ∈ f.subjCriticalIndices s x
    · have hc'_crit : c' ∈ f.criticalIndices x := by rwa [hreg.criticalIndices_eq_subj hs]
      have horth : inner ℝ a (f.orientedNormalVec s c'.1 c'.2) = 0 := by
        rw [f.inner_feasibleAxis_orientedNormalVec hreg hs hc hc'_crit]; simp [hne.symm]
      have hv0 := (f.inner_orientedNormalVec_eq_zero_iff s c'.1 c'.2 a).mp horth
      rw [subjHyperplanePattern_apply, subjHyperplanePattern_apply, f.subjReluArgs_add_smul, hv0,
        mul_zero, add_zero]
    · exact hconst c' hc' y hy_ball
  have hc_subj : c ∈ f.subjCriticalIndices s x := by rwa [← hreg.criticalIndices_eq_subj hs]
  have hAc_compat : 0 ≤ f.subjReluArgs s y c.1 c.2 * (actVal (s c.1 c.2) - 1 / 2) := by
    have h1 : inner ℝ a (f.orientedNormalVec s c.1 c.2) = 1 := by
      rw [f.inner_feasibleAxis_orientedNormalVec hreg hs hc hc]; simp
    rw [f.inner_orientedNormalVec_eq] at h1
    rw [f.subjReluArgs_add_smul, f.subjReluArgs_eq_zero_of_mem_subjCriticalIndices hc_subj,
      zero_add]
    have hprod : inner ℝ a (f.normalVec s c.1 c.2) * (actVal (s c.1 c.2) - 1 / 2) = 1 / 2 := by
      linarith
    rw [mul_assoc, hprod]; linarith
  have hsy : s ∈ f.compatiblePatterns y := by
    rw [f.compatiblePatterns_eq_subjCompatiblePatterns, mem_subjCompatiblePatterns_iff,
      isCompatible_iff]
    intro l j
    by_cases hlj : (⟨l, j⟩ : NeuronIdx n) = c
    · rcases c with ⟨lc, jc⟩; cases hlj
      rw [subjHyperplanePattern_apply, sign_mul_actVal_sub_half_nonneg_iff]; exact hAc_compat
    · rw [hH_ne ⟨l, j⟩ hlj]
      exact (isCompatible_iff _ _).mp
        ((f.mem_subjCompatiblePatterns_iff x s).mp
          (f.compatiblePatterns_eq_subjCompatiblePatterns x ▸ hs)) l j
  have hHy := f.hyperplanePattern_eq_subjHyperplanePattern_of_mem hsy
  have hHx := f.hyperplanePattern_eq_subjHyperplanePattern_of_mem hs
  have hs'y : s' ∈ f.compatiblePatterns y := by
    rw [mem_compatiblePatterns_iff, isCompatible_iff]
    intro l j
    by_cases hlj : (⟨l, j⟩ : NeuronIdx n) = c
    · rcases c with ⟨lc, jc⟩; cases hlj
      rw [← hbit, congrFun (congrFun hHy l) j, subjHyperplanePattern_apply,
        sign_mul_actVal_sub_half_nonneg_iff]
      exact hAc_compat
    · have hEqH : f.hyperplanePattern y l j = f.hyperplanePattern x l j := by
        rw [congrFun (congrFun hHy l) j, hH_ne ⟨l, j⟩ hlj, ← congrFun (congrFun hHx l) j]
      rw [hEqH]; exact (isCompatible_iff _ _).mp ((f.mem_compatiblePatterns_iff x s').mp hs') l j
  exact ⟨ε, hε, hsy, hs'y⟩

/-- Identical shared axes at any regular point: if `s, s' ∈ S^C(x)` agree at critical neuron
`c ∈ C(x)`, then their feasible axes at `c` coincide. -/
theorem feasibleAxis_eq_of_eq_bit_of_isRegularPoint (f : ReLUNetwork n)
    {x : EuclideanSpace ℝ (Fin (n 0))} (hreg : f.IsRegularPoint x)
    {c : NeuronIdx n} (hc : c ∈ f.criticalIndices x)
    {s s' : ActivationPattern n} (hs : s ∈ f.compatiblePatterns x)
    (hs' : s' ∈ f.compatiblePatterns x) (hbit : s c.1 c.2 = s' c.1 c.2) :
    f.feasibleAxis x s c = f.feasibleAxis x s' c := by
  let a := f.feasibleAxis x s c
  obtain ⟨ε, hε, hsy, hs'y⟩ :=
    f.exists_pos_compatiblePatterns_both_of_feasibleAxis hreg hc hs hs' hbit
  have hmem' : a ∈ Submodule.span ℝ
      ((fun c' : NeuronIdx n ↦ f.orientedNormalVec s' c'.1 c'.2) ''
        (f.criticalIndices x : Set (NeuronIdx n))) := by
    rw [f.span_orientedNormalVec_eq_orthogonal_criticalKernel hreg hs',
      ← f.span_orientedNormalVec_eq_orthogonal_criticalKernel hreg hs]
    exact f.feasibleAxis_mem_span hreg hs hc
  refine f.feasibleAxis_unique_of_mem_span hreg hs' hc hmem' fun c' hc' ↦ ?_
  have hc'_s : c' ∈ f.subjCriticalIndices s x := by rwa [← hreg.criticalIndices_eq_subj hs]
  have hc'_s' : c' ∈ f.subjCriticalIndices s' x := by rwa [← hreg.criticalIndices_eq_subj hs']
  have hArgs : f.subjReluArgs s' (x + ε • a) c'.1 c'.2 = f.subjReluArgs s (x + ε • a) c'.1 c'.2 :=
    congrFun (congrFun
      ((f.reluArgs_eq_subjReluArgs_of_mem hs'y).symm.trans (f.reluArgs_eq_subjReluArgs_of_mem hsy))
      c'.1) c'.2
  rw [f.subjReluArgs_add_smul, f.subjReluArgs_eq_zero_of_mem_subjCriticalIndices hc'_s', zero_add,
    f.subjReluArgs_add_smul, f.subjReluArgs_eq_zero_of_mem_subjCriticalIndices hc'_s, zero_add]
    at hArgs
  have hv_eq : inner ℝ a (f.normalVec s' c'.1 c'.2) = inner ℝ a (f.normalVec s c'.1 c'.2) :=
    mul_left_cancel₀ hε.ne' hArgs
  by_cases hcc' : c = c'
  · subst hcc'
    rw [f.inner_orientedNormalVec_eq, ← hbit, hv_eq, ← f.inner_orientedNormalVec_eq,
      f.inner_feasibleAxis_orientedNormalVec hreg hs hc hc]
  · simp only [hcc', ite_false]
    have horth : inner ℝ a (f.orientedNormalVec s c'.1 c'.2) = 0 := by
      rw [f.inner_feasibleAxis_orientedNormalVec hreg hs hc hc']; simp [hcc']
    exact (f.inner_orientedNormalVec_eq_zero_iff s' c'.1 c'.2 a).mpr
      (hv_eq.trans ((f.inner_orientedNormalVec_eq_zero_iff s c'.1 c'.2 a).mp horth))

/-- Identical shared axes at a regular vertex: if `x` is a regular vertex, `c ∈ C(x)`, and
`s, s' ∈ S^C(x)` satisfy `s_c = s'_c`, then `ã_{x,s,c} = ã_{x,s',c}`. -/
theorem feasibleAxis_eq_of_eq_bit (f : ReLUNetwork n)
    {x : EuclideanSpace ℝ (Fin (n 0))} (hx : f.IsRegularVertex x)
    {c : NeuronIdx n} (hc : c ∈ f.criticalIndices x)
    {s s' : ActivationPattern n} (hs : s ∈ f.compatiblePatterns x)
    (hs' : s' ∈ f.compatiblePatterns x) (hbit : s c.1 c.2 = s' c.1 c.2) :
    f.feasibleAxis x s c = f.feasibleAxis x s' c :=
  f.feasibleAxis_eq_of_eq_bit_of_isRegularPoint (isRegularPoint_of_isRegularVertex hx)
    hc hs hs' hbit

/-- Directional gradient agreement along a shared feasible axis at any regular point: if
`s, s' ∈ S^C(x)` share the activation `s_c = s'_c` at `c ∈ C(x)`, then
`⟨ã_{x,s,c}, ∇_s⟩ = ⟨ã_{x,s',c}, ∇_{s'}⟩`. -/
theorem inner_feasibleAxis_gradient_eq_of_eq_bit_of_isRegularPoint (f : ReLUNetwork n)
    {x : EuclideanSpace ℝ (Fin (n 0))} (hreg : f.IsRegularPoint x)
    {c : NeuronIdx n} (hc : c ∈ f.criticalIndices x)
    {s s' : ActivationPattern n} (hs : s ∈ f.compatiblePatterns x)
    (hs' : s' ∈ f.compatiblePatterns x) (hbit : s c.1 c.2 = s' c.1 c.2) :
    inner ℝ (f.feasibleAxis x s c) (f.gradient s) =
      inner ℝ (f.feasibleAxis x s' c) (f.gradient s') := by
  let a := f.feasibleAxis x s c
  have ha_eq : f.feasibleAxis x s' c = a :=
    (f.feasibleAxis_eq_of_eq_bit_of_isRegularPoint hreg hc hs hs' hbit).symm
  obtain ⟨ε, hε, hsy, hs'y⟩ :=
    f.exists_pos_compatiblePatterns_both_of_feasibleAxis hreg hc hs hs' hbit
  have hx_eq : f.subjEval s x = f.subjEval s' x :=
    (f.subjEval_eq_eval_of_mem hs).trans (f.subjEval_eq_eval_of_mem hs').symm
  have hy_eq : f.subjEval s (x + ε • a) = f.subjEval s' (x + ε • a) :=
    (f.subjEval_eq_eval_of_mem hsy).trans (f.subjEval_eq_eval_of_mem hs'y).symm
  rw [f.subjEval_add_smul, f.subjEval_add_smul, hx_eq] at hy_eq
  rw [ha_eq]
  exact mul_left_cancel₀ hε.ne' (add_left_cancel hy_eq)

/-- Directional gradient agreement along a shared feasible axis at a regular vertex:
`⟨ã_{x,s,c}, ∇_s⟩ = ⟨ã_{x,s',c}, ∇_{s'}⟩` whenever `s, s' ∈ S^C(x)` satisfy `s_c = s'_c`. -/
theorem inner_feasibleAxis_gradient_eq_of_eq_bit (f : ReLUNetwork n)
    {x : EuclideanSpace ℝ (Fin (n 0))} (hx : f.IsRegularVertex x)
    {c : NeuronIdx n} (hc : c ∈ f.criticalIndices x)
    {s s' : ActivationPattern n} (hs : s ∈ f.compatiblePatterns x)
    (hs' : s' ∈ f.compatiblePatterns x) (hbit : s c.1 c.2 = s' c.1 c.2) :
    inner ℝ (f.feasibleAxis x s c) (f.gradient s) =
      inner ℝ (f.feasibleAxis x s' c) (f.gradient s') :=
  f.inner_feasibleAxis_gradient_eq_of_eq_bit_of_isRegularPoint
    (isRegularPoint_of_isRegularVertex hx) hc hs hs' hbit

/-- The region-separating axis `a_{x,r,c} ∈ ℝ^{n₀}` determined solely by `x`, activation bit
`r : Bool`, and critical neuron `c ∈ C(x)` (defaulting to `0` for `c ∉ C(x)`). -/
noncomputable def regionSeparatingAxis (f : ReLUNetwork n) (x : EuclideanSpace ℝ (Fin (n 0)))
    (r : Bool) (c : NeuronIdx n) : EuclideanSpace ℝ (Fin (n 0)) := by
  classical
  exact if hc : c ∈ f.criticalIndices x then
    f.feasibleAxis x (f.exists_compatiblePattern_at_criticalIndex x hc r).choose c
  else 0

/-- The set `A(x)` of region-separating axes `{a_{x,r,c} | r ∈ {false, true}, c ∈ C(x)}`. -/
noncomputable def regionSeparatingAxes (f : ReLUNetwork n) (x : EuclideanSpace ℝ (Fin (n 0))) :
    Set (EuclideanSpace ℝ (Fin (n 0))) :=
  {a | ∃ r : Bool, ∃ c ∈ f.criticalIndices x, a = f.regionSeparatingAxis x r c}

/-- Definitional unfolding lemma for `ReLUNetwork.regionSeparatingAxes`. -/
theorem regionSeparatingAxes_def (f : ReLUNetwork n) (x : EuclideanSpace ℝ (Fin (n 0))) :
    f.regionSeparatingAxes x =
      {a | ∃ r : Bool, ∃ c ∈ f.criticalIndices x, a = f.regionSeparatingAxis x r c} := by rfl

/-- Membership characterization for `ReLUNetwork.regionSeparatingAxes`. -/
@[simp, grind =]
theorem mem_regionSeparatingAxes_iff (f : ReLUNetwork n) (x : EuclideanSpace ℝ (Fin (n 0)))
    (a : EuclideanSpace ℝ (Fin (n 0))) :
    a ∈ f.regionSeparatingAxes x ↔
      ∃ r : Bool, ∃ c ∈ f.criticalIndices x, a = f.regionSeparatingAxis x r c := by
  exact Iff.rfl

/-- Compatibility of region-separating axes with feasible axes at any regular point:
`a_{x, s_c, c} = ã_{x, s, c}` for all `c ∈ C(x)` and `s ∈ S^C(x)`. -/
theorem regionSeparatingAxis_eq_feasibleAxis_of_isRegularPoint (f : ReLUNetwork n)
    {x : EuclideanSpace ℝ (Fin (n 0))} (hreg : f.IsRegularPoint x)
    {c : NeuronIdx n} (hc : c ∈ f.criticalIndices x)
    {s : ActivationPattern n} (hs : s ∈ f.compatiblePatterns x) :
    f.regionSeparatingAxis x (s c.1 c.2) c = f.feasibleAxis x s c := by
  classical
  rw [regionSeparatingAxis, dite_eq_left_of_eq_true (eq_true hc)]
  have hspec := (f.exists_compatiblePattern_at_criticalIndex x hc (s c.1 c.2)).choose_spec
  exact f.feasibleAxis_eq_of_eq_bit_of_isRegularPoint hreg hc hspec.1 hs hspec.2

/-- Compatibility of region-separating axes with feasible axes at a regular vertex:
`a_{x, s_c, c} = ã_{x, s, c}` for all `c ∈ C(x)` and `s ∈ S^C(x)`. -/
theorem regionSeparatingAxis_eq_feasibleAxis (f : ReLUNetwork n)
    {x : EuclideanSpace ℝ (Fin (n 0))} (hx : f.IsRegularVertex x)
    {c : NeuronIdx n} (hc : c ∈ f.criticalIndices x)
    {s : ActivationPattern n} (hs : s ∈ f.compatiblePatterns x) :
    f.regionSeparatingAxis x (s c.1 c.2) c = f.feasibleAxis x s c :=
  f.regionSeparatingAxis_eq_feasibleAxis_of_isRegularPoint
    (isRegularPoint_of_isRegularVertex hx) hc hs

/-- At a regular vertex `x`, the set `A(x)` of region-separating axes is the union of the feasible
axis sets `Ã_s(x)` over all compatible patterns `s ∈ S^C(x)`. -/
theorem regionSeparatingAxes_eq_iUnion_feasibleAxes (f : ReLUNetwork n)
    {x : EuclideanSpace ℝ (Fin (n 0))} (hx : f.IsRegularVertex x) :
    f.regionSeparatingAxes x = ⋃ s ∈ f.compatiblePatterns x, f.feasibleAxes x s := by
  ext a
  simp only [mem_regionSeparatingAxes_iff, Set.mem_iUnion, mem_feasibleAxes_iff]
  constructor
  · rintro ⟨r, c, hc, rfl⟩
    obtain ⟨s, hs, hbit⟩ := f.exists_compatiblePattern_at_criticalIndex x hc r
    exact ⟨s, hs, c, hc, by rw [← hbit, f.regionSeparatingAxis_eq_feasibleAxis hx hc hs]⟩
  · rintro ⟨s, hs, c, hc, rfl⟩
    exact ⟨s c.1 c.2, c, hc, (f.regionSeparatingAxis_eq_feasibleAxis hx hc hs).symm⟩

/-- At a regular vertex `x`, the indexing `(r, c) ↦ a_{x,r,c}` of region-separating axes over
`Bool × C(x)` is injective. -/
theorem regionSeparatingAxis_injective (f : ReLUNetwork n)
    {x : EuclideanSpace ℝ (Fin (n 0))} (hx : f.IsRegularVertex x) :
    Function.Injective
      (fun p : Bool × f.criticalIndices x ↦ f.regionSeparatingAxis x p.1 p.2.1) := by
  have hreg := isRegularPoint_of_isRegularVertex hx
  rintro ⟨r₁, ⟨c₁, hc₁⟩⟩ ⟨r₂, ⟨c₂, hc₂⟩⟩ hEq
  dsimp only at hEq
  by_cases hc : c₁ = c₂
  · subst hc
    by_contra hne
    have hr_ne : r₁ ≠ r₂ := fun h ↦ hne (by subst h; rfl)
    obtain ⟨s₁, hs₁, hbit₁⟩ := f.exists_compatiblePattern_at_criticalIndex x hc₁ r₁
    let s₂ := flipPattern s₁ c₁
    have hs₂ : s₂ ∈ f.compatiblePatterns x :=
      f.flipPattern_mem_compatiblePatterns hs₁
        (f.hyperplanePattern_eq_zero_of_mem_criticalIndices hc₁)
    have hbit₂ : s₂ c₁.1 c₁.2 = r₂ := by
      rw [show s₂ = flipPattern s₁ c₁ from rfl, flipPattern_self, hbit₁]
      cases r₁ <;> cases r₂ <;> simp_all
    rw [← hbit₁, f.regionSeparatingAxis_eq_feasibleAxis hx hc₁ hs₁,
      ← hbit₂, f.regionSeparatingAxis_eq_feasibleAxis hx hc₁ hs₂] at hEq
    have h1 : inner ℝ (f.feasibleAxis x s₁ c₁) (f.orientedNormalVec s₁ c₁.1 c₁.2) = 1 := by
      rw [f.inner_feasibleAxis_orientedNormalVec hreg hs₁ hc₁ hc₁]; simp
    have h2 : inner ℝ (f.feasibleAxis x s₂ c₁) (f.orientedNormalVec s₂ c₁.1 c₁.2) = 1 := by
      rw [f.inner_feasibleAxis_orientedNormalVec hreg hs₂ hc₁ hc₁]; simp
    rw [show s₂ = flipPattern s₁ c₁ from rfl, f.orientedNormalVec_flipPattern_self s₁ c₁,
      inner_neg_right, ← hEq, h1] at h2
    norm_num at h2
  · classical
    let r : NeuronIdx n → Bool := fun c ↦ if c = c₁ then r₁ else r₂
    obtain ⟨s, hs, hagree⟩ := f.exists_compatiblePattern_eq_on_criticalIndices x r
    have hbit₁ : s c₁.1 c₁.2 = r₁ := by simpa [r] using hagree c₁ hc₁
    have hbit₂ : s c₂.1 c₂.2 = r₂ := by simpa [r, Ne.symm hc] using hagree c₂ hc₂
    rw [← hbit₁, f.regionSeparatingAxis_eq_feasibleAxis hx hc₁ hs,
      ← hbit₂, f.regionSeparatingAxis_eq_feasibleAxis hx hc₂ hs] at hEq
    have h1 : inner ℝ (f.feasibleAxis x s c₁) (f.orientedNormalVec s c₁.1 c₁.2) = 1 := by
      rw [f.inner_feasibleAxis_orientedNormalVec hreg hs hc₁ hc₁]; simp
    have h2 : inner ℝ (f.feasibleAxis x s c₂) (f.orientedNormalVec s c₁.1 c₁.2) = 0 := by
      rw [f.inner_feasibleAxis_orientedNormalVec hreg hs hc₂ hc₁]; simp [Ne.symm hc]
    rw [hEq, h2] at h1; norm_num at h1

/-- At every regular vertex `x`, there are exactly `2 n₀` distinct region-separating axes. -/
theorem ncard_regionSeparatingAxes (f : ReLUNetwork n)
    {x : EuclideanSpace ℝ (Fin (n 0))} (hx : f.IsRegularVertex x) :
    (f.regionSeparatingAxes x).ncard = 2 * n 0 := by
  have hrange : f.regionSeparatingAxes x =
      Set.range (fun p : Bool × f.criticalIndices x ↦ f.regionSeparatingAxis x p.1 p.2.1) := by
    ext a
    simp only [mem_regionSeparatingAxes_iff, Set.mem_range, Prod.exists, Subtype.exists]
    exact ⟨fun ⟨r, c, hc, h⟩ ↦ ⟨r, c, hc, h.symm⟩, fun ⟨r, c, hc, h⟩ ↦ ⟨r, c, hc, h.symm⟩⟩
  rw [hrange, Set.ncard_range_of_injective (f.regionSeparatingAxis_injective hx),
    Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_bool, Fintype.card_coe,
    hx.card_criticalIndices]

end ReLUNetwork

/-! ### Two-Hidden-Layer Kink Example (`exampleAxesNet`) -/

/-- Architecture width tuple `(2, 2, 1)` for `exampleAxesNet`. -/
private abbrev exAxesWidths : Fin 3 → ℕ := ![2, 2, 1]

/-- Helper constructing a 2D Euclidean vector typed at `Fin (![2, 2, 1] 0)`. -/
private def exVec2 (a b : ℝ) : EuclideanSpace ℝ (Fin (exAxesWidths 0)) :=
  WithLp.toLp 2 (![a, b] : Fin 2 → ℝ)

/-- Inner product of two `exVec2` vectors. -/
private theorem inner_exVec2 (a₁ b₁ a₂ b₂ : ℝ) :
    inner ℝ (exVec2 a₁ b₁) (exVec2 a₂ b₂) = a₂ * a₁ + b₂ * b₁ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  change dotProduct (![a₂, b₂] : Fin 2 → ℝ) (![a₁, b₁] : Fin 2 → ℝ) = a₂ * a₁ + b₂ * b₁
  simp [dotProduct, Fin.sum_univ_two]

/-- Negation of `exVec2 a b`. -/
private theorem neg_exVec2 (a b : ℝ) : -exVec2 a b = exVec2 (-a) (-b) := by
  ext r; fin_cases r <;> rfl

/-- Critical neuron `(0, 1)` of `exampleAxesNet`. -/
private abbrev exIdx01 : NeuronIdx exAxesWidths := ⟨(0 : Fin 2), (1 : Fin 2)⟩

/-- Critical neuron `(1, 0)` of `exampleAxesNet`. -/
private abbrev exIdx10 : NeuronIdx exAxesWidths := ⟨(1 : Fin 2), (0 : Fin 1)⟩

/-- The two-hidden-layer ReLU network of architecture `(2, 2, 1, 1)` with `W₁ = I₂`, `b₁ = 0`,
`W₂ = [1, -1]`, `b₂ = [-1]`, `W₃ = [1]`, `b₃ = 0`, exhibiting a hyperplane kink at `(1, 0)`. -/
def exampleAxesNet : ReLUNetwork ![2, 2, 1] where
  weight
    | ⟨0, _⟩ => !![1, 0; 0, 1]
    | ⟨1, _⟩ => !![1, -1]
  bias
    | ⟨0, _⟩ => ![0, 0]
    | ⟨1, _⟩ => ![-1]
  outWeight := ![1]
  outBias := 0

/-- The kink point `x* = (1, 0) ∈ ℝ²` of `exampleAxesNet`. -/
def exampleAxesPoint : EuclideanSpace ℝ (Fin (![2, 2, 1] 0)) :=
  WithLp.toLp 2 ![1, 0]

/-- Explicit formulas for the objective ReLU arguments of `exampleAxesNet`. -/
theorem exampleAxesNet_reluArgs (x : EuclideanSpace ℝ (Fin 2)) :
    exampleAxesNet.reluArgs x 0 (0 : Fin 2) = x.ofLp 0 ∧
    exampleAxesNet.reluArgs x 0 (1 : Fin 2) = x.ofLp 1 ∧
    exampleAxesNet.reluArgs x 1 (0 : Fin 1) =
      max (x.ofLp 0) 0 - max (x.ofLp 1) 0 - 1 := by
  have hr0 : exampleAxesNet.reluArgs x 0 = !![(1 : ℝ), 0; 0, 1] *ᵥ x.ofLp + ![(0 : ℝ), 0] :=
    (exampleAxesNet.reluArgs_def x 0).trans
      (congrArg (fun v ↦ exampleAxesNet.weight 0 *ᵥ v + exampleAxesNet.bias 0)
        (exampleAxesNet.layerOut_zero x))
  have h00 : exampleAxesNet.reluArgs x 0 (0 : Fin 2) = x.ofLp 0 :=
    (congrFun hr0 (0 : Fin 2)).trans (by simp [dotProduct, Fin.sum_univ_two])
  have h01 : exampleAxesNet.reluArgs x 0 (1 : Fin 2) = x.ofLp 1 :=
    (congrFun hr0 (1 : Fin 2)).trans (by simp [dotProduct, Fin.sum_univ_two])
  have h10 : exampleAxesNet.reluArgs x 1 (0 : Fin 1) =
      max (x.ofLp 0) 0 - max (x.ofLp 1) 0 - 1 := by
    have hl0 : exampleAxesNet.layerOut x (1 : Fin 3) (0 : Fin 2) = max (x.ofLp 0) 0 := by
      simpa [h00] using exampleAxesNet.layerOut_succ_eq_max_reluArgs x 0 (0 : Fin 2)
    have hl1 : exampleAxesNet.layerOut x (1 : Fin 3) (1 : Fin 2) = max (x.ofLp 1) 0 := by
      simpa [h01] using exampleAxesNet.layerOut_succ_eq_max_reluArgs x 0 (1 : Fin 2)
    have hlayer : (exampleAxesNet.layerOut x (1 : Fin 3) : Fin 2 → ℝ) =
        ![max (x.ofLp 0) 0, max (x.ofLp 1) 0] := by
      funext j; fin_cases j <;> [exact hl0; exact hl1]
    have hr1 : exampleAxesNet.reluArgs x 1 =
        !![(1 : ℝ), -1] *ᵥ ![max (x.ofLp 0) 0, max (x.ofLp 1) 0] + ![(-1 : ℝ)] :=
      (exampleAxesNet.reluArgs_def x 1).trans
        (congrArg (fun v ↦ exampleAxesNet.weight 1 *ᵥ v + exampleAxesNet.bias 1) hlayer)
    exact (congrFun hr1 (0 : Fin 1)).trans (by simp; ring)
  exact ⟨h00, h01, h10⟩

/-- Explicit formulas for the subjective normal vectors of `exampleAxesNet` whenever neuron `(0, 0)`
is active. -/
private theorem exampleAxesNet_normalVec {s : ActivationPattern ![2, 2, 1]}
    (hs00 : s 0 (0 : Fin 2) = true) :
    exampleAxesNet.normalVec s exIdx01.1 exIdx01.2 = exVec2 0 1 ∧
    exampleAxesNet.normalVec s exIdx10.1 exIdx10.2 = exVec2 1 (-actVal (s 0 (1 : Fin 2))) := by
  have hcoord : ∀ (v : EuclideanSpace ℝ (Fin (exAxesWidths 0))),
      (v.ofLp (0 : Fin 2) = inner ℝ (exVec2 1 0) v) ∧
      (v.ofLp (1 : Fin 2) = inner ℝ (exVec2 0 1) v) := by
    intro v
    have hv : v = exVec2 (v.ofLp (0 : Fin 2)) (v.ofLp (1 : Fin 2)) := by
      ext r; fin_cases r <;> rfl
    refine ⟨?_, ?_⟩
    · conv_rhs => rw [hv, inner_exVec2]; simp
    · conv_rhs => rw [hv, inner_exVec2]; simp
  have hlin1 : ∀ w : EuclideanSpace ℝ (Fin (exAxesWidths 0)),
      exampleAxesNet.subjLinearOut s w (1 : Fin 3) =
        ![w.ofLp (0 : Fin 2), actVal (s 0 (1 : Fin 2)) * w.ofLp (1 : Fin 2)] := by
    intro w
    have hs1 := exampleAxesNet.subjLinearOut_succ s w (0 : Fin 2)
    have hs0 := exampleAxesNet.subjLinearOut_zero s w
    funext j
    have hj := (congrFun hs1 j).trans (actDiag_mulVec (s exIdx01.1) _ j)
    have hmv : exampleAxesNet.weight exIdx01.1 *ᵥ exampleAxesNet.subjLinearOut s w 0 =
        ![w.ofLp (0 : Fin 2), w.ofLp (1 : Fin 2)] := by
      rw [hs0]
      change !![(1 : ℝ), 0; 0, 1] *ᵥ w.ofLp = _
      funext k
      fin_cases k <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    change exampleAxesNet.subjLinearOut s w exIdx01.1.succ j = _
    rw [hj, show exampleAxesNet.subjLinearOut s w exIdx01.1.castSucc =
      exampleAxesNet.subjLinearOut s w 0 from rfl, hmv]
    fin_cases j
    · change actVal (s 0 (0 : Fin 2)) * w.ofLp (0 : Fin 2) = w.ofLp (0 : Fin 2)
      simp [hs00]
    · rfl
  refine ⟨?_, ?_⟩
  · ext r
    fin_cases r
    · change (exampleAxesNet.normalVec s exIdx01.1 exIdx01.2).ofLp (0 : Fin 2) = 0
      rw [(hcoord _).1, ← exampleAxesNet.multipleInnerVec_eq_inner_normalVec,
        exampleAxesNet.multipleInnerVec_def]
      have hs0 := exampleAxesNet.subjLinearOut_zero s (exVec2 1 0)
      change (!![(1 : ℝ), 0; 0, 1] *ᵥ exampleAxesNet.subjLinearOut s (exVec2 1 0) 0) (1 : Fin 2) = 0
      rw [hs0]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, exVec2]
    · change (exampleAxesNet.normalVec s exIdx01.1 exIdx01.2).ofLp (1 : Fin 2) = 1
      rw [(hcoord _).2, ← exampleAxesNet.multipleInnerVec_eq_inner_normalVec,
        exampleAxesNet.multipleInnerVec_def]
      have hs0 := exampleAxesNet.subjLinearOut_zero s (exVec2 0 1)
      change (!![(1 : ℝ), 0; 0, 1] *ᵥ exampleAxesNet.subjLinearOut s (exVec2 0 1) 0) (1 : Fin 2) = 1
      rw [hs0]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, exVec2]
  · ext r
    fin_cases r
    · change (exampleAxesNet.normalVec s exIdx10.1 exIdx10.2).ofLp (0 : Fin 2) = 1
      rw [(hcoord _).1, ← exampleAxesNet.multipleInnerVec_eq_inner_normalVec,
        exampleAxesNet.multipleInnerVec_def]
      change (!![(1 : ℝ), -1] *ᵥ exampleAxesNet.subjLinearOut s (exVec2 1 0) (1 : Fin 3))
        (0 : Fin 1) = 1
      rw [hlin1]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, exVec2]
    · change (exampleAxesNet.normalVec s exIdx10.1 exIdx10.2).ofLp (1 : Fin 2) =
        -actVal (s 0 (1 : Fin 2))
      rw [(hcoord _).2, ← exampleAxesNet.multipleInnerVec_eq_inner_normalVec,
        exampleAxesNet.multipleInnerVec_def]
      change (!![(1 : ℝ), -1] *ᵥ exampleAxesNet.subjLinearOut s (exVec2 0 1) (1 : Fin 3))
        (0 : Fin 1) = -actVal (s 0 (1 : Fin 2))
      rw [hlin1]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, exVec2]

/-- Every pattern compatible with `exampleAxesNet` at `(1, 0)` activates neuron `(0, 0)`. -/
private theorem exampleAxesNet_compat_bit00 {s : ActivationPattern ![2, 2, 1]}
    (hs : s ∈ exampleAxesNet.compatiblePatterns exampleAxesPoint) :
    s 0 (0 : Fin 2) = true := by
  have hcomp :=
    (exampleAxesNet.mem_compatiblePatterns_iff_cases exampleAxesPoint s).mp hs 0 (0 : Fin 2)
  have harg : exampleAxesNet.subjReluArgs s exampleAxesPoint 0 (0 : Fin 2) = 1 := by
    rw [← congrFun (congrFun (exampleAxesNet.reluArgs_eq_subjReluArgs_of_mem hs) 0) (0 : Fin 2),
      (exampleAxesNet_reluArgs exampleAxesPoint).1]; rfl
  cases hb : s 0 (0 : Fin 2) <;> [linarith [hcomp.2 hb]; rfl]

/-- Helper showing `exVec2 (1 + a) b ∈ Metric.ball exampleAxesPoint ε` when `a² + b² = (ε / 2)²`. -/
private theorem exVec2_mem_ball_point {a b ε : ℝ} (hsq : a ^ 2 + b ^ 2 = (ε / 2) ^ 2)
    (hε : 0 < ε) :
    exVec2 (1 + a) b ∈ Metric.ball exampleAxesPoint ε := by
  rw [Metric.mem_ball, dist_eq_norm, EuclideanSpace.norm_eq]
  have hsum : ∑ i : Fin (exAxesWidths 0), ‖(exVec2 (1 + a) b - exampleAxesPoint).ofLp i‖ ^ 2 =
      a ^ 2 + b ^ 2 := by
    change ∑ i : Fin 2, ‖(![1 + a, b] - ![1, 0] : Fin 2 → ℝ) i‖ ^ 2 = a ^ 2 + b ^ 2
    simp [Fin.sum_univ_two]
  rw [hsum, hsq, Real.sqrt_sq (by linarith : 0 ≤ ε / 2)]; linarith

/-- The objective critical indices of `exampleAxesNet` at `exampleAxesPoint = (1, 0)` are precisely
`(0, 1)` and `(1, 0)`. -/
theorem exampleAxesNet_criticalIndices :
    exampleAxesNet.criticalIndices exampleAxesPoint =
      {⟨(0 : Fin 2), (1 : Fin 2)⟩, ⟨(1 : Fin 2), (0 : Fin 1)⟩} := by
  ext ⟨l, j⟩
  rw [exampleAxesNet.mem_criticalIndices_iff_exists_ne]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  have hArgs0 := exampleAxesNet_reluArgs exampleAxesPoint
  have hz00 : exampleAxesNet.reluArgs exampleAxesPoint 0 (0 : Fin 2) = 1 := hArgs0.1
  have hz01 : exampleAxesNet.reluArgs exampleAxesPoint 0 (1 : Fin 2) = 0 := hArgs0.2.1
  have hz10 : exampleAxesNet.reluArgs exampleAxesPoint 1 (0 : Fin 1) = 0 := by
    simpa [exampleAxesPoint] using hArgs0.2.2
  fin_cases l <;> fin_cases j
  · constructor
    · intro hc
      have hc' : (⟨(0 : Fin 2), (0 : Fin 2)⟩ : NeuronIdx ![2, 2, 1]) ∈
          exampleAxesNet.criticalIndices exampleAxesPoint :=
        (exampleAxesNet.mem_criticalIndices_iff_exists_ne _ _).mpr hc
      have h0 := exampleAxesNet.reluArgs_eq_zero_of_mem_criticalIndices hc'
      change exampleAxesNet.reluArgs exampleAxesPoint 0 (0 : Fin 2) = 0 at h0; linarith
    · rintro (h | h) <;> cases h
  · refine ⟨fun _ ↦ Or.inl rfl, fun _ ε hε ↦ ?_⟩
    let y := exVec2 (1 + 0) (ε / 2)
    refine ⟨y, exVec2_mem_ball_point (by ring) hε, ?_⟩
    have hp1 := exampleAxesNet.hyperplanePattern_apply y exIdx01.1 exIdx01.2
    have hp2 := exampleAxesNet.hyperplanePattern_apply exampleAxesPoint exIdx01.1 exIdx01.2
    change exampleAxesNet.hyperplanePattern y exIdx01.1 exIdx01.2 ≠
      exampleAxesNet.hyperplanePattern exampleAxesPoint exIdx01.1 exIdx01.2
    rw [hp1, hp2, hz01, (exampleAxesNet_reluArgs y).2.1]
    change SignType.sign (ε / 2) ≠ SignType.sign (0 : ℝ)
    rw [sign_pos (half_pos hε), sign_zero]; decide
  · refine ⟨fun _ ↦ Or.inr rfl, fun _ ε hε ↦ ?_⟩
    let y := exVec2 (1 + ε / 2) 0
    refine ⟨y, exVec2_mem_ball_point (by ring) hε, ?_⟩
    have hp1 := exampleAxesNet.hyperplanePattern_apply y exIdx10.1 exIdx10.2
    have hp2 := exampleAxesNet.hyperplanePattern_apply exampleAxesPoint exIdx10.1 exIdx10.2
    change exampleAxesNet.hyperplanePattern y exIdx10.1 exIdx10.2 ≠
      exampleAxesNet.hyperplanePattern exampleAxesPoint exIdx10.1 exIdx10.2
    rw [hp1, hp2, hz10, (exampleAxesNet_reluArgs y).2.2]
    change SignType.sign (max (1 + ε / 2) 0 - max 0 0 - 1) ≠ SignType.sign (0 : ℝ)
    rw [max_eq_left (by linarith : (0 : ℝ) ≤ 1 + ε / 2), max_self]
    rw [sign_pos (by linarith : (0 : ℝ) < 1 + ε / 2 - 0 - 1), sign_zero]; decide

/-- For every pattern `s` compatible with `exampleAxesNet` at `(1, 0)`, the subjective critical
indices equal `{(0, 1), (1, 0)}`. -/
private theorem exampleAxesNet_subjCriticalIndices {s : ActivationPattern ![2, 2, 1]}
    (hs : s ∈ exampleAxesNet.compatiblePatterns exampleAxesPoint) :
    exampleAxesNet.subjCriticalIndices s exampleAxesPoint = {exIdx01, exIdx10} := by
  obtain ⟨hn01, hn10⟩ := exampleAxesNet_normalVec (exampleAxesNet_compat_bit00 hs)
  have hEqA := exampleAxesNet.reluArgs_eq_subjReluArgs_of_mem hs
  have hArgs0 := exampleAxesNet_reluArgs exampleAxesPoint
  ext ⟨l, j⟩
  rw [exampleAxesNet.mem_subjCriticalIndices_iff_eq_zero_and_ne_zero]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  fin_cases l <;> fin_cases j
  · constructor
    · rintro ⟨h0, _⟩
      change exampleAxesNet.subjReluArgs s exampleAxesPoint 0 (0 : Fin 2) = 0 at h0
      have h1 : exampleAxesNet.subjReluArgs s exampleAxesPoint 0 (0 : Fin 2) = 1 := by
        rw [← congrFun (congrFun hEqA 0) (0 : Fin 2)]; exact hArgs0.1
      linarith
    · rintro (h | h) <;> cases h
  · refine ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ⟨?_, ?_⟩⟩
    · change exampleAxesNet.subjReluArgs s exampleAxesPoint 0 (1 : Fin 2) = 0
      rw [← congrFun (congrFun hEqA 0) (1 : Fin 2)]; exact hArgs0.2.1
    · change exampleAxesNet.normalVec s exIdx01.1 exIdx01.2 ≠ 0
      rw [hn01]; intro h0
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin (exAxesWidths 0)) ↦ v.ofLp (1 : Fin 2)) h0
      change (1 : ℝ) = 0 at h1; norm_num at h1
  · refine ⟨fun _ ↦ Or.inr rfl, fun _ ↦ ⟨?_, ?_⟩⟩
    · change exampleAxesNet.subjReluArgs s exampleAxesPoint 1 (0 : Fin 1) = 0
      rw [← congrFun (congrFun hEqA 1) (0 : Fin 1)]; simpa [exampleAxesPoint] using hArgs0.2.2
    · change exampleAxesNet.normalVec s exIdx10.1 exIdx10.2 ≠ 0
      rw [hn10]; intro h0
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin (exAxesWidths 0)) ↦ v.ofLp (0 : Fin 2)) h0
      change (1 : ℝ) = 0 at h1; norm_num at h1

/-- The kink point `exampleAxesPoint = (1, 0)` is a regular vertex of `exampleAxesNet`. -/
theorem exampleAxesNet_isRegularVertex :
    exampleAxesNet.IsRegularVertex exampleAxesPoint := by
  have hreg : exampleAxesNet.IsRegularPoint exampleAxesPoint := by
    rw [exampleAxesNet.isRegularPoint_def]; intro s hs
    obtain ⟨hn01, hn10⟩ := exampleAxesNet_normalVec (exampleAxesNet_compat_bit00 hs)
    have hsub := exampleAxesNet_subjCriticalIndices hs
    rw [Fintype.linearIndependent_iff]; intro g hg i
    let c01 : exampleAxesNet.subjCriticalIndices s exampleAxesPoint := ⟨exIdx01, by rw [hsub]; simp⟩
    let c10 : exampleAxesNet.subjCriticalIndices s exampleAxesPoint := ⟨exIdx10, by rw [hsub]; simp⟩
    have hc_ne : c01 ≠ c10 := fun h ↦ by cases congrArg Subtype.val h
    have huniv : (Finset.univ : Finset (exampleAxesNet.subjCriticalIndices s exampleAxesPoint)) =
        {c01, c10} := by
      ext ⟨c, hc⟩; have hc' := hc; rw [hsub, Finset.mem_insert, Finset.mem_singleton] at hc'
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      rcases hc' with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl]
    rw [huniv, Finset.sum_pair hc_ne] at hg
    have hv01 : exampleAxesNet.normalVec s c01.1.1 c01.1.2 = exVec2 0 1 := hn01
    have hv10 : exampleAxesNet.normalVec s c10.1.1 c10.1.2 = exVec2 1 (-actVal (s 0 (1 : Fin 2))) :=
      hn10
    rw [hv01, hv10] at hg
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin (exAxesWidths 0)) ↦ v.ofLp (0 : Fin 2)) hg
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin (exAxesWidths 0)) ↦ v.ofLp (1 : Fin 2)) hg
    change g c01 * 0 + g c10 * 1 = 0 at h0
    change g c01 * 1 + g c10 * (-actVal (s 0 (1 : Fin 2))) = 0 at h1
    have hg10 : g c10 = 0 := by linarith
    have hg01 : g c01 = 0 := by rw [hg10] at h1; linarith
    have hi : i ∈ ({c01, c10} : Finset _) := by rw [← huniv]; exact Finset.mem_univ i
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> assumption
  have hvtx : exampleAxesNet.IsVertex exampleAxesPoint := by
    rw [exampleAxesNet.isVertex_iff_criticalKernel_eq_bot, Submodule.eq_bot_iff]
    let s := exampleAxesNet.activationPattern exampleAxesPoint
    have hs := exampleAxesNet.activationPattern_mem_compatiblePatterns exampleAxesPoint
    obtain ⟨hn01, hn10⟩ := exampleAxesNet_normalVec (exampleAxesNet_compat_bit00 hs)
    intro v hv
    rw [exampleAxesNet.criticalKernel_eq_subjCriticalKernel hs,
      exampleAxesNet.mem_subjCriticalKernel_iff_forall_inner_eq_zero,
      exampleAxesNet_subjCriticalIndices hs] at hv
    have h01 := hv exIdx01 (by simp)
    have h10 := hv exIdx10 (by simp)
    have hv_eq : v = exVec2 (v.ofLp (0 : Fin 2)) (v.ofLp (1 : Fin 2)) := by
      ext r; fin_cases r <;> rfl
    rw [hn01, hv_eq, inner_exVec2] at h01
    rw [hn10, hv_eq, inner_exVec2] at h10
    have hv1 : v.ofLp (1 : Fin 2) = 0 := by linarith
    have hv0 : v.ofLp (0 : Fin 2) = 0 := by rw [hv1] at h10; linarith
    ext r; fin_cases r <;> [exact hv0; exact hv1]
  exact (exampleAxesNet.isRegularVertex_def exampleAxesPoint).mpr ⟨hvtx, hreg⟩

/-- Helper constructing a compatible activation pattern for `exampleAxesNet` at `(1, 0)` with
prescribed bits `b01` at `(0, 1)` and `b10` at `(1, 0)`. -/
private def exampleAxesPattern (b01 b10 : Bool) : ActivationPattern ![2, 2, 1]
  | ⟨0, _⟩ => ![true, b01]
  | ⟨1, _⟩ => ![b10]

/-- `exampleAxesPattern b01 b10` is compatible with `exampleAxesNet` at `(1, 0)` for all bits. -/
private theorem exampleAxesPattern_mem_compatiblePatterns (b01 b10 : Bool) :
    exampleAxesPattern b01 b10 ∈ exampleAxesNet.compatiblePatterns exampleAxesPoint := by
  rw [ReLUNetwork.mem_compatiblePatterns_iff, isCompatible_iff]
  have hArgs := exampleAxesNet_reluArgs exampleAxesPoint
  intro l j; rw [ReLUNetwork.hyperplanePattern_apply]
  fin_cases l <;> fin_cases j
  · have h1 : exampleAxesNet.reluArgs exampleAxesPoint 0 (0 : Fin 2) = 1 := hArgs.1
    change 0 ≤ ((SignType.sign (exampleAxesNet.reluArgs exampleAxesPoint 0 (0 : Fin 2)) : ℤ) : ℝ) *
      (actVal (exampleAxesPattern b01 b10 0 (0 : Fin 2)) - 1 / 2)
    rw [h1, sign_pos zero_lt_one]; norm_num [exampleAxesPattern]
  · have h0 : exampleAxesNet.reluArgs exampleAxesPoint 0 (1 : Fin 2) = 0 := hArgs.2.1
    change 0 ≤ ((SignType.sign (exampleAxesNet.reluArgs exampleAxesPoint 0 (1 : Fin 2)) : ℤ) : ℝ) *
      (actVal (exampleAxesPattern b01 b10 0 (1 : Fin 2)) - 1 / 2)
    rw [h0, sign_zero]; simp
  · have h0 : exampleAxesNet.reluArgs exampleAxesPoint 1 (0 : Fin 1) = 0 := by
      simpa [exampleAxesPoint] using hArgs.2.2
    change 0 ≤ ((SignType.sign (exampleAxesNet.reluArgs exampleAxesPoint 1 (0 : Fin 1)) : ℤ) : ℝ) *
      (actVal (exampleAxesPattern b01 b10 1 (0 : Fin 1)) - 1 / 2)
    rw [h0, sign_zero]; simp

/-- Unified helper proving `regionSeparatingAxis` at `(1, 0)` equals `exVec2 a₁ a₂` whenever `s`
matches `r` at `c` and `exVec2 a₁ a₂` satisfies the two Kronecker-delta inner products. -/
private theorem exampleAxesNet_regionSeparatingAxis_eq {r : Bool} {c : NeuronIdx exAxesWidths}
    (hc : c ∈ exampleAxesNet.criticalIndices exampleAxesPoint)
    {b01 b10 : Bool} (hbit : exampleAxesPattern b01 b10 c.1 c.2 = r) {a₁ a₂ : ℝ}
    (h01 : inner ℝ (exVec2 a₁ a₂)
      (exampleAxesNet.orientedNormalVec (exampleAxesPattern b01 b10) exIdx01.1 exIdx01.2) =
      if c = exIdx01 then 1 else 0)
    (h10 : inner ℝ (exVec2 a₁ a₂)
      (exampleAxesNet.orientedNormalVec (exampleAxesPattern b01 b10) exIdx10.1 exIdx10.2) =
      if c = exIdx10 then 1 else 0) :
    exampleAxesNet.regionSeparatingAxis exampleAxesPoint r c = exVec2 a₁ a₂ := by
  let s := exampleAxesPattern b01 b10
  have hs := exampleAxesPattern_mem_compatiblePatterns b01 b10
  have hreg_eq : exampleAxesNet.regionSeparatingAxis exampleAxesPoint r c =
      exampleAxesNet.feasibleAxis exampleAxesPoint s c := by
    rw [← hbit]
    exact exampleAxesNet.regionSeparatingAxis_eq_feasibleAxis exampleAxesNet_isRegularVertex hc hs
  rw [hreg_eq]
  refine (exampleAxesNet.feasibleAxis_unique_of_isRegularVertex
    exampleAxesNet_isRegularVertex hs hc ?_).symm
  intro c' hc'
  rw [exampleAxesNet_criticalIndices, Finset.mem_insert, Finset.mem_singleton] at hc'
  rcases hc' with rfl | rfl
  · exact h01
  · exact h10

/-- Region-separating axis `a_{x*, false, (0, 1)} = (0, -1)` for `exampleAxesNet`. -/
theorem exampleAxesNet_regionSeparatingAxis_false_01 :
    exampleAxesNet.regionSeparatingAxis exampleAxesPoint false ⟨(0 : Fin 2), (1 : Fin 2)⟩ =
      WithLp.toLp 2 ![0, -1] := by
  obtain ⟨hn01, hn10⟩ := exampleAxesNet_normalVec (s := exampleAxesPattern false true) rfl
  refine exampleAxesNet_regionSeparatingAxis_eq (c := exIdx01) (b01 := false) (b10 := true)
    (by rw [exampleAxesNet_criticalIndices]; simp) rfl ?_ ?_
  · rw [exampleAxesNet.orientedNormalVec_of_false (by rfl), hn01, neg_exVec2, inner_exVec2]; simp
  · rw [exampleAxesNet.orientedNormalVec_of_true (by rfl), hn10, inner_exVec2]
    simp [exampleAxesPattern, show exIdx01 ≠ exIdx10 by decide]

/-- Region-separating axis `a_{x*, true, (0, 1)} = (1, 1)` for `exampleAxesNet`. -/
theorem exampleAxesNet_regionSeparatingAxis_true_01 :
    exampleAxesNet.regionSeparatingAxis exampleAxesPoint true ⟨(0 : Fin 2), (1 : Fin 2)⟩ =
      WithLp.toLp 2 ![1, 1] := by
  obtain ⟨hn01, hn10⟩ := exampleAxesNet_normalVec (s := exampleAxesPattern true true) rfl
  refine exampleAxesNet_regionSeparatingAxis_eq (c := exIdx01) (b01 := true) (b10 := true)
    (by rw [exampleAxesNet_criticalIndices]; simp) rfl ?_ ?_
  · rw [exampleAxesNet.orientedNormalVec_of_true (by rfl), hn01, inner_exVec2]; simp
  · rw [exampleAxesNet.orientedNormalVec_of_true (by rfl), hn10, inner_exVec2]
    simp [exampleAxesPattern, show exIdx01 ≠ exIdx10 by decide]

/-- Region-separating axis `a_{x*, false, (1, 0)} = (-1, 0)` for `exampleAxesNet`. -/
theorem exampleAxesNet_regionSeparatingAxis_false_10 :
    exampleAxesNet.regionSeparatingAxis exampleAxesPoint false ⟨(1 : Fin 2), (0 : Fin 1)⟩ =
      WithLp.toLp 2 ![-1, 0] := by
  obtain ⟨hn01, hn10⟩ := exampleAxesNet_normalVec (s := exampleAxesPattern false false) rfl
  refine exampleAxesNet_regionSeparatingAxis_eq (c := exIdx10) (b01 := false) (b10 := false)
    (by rw [exampleAxesNet_criticalIndices]; simp) rfl ?_ ?_
  · rw [exampleAxesNet.orientedNormalVec_of_false (by rfl), hn01, neg_exVec2, inner_exVec2]
    simp [show exIdx10 ≠ exIdx01 by decide]
  · rw [exampleAxesNet.orientedNormalVec_of_false (by rfl), hn10, neg_exVec2, inner_exVec2]
    simp [exampleAxesPattern]

/-- Region-separating axis `a_{x*, true, (1, 0)} = (1, 0)` for `exampleAxesNet`. -/
theorem exampleAxesNet_regionSeparatingAxis_true_10 :
    exampleAxesNet.regionSeparatingAxis exampleAxesPoint true ⟨(1 : Fin 2), (0 : Fin 1)⟩ =
      WithLp.toLp 2 ![1, 0] := by
  obtain ⟨hn01, hn10⟩ := exampleAxesNet_normalVec (s := exampleAxesPattern false true) rfl
  refine exampleAxesNet_regionSeparatingAxis_eq (c := exIdx10) (b01 := false) (b10 := true)
    (by rw [exampleAxesNet_criticalIndices]; simp) rfl ?_ ?_
  · rw [exampleAxesNet.orientedNormalVec_of_false (by rfl), hn01, neg_exVec2, inner_exVec2]
    simp [show exIdx10 ≠ exIdx01 by decide]
  · rw [exampleAxesNet.orientedNormalVec_of_true (by rfl), hn10, inner_exVec2]
    simp [exampleAxesPattern]

end Papers.arxiv_2011_14895
