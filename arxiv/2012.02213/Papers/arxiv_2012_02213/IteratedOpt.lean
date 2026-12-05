module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Pedro Felzenszwalb, Caroline Klivans, and
Alice Paul, "Iterated Linear Optimization", arXiv:2012.02213 (v1),
https://arxiv.org/abs/2012.02213v1. Original paper copyright (c) 2020 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Optimization.Conic.Elliptope.NormalCone

import Mathlib.Topology.Separation.Connected

/-!
# Iterated Linear Optimization Sequences, Convergence, and Fixed-Point Classification

This module formalizes the general convergence theory and fixed-point geometry of iterated linear
support maximization over compact sets in an arbitrary real inner product space `E` (generalizing
`\mathbb{R}^n` without requiring finite-dimensionality):

1. **Iterated sequences and fixed points (`Papers.arxiv_2012_02213`)**:
   `Papers.arxiv_2012_02213.IsLinOptIterSeq` (`x 0 ∈ Δ` and `x (i + 1) ∈ linOptSet Δ (x i)`),
   existence of iterated sequences on compact domains, `Papers.arxiv_2012_02213.IsLinOptFixedPt`,
   normal-cone duality with `VariationalAnalysis.convexNormalCone`, characterization of `0` as a
   fixed point, and constant fixed-point trajectories.
2. **Quadratic norm-maximization linearization**:
   `Papers.arxiv_2012_02213.quadNormObj` and its first-order affine lower bound
   `Papers.arxiv_2012_02213.quadNormLinApprox`, proving global lower-bounding and exact ascent
   equivalence.
3. **Convergence theory**:
   stepwise inner-product monotonicity (`inner_self_le_inner_succ`,
   `inner_succ_le_inner_succ_self`), norm-squared monotonicity, step-size decay
   `‖x (i + 1) - x i‖ → 0`, nonemptiness, compactness, and connectedness of
   `{p | MapClusterPt p Filter.atTop x}` (via the Asic–Adamovic distance-splitting argument),
   fixed-point membership of every cluster point,
   `Papers.arxiv_2012_02213.iterated_linOpt_converges`, and
   convergence to a single fixed point when the set of fixed points is finite.
4. **Fixed-point boundary geometry and stability classification**:
   boundary membership for nonzero fixed points, smooth one-dimensional normal-cone ray
   characterization, attractive fixed points (`Papers.arxiv_2012_02213.IsAttractiveLinOptFixedPt`)
   with one-step ball stabilization, repelling fixed points
   (`Papers.arxiv_2012_02213.IsRepellingLinOptFixedPt`),
   the radial-ray obstruction on convex domains containing `0`, and the repaired off-ray repelling
   predicate (`Papers.arxiv_2012_02213.IsRayRepellingLinOptFixedPt`).
5. **Concrete benchmark witnesses**:
   non-vacuity and separation witnesses on `Set.Icc (-1 : ℝ) 2` and a planar parabolic cap in
   `EuclideanSpace ℝ (Fin 2)`, demonstrating `Papers.arxiv_2012_02213.IsAttractiveLinOptFixedPt`,
   `Papers.arxiv_2012_02213.IsRepellingLinOptFixedPt`, and a nonzero boundary fixed point
   satisfying `Papers.arxiv_2012_02213.IsRayRepellingLinOptFixedPt` while failing
   `Papers.arxiv_2012_02213.IsRepellingLinOptFixedPt`.

## Main declarations

* `Papers.arxiv_2012_02213.IsLinOptIterSeq`,
  `Papers.arxiv_2012_02213.exists_isLinOptIterSeq_of_isCompact`.
* `Papers.arxiv_2012_02213.IsLinOptFixedPt`,
  `Papers.arxiv_2012_02213.isLinOptFixedPt_iff_mem_convexNormalCone`.
* `Papers.arxiv_2012_02213.quadNormObj`, `Papers.arxiv_2012_02213.quadNormLinApprox`,
  `Papers.arxiv_2012_02213.quadNormLinApprox_le_quadNormObj`,
  `Papers.arxiv_2012_02213.mem_linOptSet_iff_forall_quadNormLinApprox_le`.
* `Papers.arxiv_2012_02213.inner_self_le_inner_succ`,
  `Papers.arxiv_2012_02213.inner_succ_le_inner_succ_self`,
  `Papers.arxiv_2012_02213.norm_sq_mono_of_isLinOptIterSeq`,
  `Papers.arxiv_2012_02213.norm_mono_of_isLinOptIterSeq`,
  `Papers.arxiv_2012_02213.norm_sub_succ_sq_le`,
  `Papers.arxiv_2012_02213.exists_tendsto_norm_sq_of_isLinOptIterSeq`,
  `Papers.arxiv_2012_02213.tendsto_norm_sub_succ_of_isLinOptIterSeq`,
  `Papers.arxiv_2012_02213.nonempty_clusterPts_of_isLinOptIterSeq`,
  `Papers.arxiv_2012_02213.isCompact_clusterPts_of_isLinOptIterSeq`,
  `Papers.arxiv_2012_02213.isConnected_clusterPts_of_isLinOptIterSeq`,
  `Papers.arxiv_2012_02213.isLinOptFixedPt_of_mapClusterPt`,
  `Papers.arxiv_2012_02213.iterated_linOpt_converges`,
  `Papers.arxiv_2012_02213.exists_tendsto_isLinOptFixedPt_of_finite`.
* `Papers.arxiv_2012_02213.notMem_interior_of_isLinOptFixedPt_of_ne_zero`,
  `Papers.arxiv_2012_02213.mem_frontier_of_isLinOptFixedPt_of_ne_zero`,
  `Papers.arxiv_2012_02213.isLinOptFixedPt_iff_exists_nonneg_smul_of_convexNormalCone_eq`,
  `Papers.arxiv_2012_02213.IsAttractiveLinOptFixedPt`,
  `Papers.arxiv_2012_02213.eq_of_isLinOptIterSeq_of_ball_linOptSet_eq_singleton`,
  `Papers.arxiv_2012_02213.isAttractiveLinOptFixedPt_of_ball_linOptSet_eq_singleton`,
  `Papers.arxiv_2012_02213.IsRepellingLinOptFixedPt`,
  `Papers.arxiv_2012_02213.not_isRepellingLinOptFixedPt_of_zero_mem_of_linOptSet_eq_singleton`,
  `Papers.arxiv_2012_02213.IsRayRepellingLinOptFixedPt`,
  `Papers.arxiv_2012_02213.isAttractiveLinOptFixedPt_Icc_two`,
  `Papers.arxiv_2012_02213.isRepellingLinOptFixedPt_Icc_zero`,
  `Papers.arxiv_2012_02213.parabolicCap`, `Papers.arxiv_2012_02213.parabolicApex`,
  `Papers.arxiv_2012_02213.not_isRepellingLinOptFixedPt_parabolicCap_apex`,
  `Papers.arxiv_2012_02213.isRayRepellingLinOptFixedPt_parabolicCap_apex`.

## Source correspondence

Corresponds to `iteration.tex` (`arXiv:2012.02213v1`), Sections 2–3:
* Section 2 (lines 108–130): `Papers.arxiv_2012_02213.IsLinOptIterSeq`,
  `Papers.arxiv_2012_02213.isLinOptIterSeq_def`,
  `Papers.arxiv_2012_02213.isLinOptIterSeq_iff`, `Papers.arxiv_2012_02213.IsLinOptIterSeq.mem`,
  `Papers.arxiv_2012_02213.IsLinOptIterSeq.succ_mem_linOptSet`,
  `Papers.arxiv_2012_02213.IsLinOptIterSeq.shift`,
  `Papers.arxiv_2012_02213.exists_isLinOptIterSeq_of_isCompact`,
  `Papers.arxiv_2012_02213.quadNormObj`, `Papers.arxiv_2012_02213.quadNormObj_def`,
  `Papers.arxiv_2012_02213.quadNormObj_zero`, `Papers.arxiv_2012_02213.quadNormObj_neg`,
  `Papers.arxiv_2012_02213.quadNormLinApprox`, `Papers.arxiv_2012_02213.quadNormLinApprox_def`,
  `Papers.arxiv_2012_02213.quadNormLinApprox_self`,
  `Papers.arxiv_2012_02213.quadNormLinApprox_zero_left`,
  `Papers.arxiv_2012_02213.quadNormLinApprox_le_quadNormObj`,
  `Papers.arxiv_2012_02213.mem_linOptSet_iff_forall_quadNormLinApprox_le`,
  `Papers.arxiv_2012_02213.IsLinOptIterSeq.quadNormObj_le_quadNormLinApprox_succ`,
  `Papers.arxiv_2012_02213.quadNormObj_mono_of_isLinOptIterSeq`.
*  (lines 144–204, including  and ):
  `Papers.arxiv_2012_02213.inner_self_le_inner_succ`,
  `Papers.arxiv_2012_02213.inner_self_le_inner_succ_left`,
  `Papers.arxiv_2012_02213.inner_succ_le_inner_succ_self`,
  `Papers.arxiv_2012_02213.norm_sq_mono_of_isLinOptIterSeq`,
  `Papers.arxiv_2012_02213.norm_mono_of_isLinOptIterSeq`,
  `Papers.arxiv_2012_02213.norm_sub_succ_sq_le`,
  `Papers.arxiv_2012_02213.exists_tendsto_norm_sq_of_isLinOptIterSeq`,
  `Papers.arxiv_2012_02213.tendsto_norm_sub_succ_of_isLinOptIterSeq`,
  `Papers.arxiv_2012_02213.nonempty_clusterPts_of_isLinOptIterSeq`,
  `Papers.arxiv_2012_02213.isCompact_clusterPts_of_isLinOptIterSeq`,
  `Papers.arxiv_2012_02213.isConnected_clusterPts_of_isLinOptIterSeq`,
  `Papers.arxiv_2012_02213.isLinOptFixedPt_of_mapClusterPt`,
  `Papers.arxiv_2012_02213.iterated_linOpt_converges`,
  `Papers.arxiv_2012_02213.exists_tendsto_isLinOptFixedPt_of_finite`.
* Section 3 (lines 209–384, including ):
  `Papers.arxiv_2012_02213.IsLinOptFixedPt`,
  `Papers.arxiv_2012_02213.isLinOptFixedPt_def`, `Papers.arxiv_2012_02213.isLinOptFixedPt_iff`,
  `Papers.arxiv_2012_02213.IsLinOptFixedPt.mem`,
  `Papers.arxiv_2012_02213.isLinOptFixedPt_iff_mem_convexNormalCone`,
  `Papers.arxiv_2012_02213.isLinOptFixedPt_zero_iff`,
  `Papers.arxiv_2012_02213.isLinOptIterSeq_const`,
  `Papers.arxiv_2012_02213.notMem_interior_of_isLinOptFixedPt_of_ne_zero`,
  `Papers.arxiv_2012_02213.mem_frontier_of_isLinOptFixedPt_of_ne_zero`,
  `Papers.arxiv_2012_02213.isLinOptFixedPt_iff_exists_nonneg_smul_of_convexNormalCone_eq`,
  `Papers.arxiv_2012_02213.IsAttractiveLinOptFixedPt`,
  `Papers.arxiv_2012_02213.isAttractiveLinOptFixedPt_def`,
  `Papers.arxiv_2012_02213.isAttractiveLinOptFixedPt_iff`,
  `Papers.arxiv_2012_02213.IsAttractiveLinOptFixedPt.isLinOptFixedPt`,
  `Papers.arxiv_2012_02213.eq_of_isLinOptIterSeq_of_ball_linOptSet_eq_singleton`,
  `Papers.arxiv_2012_02213.isAttractiveLinOptFixedPt_of_ball_linOptSet_eq_singleton`,
  `Papers.arxiv_2012_02213.IsRepellingLinOptFixedPt`,
  `Papers.arxiv_2012_02213.isRepellingLinOptFixedPt_def`,
  `Papers.arxiv_2012_02213.isRepellingLinOptFixedPt_iff`,
  `Papers.arxiv_2012_02213.IsRepellingLinOptFixedPt.isLinOptFixedPt`,
  `Papers.arxiv_2012_02213.not_isRepellingLinOptFixedPt_of_zero_mem_of_linOptSet_eq_singleton`,
  `Papers.arxiv_2012_02213.IsRayRepellingLinOptFixedPt`,
  `Papers.arxiv_2012_02213.isRayRepellingLinOptFixedPt_def`,
  `Papers.arxiv_2012_02213.isRayRepellingLinOptFixedPt_iff`,
  `Papers.arxiv_2012_02213.IsRayRepellingLinOptFixedPt.isLinOptFixedPt`,
  `Papers.arxiv_2012_02213.IsRepellingLinOptFixedPt.isRayRepellingLinOptFixedPt`.
* Concrete witnesses for Section 3 stability classification:
  `Papers.arxiv_2012_02213.linOptSet_Icc_eq_singleton_two`,
  `Papers.arxiv_2012_02213.isAttractiveLinOptFixedPt_Icc_two`,
  `Papers.arxiv_2012_02213.isRepellingLinOptFixedPt_Icc_zero`,
  `Papers.arxiv_2012_02213.parabolicCap`, `Papers.arxiv_2012_02213.parabolicCap_def`,
  `Papers.arxiv_2012_02213.mem_parabolicCap_iff`, `Papers.arxiv_2012_02213.parabolicApex`,
  `Papers.arxiv_2012_02213.parabolicApex_def`, `Papers.arxiv_2012_02213.parabolicApex_ofLp`,
  `Papers.arxiv_2012_02213.not_isRepellingLinOptFixedPt_parabolicCap_apex`,
  `Papers.arxiv_2012_02213.isRayRepellingLinOptFixedPt_parabolicCap_apex`.

## Formalization Notes

* Statement discrepancy on the literal repelling fixed-point condition in Subsection
   (`iteration.tex`, lines 359–364,
  `arXiv:2012.02213v1`): under the standing assumptions that `Δ` is convex and `0 ∈ Δ`, any
  nonzero fixed point `x ≠ 0` with `linOptSet Δ x = {x}` cannot satisfy the literal condition
  `Papers.arxiv_2012_02213.IsRepellingLinOptFixedPt Δ x`
  (`not_isRepellingLinOptFixedPt_of_zero_mem_of_linOptSet_eq_singleton`),
  because radial points `(1 - δ) • x ∈ Δ` (`0 < δ < 1`) are arbitrarily close to `x`, distinct
  from `x`, and satisfy `linOptSet Δ ((1 - δ) • x) = linOptSet Δ x = {x}`. Excluding initial
  points on the positive ray `{t • x | 0 < t}` yields the repaired off-ray repelling predicate
  `Papers.arxiv_2012_02213.IsRayRepellingLinOptFixedPt`.
-/

@[expose] public section

open Filter Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2012_02213

open Optimization

/-! ### 1. Iterated linear optimization sequences and fixed points -/

section IteratedSeqAndFixedPt

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- An iterated linear optimization sequence over `Δ : Set E`: `x 0 ∈ Δ` and each step
`x (i + 1)` maximizes `z ↦ ⟪x i, z⟫_ℝ` over `Δ` (`x (i + 1) ∈ linOptSet Δ (x i)`). -/
def IsLinOptIterSeq (Δ : Set E) (x : ℕ → E) : Prop :=
  x 0 ∈ Δ ∧ ∀ i, x (i + 1) ∈ linOptSet Δ (x i)

/-- Definitional unfolding of `Papers.arxiv_2012_02213.IsLinOptIterSeq`. -/
theorem isLinOptIterSeq_def (Δ : Set E) (x : ℕ → E) :
    IsLinOptIterSeq Δ x ↔ x 0 ∈ Δ ∧ ∀ i, x (i + 1) ∈ linOptSet Δ (x i) :=
  Iff.rfl

/-- Logical characterization of `Papers.arxiv_2012_02213.IsLinOptIterSeq`. -/
@[simp, grind =]
theorem isLinOptIterSeq_iff {Δ : Set E} {x : ℕ → E} :
    IsLinOptIterSeq Δ x ↔ x 0 ∈ Δ ∧ ∀ i, x (i + 1) ∈ linOptSet Δ (x i) :=
  Iff.rfl

/-- Every term of an iterated linear optimization sequence over `Δ` belongs to `Δ`. -/
theorem IsLinOptIterSeq.mem {Δ : Set E} {x : ℕ → E} (hx : IsLinOptIterSeq Δ x) (i : ℕ) :
    x i ∈ Δ := by
  cases i with
  | zero => exact hx.1
  | succ j => exact linOptSet_subset (hx.2 j)

/-- Each step `x (i + 1)` of an iterated linear optimization sequence over `Δ` belongs to
`linOptSet Δ (x i)`. -/
theorem IsLinOptIterSeq.succ_mem_linOptSet {Δ : Set E} {x : ℕ → E}
    (hx : IsLinOptIterSeq Δ x) (i : ℕ) :
    x (i + 1) ∈ linOptSet Δ (x i) :=
  hx.2 i

/-- Every tail shift `i ↦ x (i + k)` of an iterated linear optimization sequence over `Δ` is again
an iterated linear optimization sequence over `Δ`. -/
theorem IsLinOptIterSeq.shift {Δ : Set E} {x : ℕ → E} (hx : IsLinOptIterSeq Δ x) (k : ℕ) :
    IsLinOptIterSeq Δ (fun i ↦ x (i + k)) :=
  ⟨by simpa only [Nat.zero_add] using hx.mem k,
    fun i ↦ by simpa only [Nat.add_assoc, Nat.add_comm 1 k] using hx.2 (i + k)⟩

/-- Over a compact domain `Δ`, every starting point `x₀ ∈ Δ` generates at least one iterated
linear optimization sequence. -/
theorem exists_isLinOptIterSeq_of_isCompact {Δ : Set E} (hΔ : IsCompact Δ) {x₀ : E}
    (hx₀ : x₀ ∈ Δ) :
    ∃ x : ℕ → E, x 0 = x₀ ∧ IsLinOptIterSeq Δ x := by
  let step : E → E := fun y ↦ (nonempty_linOptSet_of_isCompact hΔ ⟨x₀, hx₀⟩ y).choose
  refine ⟨fun i ↦ step^[i] x₀, rfl, hx₀, fun i ↦ ?_⟩
  dsimp only
  rw [Function.iterate_succ_apply']
  exact (nonempty_linOptSet_of_isCompact hΔ ⟨x₀, hx₀⟩ (step^[i] x₀)).choose_spec

/-- A fixed point of iterated linear optimization over `Δ`: a point `x : E` satisfying
`x ∈ linOptSet Δ x`. -/
def IsLinOptFixedPt (Δ : Set E) (x : E) : Prop :=
  x ∈ linOptSet Δ x

/-- Definitional unfolding of `Papers.arxiv_2012_02213.IsLinOptFixedPt`. -/
theorem isLinOptFixedPt_def (Δ : Set E) (x : E) :
    IsLinOptFixedPt Δ x ↔ x ∈ linOptSet Δ x :=
  Iff.rfl

/-- Logical characterization of `Papers.arxiv_2012_02213.IsLinOptFixedPt`. -/
@[simp, grind =]
theorem isLinOptFixedPt_iff {Δ : Set E} {x : E} :
    IsLinOptFixedPt Δ x ↔ x ∈ linOptSet Δ x :=
  Iff.rfl

/-- Every fixed point of iterated linear optimization over `Δ` belongs to `Δ`. -/
theorem IsLinOptFixedPt.mem {Δ : Set E} {x : E} (hx : IsLinOptFixedPt Δ x) : x ∈ Δ :=
  linOptSet_subset hx

/-- Fixed-point duality with the convex normal cone: `x` is a fixed point of iterated linear
optimization over `Δ` if and only if `x ∈ VariationalAnalysis.convexNormalCone Δ x`. -/
theorem isLinOptFixedPt_iff_mem_convexNormalCone {Δ : Set E} {x : E} :
    IsLinOptFixedPt Δ x ↔ x ∈ VariationalAnalysis.convexNormalCone Δ x :=
  mem_linOptSet_iff_mem_convexNormalCone

/-- The origin `0` is a fixed point of iterated linear optimization over `Δ` if and only if
`0 ∈ Δ`. -/
@[grind =]
theorem isLinOptFixedPt_zero_iff {Δ : Set E} :
    IsLinOptFixedPt Δ (0 : E) ↔ (0 : E) ∈ Δ := by
  simp [isLinOptFixedPt_def]

/-- Every fixed point `x` defines a constant iterated linear optimization sequence over `Δ`. -/
theorem isLinOptIterSeq_const {Δ : Set E} {x : E} (hx : IsLinOptFixedPt Δ x) :
    IsLinOptIterSeq Δ (fun _ ↦ x) :=
  ⟨hx.mem, fun _ ↦ hx⟩

end IteratedSeqAndFixedPt

/-! ### 2. Quadratic norm-maximization linearization -/

section QuadNormObj

variable {E : Type*} [NormedAddCommGroup E]

/-- Half the squared norm `x ↦ (1 / 2) * ‖x‖ ^ 2`. -/
noncomputable def quadNormObj (x : E) : ℝ :=
  (1 / 2 : ℝ) * ‖x‖ ^ 2

/-- Definitional unfolding of `Papers.arxiv_2012_02213.quadNormObj`. -/
theorem quadNormObj_def (x : E) : quadNormObj x = (1 / 2 : ℝ) * ‖x‖ ^ 2 :=
  rfl

/-- At `0`, the quadratic norm objective vanishes. -/
@[simp, grind =]
theorem quadNormObj_zero : quadNormObj (0 : E) = 0 := by
  simp [quadNormObj_def]

/-- The quadratic norm objective is even: `quadNormObj (-x) = quadNormObj x`. -/
@[simp, grind =]
theorem quadNormObj_neg (x : E) : quadNormObj (-x) = quadNormObj x := by
  simp [quadNormObj_def]

end QuadNormObj

section QuadNormLinApprox

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- First-order affine approximation `x ↦ quadNormObj x₀ + ⟪x₀, x - x₀⟫_ℝ` of `quadNormObj`
at `x₀ : E`. -/
noncomputable def quadNormLinApprox (x₀ x : E) : ℝ :=
  quadNormObj x₀ + ⟪x₀, x - x₀⟫_ℝ

/-- Definitional unfolding of `Papers.arxiv_2012_02213.quadNormLinApprox`. -/
theorem quadNormLinApprox_def (x₀ x : E) :
    quadNormLinApprox x₀ x = quadNormObj x₀ + ⟪x₀, x - x₀⟫_ℝ :=
  rfl

/-- The affine approximation `quadNormLinApprox x₀` coincides with `quadNormObj` at `x₀`. -/
@[simp, grind =]
theorem quadNormLinApprox_self (x₀ : E) : quadNormLinApprox x₀ x₀ = quadNormObj x₀ := by
  simp [quadNormLinApprox_def]

/-- Linearizing `quadNormObj` at `0` yields the zero functional. -/
@[simp, grind =]
theorem quadNormLinApprox_zero_left (x : E) : quadNormLinApprox (0 : E) x = 0 := by
  simp [quadNormLinApprox_def]

/-- The affine approximation `quadNormLinApprox x₀` globally lower-bounds `quadNormObj`. -/
theorem quadNormLinApprox_le_quadNormObj (x₀ x : E) :
    quadNormLinApprox x₀ x ≤ quadNormObj x := by
  rw [quadNormLinApprox_def, quadNormObj_def, quadNormObj_def]
  have hsq : ‖x - x₀‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x₀, x⟫_ℝ + ‖x₀‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_comm]
  rw [inner_sub_right, real_inner_self_eq_norm_sq]
  linarith [sq_nonneg ‖x - x₀‖]

/-- Maximizing `z ↦ ⟪x₀, z⟫_ℝ` over `Δ` is equivalent to maximizing the affine lower bound
`quadNormLinApprox x₀` over `Δ`. -/
theorem mem_linOptSet_iff_forall_quadNormLinApprox_le {Δ : Set E} {x₀ y : E} :
    y ∈ linOptSet Δ x₀ ↔ y ∈ Δ ∧ ∀ z ∈ Δ, quadNormLinApprox x₀ z ≤ quadNormLinApprox x₀ y := by
  rw [mem_linOptSet_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun z _ ↦ ?_
  rw [quadNormLinApprox_def, quadNormLinApprox_def, inner_sub_right, inner_sub_right]
  constructor <;> intro h <;> linarith

/-- Along an iterated linear optimization sequence `x`, the affine approximation at `x i`
evaluated at `x (i + 1)` is at least `quadNormObj (x i)`. -/
theorem IsLinOptIterSeq.quadNormObj_le_quadNormLinApprox_succ {Δ : Set E} {x : ℕ → E}
    (hx : IsLinOptIterSeq Δ x) (i : ℕ) :
    quadNormObj (x i) ≤ quadNormLinApprox (x i) (x (i + 1)) := by
  rw [← quadNormLinApprox_self (x i)]
  exact (mem_linOptSet_iff_forall_quadNormLinApprox_le.mp (hx.2 i)).2 (x i) (hx.mem i)

/-- Along an iterated linear optimization sequence `x`, `quadNormObj (x i)` is monotone
nondecreasing. -/
theorem quadNormObj_mono_of_isLinOptIterSeq {Δ : Set E} {x : ℕ → E} (hx : IsLinOptIterSeq Δ x) :
    Monotone (fun i ↦ quadNormObj (x i)) :=
  monotone_nat_of_le_succ fun i ↦
    (hx.quadNormObj_le_quadNormLinApprox_succ i).trans (quadNormLinApprox_le_quadNormObj _ _)

end QuadNormLinApprox

/-! ### 3. Convergence theorem -/

section Convergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Stepwise alignment inequality: along an iterated linear optimization sequence `x`,
`⟪x i, x i⟫_ℝ ≤ ⟪x i, x (i + 1)⟫_ℝ`. -/
theorem inner_self_le_inner_succ {Δ : Set E} {x : ℕ → E} (hx : IsLinOptIterSeq Δ x) (i : ℕ) :
    ⟪x i, x i⟫_ℝ ≤ ⟪x i, x (i + 1)⟫_ℝ :=
  (mem_linOptSet_iff.mp (hx.2 i)).2 (x i) (hx.mem i)

/-- Symmetric form of the stepwise alignment inequality: `⟪x i, x i⟫_ℝ ≤ ⟪x (i + 1), x i⟫_ℝ`. -/
theorem inner_self_le_inner_succ_left {Δ : Set E} {x : ℕ → E} (hx : IsLinOptIterSeq Δ x) (i : ℕ) :
    ⟪x i, x i⟫_ℝ ≤ ⟪x (i + 1), x i⟫_ℝ := by
  rw [real_inner_comm (x i) (x (i + 1))]
  exact inner_self_le_inner_succ hx i

/-- Second stepwise inequality: along an iterated linear optimization sequence `x`,
`⟪x i, x (i + 1)⟫_ℝ ≤ ⟪x (i + 1), x (i + 1)⟫_ℝ`. -/
theorem inner_succ_le_inner_succ_self {Δ : Set E} {x : ℕ → E} (hx : IsLinOptIterSeq Δ x) (i : ℕ) :
    ⟪x i, x (i + 1)⟫_ℝ ≤ ⟪x (i + 1), x (i + 1)⟫_ℝ := by
  have hstep := inner_self_le_inner_succ hx i
  have hnn : 0 ≤ ‖x (i + 1) - x i‖ ^ 2 := sq_nonneg _
  have hcomm : ⟪x (i + 1), x i⟫_ℝ = ⟪x i, x (i + 1)⟫_ℝ := real_inner_comm _ _
  rw [norm_sub_sq_real, hcomm] at hnn
  rw [real_inner_self_eq_norm_sq] at hstep ⊢
  linarith

/-- Along an iterated linear optimization sequence `x`, the squared norms `‖x i‖ ^ 2` form a
monotone nondecreasing sequence. -/
theorem norm_sq_mono_of_isLinOptIterSeq {Δ : Set E} {x : ℕ → E} (hx : IsLinOptIterSeq Δ x) :
    Monotone (fun i ↦ ‖x i‖ ^ 2) := by
  refine monotone_nat_of_le_succ fun i ↦ ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  exact (inner_self_le_inner_succ hx i).trans (inner_succ_le_inner_succ_self hx i)

/-- Along an iterated linear optimization sequence `x`, the norms `‖x i‖` form a monotone
nondecreasing sequence. -/
theorem norm_mono_of_isLinOptIterSeq {Δ : Set E} {x : ℕ → E} (hx : IsLinOptIterSeq Δ x) :
    Monotone (fun i ↦ ‖x i‖) := fun _ _ hij ↦
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (norm_sq_mono_of_isLinOptIterSeq hx hij)

/-- Step-size bound in terms of squared-norm increments:
`‖x (i + 1) - x i‖ ^ 2 ≤ ‖x (i + 1)‖ ^ 2 - ‖x i‖ ^ 2`. -/
theorem norm_sub_succ_sq_le {Δ : Set E} {x : ℕ → E} (hx : IsLinOptIterSeq Δ x) (i : ℕ) :
    ‖x (i + 1) - x i‖ ^ 2 ≤ ‖x (i + 1)‖ ^ 2 - ‖x i‖ ^ 2 := by
  have hstep := inner_self_le_inner_succ hx i
  rw [real_inner_self_eq_norm_sq] at hstep
  rw [norm_sub_sq_real, real_inner_comm]
  linarith

/-- Over a compact domain `Δ`, the squared norms `‖x i‖ ^ 2` of an iterated linear optimization
sequence converge monotonically from below to a finite limit `a`. -/
theorem exists_tendsto_norm_sq_of_isLinOptIterSeq {Δ : Set E} (hΔ : IsCompact Δ) {x : ℕ → E}
    (hx : IsLinOptIterSeq Δ x) :
    ∃ a : ℝ, Filter.Tendsto (fun i ↦ ‖x i‖ ^ 2) Filter.atTop (nhds a) ∧ ∀ i, ‖x i‖ ^ 2 ≤ a := by
  obtain ⟨C, hC⟩ := hΔ.isBounded.subset_closedBall (0 : E)
  have hbdd : BddAbove (Set.range fun i ↦ ‖x i‖ ^ 2) := by
    refine ⟨max C 0 ^ 2, ?_⟩
    rintro _ ⟨i, rfl⟩
    have hi : ‖x i‖ ≤ max C 0 := by
      have hmem := hC (hx.mem i)
      rw [Metric.mem_closedBall, dist_zero_right] at hmem
      exact hmem.trans (le_max_left C 0)
    exact (sq_le_sq₀ (norm_nonneg _) (le_max_right C 0)).mpr hi
  exact ⟨⨆ i, ‖x i‖ ^ 2, tendsto_atTop_ciSup (norm_sq_mono_of_isLinOptIterSeq hx) hbdd,
    fun i ↦ le_ciSup hbdd i⟩

/-- Over a compact domain `Δ`, consecutive step sizes `‖x (i + 1) - x i‖` of an iterated linear
optimization sequence tend to `0`. -/
theorem tendsto_norm_sub_succ_of_isLinOptIterSeq {Δ : Set E} (hΔ : IsCompact Δ) {x : ℕ → E}
    (hx : IsLinOptIterSeq Δ x) :
    Filter.Tendsto (fun i ↦ ‖x (i + 1) - x i‖) Filter.atTop (nhds 0) := by
  obtain ⟨a, ha, _⟩ := exists_tendsto_norm_sq_of_isLinOptIterSeq hΔ hx
  have hdiff : Filter.Tendsto (fun i ↦ ‖x (i + 1)‖ ^ 2 - ‖x i‖ ^ 2) Filter.atTop (nhds 0) := by
    simpa only [Function.comp_def, sub_self] using (ha.comp (tendsto_add_atTop_nat 1)).sub ha
  have hsq : Filter.Tendsto (fun i ↦ ‖x (i + 1) - x i‖ ^ 2) Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiff
      (fun i ↦ sq_nonneg _) (norm_sub_succ_sq_le hx)
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto 0).comp hsq

/-- Over a compact domain `Δ`, every iterated linear optimization sequence has at least one
cluster point. -/
theorem nonempty_clusterPts_of_isLinOptIterSeq {Δ : Set E} (hΔ : IsCompact Δ) {x : ℕ → E}
    (hx : IsLinOptIterSeq Δ x) :
    {p : E | MapClusterPt p Filter.atTop x}.Nonempty := by
  obtain ⟨p, _, hp⟩ := hΔ.exists_mapClusterPt (f := Filter.atTop) (u := x)
    (le_principal_iff.mpr (mem_map.mpr (Eventually.of_forall hx.mem)))
  exact ⟨p, hp⟩

/-- Over a compact domain `Δ`, the set of cluster points of any iterated linear optimization
sequence is compact. -/
theorem isCompact_clusterPts_of_isLinOptIterSeq {Δ : Set E} (hΔ : IsCompact Δ) {x : ℕ → E}
    (hx : IsLinOptIterSeq Δ x) :
    IsCompact {p : E | MapClusterPt p Filter.atTop x} :=
  hΔ.of_isClosed_subset isClosed_setOfPred_clusterPt fun _ hp ↦
    hΔ.isClosed.mem_of_mapClusterPt hp (Eventually.of_forall hx.mem)

private lemma exists_crossing_index {f : ℕ → ℝ}
    (hfreq_neg : ∃ᶠ i in Filter.atTop, f i < 0)
    (hfreq_pos : ∃ᶠ i in Filter.atTop, 0 < f i)
    (htend : Filter.Tendsto (fun i ↦ |f (i + 1) - f i|) Filter.atTop (nhds 0))
    (M : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, M < k ∧ 0 ≤ f k ∧ f k < ε := by
  classical
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend ε hε
  obtain ⟨i₀, hi₀_ge, hf₀⟩ := Filter.frequently_atTop.mp hfreq_neg (max M N + 1)
  obtain ⟨i₁, hi₀₁, hf₁⟩ := Filter.frequently_atTop.mp hfreq_pos i₀
  have hEx : ∃ j, i₀ ≤ j ∧ 0 ≤ f j := ⟨i₁, hi₀₁, hf₁.le⟩
  set k := Nat.find hEx
  obtain ⟨hi₀k, hfk⟩ := Nat.find_spec hEx
  have hk_ne : k ≠ i₀ := fun h ↦ by change 0 ≤ f k at hfk; rw [h] at hfk; linarith
  have hi₀_lt_k : i₀ < k := lt_of_le_of_ne hi₀k hk_ne.symm
  have hk_pos : 0 < k := lt_of_le_of_lt (Nat.zero_le i₀) hi₀_lt_k
  have hm_ge_i₀ : i₀ ≤ k - 1 := Nat.le_sub_one_of_lt hi₀_lt_k
  have hfm : f (k - 1) < 0 := by
    by_contra hnot
    exact Nat.find_min hEx (Nat.sub_lt hk_pos one_pos) ⟨hm_ge_i₀, not_lt.mp hnot⟩
  have hm_ge_N : N ≤ k - 1 :=
    (le_max_right M N).trans ((Nat.le_succ _).trans (hi₀_ge.trans hm_ge_i₀))
  have hstep := hN (k - 1) hm_ge_N
  rw [Real.dist_eq, sub_zero, abs_abs, Nat.sub_add_cancel hk_pos] at hstep
  have hlt : f k < ε := by
    have := (abs_lt.mp hstep).2
    linarith
  exact ⟨k, lt_of_le_of_lt (le_trans (le_max_left M N) (Nat.le_succ _))
    (lt_of_le_of_lt hi₀_ge hi₀_lt_k), hfk, hlt⟩

/-- Over a compact domain `Δ`, the set of cluster points of any iterated linear optimization
sequence is connected (and therefore either a singleton or a nontrivial continuum). -/
theorem isConnected_clusterPts_of_isLinOptIterSeq {Δ : Set E} (hΔ : IsCompact Δ) {x : ℕ → E}
    (hx : IsLinOptIterSeq Δ x) :
    IsConnected {p : E | MapClusterPt p Filter.atTop x} := by
  classical
  refine ⟨nonempty_clusterPts_of_isLinOptIterSeq hΔ hx, ?_⟩
  let ω : Set E := {p : E | MapClusterPt p Filter.atTop x}
  have hω_closed : IsClosed ω := isClosed_setOfPred_clusterPt
  rw [isPreconnected_iff_subset_of_fully_disjoint_closed hω_closed]
  intro u v hu hv hωuv huv
  by_contra hnot
  rw [not_or] at hnot
  obtain ⟨p₁, hp₁ω, hp₁v_not⟩ := Set.not_subset.mp hnot.2
  obtain ⟨p₂, hp₂ω, hp₂u_not⟩ := Set.not_subset.mp hnot.1
  let K₁ : Set E := ω ∩ u
  let K₂ : Set E := ω ∩ v
  have hK₁_ne : K₁.Nonempty := ⟨p₁, hp₁ω, (hωuv hp₁ω).resolve_right hp₁v_not⟩
  have hK₂_ne : K₂.Nonempty := ⟨p₂, hp₂ω, (hωuv hp₂ω).resolve_left hp₂u_not⟩
  have hK₁_closed : IsClosed K₁ := hω_closed.inter hu
  have hK₂_closed : IsClosed K₂ := hω_closed.inter hv
  have hK_disj : Disjoint K₁ K₂ := huv.mono inter_subset_right inter_subset_right
  let g : E → ℝ := fun z ↦ Metric.infDist z K₁ - Metric.infDist z K₂
  have hg_cont : Continuous g :=
    (Metric.continuous_infDist_pt K₁).sub (Metric.continuous_infDist_pt K₂)
  have hg_neg : ∀ p ∈ K₁, g p < 0 := fun p hp ↦ by
    have h0 : Metric.infDist p K₁ = 0 := Metric.infDist_zero_of_mem hp
    have hpos : 0 < Metric.infDist p K₂ :=
      (hK₂_closed.notMem_iff_infDist_pos hK₂_ne).mp (hK_disj.notMem_of_mem_left hp)
    dsimp [g]
    linarith
  have hg_pos : ∀ p ∈ K₂, 0 < g p := fun p hp ↦ by
    have h0 : Metric.infDist p K₂ = 0 := Metric.infDist_zero_of_mem hp
    have hpos : 0 < Metric.infDist p K₁ :=
      (hK₁_closed.notMem_iff_infDist_pos hK₁_ne).mp (hK_disj.notMem_of_mem_right hp)
    dsimp [g]
    linarith
  have hg_ne_zero : ∀ p ∈ ω, g p ≠ 0 := fun p hp ↦ by
    rcases hωuv hp with hpu | hpv
    · exact (hg_neg p ⟨hp, hpu⟩).ne
    · exact (hg_pos p ⟨hp, hpv⟩).ne'
  have hfreq_neg : ∃ᶠ i in Filter.atTop, g (x i) < 0 := by
    obtain ⟨q₁, hq₁⟩ := hK₁_ne
    exact hq₁.1.frequently (hg_cont.continuousAt.tendsto (gt_mem_nhds (hg_neg q₁ hq₁)))
  have hfreq_pos : ∃ᶠ i in Filter.atTop, 0 < g (x i) := by
    obtain ⟨q₂, hq₂⟩ := hK₂_ne
    exact hq₂.1.frequently (hg_cont.continuousAt.tendsto (lt_mem_nhds (hg_pos q₂ hq₂)))
  have hg_step_le : ∀ i, |g (x (i + 1)) - g (x i)| ≤ 2 * ‖x (i + 1) - x i‖ := fun i ↦ by
    have h1 : |Metric.infDist (x (i + 1)) K₁ - Metric.infDist (x i) K₁| ≤ ‖x (i + 1) - x i‖ := by
      simpa [Real.dist_eq, dist_eq_norm, one_mul] using
        (Metric.lipschitz_infDist_pt K₁).dist_le_mul (x (i + 1)) (x i)
    have h2 : |Metric.infDist (x (i + 1)) K₂ - Metric.infDist (x i) K₂| ≤ ‖x (i + 1) - x i‖ := by
      simpa [Real.dist_eq, dist_eq_norm, one_mul] using
        (Metric.lipschitz_infDist_pt K₂).dist_le_mul (x (i + 1)) (x i)
    have hsplit : g (x (i + 1)) - g (x i) =
        (Metric.infDist (x (i + 1)) K₁ - Metric.infDist (x i) K₁) -
          (Metric.infDist (x (i + 1)) K₂ - Metric.infDist (x i) K₂) := by
      dsimp [g]
      ring
    rw [hsplit]
    exact (abs_sub _ _).trans (by linarith)
  have hg_step : Filter.Tendsto (fun i ↦ |g (x (i + 1)) - g (x i)|) Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [mul_zero] using
        (tendsto_norm_sub_succ_of_isLinOptIterSeq hΔ hx).const_mul 2)
      (fun _ ↦ abs_nonneg _) hg_step_le
  have hcross : ∀ M n : ℕ, ∃ k : ℕ, M < k ∧ 0 ≤ g (x k) ∧ g (x k) < 1 / ((n : ℝ) + 1) :=
    fun M n ↦ exists_crossing_index hfreq_neg hfreq_pos hg_step M (by positivity)
  let k : ℕ → ℕ := Nat.rec (hcross 0 0).choose fun n prev ↦ (hcross prev (n + 1)).choose
  have hk_strict : StrictMono k := strictMono_nat_of_lt_succ fun n ↦
    (hcross (k n) (n + 1)).choose_spec.1
  have hk_bound : ∀ n, 0 ≤ g (x (k n)) ∧ g (x (k n)) < 1 / ((n : ℝ) + 1) := fun n ↦ by
    cases n with
    | zero => exact (hcross 0 0).choose_spec.2
    | succ m => exact (hcross (k m) (m + 1)).choose_spec.2
  obtain ⟨p, _, φ, hφ_mono, hlim⟩ := hΔ.tendsto_subseq fun n ↦ hx.mem (k n)
  have hpω : p ∈ ω := hlim.mapClusterPt.of_comp (hk_strict.comp hφ_mono).tendsto_atTop
  have hg_lim : Filter.Tendsto (fun n ↦ g (x (k (φ n)))) Filter.atTop (nhds (g p)) :=
    (hg_cont.tendsto p).comp hlim
  have hg_le : ∀ n, g (x (k (φ n))) ≤ 1 / ((n : ℝ) + 1) := fun n ↦ by
    have h1 := (hk_bound (φ n)).2.le
    have h2 : (n : ℝ) + 1 ≤ (φ n : ℝ) + 1 := by
      exact_mod_cast Nat.succ_le_succ (hφ_mono.id_le n)
    exact h1.trans (one_div_le_one_div_of_le (by positivity) h2)
  have hg_zero : Filter.Tendsto (fun n ↦ g (x (k (φ n)))) Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun n ↦ (hk_bound (φ n)).1) hg_le
  exact hg_ne_zero p hpω (tendsto_nhds_unique hg_lim hg_zero)

/-- Over a compact domain `Δ`, every cluster point of an iterated linear optimization sequence is
a fixed point of `Δ`. -/
theorem isLinOptFixedPt_of_mapClusterPt {Δ : Set E} (hΔ : IsCompact Δ) {x : ℕ → E}
    (hx : IsLinOptIterSeq Δ x) {p : E} (hp : MapClusterPt p Filter.atTop x) :
    IsLinOptFixedPt Δ p := by
  have hpΔ : p ∈ Δ := hΔ.isClosed.mem_of_mapClusterPt hp (Eventually.of_forall hx.mem)
  obtain ⟨a, ha_lim, ha_le⟩ := exists_tendsto_norm_sq_of_isLinOptIterSeq hΔ hx
  have hnorm_lim : ‖p‖ ^ 2 = a := by
    have hcl : MapClusterPt (‖p‖ ^ 2) Filter.atTop (fun i ↦ ‖x i‖ ^ 2) :=
      hp.continuousAt_comp ((continuous_norm.pow 2).continuousAt)
    have hnb : (𝓝 (‖p‖ ^ 2) ⊓ map (fun i ↦ ‖x i‖ ^ 2) Filter.atTop).NeBot := hcl.clusterPt
    exact tendsto_nhds_unique (f := id) (tendsto_id.mono_left inf_le_left)
      (tendsto_id.mono_left (inf_le_right.trans ha_lim))
  by_contra hnot
  rw [isLinOptFixedPt_iff, mem_linOptSet_iff, not_and_or, not_forall] at hnot
  obtain hnotΔ | ⟨y, hlt⟩ := hnot
  · exact hnotΔ hpΔ
  · push Not at hlt
    obtain ⟨hyΔ, hlt⟩ := hlt
    rw [real_inner_self_eq_norm_sq, hnorm_lim] at hlt
    have hcont : Continuous (fun z : E ↦ ⟪z, y⟫_ℝ) := continuous_id.inner continuous_const
    have hfreq : ∃ᶠ i in Filter.atTop, a < ⟪x i, y⟫_ℝ :=
      hp.frequently (hcont.continuousAt.tendsto (lt_mem_nhds hlt))
    obtain ⟨i, hi⟩ := hfreq.exists
    have h1 : ⟪x i, y⟫_ℝ ≤ ⟪x i, x (i + 1)⟫_ℝ := (mem_linOptSet_iff.mp (hx.2 i)).2 y hyΔ
    have h2 : ⟪x i, x (i + 1)⟫_ℝ ≤ ‖x (i + 1)‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      exact inner_succ_le_inner_succ_self hx i
    linarith [ha_le (i + 1)]

/-- **Convergence of iterated linear optimization**: for any iterated linear optimization sequence
`x` over a compact set `Δ : Set E`, the set of cluster points is nonempty, connected whenever
nontrivial, and consists entirely of fixed points. -/
theorem iterated_linOpt_converges {Δ : Set E} (hΔ : IsCompact Δ) {x : ℕ → E}
    (hx : IsLinOptIterSeq Δ x) :
    (∃ p, MapClusterPt p Filter.atTop x) ∧
      ({p : E | MapClusterPt p Filter.atTop x}.Nontrivial →
        IsConnected {p : E | MapClusterPt p Filter.atTop x}) ∧
      (∀ p, MapClusterPt p Filter.atTop x → IsLinOptFixedPt Δ p) :=
  ⟨nonempty_clusterPts_of_isLinOptIterSeq hΔ hx,
    fun _ ↦ isConnected_clusterPts_of_isLinOptIterSeq hΔ hx,
    fun _ hp ↦ isLinOptFixedPt_of_mapClusterPt hΔ hx hp⟩

/-- If `Δ` is compact and has only finitely many fixed points, then every iterated linear
optimization sequence over `Δ` converges to a single fixed point. -/
theorem exists_tendsto_isLinOptFixedPt_of_finite {Δ : Set E} (hΔ : IsCompact Δ)
    (hfin : {p : E | IsLinOptFixedPt Δ p}.Finite) {x : ℕ → E} (hx : IsLinOptIterSeq Δ x) :
    ∃ p, IsLinOptFixedPt Δ p ∧ Filter.Tendsto x Filter.atTop (nhds p) := by
  let ω : Set E := {p : E | MapClusterPt p Filter.atTop x}
  have hω_conn := isConnected_clusterPts_of_isLinOptIterSeq hΔ hx
  have hω_fin : ω.Finite := hfin.subset fun _ hp ↦ isLinOptFixedPt_of_mapClusterPt hΔ hx hp
  obtain ⟨p, hpω⟩ := hω_conn.nonempty
  have huniq : ∀ q ∈ ω, q = p := fun q hq ↦ by
    by_contra hne
    exact (hω_conn.isPreconnected.infinite_of_nontrivial ⟨q, hq, p, hpω, hne⟩) hω_fin
  exact ⟨p, isLinOptFixedPt_of_mapClusterPt hΔ hx hpω,
    hΔ.tendsto_nhds_of_unique_mapClusterPt (Eventually.of_forall hx.mem) fun q _ hq ↦ huniq q hq⟩

end Convergence

/-! ### 4. Fixed-point geometry and stability classification -/

section FixedPointClassification

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Every nonzero fixed point of iterated linear optimization over `Δ` lies outside `interior Δ`.
-/
theorem notMem_interior_of_isLinOptFixedPt_of_ne_zero {Δ : Set E} {x : E}
    (hx : IsLinOptFixedPt Δ x) (hx0 : x ≠ 0) :
    x ∉ interior Δ := by
  intro hx_int
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx_int)
  have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  let t : ℝ := (r / 2) / ‖x‖
  have ht : 0 < t := div_pos (half_pos hr) hnorm
  have hy : x + t • x ∈ Δ := hball <| by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le,
      div_mul_cancel₀ _ hnorm.ne']
    exact half_lt_self hr
  have hle : ⟪x, x + t • x⟫_ℝ ≤ ⟪x, x⟫_ℝ :=
    (mem_linOptSet_iff.mp (isLinOptFixedPt_iff.mp hx)).2 (x + t • x) hy
  rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq] at hle
  have hpos : 0 < t * ‖x‖ ^ 2 := mul_pos ht (sq_pos_of_pos hnorm)
  linarith

/-- Every nonzero fixed point of iterated linear optimization over `Δ` lies on `frontier Δ`. -/
theorem mem_frontier_of_isLinOptFixedPt_of_ne_zero {Δ : Set E} {x : E}
    (hx : IsLinOptFixedPt Δ x) (hx0 : x ≠ 0) :
    x ∈ frontier Δ :=
  ⟨subset_closure hx.mem, notMem_interior_of_isLinOptFixedPt_of_ne_zero hx hx0⟩

/-- Smooth one-dimensional normal-cone ray characterization: when the convex normal cone of `Δ` at
`x` is the ray `{y | ∃ t ≥ 0, y = t • n}`, `x` is a fixed point if and only if `x = t • n` for
some `t ≥ 0`. -/
theorem isLinOptFixedPt_iff_exists_nonneg_smul_of_convexNormalCone_eq {Δ : Set E} {x n : E}
    (hcone : VariationalAnalysis.convexNormalCone Δ x = {y : E | ∃ t : ℝ, 0 ≤ t ∧ y = t • n}) :
    IsLinOptFixedPt Δ x ↔ ∃ t : ℝ, 0 ≤ t ∧ x = t • n := by
  rw [isLinOptFixedPt_iff_mem_convexNormalCone, hcone]
  rfl

/-- An *attractive* fixed point of iterated linear optimization over `Δ`: a fixed point `x`
admitting `ε > 0` such that every iterated linear optimization sequence starting within distance
`< ε` of `x` converges to `x`. -/
def IsAttractiveLinOptFixedPt (Δ : Set E) (x : E) : Prop :=
  IsLinOptFixedPt Δ x ∧
    ∃ ε > 0, ∀ seq : ℕ → E, IsLinOptIterSeq Δ seq → ‖x - seq 0‖ < ε →
      Filter.Tendsto seq Filter.atTop (nhds x)

/-- Definitional unfolding of `Papers.arxiv_2012_02213.IsAttractiveLinOptFixedPt`. -/
theorem isAttractiveLinOptFixedPt_def (Δ : Set E) (x : E) :
    IsAttractiveLinOptFixedPt Δ x ↔
      IsLinOptFixedPt Δ x ∧
        ∃ ε > 0, ∀ seq : ℕ → E, IsLinOptIterSeq Δ seq → ‖x - seq 0‖ < ε →
          Filter.Tendsto seq Filter.atTop (nhds x) :=
  Iff.rfl

/-- Logical characterization of `Papers.arxiv_2012_02213.IsAttractiveLinOptFixedPt`. -/
@[simp, grind =]
theorem isAttractiveLinOptFixedPt_iff {Δ : Set E} {x : E} :
    IsAttractiveLinOptFixedPt Δ x ↔
      IsLinOptFixedPt Δ x ∧
        ∃ ε > 0, ∀ seq : ℕ → E, IsLinOptIterSeq Δ seq → ‖x - seq 0‖ < ε →
          Filter.Tendsto seq Filter.atTop (nhds x) :=
  Iff.rfl

/-- Every attractive fixed point is a fixed point of iterated linear optimization over `Δ`. -/
theorem IsAttractiveLinOptFixedPt.isLinOptFixedPt {Δ : Set E} {x : E}
    (hx : IsAttractiveLinOptFixedPt Δ x) : IsLinOptFixedPt Δ x :=
  hx.1

/-- If `x` is the unique support maximizer over `Δ` throughout `Metric.ball x r` (`0 < r`), then
every iterated linear optimization sequence starting at distance `< r` from `x` hits `x` at step
`1` and remains equal to `x` for all `k ≥ 1`. -/
theorem eq_of_isLinOptIterSeq_of_ball_linOptSet_eq_singleton {Δ : Set E} {x : E} {r : ℝ}
    (hr : 0 < r) (hball : ∀ u ∈ Metric.ball x r, linOptSet Δ u = {x}) {seq : ℕ → E}
    (hseq : IsLinOptIterSeq Δ seq) (h0 : ‖x - seq 0‖ < r) {k : ℕ} (hk : 1 ≤ k) :
    seq k = x := by
  have hsucc : ∀ j : ℕ, seq (j + 1) = x := by
    intro j
    induction j with
    | zero =>
      have hmem0 : seq 0 ∈ Metric.ball x r := by
        rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev]
        exact h0
      have h1 := hseq.2 0
      rw [hball (seq 0) hmem0, Set.mem_singleton_iff] at h1
      exact h1
    | succ m ih =>
      have hm := hseq.2 (m + 1)
      rw [ih, hball x (Metric.mem_ball_self hr), Set.mem_singleton_iff] at hm
      exact hm
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact hsucc j

/-- If `x` is the unique support maximizer over `Δ` throughout `Metric.ball x r` (`0 < r`), then
`x` is an attractive fixed point of iterated linear optimization over `Δ`. -/
theorem isAttractiveLinOptFixedPt_of_ball_linOptSet_eq_singleton {Δ : Set E} {x : E} {r : ℝ}
    (hr : 0 < r) (hball : ∀ u ∈ Metric.ball x r, linOptSet Δ u = {x}) :
    IsAttractiveLinOptFixedPt Δ x := by
  refine ⟨?_, r, hr, fun seq hseq h0 ↦ tendsto_atTop_of_eventually_const (i₀ := 1) fun k hk ↦
    eq_of_isLinOptIterSeq_of_ball_linOptSet_eq_singleton hr hball hseq h0 hk⟩
  rw [isLinOptFixedPt_iff, hball x (Metric.mem_ball_self hr)]
  exact Set.mem_singleton x

/-- Literal *repelling* fixed point predicate: a fixed point `x` admitting `ε > 0` such that
every iterated linear optimization sequence starting at `seq 0 ≠ x` within distance `< ε`
eventually leaves `Metric.closedBall x ε`. -/
def IsRepellingLinOptFixedPt (Δ : Set E) (x : E) : Prop :=
  IsLinOptFixedPt Δ x ∧
    ∃ ε > 0, ∀ seq : ℕ → E, IsLinOptIterSeq Δ seq → ‖x - seq 0‖ < ε → seq 0 ≠ x →
      ∃ k, ε < ‖seq k - x‖

/-- Definitional unfolding of `Papers.arxiv_2012_02213.IsRepellingLinOptFixedPt`. -/
theorem isRepellingLinOptFixedPt_def (Δ : Set E) (x : E) :
    IsRepellingLinOptFixedPt Δ x ↔
      IsLinOptFixedPt Δ x ∧
        ∃ ε > 0, ∀ seq : ℕ → E, IsLinOptIterSeq Δ seq → ‖x - seq 0‖ < ε → seq 0 ≠ x →
          ∃ k, ε < ‖seq k - x‖ :=
  Iff.rfl

/-- Logical characterization of `Papers.arxiv_2012_02213.IsRepellingLinOptFixedPt`. -/
@[simp, grind =]
theorem isRepellingLinOptFixedPt_iff {Δ : Set E} {x : E} :
    IsRepellingLinOptFixedPt Δ x ↔
      IsLinOptFixedPt Δ x ∧
        ∃ ε > 0, ∀ seq : ℕ → E, IsLinOptIterSeq Δ seq → ‖x - seq 0‖ < ε → seq 0 ≠ x →
          ∃ k, ε < ‖seq k - x‖ :=
  Iff.rfl

/-- Every repelling fixed point is a fixed point of iterated linear optimization over `Δ`. -/
theorem IsRepellingLinOptFixedPt.isLinOptFixedPt {Δ : Set E} {x : E}
    (hx : IsRepellingLinOptFixedPt Δ x) : IsLinOptFixedPt Δ x :=
  hx.1

/-- **Radial-ray obstruction**: if `Δ` is convex, `0 ∈ Δ`, `x ≠ 0`, and `linOptSet Δ x = {x}`,
then `x` cannot satisfy `Papers.arxiv_2012_02213.IsRepellingLinOptFixedPt Δ x`, because points `(1
- δ) • x`
along the segment from `0` to `x` lie in `Δ`, differ from `x`, and step directly to `x`. -/
theorem not_isRepellingLinOptFixedPt_of_zero_mem_of_linOptSet_eq_singleton {Δ : Set E} {x : E}
    (hconv : Convex ℝ Δ) (h0 : (0 : E) ∈ Δ) (hx0 : x ≠ 0) (huniq : linOptSet Δ x = {x}) :
    ¬ IsRepellingLinOptFixedPt Δ x := by
  rintro ⟨_, ε, hε, hrep⟩
  have hxΔ : x ∈ Δ := linOptSet_subset (huniq ▸ Set.mem_singleton x)
  have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  let δ : ℝ := min (1 / 2) ((ε / 2) / ‖x‖)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos (half_pos hε) hnorm)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_le_norm : δ ≤ (ε / 2) / ‖x‖ := min_le_right _ _
  let t : ℝ := 1 - δ
  have ht_pos : 0 < t := by dsimp [t]; linarith
  let x₀ : E := t • x
  have hx₀Δ : x₀ ∈ Δ := by
    have hcomb : x₀ = t • x + δ • (0 : E) := by simp [x₀]
    rw [hcomb]
    exact hconv hxΔ h0 ht_pos.le hδ_pos.le (by dsimp [t]; ring)
  let seq : ℕ → E := fun i ↦ if i = 0 then x₀ else x
  have hseq : IsLinOptIterSeq Δ seq := by
    refine ⟨hx₀Δ, fun i ↦ ?_⟩
    cases i with
    | zero =>
      change x ∈ linOptSet Δ x₀
      dsimp [x₀]
      rw [linOptSet_smul_pos ht_pos, huniq]
      exact Set.mem_singleton x
    | succ j =>
      change x ∈ linOptSet Δ x
      rw [huniq]
      exact Set.mem_singleton x
  have hdist0 : ‖x - seq 0‖ < ε := by
    change ‖x - x₀‖ < ε
    have hdiff : x - x₀ = δ • x := by
      dsimp [x₀, t]
      rw [sub_smul, one_smul]
      abel
    rw [hdiff, norm_smul, Real.norm_of_nonneg hδ_pos.le]
    have hmul : δ * ‖x‖ ≤ ε / 2 := by
      calc δ * ‖x‖ ≤ ((ε / 2) / ‖x‖) * ‖x‖ := mul_le_mul_of_nonneg_right hδ_le_norm hnorm.le
        _ = ε / 2 := div_mul_cancel₀ _ hnorm.ne'
    linarith
  have hne0 : seq 0 ≠ x := by
    change x₀ ≠ x
    intro h
    have hzero : δ • x = 0 := by
      have hsub : x - x₀ = δ • x := by
        dsimp [x₀, t]
        rw [sub_smul, one_smul]
        abel
      rw [← hsub, h, sub_self]
    rcases smul_eq_zero.mp hzero with hδ0 | hx0'
    · exact hδ_pos.ne' hδ0
    · exact hx0 hx0'
  obtain ⟨k, hk⟩ := hrep seq hseq hdist0 hne0
  cases k with
  | zero =>
    rw [norm_sub_rev] at hk
    linarith
  | succ j =>
    change ε < ‖x - x‖ at hk
    rw [sub_self, norm_zero] at hk
    linarith

/-- Repaired *off-ray repelling* fixed point predicate: a fixed point `x` admitting `ε > 0` such
that every iterated linear optimization sequence starting within distance `< ε` of `x` off the
positive ray `{t • x | 0 < t}` eventually leaves `Metric.closedBall x ε`. -/
def IsRayRepellingLinOptFixedPt (Δ : Set E) (x : E) : Prop :=
  IsLinOptFixedPt Δ x ∧
    ∃ ε > 0, ∀ seq : ℕ → E, IsLinOptIterSeq Δ seq → ‖x - seq 0‖ < ε →
      (¬ ∃ t : ℝ, 0 < t ∧ seq 0 = t • x) → ∃ k, ε < ‖seq k - x‖

/-- Definitional unfolding of `Papers.arxiv_2012_02213.IsRayRepellingLinOptFixedPt`. -/
theorem isRayRepellingLinOptFixedPt_def (Δ : Set E) (x : E) :
    IsRayRepellingLinOptFixedPt Δ x ↔
      IsLinOptFixedPt Δ x ∧
        ∃ ε > 0, ∀ seq : ℕ → E, IsLinOptIterSeq Δ seq → ‖x - seq 0‖ < ε →
          (¬ ∃ t : ℝ, 0 < t ∧ seq 0 = t • x) → ∃ k, ε < ‖seq k - x‖ :=
  Iff.rfl

/-- Logical characterization of `Papers.arxiv_2012_02213.IsRayRepellingLinOptFixedPt`. -/
@[simp, grind =]
theorem isRayRepellingLinOptFixedPt_iff {Δ : Set E} {x : E} :
    IsRayRepellingLinOptFixedPt Δ x ↔
      IsLinOptFixedPt Δ x ∧
        ∃ ε > 0, ∀ seq : ℕ → E, IsLinOptIterSeq Δ seq → ‖x - seq 0‖ < ε →
          (¬ ∃ t : ℝ, 0 < t ∧ seq 0 = t • x) → ∃ k, ε < ‖seq k - x‖ :=
  Iff.rfl

/-- Every off-ray repelling fixed point is a fixed point of iterated linear optimization over `Δ`.
-/
theorem IsRayRepellingLinOptFixedPt.isLinOptFixedPt {Δ : Set E} {x : E}
    (hx : IsRayRepellingLinOptFixedPt Δ x) : IsLinOptFixedPt Δ x :=
  hx.1

/-- Every literally repelling fixed point is off-ray repelling. -/
theorem IsRepellingLinOptFixedPt.isRayRepellingLinOptFixedPt {Δ : Set E} {x : E}
    (hx : IsRepellingLinOptFixedPt Δ x) : IsRayRepellingLinOptFixedPt Δ x := by
  obtain ⟨hfp, ε, hε, hrep⟩ := hx
  refine ⟨hfp, ε, hε, fun seq hseq h0 hnot_ray ↦ hrep seq hseq h0 fun heq ↦ ?_⟩
  exact hnot_ray ⟨1, zero_lt_one, by rw [heq, one_smul]⟩

end FixedPointClassification

/-! ### 5. Concrete benchmark witnesses -/

section Witnesses

/-- On `Set.Icc (-1 : ℝ) 2`, the right endpoint `2` is the unique linear support maximizer for
every direction `u ∈ Metric.ball 2 1`. -/
theorem linOptSet_Icc_eq_singleton_two {u : ℝ} (hu : u ∈ Metric.ball (2 : ℝ) 1) :
    linOptSet (Set.Icc (-1 : ℝ) 2) u = {2} := by
  have hu_pos : 0 < u := by
    rw [Metric.mem_ball, Real.dist_eq] at hu
    linarith [(abs_lt.mp hu).1]
  refine Set.eq_singleton_iff_unique_mem.mpr ⟨⟨by norm_num, fun z hz ↦ ?_⟩, fun y hy ↦ ?_⟩
  · simpa [RCLike.inner_apply, mul_comm] using mul_le_mul_of_nonneg_left hz.2 hu_pos.le
  · have hle : ⟪u, (2 : ℝ)⟫_ℝ ≤ ⟪u, y⟫_ℝ := (mem_linOptSet_iff.mp hy).2 2 (by norm_num)
    simp only [RCLike.inner_apply, conj_trivial] at hle
    exact le_antisymm (mem_linOptSet_iff.mp hy).1.2 (by nlinarith)

/-- On `Set.Icc (-1 : ℝ) 2`, `2` is an attractive fixed point of iterated linear optimization. -/
theorem isAttractiveLinOptFixedPt_Icc_two :
    IsAttractiveLinOptFixedPt (Set.Icc (-1 : ℝ) 2) 2 :=
  isAttractiveLinOptFixedPt_of_ball_linOptSet_eq_singleton zero_lt_one fun _ hu ↦
    linOptSet_Icc_eq_singleton_two hu

/-- On `Set.Icc (-1 : ℝ) 2`, `0` is a repelling fixed point of iterated linear optimization. -/
theorem isRepellingLinOptFixedPt_Icc_zero :
    IsRepellingLinOptFixedPt (Set.Icc (-1 : ℝ) 2) 0 := by
  refine ⟨isLinOptFixedPt_zero_iff.mpr (by norm_num), 1 / 2, by norm_num, fun seq hseq _ hne ↦ ?_⟩
  refine ⟨1, ?_⟩
  have h1 := mem_linOptSet_iff.mp (hseq.2 0)
  simp only [RCLike.inner_apply, conj_trivial] at h1
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : (-1) * seq 0 ≤ seq 1 * seq 0 := h1.2 (-1) (by norm_num)
    have hseq1 : seq 1 ≤ -1 := by nlinarith
    rw [sub_zero, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    linarith
  · have hle : 2 * seq 0 ≤ seq 1 * seq 0 := h1.2 2 (by norm_num)
    have hseq1 : 2 ≤ seq 1 := by nlinarith
    rw [sub_zero, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    linarith

/-- Planar parabolic cap `{u | 0 ≤ u₀ ∧ u₁ ^ 2 ≤ 4 * (1 - u₀)}` in `EuclideanSpace ℝ (Fin 2)`.
-/
noncomputable def parabolicCap : Set (EuclideanSpace ℝ (Fin 2)) :=
  {u | 0 ≤ u.ofLp 0 ∧ u.ofLp 1 ^ 2 ≤ 4 * (1 - u.ofLp 0)}

/-- Definitional unfolding of `Papers.arxiv_2012_02213.parabolicCap`. -/
theorem parabolicCap_def :
    parabolicCap =
      {u : EuclideanSpace ℝ (Fin 2) | 0 ≤ u.ofLp 0 ∧ u.ofLp 1 ^ 2 ≤ 4 * (1 - u.ofLp 0)} :=
  rfl

/-- Membership characterization for `Papers.arxiv_2012_02213.parabolicCap`. -/
@[simp, grind =]
theorem mem_parabolicCap_iff {u : EuclideanSpace ℝ (Fin 2)} :
    u ∈ parabolicCap ↔ 0 ≤ u.ofLp 0 ∧ u.ofLp 1 ^ 2 ≤ 4 * (1 - u.ofLp 0) :=
  Iff.rfl

/-- Apex `(1, 0)` of `Papers.arxiv_2012_02213.parabolicCap` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def parabolicApex : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0

/-- Definitional unfolding of `Papers.arxiv_2012_02213.parabolicApex`. -/
theorem parabolicApex_def :
    parabolicApex = WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0) :=
  rfl

/-- Coordinate evaluation of `Papers.arxiv_2012_02213.parabolicApex`. -/
@[simp, grind =]
theorem parabolicApex_ofLp (i : Fin 2) :
    parabolicApex.ofLp i = if i = 0 then (1 : ℝ) else 0 :=
  rfl

private lemma zero_mem_parabolicCap : (0 : EuclideanSpace ℝ (Fin 2)) ∈ parabolicCap := by
  rw [mem_parabolicCap_iff]
  change 0 ≤ (0 : ℝ) ∧ (0 : ℝ) ^ 2 ≤ 4 * (1 - 0)
  norm_num

private lemma convex_parabolicCap : Convex ℝ parabolicCap := by
  intro u hu v hv a b ha hb hab
  rw [mem_parabolicCap_iff] at hu hv ⊢
  refine ⟨add_nonneg (mul_nonneg ha hu.1) (mul_nonneg hb hv.1), ?_⟩
  change (a * u.ofLp 1 + b * v.ofLp 1) ^ 2 ≤ 4 * (1 - (a * u.ofLp 0 + b * v.ofLp 0))
  have hsq : (a * u.ofLp 1 + b * v.ofLp 1) ^ 2 ≤ a * u.ofLp 1 ^ 2 + b * v.ofLp 1 ^ 2 := by
    have hdiff : a * u.ofLp 1 ^ 2 + b * v.ofLp 1 ^ 2 - (a * u.ofLp 1 + b * v.ofLp 1) ^ 2 =
        a * b * (u.ofLp 1 - v.ofLp 1) ^ 2 := by
      have ha' : a - a ^ 2 = a * b := by nlinarith
      have hb' : b - b ^ 2 = a * b := by nlinarith
      nlinarith
    nlinarith [mul_nonneg ha hb, sq_nonneg (u.ofLp 1 - v.ofLp 1)]
  have hlin : a * u.ofLp 1 ^ 2 + b * v.ofLp 1 ^ 2 ≤
      4 * (1 - (a * u.ofLp 0 + b * v.ofLp 0)) := by
    have ha' := mul_le_mul_of_nonneg_left hu.2 ha
    have hv' := mul_le_mul_of_nonneg_left hv.2 hb
    nlinarith
  exact hsq.trans hlin

private lemma inner_fin2 (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫_ℝ = u.ofLp 0 * v.ofLp 0 + u.ofLp 1 * v.ofLp 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [RCLike.inner_apply, mul_comm]

private lemma norm_sq_fin2 (u : EuclideanSpace ℝ (Fin 2)) :
    ‖u‖ ^ 2 = u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma linOptSet_parabolicCap_apex :
    linOptSet parabolicCap parabolicApex = {parabolicApex} := by
  refine Set.eq_singleton_iff_unique_mem.mpr ⟨⟨by simp, fun z hz ↦ ?_⟩, fun y hy ↦ ?_⟩
  · rw [inner_fin2, inner_fin2]
    rw [mem_parabolicCap_iff] at hz
    simp only [parabolicApex_ofLp, Fin.isValue, ↓reduceIte, one_ne_zero, one_mul, zero_mul,
      add_zero]
    linarith [hz.2, sq_nonneg (z.ofLp 1)]
  · obtain ⟨hy_mem, hmax⟩ := mem_linOptSet_iff.mp hy
    rw [mem_parabolicCap_iff] at hy_mem
    have hle := hmax parabolicApex (by simp)
    rw [inner_fin2, inner_fin2] at hle
    simp only [parabolicApex_ofLp, Fin.isValue, ↓reduceIte, one_ne_zero, one_mul, zero_mul,
      add_zero] at hle
    have hy0 : y.ofLp 0 = 1 := by linarith [hy_mem.2, sq_nonneg (y.ofLp 1)]
    have hy1 : y.ofLp 1 = 0 := by
      have hsq0 : y.ofLp 1 ^ 2 ≤ 0 := by linarith [hy_mem.2]
      nlinarith [sq_nonneg (y.ofLp 1)]
    ext i
    fin_cases i <;> simp [hy0, hy1]

/-- At the apex `(1, 0)` of the planar parabolic cap `{u | 0 ≤ u₀ ∧ u₁ ^ 2 ≤ 4 * (1 - u₀)}`,
the literal repelling predicate fails because the domain is convex and contains `0`. -/
theorem not_isRepellingLinOptFixedPt_parabolicCap_apex :
    ¬ IsRepellingLinOptFixedPt parabolicCap parabolicApex :=
  not_isRepellingLinOptFixedPt_of_zero_mem_of_linOptSet_eq_singleton
    convex_parabolicCap zero_mem_parabolicCap
    (fun h ↦ by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h
      simp only [parabolicApex_ofLp, Fin.isValue, ↓reduceIte, PiLp.zero_apply] at h0
      norm_num at h0)
    linOptSet_parabolicCap_apex

/-- At the apex `(1, 0)` of the planar parabolic cap `{u | 0 ≤ u₀ ∧ u₁ ^ 2 ≤ 4 * (1 - u₀)}`,
every initial point off the positive ray escapes the `1/4`-ball, witnessing
`Papers.arxiv_2012_02213.IsRayRepellingLinOptFixedPt`. -/
theorem isRayRepellingLinOptFixedPt_parabolicCap_apex :
    IsRayRepellingLinOptFixedPt parabolicCap parabolicApex := by
  refine ⟨by rw [isLinOptFixedPt_iff, linOptSet_parabolicCap_apex]; exact Set.mem_singleton _,
    1 / 4, by norm_num, ?_⟩
  intro seq hseq h0 hnot_ray
  have ha0_bounds : 3 / 4 < (seq 0).ofLp 0 ∧ |(seq 0).ofLp 1| < 1 / 4 := by
    have hsq : ‖parabolicApex - seq 0‖ ^ 2 < (1 / 4 : ℝ) ^ 2 :=
      (sq_lt_sq₀ (norm_nonneg _) (by norm_num)).mpr h0
    rw [norm_sq_fin2] at hsq
    have h0' : (1 - (seq 0).ofLp 0) ^ 2 + (-(seq 0).ofLp 1) ^ 2 < 1 / 16 := by
      simp only [PiLp.sub_apply, parabolicApex_ofLp, Fin.isValue, ↓reduceIte, one_ne_zero] at hsq
      linarith
    have h1 : (1 - (seq 0).ofLp 0) ^ 2 < 1 / 16 := by nlinarith [sq_nonneg ((seq 0).ofLp 1)]
    have h2 : (seq 0).ofLp 1 ^ 2 < 1 / 16 := by nlinarith [sq_nonneg (1 - (seq 0).ofLp 0)]
    refine ⟨by nlinarith, ?_⟩
    rw [abs_lt]
    constructor <;> nlinarith
  have hb0_ne : (seq 0).ofLp 1 ≠ 0 := fun hb0 ↦ by
    refine hnot_ray ⟨(seq 0).ofLp 0, by linarith [ha0_bounds.1], ?_⟩
    ext i
    fin_cases i
    · simp
    · simpa using hb0
  by_contra hstay
  push Not at hstay
  have hcoord : ∀ k, 3 / 4 ≤ (seq k).ofLp 0 ∧ (seq k).ofLp 0 ≤ 1 ∧ |(seq k).ofLp 1| ≤ 1 / 4 := by
    intro k
    have hk := hstay k
    have hsq : ‖seq k - parabolicApex‖ ^ 2 ≤ (1 / 4 : ℝ) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mpr hk
    rw [norm_sq_fin2] at hsq
    have hk' : ((seq k).ofLp 0 - 1) ^ 2 + (seq k).ofLp 1 ^ 2 ≤ 1 / 16 := by
      simp only [PiLp.sub_apply, parabolicApex_ofLp, Fin.isValue, ↓reduceIte, one_ne_zero,
        sub_zero] at hsq
      linarith
    have hkmem := (mem_parabolicCap_iff.mp (hseq.mem k)).2
    refine ⟨by nlinarith [sq_nonneg ((seq k).ofLp 1)],
      by linarith [sq_nonneg ((seq k).ofLp 1)], ?_⟩
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg ((seq k).ofLp 0 - 1)]
  have hstep : ∀ k, (seq (k + 1)).ofLp 1 = 2 * (seq k).ofLp 1 / (seq k).ofLp 0 := by
    intro k
    obtain ⟨ha_lo, _, hb_hi⟩ := hcoord k
    set a : ℝ := (seq k).ofLp 0
    set b : ℝ := (seq k).ofLp 1
    have ha_pos : 0 < a := by linarith
    let z : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then 1 - (b / a) ^ 2 else 2 * b / a
    have hz_mem : z ∈ parabolicCap := by
      rw [mem_parabolicCap_iff]
      refine ⟨?_, ?_⟩
      · change 0 ≤ 1 - (b / a) ^ 2
        have hba : |b / a| ≤ 1 := by
          rw [abs_div, abs_of_pos ha_pos, div_le_one ha_pos]
          exact hb_hi.trans (by linarith)
        have hsq_ba : (b / a) ^ 2 ≤ 1 := by
          rw [← sq_abs]
          nlinarith [abs_nonneg (b / a)]
        linarith
      · change (2 * b / a) ^ 2 ≤ 4 * (1 - (1 - (b / a) ^ 2))
        field_simp
        linarith
    have hmax := (mem_linOptSet_iff.mp (hseq.2 k)).2 z hz_mem
    have hmemk := (mem_parabolicCap_iff.mp (hseq.mem (k + 1))).2
    rw [inner_fin2, inner_fin2] at hmax
    have hz0 : z.ofLp 0 = 1 - (b / a) ^ 2 := rfl
    have hz1 : z.ofLp 1 = 2 * b / a := rfl
    rw [hz0, hz1] at hmax
    have hdiff : a * (1 - (b / a) ^ 2) + b * (2 * b / a) -
        (a * (seq (k + 1)).ofLp 0 + b * (seq (k + 1)).ofLp 1) ≥
        (a / 4) * ((seq (k + 1)).ofLp 1 - 2 * b / a) ^ 2 := by
      have hsq : a * ((seq (k + 1)).ofLp 1) ^ 2 ≤ a * (4 * (1 - (seq (k + 1)).ofLp 0)) :=
        mul_le_mul_of_nonneg_left hmemk ha_pos.le
      have halg : a * (1 - (b / a) ^ 2) + b * (2 * b / a) -
          (a * (1 - (seq (k + 1)).ofLp 1 ^ 2 / 4) + b * (seq (k + 1)).ofLp 1) =
          (a / 4) * ((seq (k + 1)).ofLp 1 - 2 * b / a) ^ 2 := by
        field_simp
        ring
      linarith
    have hsq_nonpos : (a / 4) * ((seq (k + 1)).ofLp 1 - 2 * b / a) ^ 2 ≤ 0 := by linarith
    have hsq0 : ((seq (k + 1)).ofLp 1 - 2 * b / a) ^ 2 = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hsq_nonpos (by linarith)) (sq_nonneg _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  have hgrowth : ∀ k : ℕ, (2 : ℝ) ^ k * |(seq 0).ofLp 1| ≤ |(seq k).ofLp 1| := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [hstep k, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos (by linarith [(hcoord k).1] : 0 < (seq k).ofLp 0)]
      have hle1 : (seq k).ofLp 0 ≤ 1 := (hcoord k).2.1
      have hdiv : 2 * |(seq k).ofLp 1| ≤ 2 * |(seq k).ofLp 1| / (seq k).ofLp 0 := by
        rw [le_div_iff₀ (by linarith [(hcoord k).1])]
        nlinarith [abs_nonneg ((seq k).ofLp 1)]
      calc (2 : ℝ) ^ (k + 1) * |(seq 0).ofLp 1|
          = 2 * ((2 : ℝ) ^ k * |(seq 0).ofLp 1|) := by ring
        _ ≤ 2 * |(seq k).ofLp 1| := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ ≤ 2 * |(seq k).ofLp 1| / (seq k).ofLp 0 := hdiv
  have hpos0 : 0 < |(seq 0).ofLp 1| := abs_pos.mpr hb0_ne
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ((1 / 4 : ℝ) / |(seq 0).ofLp 1|) one_lt_two
  have hbig : 1 / 4 < |(seq k).ofLp 1| := by
    have hk' : 1 / 4 < (2 : ℝ) ^ k * |(seq 0).ofLp 1| := (div_lt_iff₀ hpos0).mp hk
    exact hk'.trans_le (hgrowth k)
  linarith [(hcoord k).2.2]

end Witnesses

end Papers.arxiv_2012_02213
