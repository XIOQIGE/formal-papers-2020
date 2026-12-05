module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandeep Silwal, "A Concentration Inequality
   for the Facility Location Problem", arXiv:2012.04488 (v2), https://arxiv.org/abs/2012.04488.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_04488.Objective

import Mathlib.Topology.Order.IntermediateValue

/-!
# Local Radii $r_p$ and Ball-Intersection Bound (`\label{eq:rdef}`, `\label{lem:intersection}`)

This module defines the local radii $r_p > 0$ from Section 2 (`\label{sec:prelim}`,
`\label{eq:rdef}`, `\label{fig:circle_radii}`) of Sandeep Silwal, *A Concentration Inequality for
the Facility Location Problem* (`arXiv:2012.04488v2`) in arbitrary Euclidean dimension
`EuclideanSpace ℝ (Fin d)`, proves their existence, uniqueness, monotonicity, and basic bounds,
and formalizes Lemma 2.1 (`\label{lem:intersection}`) in both closed-ball and open-ball
formulations:

1. **Closed and open balls $B(p, r) \cap X$**:
   - `indexedBall`, `openIndexedBall`, `ballInSet`, `openBallInSet`, `ballIndices`,
     `openBallIndices`.
2. **Defining equation $\sum_{q \in B(p, r_p) \cap X} (r_p - \|p - q\|) = 1$**:
   - `indexedRadiusSum`, `setRadiusSum`, `tupleRadiusSum`, together with `indexedPointRadius`,
     `setPointRadius`, `pointRadius` and existence/uniqueness, positivity, $r_p \le 1$, and
     antitonicity under adding points.
3. **Lemma 2.1 (`\label{lem:intersection}`)**:
   - Closed-ball bounds `inv_card_indexedBall_le_indexedPointRadius`,
     `inv_card_ballInSet_le_setPointRadius`, `inv_card_ballIndices_le_pointRadius`.
   - Open-ball bounds `inv_card_openIndexedBall_le_indexedPointRadius`,
     `inv_card_openBallInSet_le_setPointRadius`, `inv_card_openBallIndices_le_pointRadius`.

## Main declarations

* `Papers.«arxiv-2012.04488».indexedBall`, `Papers.«arxiv-2012.04488».openIndexedBall`
* `Papers.«arxiv-2012.04488».indexedRadiusSum`, `Papers.«arxiv-2012.04488».indexedPointRadius`
* `Papers.«arxiv-2012.04488».existsUnique_indexedPointRadius`
* `Papers.«arxiv-2012.04488».inv_card_indexedBall_le_indexedPointRadius`,
  `Papers.«arxiv-2012.04488».inv_card_openIndexedBall_le_indexedPointRadius`
* `Papers.«arxiv-2012.04488».ballInSet`, `Papers.«arxiv-2012.04488».openBallInSet`,
  `Papers.«arxiv-2012.04488».setRadiusSum`, `Papers.«arxiv-2012.04488».setPointRadius`
* `Papers.«arxiv-2012.04488».inv_card_ballInSet_le_setPointRadius`,
  `Papers.«arxiv-2012.04488».inv_card_openBallInSet_le_setPointRadius`
* `Papers.«arxiv-2012.04488».ballIndices`, `Papers.«arxiv-2012.04488».openBallIndices`,
  `Papers.«arxiv-2012.04488».tupleRadiusSum`, `Papers.«arxiv-2012.04488».pointRadius`
* `Papers.«arxiv-2012.04488».inv_card_ballIndices_le_pointRadius`,
  `Papers.«arxiv-2012.04488».inv_card_openBallIndices_le_pointRadius`

## Source correspondence

* `main.tex` (`arXiv:2012.04488v2`, lines 175–215):
  - `\label{sec:prelim}`, `\label{eq:rdef}` & `\label{fig:circle_radii}` (lines 175–209):
    `indexedBall`, `openIndexedBall`, `indexedRadiusSum`, `indexedPointRadius`,
    `existsUnique_indexedPointRadius`, `ballInSet`, `setRadiusSum`, `setPointRadius`,
    `existsUnique_setPointRadius`, `ballIndices`, `tupleRadiusSum`, `pointRadius`,
    `existsUnique_pointRadius`.
  - `\label{lem:intersection}` (Lemma 2.1, lines 213–215):
    `inv_card_indexedBall_le_indexedPointRadius`,
    `inv_card_openIndexedBall_le_indexedPointRadius`, `inv_card_ballInSet_le_setPointRadius`,
    `inv_card_openBallInSet_le_setPointRadius`, `inv_card_ballIndices_le_pointRadius`,
    `inv_card_openBallIndices_le_pointRadius`.

## Formalization Notes

None.
-/

public section

open Finset

namespace Papers.arxiv_2012_04488

variable {d : ℕ}

private lemma norm_sub_triangle (a b c : EuclideanSpace ℝ (Fin d)) :
    ‖a - c‖ ≤ ‖a - b‖ + ‖b - c‖ := by
  simpa only [dist_eq_norm] using dist_triangle a b c

/-! ### 1. Indexed Balls, Radius Sums, and Local Radii $r_p$ -/

section IndexedRadii

variable {ι : Type*}

/-- The set of indices in `I` whose points lie in the closed ball $B(p, r)$ centered at `p`. -/
noncomputable def indexedBall (I : Finset ι) (X : ι → EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d)) (r : ℝ) : Finset ι :=
  I.filter (fun j ↦ ‖p - X j‖ ≤ r)

/-- Definitional unfolding of `indexedBall`. -/
theorem indexedBall_def (I : Finset ι) (X : ι → EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    indexedBall I X p r = I.filter (fun j ↦ ‖p - X j‖ ≤ r) := by
  rfl

/-- Membership characterization for `indexedBall`. -/
@[simp, grind =]
theorem mem_indexedBall_iff {I : Finset ι} {X : ι → EuclideanSpace ℝ (Fin d)}
    {p : EuclideanSpace ℝ (Fin d)} {r : ℝ} {j : ι} :
    j ∈ indexedBall I X p r ↔ j ∈ I ∧ ‖p - X j‖ ≤ r :=
  Finset.mem_filter

/-- The set of indices in `I` whose points lie in the open ball $B^{\circ}(p, r)$ centered at
`p`. -/
noncomputable def openIndexedBall (I : Finset ι) (X : ι → EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d)) (r : ℝ) : Finset ι :=
  I.filter (fun j ↦ ‖p - X j‖ < r)

/-- Definitional unfolding of `openIndexedBall`. -/
theorem openIndexedBall_def (I : Finset ι) (X : ι → EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    openIndexedBall I X p r = I.filter (fun j ↦ ‖p - X j‖ < r) := by
  rfl

/-- Membership characterization for `openIndexedBall`. -/
@[simp, grind =]
theorem mem_openIndexedBall_iff {I : Finset ι} {X : ι → EuclideanSpace ℝ (Fin d)}
    {p : EuclideanSpace ℝ (Fin d)} {r : ℝ} {j : ι} :
    j ∈ openIndexedBall I X p r ↔ j ∈ I ∧ ‖p - X j‖ < r :=
  Finset.mem_filter

/-- Every open ball `openIndexedBall I X p r` is contained in `indexedBall I X p r`. -/
theorem openIndexedBall_subset_indexedBall (I : Finset ι) (X : ι → EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    openIndexedBall I X p r ⊆ indexedBall I X p r := fun _ hj ↦
  mem_indexedBall_iff.mpr ⟨(mem_openIndexedBall_iff.mp hj).1,
    (mem_openIndexedBall_iff.mp hj).2.le⟩

/-- If `i ∈ I`, then for `r ≥ 0` we have `i ∈ indexedBall I X (X i) r`. -/
theorem mem_indexedBall_self {I : Finset ι} (X : ι → EuclideanSpace ℝ (Fin d)) {i : ι}
    (hi : i ∈ I) {r : ℝ} (hr : 0 ≤ r) :
    i ∈ indexedBall I X (X i) r := by
  simp [hi, hr]

/-- If `i ∈ I`, then for `r > 0` we have `i ∈ openIndexedBall I X (X i) r`. -/
theorem mem_openIndexedBall_self {I : Finset ι} (X : ι → EuclideanSpace ℝ (Fin d)) {i : ι}
    (hi : i ∈ I) {r : ℝ} (hr : 0 < r) :
    i ∈ openIndexedBall I X (X i) r := by
  simp [hi, hr]

/-- Monotonicity of `indexedBall` in the radius `r`. -/
theorem indexedBall_mono_radius {I : Finset ι} {X : ι → EuclideanSpace ℝ (Fin d)}
    {p : EuclideanSpace ℝ (Fin d)} {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    indexedBall I X p r₁ ⊆ indexedBall I X p r₂ :=
  fun _ hj ↦ mem_indexedBall_iff.mpr ⟨(mem_indexedBall_iff.mp hj).1,
    (mem_indexedBall_iff.mp hj).2.trans hr⟩

/-- Monotonicity of `indexedBall` in the index set `I`. -/
theorem indexedBall_mono_set {I J : Finset ι} (hIJ : I ⊆ J) (X : ι → EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    indexedBall I X p r ⊆ indexedBall J X p r :=
  Finset.filter_subset_filter _ hIJ

/-- Monotonicity of `openIndexedBall` in the radius `r`. -/
theorem openIndexedBall_mono_radius {I : Finset ι} {X : ι → EuclideanSpace ℝ (Fin d)}
    {p : EuclideanSpace ℝ (Fin d)} {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    openIndexedBall I X p r₁ ⊆ openIndexedBall I X p r₂ :=
  fun _ hj ↦ mem_openIndexedBall_iff.mpr ⟨(mem_openIndexedBall_iff.mp hj).1,
    (mem_openIndexedBall_iff.mp hj).2.trans_le hr⟩

/-- Monotonicity of `openIndexedBall` in the index set `I`. -/
theorem openIndexedBall_mono_set {I J : Finset ι} (hIJ : I ⊆ J)
    (X : ι → EuclideanSpace ℝ (Fin d)) (p : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    openIndexedBall I X p r ⊆ openIndexedBall J X p r :=
  Finset.filter_subset_filter _ hIJ

/-- The radius sum $\sum_{q \in B(p, r) \cap X} (r - \|p - q\|)$ from Equation (2)
(`\label{eq:rdef}`). -/
noncomputable def indexedRadiusSum (I : Finset ι) (X : ι → EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d)) (r : ℝ) : ℝ :=
  ∑ j ∈ indexedBall I X p r, (r - ‖p - X j‖)

/-- Definitional unfolding of `indexedRadiusSum`. -/
theorem indexedRadiusSum_def (I : Finset ι) (X : ι → EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    indexedRadiusSum I X p r = ∑ j ∈ indexedBall I X p r, (r - ‖p - X j‖) := by
  rfl

/-- Equivalent representation of `indexedRadiusSum` as a sum over all `j ∈ I` of
`max (r - ‖p - X j‖) 0`. -/
theorem indexedRadiusSum_eq_sum_max (I : Finset ι) (X : ι → EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    indexedRadiusSum I X p r = ∑ j ∈ I, max (r - ‖p - X j‖) 0 := by
  rw [indexedRadiusSum_def, indexedBall_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with h
  · exact (max_eq_left (sub_nonneg.mpr h)).symm
  · exact (max_eq_right (sub_nonpos.mpr (le_of_not_ge h))).symm

/-- Equivalent representation of `indexedRadiusSum` over the open ball `openIndexedBall I X p r`
(boundary points with `‖p - X j‖ = r` contribute `0`). -/
theorem indexedRadiusSum_eq_sum_openIndexedBall (I : Finset ι) (X : ι → EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    indexedRadiusSum I X p r = ∑ j ∈ openIndexedBall I X p r, (r - ‖p - X j‖) := by
  rw [indexedRadiusSum_eq_sum_max, openIndexedBall_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with h
  · exact max_eq_left (sub_nonneg.mpr h.le)
  · exact max_eq_right (sub_nonpos.mpr (le_of_not_gt h))

/-- For `r ≤ 0`, `indexedRadiusSum I X p r = 0`. -/
@[simp, grind =]
theorem indexedRadiusSum_of_nonpos (I : Finset ι) (X : ι → EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : r ≤ 0) :
    indexedRadiusSum I X p r = 0 := by
  rw [indexedRadiusSum_eq_sum_max]
  refine Finset.sum_eq_zero fun j _ ↦ max_eq_right ?_
  linarith [norm_nonneg (p - X j)]

/-- `indexedRadiusSum` is always nonnegative. -/
theorem indexedRadiusSum_nonneg (I : Finset ι) (X : ι → EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    0 ≤ indexedRadiusSum I X p r := by
  rw [indexedRadiusSum_eq_sum_max]
  exact Finset.sum_nonneg fun _ _ ↦ le_max_right _ _

/-- Monotonicity of `indexedRadiusSum` in the radius `r`. -/
theorem indexedRadiusSum_mono_radius (I : Finset ι) (X : ι → EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d)) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    indexedRadiusSum I X p r₁ ≤ indexedRadiusSum I X p r₂ := by
  rw [indexedRadiusSum_eq_sum_max, indexedRadiusSum_eq_sum_max]
  exact Finset.sum_le_sum fun j _ ↦ max_le_max_right 0 (by linarith)

/-- Monotonicity of `indexedRadiusSum` in the index set `I`. -/
theorem indexedRadiusSum_mono_set {I J : Finset ι} (hIJ : I ⊆ J)
    (X : ι → EuclideanSpace ℝ (Fin d)) (p : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    indexedRadiusSum I X p r ≤ indexedRadiusSum J X p r := by
  rw [indexedRadiusSum_eq_sum_max, indexedRadiusSum_eq_sum_max]
  exact Finset.sum_le_sum_of_subset_of_nonneg hIJ fun _ _ _ ↦ le_max_right _ _

/-- Strict monotonicity of `indexedRadiusSum I X (X i)` on `[0, ∞)` when `i ∈ I`. -/
theorem indexedRadiusSum_strictMonoOn {I : Finset ι} (X : ι → EuclideanSpace ℝ (Fin d)) {i : ι}
    (hi : i ∈ I) :
    StrictMonoOn (indexedRadiusSum I X (X i)) (Set.Ici 0) := by
  classical
  intro r₁ hr₁ r₂ hr₂ hlt
  have hr₁_nn : 0 ≤ r₁ := hr₁
  have hr₂_nn : 0 ≤ r₂ := hr₂
  rw [indexedRadiusSum_eq_sum_max, indexedRadiusSum_eq_sum_max,
    ← Finset.add_sum_erase I _ hi, ← Finset.add_sum_erase I _ hi]
  have hself₁ : max (r₁ - ‖X i - X i‖) 0 = r₁ := by simp [hr₁_nn]
  have hself₂ : max (r₂ - ‖X i - X i‖) 0 = r₂ := by simp [hr₂_nn]
  have hrest : ∑ j ∈ I.erase i, max (r₁ - ‖X i - X j‖) 0 ≤
      ∑ j ∈ I.erase i, max (r₂ - ‖X i - X j‖) 0 :=
    Finset.sum_le_sum fun j _ ↦ max_le_max_right 0 (by linarith)
  linarith

/-- Continuity of `r ↦ indexedRadiusSum I X p r`. -/
theorem continuous_indexedRadiusSum (I : Finset ι) (X : ι → EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d)) :
    Continuous (indexedRadiusSum I X p) := by
  have hEq : indexedRadiusSum I X p = fun r ↦ ∑ j ∈ I, max (r - ‖p - X j‖) 0 :=
    funext (indexedRadiusSum_eq_sum_max I X p)
  rw [hEq]
  fun_prop

/-- Existence and uniqueness of the radius $r_p > 0$ satisfying Equation (2) (`\label{eq:rdef}`)
for `p = X i` with `i ∈ I`. -/
theorem existsUnique_indexedPointRadius {I : Finset ι} (X : ι → EuclideanSpace ℝ (Fin d)) {i : ι}
    (hi : i ∈ I) :
    ∃! r : ℝ, 0 < r ∧ indexedRadiusSum I X (X i) r = 1 := by
  have h0 : indexedRadiusSum I X (X i) 0 = 0 := indexedRadiusSum_of_nonpos I X (X i) le_rfl
  have h1 : 1 ≤ indexedRadiusSum I X (X i) 1 := by
    rw [indexedRadiusSum_eq_sum_max]
    refine le_trans ?_ (Finset.single_le_sum (fun j _ ↦ le_max_right (1 - ‖X i - X j‖) 0) hi)
    simp
  have hmem : (1 : ℝ) ∈ Set.Icc (indexedRadiusSum I X (X i) 0) (indexedRadiusSum I X (X i) 1) :=
    ⟨by linarith, h1⟩
  obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Icc zero_le_one
    (continuous_indexedRadiusSum I X (X i)).continuousOn hmem
  have hr_pos : 0 < r := lt_of_le_of_ne hr_mem.1 fun h ↦ by
    rw [← h, h0] at hr_eq
    norm_num at hr_eq
  refine ⟨r, ⟨hr_pos, hr_eq⟩, fun r' ⟨hr'_pos, hr'_eq⟩ ↦ ?_⟩
  exact (indexedRadiusSum_strictMonoOn X hi).injOn hr'_pos.le hr_pos.le (hr'_eq.trans hr_eq.symm)

/-- The radius $r_p > 0$ defined by Equation (2) (`\label{eq:rdef}`): the infimum of
`{r : ℝ | 0 < r ∧ indexedRadiusSum I X p r = 1}`. -/
noncomputable def indexedPointRadius (I : Finset ι) (X : ι → EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sInf {r : ℝ | 0 < r ∧ indexedRadiusSum I X p r = 1}

/-- Definitional unfolding of `indexedPointRadius`. -/
theorem indexedPointRadius_def (I : Finset ι) (X : ι → EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d)) :
    indexedPointRadius I X p = sInf {r : ℝ | 0 < r ∧ indexedRadiusSum I X p r = 1} := by
  rfl

/-- For `i ∈ I`, `indexedPointRadius I X (X i)` is strictly positive and satisfies Equation (2). -/
theorem indexedPointRadius_spec {I : Finset ι} (X : ι → EuclideanSpace ℝ (Fin d)) {i : ι}
    (hi : i ∈ I) :
    0 < indexedPointRadius I X (X i) ∧
      indexedRadiusSum I X (X i) (indexedPointRadius I X (X i)) = 1 := by
  obtain ⟨r₀, hr₀, huniq⟩ := existsUnique_indexedPointRadius X hi
  have hset : {r : ℝ | 0 < r ∧ indexedRadiusSum I X (X i) r = 1} = {r₀} :=
    Set.ext fun r ↦ ⟨fun h ↦ huniq r h, fun h ↦ h.symm ▸ hr₀⟩
  rw [indexedPointRadius_def, hset, csInf_singleton]
  exact hr₀

/-- For `i ∈ I`, `0 < indexedPointRadius I X (X i)`. -/
theorem indexedPointRadius_pos {I : Finset ι} (X : ι → EuclideanSpace ℝ (Fin d)) {i : ι}
    (hi : i ∈ I) :
    0 < indexedPointRadius I X (X i) :=
  (indexedPointRadius_spec X hi).1

/-- For any point `p`, `0 ≤ indexedPointRadius I X p`. -/
theorem indexedPointRadius_nonneg (I : Finset ι) (X : ι → EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d)) :
    0 ≤ indexedPointRadius I X p :=
  Real.sInf_nonneg fun _ hr ↦ hr.1.le

/-- Equation (2) (`\label{eq:rdef}`) for `indexedPointRadius`: for `i ∈ I`,
$\sum_{j \in B(X_i, r_{X_i}) \cap X} (r_{X_i} - \|X_i - X_j\|) = 1$. -/
theorem indexedRadiusSum_indexedPointRadius {I : Finset ι} (X : ι → EuclideanSpace ℝ (Fin d))
    {i : ι} (hi : i ∈ I) :
    indexedRadiusSum I X (X i) (indexedPointRadius I X (X i)) = 1 :=
  (indexedPointRadius_spec X hi).2

/-- Upper-bound criterion for `indexedPointRadius`: if `0 ≤ r` and
`1 ≤ indexedRadiusSum I X (X i) r` (`i ∈ I`), then `indexedPointRadius I X (X i) ≤ r`. -/
theorem indexedPointRadius_le_of_one_le_indexedRadiusSum {I : Finset ι}
    (X : ι → EuclideanSpace ℝ (Fin d)) {i : ι} (hi : i ∈ I) {r : ℝ} (hr : 0 ≤ r)
    (hsum : 1 ≤ indexedRadiusSum I X (X i) r) :
    indexedPointRadius I X (X i) ≤ r := by
  by_contra hlt
  push Not at hlt
  have h1 := (indexedRadiusSum_strictMonoOn X hi) hr
    (indexedPointRadius_pos X hi).le hlt
  rw [indexedRadiusSum_indexedPointRadius X hi] at h1
  linarith

/-- Lower-bound criterion for `indexedPointRadius`: if `indexedRadiusSum I X (X i) r ≤ 1`
(`i ∈ I`), then `r ≤ indexedPointRadius I X (X i)`. -/
theorem le_indexedPointRadius_of_indexedRadiusSum_le_one {I : Finset ι}
    (X : ι → EuclideanSpace ℝ (Fin d)) {i : ι} (hi : i ∈ I) {r : ℝ}
    (hsum : indexedRadiusSum I X (X i) r ≤ 1) :
    r ≤ indexedPointRadius I X (X i) := by
  rcases le_or_gt r 0 with hr | hr
  · exact hr.trans (indexedPointRadius_nonneg I X (X i))
  · by_contra hlt
    push Not at hlt
    have h1 := (indexedRadiusSum_strictMonoOn X hi)
      (indexedPointRadius_pos X hi).le hr.le hlt
    rw [indexedRadiusSum_indexedPointRadius X hi] at h1
    linarith

/-- For `i ∈ I`, `indexedPointRadius I X (X i) ≤ 1`. -/
theorem indexedPointRadius_le_one {I : Finset ι} (X : ι → EuclideanSpace ℝ (Fin d)) {i : ι}
    (hi : i ∈ I) :
    indexedPointRadius I X (X i) ≤ 1 := by
  refine indexedPointRadius_le_of_one_le_indexedRadiusSum X hi zero_le_one ?_
  rw [indexedRadiusSum_eq_sum_max]
  refine le_trans ?_ (Finset.single_le_sum (fun j _ ↦ le_max_right (1 - ‖X i - X j‖) 0) hi)
  simp

/-- Antitonicity of `indexedPointRadius` in the index set `I`: adding points to the set can only
decrease the radius defined in Equation (2) (`\label{eq:rdef}`). -/
theorem indexedPointRadius_anti_set {I J : Finset ι} (hIJ : I ⊆ J)
    (X : ι → EuclideanSpace ℝ (Fin d)) {i : ι} (hi : i ∈ I) :
    indexedPointRadius J X (X i) ≤ indexedPointRadius I X (X i) := by
  refine indexedPointRadius_le_of_one_le_indexedRadiusSum X (hIJ hi)
    (indexedPointRadius_nonneg I X (X i)) ?_
  rw [← indexedRadiusSum_indexedPointRadius X hi]
  exact indexedRadiusSum_mono_set hIJ X (X i) (indexedPointRadius I X (X i))

/-- Deterministic upper bound on `indexedPointRadius` from the number of points in $B(X_i, r)$:
for any `r ≥ 0` and `i ∈ I`,
`indexedPointRadius I X (X i) ≤ r + 1 / (indexedBall I X (X i) r).card`. -/
theorem indexedPointRadius_le_add_inv_card_indexedBall {I : Finset ι}
    (X : ι → EuclideanSpace ℝ (Fin d)) {i : ι} (hi : i ∈ I) {r : ℝ} (hr : 0 ≤ r) :
    indexedPointRadius I X (X i) ≤ r + 1 / ((indexedBall I X (X i) r).card : ℝ) := by
  set B := indexedBall I X (X i) r
  have hiB : i ∈ B := mem_indexedBall_self X hi hr
  have hB_pos : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨i, hiB⟩
  set R := r + 1 / (B.card : ℝ)
  have hR_nn : 0 ≤ R := by positivity
  refine indexedPointRadius_le_of_one_le_indexedRadiusSum X hi hR_nn ?_
  have hsub : B ⊆ indexedBall I X (X i) R :=
    indexedBall_mono_radius (le_add_of_nonneg_right (by positivity))
  rw [indexedRadiusSum_def]
  calc (1 : ℝ) = (B.card : ℝ) * (1 / (B.card : ℝ)) := (mul_one_div_cancel hB_pos.ne').symm
    _ = ∑ _j ∈ B, (1 / (B.card : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ j ∈ B, (R - ‖X i - X j‖) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hdist : ‖X i - X j‖ ≤ r := (mem_indexedBall_iff.mp hj).2
        simp only [R]
        linarith
    _ ≤ ∑ j ∈ indexedBall I X (X i) R, (R - ‖X i - X j‖) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun j hj _ ↦
          sub_nonneg.mpr (mem_indexedBall_iff.mp hj).2

/-! ### 2. Lemma 2.1 (`\label{lem:intersection}`): Closed- and Open-Ball Lower Bounds -/

/-- **Lemma 2.1 (`\label{lem:intersection}`, closed-ball indexed form)**: every `i ∈ I` satisfies
`1 / |B(X_i, r_{X_i}) ∩ X| ≤ r_{X_i}`. -/
theorem inv_card_indexedBall_le_indexedPointRadius {I : Finset ι}
    (X : ι → EuclideanSpace ℝ (Fin d)) {i : ι} (hi : i ∈ I) :
    1 / ((indexedBall I X (X i) (indexedPointRadius I X (X i))).card : ℝ) ≤
      indexedPointRadius I X (X i) := by
  set r := indexedPointRadius I X (X i)
  set B := indexedBall I X (X i) r
  have hiB : i ∈ B := mem_indexedBall_self X hi (indexedPointRadius_nonneg I X (X i))
  have hB_pos : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨i, hiB⟩
  rw [div_le_iff₀ hB_pos, mul_comm]
  calc (1 : ℝ) = indexedRadiusSum I X (X i) r := (indexedRadiusSum_indexedPointRadius X hi).symm
    _ = ∑ j ∈ B, (r - ‖X i - X j‖) := by rw [indexedRadiusSum_def]
    _ ≤ ∑ _j ∈ B, r := Finset.sum_le_sum fun j _ ↦ sub_le_self r (norm_nonneg _)
    _ = (B.card : ℝ) * r := by rw [Finset.sum_const, nsmul_eq_mul]

/-- **Lemma 2.1 (`\label{lem:intersection}`, open-ball indexed form)**: every `i ∈ I` satisfies
`1 / |B^{\circ}(X_i, r_{X_i}) ∩ X| ≤ r_{X_i}`. -/
theorem inv_card_openIndexedBall_le_indexedPointRadius {I : Finset ι}
    (X : ι → EuclideanSpace ℝ (Fin d)) {i : ι} (hi : i ∈ I) :
    1 / ((openIndexedBall I X (X i) (indexedPointRadius I X (X i))).card : ℝ) ≤
      indexedPointRadius I X (X i) := by
  set r := indexedPointRadius I X (X i)
  set B := openIndexedBall I X (X i) r
  have hr_pos : 0 < r := indexedPointRadius_pos X hi
  have hiB : i ∈ B := mem_openIndexedBall_self X hi hr_pos
  have hB_pos : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨i, hiB⟩
  rw [div_le_iff₀ hB_pos, mul_comm]
  calc (1 : ℝ) = indexedRadiusSum I X (X i) r := (indexedRadiusSum_indexedPointRadius X hi).symm
    _ = ∑ j ∈ B, (r - ‖X i - X j‖) := indexedRadiusSum_eq_sum_openIndexedBall I X (X i) r
    _ ≤ ∑ _j ∈ B, r := Finset.sum_le_sum fun j _ ↦ sub_le_self r (norm_nonneg _)
    _ = (B.card : ℝ) * r := by rw [Finset.sum_const, nsmul_eq_mul]

/-- Deterministic lower bound on `indexedPointRadius` from an upper bound on $|B(X_i, r) \cap X|$:
for `r ≥ 0`, if `((indexedBall I X (X i) r).card : ℝ) ≤ K` (note `1 ≤ K` since `i ∈ B(X_i, r)`),
then `min r (1 / K) ≤ indexedPointRadius I X (X i)`. -/
theorem min_le_indexedPointRadius_of_card_indexedBall_le {I : Finset ι}
    (X : ι → EuclideanSpace ℝ (Fin d)) {i : ι} (hi : i ∈ I) {r K : ℝ} (hr : 0 ≤ r)
    (hcard : ((indexedBall I X (X i) r).card : ℝ) ≤ K) :
    min r (1 / K) ≤ indexedPointRadius I X (X i) := by
  have hiB_r : i ∈ indexedBall I X (X i) r := mem_indexedBall_self X hi hr
  have hK_pos : 0 < K := lt_of_lt_of_le (by
    exact_mod_cast Finset.card_pos.mpr ⟨i, hiB_r⟩) hcard
  rcases le_or_gt (indexedPointRadius I X (X i)) r with hle | hgt
  · refine (min_le_right r (1 / K)).trans ?_
    have hsub : indexedBall I X (X i) (indexedPointRadius I X (X i)) ⊆
        indexedBall I X (X i) r := indexedBall_mono_radius hle
    have hsub_card :
        ((indexedBall I X (X i) (indexedPointRadius I X (X i))).card : ℝ) ≤
          ((indexedBall I X (X i) r).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    have hcard_le :
        ((indexedBall I X (X i) (indexedPointRadius I X (X i))).card : ℝ) ≤ K :=
      hsub_card.trans hcard
    have hiB : i ∈ indexedBall I X (X i) (indexedPointRadius I X (X i)) :=
      mem_indexedBall_self X hi (indexedPointRadius_nonneg I X (X i))
    have hpos : (0 : ℝ) <
        ((indexedBall I X (X i) (indexedPointRadius I X (X i))).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨i, hiB⟩
    exact (one_div_le_one_div_of_le hpos hcard_le).trans
      (inv_card_indexedBall_le_indexedPointRadius X hi)
  · exact (min_le_left r (1 / K)).trans hgt.le

/-- $1$-Lipschitz property of `indexedPointRadius`: for any `i, j ∈ I`,
`indexedPointRadius I X (X i) ≤ ‖X i - X j‖ + indexedPointRadius I X (X j)`. -/
theorem indexedPointRadius_le_norm_sub_add {I : Finset ι}
    (X : ι → EuclideanSpace ℝ (Fin d)) {i j : ι} (hi : i ∈ I) (hj : j ∈ I) :
    indexedPointRadius I X (X i) ≤ ‖X i - X j‖ + indexedPointRadius I X (X j) := by
  set rj := indexedPointRadius I X (X j)
  set R := ‖X i - X j‖ + rj
  have hR_nn : 0 ≤ R := add_nonneg (norm_nonneg _) (indexedPointRadius_nonneg I X (X j))
  refine indexedPointRadius_le_of_one_le_indexedRadiusSum X hi hR_nn ?_
  rw [← indexedRadiusSum_indexedPointRadius X hj, indexedRadiusSum_eq_sum_max,
    indexedRadiusSum_eq_sum_max]
  refine Finset.sum_le_sum fun k _ ↦ max_le_max_right 0 ?_
  have htri : ‖X i - X k‖ ≤ ‖X i - X j‖ + ‖X j - X k‖ := norm_sub_triangle (X i) (X j) (X k)
  simp only [R]
  linarith

end IndexedRadii

/-! ### 3. Set and Tuple Specializations of Local Radii and Lemma 2.1 -/

/-- The finite set of points in the closed ball $B(p, r) \cap X$ for a finite point set `X`. -/
noncomputable def ballInSet (X : Finset (EuclideanSpace ℝ (Fin d)))
    (p : EuclideanSpace ℝ (Fin d)) (r : ℝ) : Finset (EuclideanSpace ℝ (Fin d)) :=
  indexedBall X id p r

/-- Definitional unfolding of `ballInSet`. -/
theorem ballInSet_def (X : Finset (EuclideanSpace ℝ (Fin d)))
    (p : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    ballInSet X p r = X.filter (fun q ↦ ‖p - q‖ ≤ r) := by
  rfl

/-- Bridge equality `ballInSet X p r = indexedBall X id p r`. -/
theorem ballInSet_eq_indexedBall (X : Finset (EuclideanSpace ℝ (Fin d)))
    (p : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    ballInSet X p r = indexedBall X id p r := by
  rfl

/-- Membership characterization for `ballInSet`. -/
@[simp, grind =]
theorem mem_ballInSet_iff {X : Finset (EuclideanSpace ℝ (Fin d))}
    {p q : EuclideanSpace ℝ (Fin d)} {r : ℝ} :
    q ∈ ballInSet X p r ↔ q ∈ X ∧ ‖p - q‖ ≤ r :=
  Finset.mem_filter

/-- The finite set of points in the open ball $B^{\circ}(p, r) \cap X$ for a finite point set
`X`. -/
noncomputable def openBallInSet (X : Finset (EuclideanSpace ℝ (Fin d)))
    (p : EuclideanSpace ℝ (Fin d)) (r : ℝ) : Finset (EuclideanSpace ℝ (Fin d)) :=
  openIndexedBall X id p r

/-- Definitional unfolding of `openBallInSet`. -/
theorem openBallInSet_def (X : Finset (EuclideanSpace ℝ (Fin d)))
    (p : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    openBallInSet X p r = X.filter (fun q ↦ ‖p - q‖ < r) := by
  rfl

/-- Membership characterization for `openBallInSet`. -/
@[simp, grind =]
theorem mem_openBallInSet_iff {X : Finset (EuclideanSpace ℝ (Fin d))}
    {p q : EuclideanSpace ℝ (Fin d)} {r : ℝ} :
    q ∈ openBallInSet X p r ↔ q ∈ X ∧ ‖p - q‖ < r :=
  Finset.mem_filter

/-- The radius sum $\sum_{q \in B(p, r) \cap X} (r - \|p - q\|)$ for a finite point set `X`. -/
noncomputable def setRadiusSum (X : Finset (EuclideanSpace ℝ (Fin d)))
    (p : EuclideanSpace ℝ (Fin d)) (r : ℝ) : ℝ :=
  indexedRadiusSum X id p r

/-- Definitional unfolding of `setRadiusSum`. -/
theorem setRadiusSum_def (X : Finset (EuclideanSpace ℝ (Fin d)))
    (p : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    setRadiusSum X p r = ∑ q ∈ ballInSet X p r, (r - ‖p - q‖) := by
  rfl

/-- Existence and uniqueness of the radius $r_p > 0$ satisfying Equation (2) (`\label{eq:rdef}`)
for `p ∈ X`. -/
theorem existsUnique_setPointRadius {X : Finset (EuclideanSpace ℝ (Fin d))}
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ X) :
    ∃! r : ℝ, 0 < r ∧ setRadiusSum X p r = 1 :=
  existsUnique_indexedPointRadius id hp

/-- The local radius $r_p$ defined by Equation (2) (`\label{eq:rdef}`) for a finite point set
`X`. -/
noncomputable def setPointRadius (X : Finset (EuclideanSpace ℝ (Fin d)))
    (p : EuclideanSpace ℝ (Fin d)) : ℝ :=
  indexedPointRadius X id p

/-- Definitional unfolding of `setPointRadius`. -/
theorem setPointRadius_def (X : Finset (EuclideanSpace ℝ (Fin d)))
    (p : EuclideanSpace ℝ (Fin d)) :
    setPointRadius X p = sInf {r : ℝ | 0 < r ∧ setRadiusSum X p r = 1} := by
  rfl

/-- Bridge equality `setPointRadius X p = indexedPointRadius X id p`. -/
theorem setPointRadius_eq_indexedPointRadius (X : Finset (EuclideanSpace ℝ (Fin d)))
    (p : EuclideanSpace ℝ (Fin d)) :
    setPointRadius X p = indexedPointRadius X id p := by
  rfl

/-- Positivity of `setPointRadius X p` for `p ∈ X`. -/
theorem setPointRadius_pos {X : Finset (EuclideanSpace ℝ (Fin d))}
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ X) :
    0 < setPointRadius X p :=
  indexedPointRadius_pos id hp

/-- Nonnegativity of `setPointRadius X p`. -/
theorem setPointRadius_nonneg (X : Finset (EuclideanSpace ℝ (Fin d)))
    (p : EuclideanSpace ℝ (Fin d)) :
    0 ≤ setPointRadius X p :=
  indexedPointRadius_nonneg X id p

/-- Equation (2) (`\label{eq:rdef}`) for `setPointRadius`: for `p ∈ X`,
$\sum_{q \in B(p, r_p) \cap X} (r_p - \|p - q\|) = 1$. -/
theorem setRadiusSum_setPointRadius {X : Finset (EuclideanSpace ℝ (Fin d))}
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ X) :
    setRadiusSum X p (setPointRadius X p) = 1 :=
  indexedRadiusSum_indexedPointRadius id hp

/-- Upper bound `setPointRadius X p ≤ 1` for `p ∈ X`. -/
theorem setPointRadius_le_one {X : Finset (EuclideanSpace ℝ (Fin d))}
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ X) :
    setPointRadius X p ≤ 1 :=
  indexedPointRadius_le_one id hp

/-- Antitonicity of `setPointRadius` as the finite point set grows: if `X ⊆ Y` and `p ∈ X`, then
`setPointRadius Y p ≤ setPointRadius X p`. -/
theorem setPointRadius_anti {X Y : Finset (EuclideanSpace ℝ (Fin d))} (hXY : X ⊆ Y)
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ X) :
    setPointRadius Y p ≤ setPointRadius X p :=
  indexedPointRadius_anti_set hXY id hp

/-- **Lemma 2.1 (`\label{lem:intersection}`, finite point-set closed-ball form)**: every point
`p ∈ X` satisfies `1 / |B(p, r_p) ∩ X| ≤ r_p`. -/
theorem inv_card_ballInSet_le_setPointRadius {X : Finset (EuclideanSpace ℝ (Fin d))}
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ X) :
    1 / ((ballInSet X p (setPointRadius X p)).card : ℝ) ≤ setPointRadius X p :=
  inv_card_indexedBall_le_indexedPointRadius id hp

/-- **Lemma 2.1 (`\label{lem:intersection}`, finite point-set open-ball form)**: every point
`p ∈ X` satisfies `1 / |B^{\circ}(p, r_p) ∩ X| ≤ r_p`. -/
theorem inv_card_openBallInSet_le_setPointRadius {X : Finset (EuclideanSpace ℝ (Fin d))}
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ X) :
    1 / ((openBallInSet X p (setPointRadius X p)).card : ℝ) ≤ setPointRadius X p :=
  inv_card_openIndexedBall_le_indexedPointRadius id hp

/-- The set of indices `{j : Fin n | ‖p - X j‖ ≤ r}` representing the closed ball
$B(p, r) \cap X$ for an $n$-tuple `X : Fin n → EuclideanSpace ℝ (Fin d)`. -/
noncomputable def ballIndices {n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d)) (r : ℝ) : Finset (Fin n) :=
  indexedBall Finset.univ X p r

/-- Definitional unfolding of `ballIndices`. -/
theorem ballIndices_def {n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    ballIndices X p r = Finset.univ.filter (fun j : Fin n ↦ ‖p - X j‖ ≤ r) := by
  rfl

/-- Bridge equality `ballIndices X p r = indexedBall Finset.univ X p r`. -/
theorem ballIndices_eq_indexedBall {n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    ballIndices X p r = indexedBall Finset.univ X p r := by
  rfl

/-- Membership characterization for `ballIndices`. -/
@[simp, grind =]
theorem mem_ballIndices_iff {n : ℕ} {X : Fin n → EuclideanSpace ℝ (Fin d)}
    {p : EuclideanSpace ℝ (Fin d)} {r : ℝ} {j : Fin n} :
    j ∈ ballIndices X p r ↔ ‖p - X j‖ ≤ r := by
  simp [ballIndices]

/-- The set of indices `{j : Fin n | ‖p - X j‖ < r}` representing the open ball
$B^{\circ}(p, r) \cap X$ for an $n$-tuple `X : Fin n → EuclideanSpace ℝ (Fin d)`. -/
noncomputable def openBallIndices {n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d)) (r : ℝ) : Finset (Fin n) :=
  openIndexedBall Finset.univ X p r

/-- Definitional unfolding of `openBallIndices`. -/
theorem openBallIndices_def {n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    openBallIndices X p r = Finset.univ.filter (fun j : Fin n ↦ ‖p - X j‖ < r) := by
  rfl

/-- Membership characterization for `openBallIndices`. -/
@[simp, grind =]
theorem mem_openBallIndices_iff {n : ℕ} {X : Fin n → EuclideanSpace ℝ (Fin d)}
    {p : EuclideanSpace ℝ (Fin d)} {r : ℝ} {j : Fin n} :
    j ∈ openBallIndices X p r ↔ ‖p - X j‖ < r := by
  simp [openBallIndices]

/-- The radius sum $\sum_{j \in B(p, r) \cap X} (r - \|p - X_j\|)$ for an $n$-tuple `X`. -/
noncomputable def tupleRadiusSum {n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d)) (r : ℝ) : ℝ :=
  indexedRadiusSum Finset.univ X p r

/-- Definitional unfolding of `tupleRadiusSum`. -/
theorem tupleRadiusSum_def {n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    tupleRadiusSum X p r = ∑ j ∈ ballIndices X p r, (r - ‖p - X j‖) := by
  rfl

/-- Bridge equality `tupleRadiusSum X p r = indexedRadiusSum Finset.univ X p r`. -/
theorem tupleRadiusSum_eq_indexedRadiusSum {n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    tupleRadiusSum X p r = indexedRadiusSum Finset.univ X p r := by
  rfl

/-- Existence and uniqueness of the radius $r_{X_i} > 0$ satisfying Equation (2) (`\label{eq:rdef}`)
for an $n$-tuple `X` and `i : Fin n`. -/
theorem existsUnique_pointRadius {n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    ∃! r : ℝ, 0 < r ∧ tupleRadiusSum X (X i) r = 1 :=
  existsUnique_indexedPointRadius X (Finset.mem_univ i)

/-- The local radius $r_p$ defined by Equation (2) (`\label{eq:rdef}`) for an $n$-tuple
`X : Fin n → EuclideanSpace ℝ (Fin d)`. -/
noncomputable def pointRadius {n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d)) : ℝ :=
  indexedPointRadius Finset.univ X p

/-- Definitional unfolding of `pointRadius`. -/
theorem pointRadius_def {n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d)) :
    pointRadius X p = sInf {r : ℝ | 0 < r ∧ tupleRadiusSum X p r = 1} := by
  rfl

/-- Bridge equality `pointRadius X p = indexedPointRadius Finset.univ X p`. -/
theorem pointRadius_eq_indexedPointRadius {n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d)) :
    pointRadius X p = indexedPointRadius Finset.univ X p := by
  rfl

/-- Positivity of `pointRadius X (X i)` for `i : Fin n`. -/
theorem pointRadius_pos {n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    0 < pointRadius X (X i) :=
  indexedPointRadius_pos X (Finset.mem_univ i)

/-- Nonnegativity of `pointRadius X p`. -/
theorem pointRadius_nonneg {n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d)) :
    0 ≤ pointRadius X p :=
  indexedPointRadius_nonneg Finset.univ X p

/-- Equation (2) (`\label{eq:rdef}`) for `pointRadius`: for `i : Fin n`,
$\sum_{j \in B(X_i, r_{X_i}) \cap X} (r_{X_i} - \|X_i - X_j\|) = 1$. -/
theorem tupleRadiusSum_pointRadius {n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    tupleRadiusSum X (X i) (pointRadius X (X i)) = 1 :=
  indexedRadiusSum_indexedPointRadius X (Finset.mem_univ i)

/-- Upper bound `pointRadius X (X i) ≤ 1` for `i : Fin n`. -/
theorem pointRadius_le_one {n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    pointRadius X (X i) ≤ 1 :=
  indexedPointRadius_le_one X (Finset.mem_univ i)

/-- When `X : Fin n → EuclideanSpace ℝ (Fin d)` has distinct points (`Function.Injective X`),
`pointRadius X p` coincides with `setPointRadius (Finset.univ.image X) p`. -/
theorem pointRadius_eq_setPointRadius_image {n : ℕ} {X : Fin n → EuclideanSpace ℝ (Fin d)}
    (hX : Function.Injective X) (p : EuclideanSpace ℝ (Fin d)) :
    pointRadius X p = setPointRadius (Finset.univ.image X) p := by
  classical
  rw [pointRadius_def, setPointRadius_def]
  congr 1
  ext r
  have hsum : tupleRadiusSum X p r = setRadiusSum (Finset.univ.image X) p r := by
    rw [tupleRadiusSum_eq_indexedRadiusSum, setRadiusSum,
      indexedRadiusSum_eq_sum_max, indexedRadiusSum_eq_sum_max,
      Finset.sum_image fun _ _ _ _ h ↦ hX h]
    rfl
  simp [hsum]

/-- **Lemma 2.1 (`\label{lem:intersection}`, tuple closed-ball form)**: every point `X i`
(`i : Fin n`) satisfies `1 / |B(X_i, r_{X_i}) ∩ X| ≤ r_{X_i}`. -/
theorem inv_card_ballIndices_le_pointRadius {n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (i : Fin n) :
    1 / ((ballIndices X (X i) (pointRadius X (X i))).card : ℝ) ≤ pointRadius X (X i) :=
  inv_card_indexedBall_le_indexedPointRadius X (Finset.mem_univ i)

/-- **Lemma 2.1 (`\label{lem:intersection}`, tuple open-ball form)**: every point `X i`
(`i : Fin n`) satisfies `1 / |B^{\circ}(X_i, r_{X_i}) ∩ X| ≤ r_{X_i}`. -/
theorem inv_card_openBallIndices_le_pointRadius {n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (i : Fin n) :
    1 / ((openBallIndices X (X i) (pointRadius X (X i))).card : ℝ) ≤ pointRadius X (X i) :=
  inv_card_openIndexedBall_le_indexedPointRadius X (Finset.mem_univ i)

end Papers.arxiv_2012_04488
