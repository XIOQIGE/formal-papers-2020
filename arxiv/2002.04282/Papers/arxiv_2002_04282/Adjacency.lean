module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexis Bès, Christian Choffrut, "Theories
   of real addition with and without a predicate for integers", arXiv:2002.04282 (v1),
   https://arxiv.org/abs/2002.04282, DOI: https://doi.org/10.23638/LMCS-17(2:18)2021. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Papers.arxiv_2002_04282.StrataBasic

/-!
# Safe Radii, Relative Strata, and Neighborhood Class Adjacency

Uniform safe radii, invariance and monotonicity of $\mathrm{Str}_X(x)$ under local translation
equivalence and safe balls, relative $(X, P)$-strata and $(X, P)$-singular points on affine
subspaces, and directional adjacency and open-segment structure of neighborhood equivalence classes
along lines, from Section 3 (second half) and Section 5 of Alexis Bès and Christian Choffrut,
*"Theories of real addition with and without a predicate for integers"* (`arXiv:2002.04282v1`),
under standard Lean axioms.

## Main declarations

- `IsSafeRadius`, `exists_isSafeRadius`: uniform safe radii for $\mathrm{Str}_X(x)$.
- `strataSubspace_eq_of_sameNeighborhood`, `halfPlaneUnionLine`,
  `strataSubspace_le_of_mem_ball_isSafeRadius`: invariance of $\mathrm{Str}_X(x)$ under $\sim_X$,
  counterexample to the converse, and inclusion $\mathrm{Str}_X(x) \le \mathrm{Str}_X(y)$ on safe
  balls.
- `IsRelStratumAt`, `IsRelSingularPoint`, `lowerHalfPlane`, `lowerHalfPlaneUnionVerticalAxis`:
  relative $(X, P)$-strata and $(X, P)$-singular points on an affine subspace $P$.
- `IsNeighborhoodClass`, `classStrataSubspace`, `classDim`, `IsPointDirAdjacent`,
  `IsClassDirAdjacent`, `unionAxes`: neighborhood classes, common strata $\mathrm{Str}_X(E)$,
  dimension $\dim_X(E)$, and directional $v$-adjacency.
- `classStrataSubspace_le_of_mem_closure`, `not_mem_classStrataSubspace_of_mem_closure_of_ne`,
  `classDim_lt_of_mem_closure_of_ne`: strata inclusion and dimension drop under adherence.
- `exists_openSegment_subset_neighborhoodClass`, `exists_openSegment_in_lineDir_inter_class`,
  `openSegment_boundary_left_adjacent`, `openSegment_boundary_right_adjacent`,
  `isOpen_lineDir_param_inter_class`, `lineDir_inter_class_eq_sUnion_disjoint_openSegments`:
  open-segment structure of $L_v(x) \cap E$, maximal pairwise disjoint open-segment decomposition,
  and boundary adjacency.

## Source correspondence

- Section 3 (`\label{sec:strata}`):
  - `\label{pr:uniform-radius}` and safe radius definition $\leftrightarrow$ `IsSafeRadius`,
    `exists_isSafeRadius`, `isSafeRadius_unitSquare_center`, `isSafeRadius_unitSquare_origin`,
    `isSafeRadius_unitSquare_bottomMidpoint`
  - `\label{le:sim-and-str}` and counterexample $\leftrightarrow$
    `strataSubspace_eq_of_sameNeighborhood`, `halfPlaneUnionLine`,
    `strataSubspace_halfPlaneUnionLine_eq`, `not_sameNeighborhood_halfPlaneUnionLine`
  - `\label{le:strx-subset-stry}` and `\label{ex:square3}` $\leftrightarrow$
    `strataSubspace_le_of_mem_ball_isSafeRadius`,
    `strataSubspace_unitSquare_lt_of_mem_ball_bottomMidpoint`,
    `strataSubspace_unitSquare_eq_of_mem_ball_bottomMidpoint`
  - `\label{de:H-singular}` and affine-restriction examples $\leftrightarrow$ `IsRelStratumAt`,
    `IsRelSingularPoint`, `isRelSingularPoint_lowerHalfPlane_origin`,
    `isSingularPoint_lowerHalfPlaneUnionVerticalAxis_origin`,
    `not_isRelSingularPoint_lowerHalfPlaneUnionVerticalAxis_origin`
- Section 5 (`\label{sec:neighborhoods}`):
  - Adjacency definition, `\label{le:congruence}`, and axes example $\leftrightarrow$
    `IsPointDirAdjacent`, `IsClassDirAdjacent`, `isPointDirAdjacent_of_mem_of_isClassDirAdjacent`,
    `eq_of_isClassDirAdjacent`, `unionAxes`, `isClassDirAdjacent_unionAxes_horizontal`,
    `isClassDirAdjacent_unionAxes_vertical`
  - `\label{le:adherence}`, `\label{lem:open-bis}`, `\label{cor:open-ter}` $\leftrightarrow$
    `classStrataSubspace_le_of_mem_closure`, `not_mem_classStrataSubspace_of_mem_closure_of_ne`,
    `classDim_lt_of_mem_closure_of_ne`, `exists_openSegment_subset_neighborhoodClass`,
    `exists_openSegment_in_lineDir_inter_class`, `openSegment_boundary_left_adjacent`,
    `openSegment_boundary_right_adjacent`, `isOpen_lineDir_param_inter_class`,
    `lineDir_inter_class_eq_sUnion_disjoint_openSegments`
-/

public section

namespace Papers.arxiv_2002_04282

variable {n : ℕ}

private lemma norm_fin2_lt_iff {t : Fin 2 → ℝ} {r : ℝ} (hr : 0 < r) :
    ‖t‖ < r ↔ |t 0| < r ∧ |t 1| < r := by
  simpa [Metric.mem_ball, dist_zero_right] using mem_ball_fin2_iff (w := t) (x := 0) hr

/-! ### Section 3.5: Uniform safe radius -/

/-- A positive real $r > 0$ is a safe radius for $x \in \mathbb{R}^n$ relative to
$X \subseteq \mathbb{R}^n$ if $B(x, r) \cap L_v(X \cap B(x, r)) \subseteq X$ holds simultaneously
for all $v \in \mathrm{Str}_X(x)$. -/
def IsSafeRadius (X : Set (Fin n → ℝ)) (x : Fin n → ℝ) (r : ℝ) : Prop :=
  0 < r ∧ ∀ v ∈ strataSubspace X x, Metric.ball x r ∩ lineHull v (X ∩ Metric.ball x r) ⊆ X

theorem isSafeRadius_def (X : Set (Fin n → ℝ)) (x : Fin n → ℝ) (r : ℝ) :
    IsSafeRadius X x r ↔
      0 < r ∧ ∀ v ∈ strataSubspace X x, Metric.ball x r ∩ lineHull v (X ∩ Metric.ball x r) ⊆ X := by
  rfl

@[grind =] theorem isSafeRadius_iff {X : Set (Fin n → ℝ)} {x : Fin n → ℝ} {r : ℝ} :
    IsSafeRadius X x r ↔
      0 < r ∧ ∀ v ∈ strataSubspace X x, Metric.ball x r ∩ lineHull v (X ∩ Metric.ball x r) ⊆ X := by
  rfl

theorem IsSafeRadius.pos {X : Set (Fin n → ℝ)} {x : Fin n → ℝ} {r : ℝ}
    (hr : IsSafeRadius X x r) : 0 < r := (isSafeRadius_iff.mp hr).1

/-- Any positive radius $0 < s \le r$ smaller than a safe radius $r$ is also a safe radius. -/
theorem IsSafeRadius.mono {X : Set (Fin n → ℝ)} {x : Fin n → ℝ} {r s : ℝ}
    (hr : IsSafeRadius X x r) (hs0 : 0 < s) (hsr : s ≤ r) : IsSafeRadius X x s :=
  isSafeRadius_iff.mpr ⟨hs0, fun v hv ↦
    ball_inter_lineHull_subset_mono hsr ((isSafeRadius_iff.mp hr).2 v hv)⟩

/-- At an $X$-singular point $x$, every positive real $r > 0$ is a safe radius. -/
theorem isSafeRadius_of_isSingularPoint {X : Set (Fin n → ℝ)} {x : Fin n → ℝ}
    (hx : IsSingularPoint X x) {r : ℝ} (hr : 0 < r) : IsSafeRadius X x r := by
  refine isSafeRadius_iff.mpr ⟨hr, fun v hv ↦ ?_⟩
  rw [isSingularPoint_iff.mp hx, Submodule.mem_bot] at hv; subst hv
  rintro z ⟨_, hz⟩
  rcases mem_lineHull_iff.mp hz with ⟨w, hw, α, rfl⟩
  simpa using hw.1

private theorem exists_common_radius_of_finset {X : Set (Fin n → ℝ)} {x : Fin n → ℝ}
    (s : Finset (Fin n → ℝ)) (hs : (s : Set (Fin n → ℝ)) ⊆ strataSubspace X x) :
    ∃ r : ℝ, ∃ hr : 0 < r, (s : Set (Fin n → ℝ)) ⊆ strataSubspaceAtRadius X x r hr := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨1, zero_lt_one, by simp⟩
  | insert v s _ ih =>
    have hvmem := hs (Finset.mem_coe.mpr (Finset.mem_insert_self v s))
    rw [SetLike.mem_coe, mem_strataSubspace_iff, isStratumAt_iff] at hvmem
    obtain ⟨r₁, hr₁, h₁⟩ := hvmem
    obtain ⟨r₂, hr₂, h₂⟩ :=
      ih (Set.Subset.trans (Finset.coe_subset.mpr (Finset.subset_insert v s)) hs)
    refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun w hw ↦ ?_⟩
    rw [Finset.coe_insert, Set.mem_insert_iff] at hw
    rcases hw with rfl | hws
    · exact strataSubspaceAtRadius_antitone hr₁ (lt_min hr₁ hr₂) (min_le_left _ _)
        ((mem_strataSubspaceAtRadius_iff hr₁).mpr h₁)
    · exact strataSubspaceAtRadius_antitone hr₂ (lt_min hr₁ hr₂) (min_le_right _ _) (h₂ hws)

/-- For every subset $X \subseteq \mathbb{R}^n$ and every point $x \in \mathbb{R}^n$, there exists a
safe radius $r > 0$ for $x$. -/
theorem exists_isSafeRadius (X : Set (Fin n → ℝ)) (x : Fin n → ℝ) :
    ∃ r > 0, IsSafeRadius X x r := by
  obtain ⟨s, hs⟩ := (strataSubspace X x).fg_top.mp Module.Finite.fg_top
  have hs_sub : (s : Set (Fin n → ℝ)) ⊆ strataSubspace X x := by
    rw [← hs]; exact Submodule.subset_span
  obtain ⟨r, hr, hsub⟩ := exists_common_radius_of_finset s hs_sub
  have hspan : strataSubspace X x ≤ strataSubspaceAtRadius X x r hr := by
    rw [← hs]; exact Submodule.span_le.mpr hsub
  exact ⟨r, hr, isSafeRadius_iff.mpr ⟨hr, fun v hv ↦
    (mem_strataSubspaceAtRadius_iff hr).mp (hspan hv)⟩⟩

/-- For the center `![1/2, 1/2]` of `unitSquare`, $r = 1/2$ is a safe radius. -/
theorem isSafeRadius_unitSquare_center :
    IsSafeRadius unitSquare ![1 / 2, 1 / 2] (1 / 2) := by
  refine isSafeRadius_iff.mpr ⟨by norm_num, fun v _ z ⟨hzball, _⟩ ↦ ?_⟩
  obtain ⟨hz0, hz1⟩ := (mem_ball_fin2_iff (by norm_num : (0 : ℝ) < 1 / 2)).mp hzball
  rw [abs_lt] at hz0 hz1; simp only [vec2_zero, vec2_one] at hz0 hz1
  exact mem_unitSquare_iff.mpr ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- For the singular vertex `![0, 0]` of `unitSquare`, every $r > 0$ is a safe radius. -/
theorem isSafeRadius_unitSquare_origin {r : ℝ} (hr : 0 < r) :
    IsSafeRadius unitSquare ![0, 0] r :=
  isSafeRadius_of_isSingularPoint isSingularPoint_unitSquare_origin hr

/-- For the bottom-edge midpoint `![1/2, 0]` of `unitSquare`, $r = 1/2$ is a safe radius. -/
theorem isSafeRadius_unitSquare_bottomMidpoint :
    IsSafeRadius unitSquare ![1 / 2, 0] (1 / 2) := by
  have hr : (0 : ℝ) < 1 / 2 := by norm_num
  refine isSafeRadius_iff.mpr ⟨hr, fun v hv z ⟨hzball, hzhull⟩ ↦ ?_⟩
  rw [strataSubspace_unitSquare_bottomMidpoint, mem_span_e0_iff] at hv
  obtain ⟨y, ⟨hyX, _⟩, α, rfl⟩ := mem_lineHull_iff.mp hzhull
  obtain ⟨hz0, _⟩ := (mem_ball_fin2_iff hr).mp hzball; rw [abs_lt] at hz0
  rw [mem_unitSquare_iff] at hyX ⊢
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hv, mul_zero,
    add_zero, vec2_zero] at hz0 ⊢
  exact ⟨⟨by linarith, by linarith⟩, hyX.2⟩

/-! ### Section 3.6: Invariance of strata under $\sim_X$ and counterexample to converse -/

/-- If $x \sim_X y$, every $X$-stratum at $x$ is an $X$-stratum at $y$. -/
theorem isStratumAt_of_sameNeighborhood {X : Set (Fin n → ℝ)} {x y v : Fin n → ℝ}
    (h : SameNeighborhood X x y) (hv : IsStratumAt X x v) : IsStratumAt X y v := by
  obtain ⟨r₁, hr₁, hxy⟩ := sameNeighborhood_iff.mp h
  obtain ⟨r₂, hr₂, hvx⟩ := isStratumAt_iff.mp hv
  let r := min r₁ r₂
  refine isStratumAt_iff.mpr ⟨r, lt_min hr₁ hr₂, fun z ⟨hzball, hzhull⟩ ↦ ?_⟩
  obtain ⟨w, ⟨hwX, hwball⟩, α, rfl⟩ := mem_lineHull_iff.mp hzhull
  have hwy : ‖w - y‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hwball
  have hzy : ‖w + α • v - y‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hzball
  have hwx_mem : x + (w - y) ∈ X :=
    (hxy (w - y) (lt_of_lt_of_le hwy (min_le_left _ _))).mpr (by
      have h1 : y + (w - y) = w := by abel
      rwa [h1])
  have hwx_ball : x + (w - y) ∈ Metric.ball x r₂ := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact lt_of_lt_of_le hwy (min_le_right _ _)
  have hzx_ball : x + (w - y) + α • v ∈ Metric.ball x r₂ := by
    have h1 : dist (x + (w - y) + α • v) x = ‖w + α • v - y‖ := by
      rw [dist_eq_norm]; congr 1; abel
    rw [Metric.mem_ball, h1]; exact lt_of_lt_of_le hzy (min_le_right _ _)
  have hzx_mem : x + (w - y) + α • v ∈ X :=
    hvx ⟨hzx_ball, mem_lineHull_iff.mpr ⟨x + (w - y), ⟨hwx_mem, hwx_ball⟩, α, rfl⟩⟩
  have hshift : x + (w - y) + α • v = x + (w + α • v - y) := by abel
  rw [hshift] at hzx_mem
  have hy_shift : y + (w + α • v - y) = w + α • v := by abel
  rw [← hy_shift]; exact (hxy (w + α • v - y) (lt_of_lt_of_le hzy (min_le_left _ _))).mp hzx_mem

/-- Points with the same $X$-neighborhood have identical strata subspaces:
$x \sim_X y \implies \mathrm{Str}_X(x) = \mathrm{Str}_X(y)$. -/
theorem strataSubspace_eq_of_sameNeighborhood {X : Set (Fin n → ℝ)} {x y : Fin n → ℝ}
    (h : SameNeighborhood X x y) : strataSubspace X x = strataSubspace X y := by
  ext v; simp only [mem_strataSubspace_iff]
  exact ⟨isStratumAt_of_sameNeighborhood h, isStratumAt_of_sameNeighborhood h.symm⟩

/-- Points with the same $X$-neighborhood have the same dimension $\dim_X(x) = \dim_X(y)$. -/
theorem pointDim_eq_of_sameNeighborhood {X : Set (Fin n → ℝ)} {x y : Fin n → ℝ}
    (h : SameNeighborhood X x y) : pointDim X x = pointDim X y := by
  rw [pointDim_def, pointDim_def, strataSubspace_eq_of_sameNeighborhood h]

/-- Singularity is invariant under $\sim_X$. -/
theorem isSingularPoint_iff_of_sameNeighborhood {X : Set (Fin n → ℝ)} {x y : Fin n → ℝ}
    (h : SameNeighborhood X x y) : IsSingularPoint X x ↔ IsSingularPoint X y := by
  rw [isSingularPoint_iff, isSingularPoint_iff, strataSubspace_eq_of_sameNeighborhood h]

/-- Nonsingularity is invariant under $\sim_X$. -/
theorem isNonsingularPoint_iff_of_sameNeighborhood {X : Set (Fin n → ℝ)} {x y : Fin n → ℝ}
    (h : SameNeighborhood X x y) : IsNonsingularPoint X x ↔ IsNonsingularPoint X y := by
  rw [isNonsingularPoint_iff, isNonsingularPoint_iff, strataSubspace_eq_of_sameNeighborhood h]

/-- The union of the lower closed half-plane and a horizontal line
$\{x \in \mathbb{R}^2 \mid x_1 \le 0 \lor x_1 = 1\}$, providing the counterexample to the
converse of `\label{le:sim-and-str}`. -/
def halfPlaneUnionLine : Set (Fin 2 → ℝ) := {x | x 1 ≤ 0} ∪ {x | x 1 = 1}

theorem halfPlaneUnionLine_def :
    halfPlaneUnionLine = {x : Fin 2 → ℝ | x 1 ≤ 0} ∪ {x : Fin 2 → ℝ | x 1 = 1} := by rfl

@[simp, grind =] theorem mem_halfPlaneUnionLine_iff {x : Fin 2 → ℝ} :
    x ∈ halfPlaneUnionLine ↔ x 1 ≤ 0 ∨ x 1 = 1 := by rfl

private theorem isStratumAt_halfPlaneUnionLine_of_snd_eq_zero {x v : Fin 2 → ℝ} (hv1 : v 1 = 0) :
    IsStratumAt halfPlaneUnionLine x v := by
  refine isStratumAt_iff.mpr ⟨1, zero_lt_one, fun z ⟨_, hzhull⟩ ↦ ?_⟩
  obtain ⟨y, ⟨hyX, _⟩, α, rfl⟩ := mem_lineHull_iff.mp hzhull
  simpa [mem_halfPlaneUnionLine_iff, hv1] using hyX

/-- At `![0, 0]`, the strata subspace of `halfPlaneUnionLine` is spanned by `![1, 0]`. -/
theorem strataSubspace_halfPlaneUnionLine_origin :
    strataSubspace halfPlaneUnionLine ![0, 0] = Submodule.span ℝ {![1, 0]} := by
  ext v; rw [mem_strataSubspace_iff, mem_span_e0_iff]
  refine ⟨fun hv ↦ ?_, isStratumAt_halfPlaneUnionLine_of_snd_eq_zero⟩
  obtain ⟨α, hα, hnorm, hpos, hneg⟩ := exists_pos_add_sub_smul_mem_of_isStratumAt (by simp) hv
  obtain ⟨_, hsmall⟩ := (norm_fin2_lt_iff (by norm_num : (0 : ℝ) < 1 / 2)).mp hnorm
  simp only [Pi.smul_apply, smul_eq_mul, abs_lt] at hsmall
  rw [mem_halfPlaneUnionLine_iff] at hpos hneg
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, vec2_one, zero_add, neg_mul] at hpos hneg
  rcases hpos with hp | hp
  · rcases hneg with hn | hn <;> nlinarith
  · linarith

/-- At `![0, 1]`, the strata subspace of `halfPlaneUnionLine` is also spanned by `![1, 0]`. -/
theorem strataSubspace_halfPlaneUnionLine_zero_one :
    strataSubspace halfPlaneUnionLine ![0, 1] = Submodule.span ℝ {![1, 0]} := by
  ext v; rw [mem_strataSubspace_iff, mem_span_e0_iff]
  refine ⟨fun hv ↦ ?_, isStratumAt_halfPlaneUnionLine_of_snd_eq_zero⟩
  obtain ⟨α, hα, hnorm, hpos, _⟩ := exists_pos_add_sub_smul_mem_of_isStratumAt (by simp) hv
  obtain ⟨_, hsmall⟩ := (norm_fin2_lt_iff (by norm_num : (0 : ℝ) < 1 / 2)).mp hnorm
  simp only [Pi.smul_apply, smul_eq_mul, abs_lt] at hsmall
  rw [mem_halfPlaneUnionLine_iff] at hpos
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, vec2_one] at hpos
  rcases hpos with hp | hp <;> nlinarith

/-- The points `![0, 0]` and `![0, 1]` have the same `halfPlaneUnionLine`-strata subspace. -/
theorem strataSubspace_halfPlaneUnionLine_eq :
    strataSubspace halfPlaneUnionLine ![0, 0] =
      strataSubspace halfPlaneUnionLine ![0, 1] := by
  rw [strataSubspace_halfPlaneUnionLine_origin, strataSubspace_halfPlaneUnionLine_zero_one]

/-- Although `![0, 0]` and `![0, 1]` have the same `halfPlaneUnionLine`-strata subspace, they do not
have the same `halfPlaneUnionLine`-neighborhood, refuting the converse of
`\label{le:sim-and-str}`. -/
theorem not_sameNeighborhood_halfPlaneUnionLine :
    ¬ SameNeighborhood halfPlaneUnionLine ![0, 0] ![0, 1] := by
  intro h; obtain ⟨r, hr, ht⟩ := sameNeighborhood_iff.mp h
  let δ := min (r / 2) (1 / 2); have hδ : 0 < δ := lt_min (half_pos hr) (by norm_num)
  have hδr : δ < r := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr)
  have hδ1 : δ ≤ 1 / 2 := min_le_right _ _
  have hnorm : ‖(![0, -δ] : Fin 2 → ℝ)‖ < r := by
    rw [norm_fin2_lt_iff hr]; simp [abs_of_pos hδ, hδr, hr]
  have h0 : (![0, 0] : Fin 2 → ℝ) + ![0, -δ] ∈ halfPlaneUnionLine := by
    simp [mem_halfPlaneUnionLine_iff, le_of_lt hδ]
  have h1 := (ht ![0, -δ] hnorm).mp h0
  simp only [mem_halfPlaneUnionLine_iff, Pi.add_apply, vec2_one] at h1
  rcases h1 with h1a | h1b <;> linarith

/-! ### Section 3.7: Strata inclusion in a safe ball -/

/-- If $r$ is a safe radius for $x \in \mathbb{R}^n$, then for every $y \in B(x, r)$ we have
$\mathrm{Str}_X(x) \le \mathrm{Str}_X(y)$. -/
theorem strataSubspace_le_of_mem_ball_isSafeRadius {X : Set (Fin n → ℝ)} {x y : Fin n → ℝ}
    {r : ℝ} (hr : IsSafeRadius X x r) (hy : y ∈ Metric.ball x r) :
    strataSubspace X x ≤ strataSubspace X y := by
  intro v hv; rw [Metric.mem_ball] at hy
  exact mem_strataSubspace_iff.mpr (isStratumAt_iff.mpr
    ⟨r - dist y x, sub_pos.mpr hy, ball_inter_lineHull_subset_of_ball_subset
      (fun z hz ↦ Metric.mem_ball.mpr (by linarith [Metric.mem_ball.mp hz, dist_triangle z y x]))
      ((isSafeRadius_iff.mp hr).2 v hv)⟩)

/-- If $r$ is a safe radius for $x$ and $y \in B(x, r)$, then $\dim_X(x) \le \dim_X(y)$. -/
theorem pointDim_le_of_mem_ball_isSafeRadius {X : Set (Fin n → ℝ)} {x y : Fin n → ℝ}
    {r : ℝ} (hr : IsSafeRadius X x r) (hy : y ∈ Metric.ball x r) :
    pointDim X x ≤ pointDim X y := by
  rw [pointDim_def, pointDim_def]
  exact Submodule.finrank_mono (strataSubspace_le_of_mem_ball_isSafeRadius hr hy)

/-- For any point $y \in B(![1/2, 0], 1/2)$ not lying on the bottom edge ($y_1 \ne 0$),
$\mathrm{Str}_{\mathrm{unitSquare}}(y) = \mathbb{R}^2$. -/
theorem strataSubspace_unitSquare_eq_top_of_mem_ball_bottomMidpoint {y : Fin 2 → ℝ}
    (hy : y ∈ Metric.ball (![1 / 2, 0] : Fin 2 → ℝ) (1 / 2)) (hy1 : y 1 ≠ 0) :
    strataSubspace unitSquare y = ⊤ := by
  obtain ⟨hy0, hy1_lt⟩ := (mem_ball_fin2_iff (by norm_num : (0 : ℝ) < 1 / 2)).mp hy
  rw [abs_lt] at hy0 hy1_lt; simp only [vec2_zero, vec2_one, sub_zero] at hy0 hy1_lt
  rcases lt_trichotomy (y 1) 0 with hneg | hy10 | hpos
  · refine strataSubspace_unitSquare_of_not_mem ?_
    rw [mem_unitSquare_iff]; intro h; linarith [h.2.1]
  · exact (hy1 hy10).elim
  · exact strataSubspace_unitSquare_of_interior ⟨by linarith, by linarith⟩ ⟨hpos, by linarith⟩

/-- For any point $y \in B(![1/2, 0], 1/2)$ off the bottom edge ($y_1 \ne 0$),
$\mathrm{Str}_{\mathrm{unitSquare}}(![1/2, 0]) < \mathrm{Str}_{\mathrm{unitSquare}}(y)$. -/
theorem strataSubspace_unitSquare_lt_of_mem_ball_bottomMidpoint {y : Fin 2 → ℝ}
    (hy : y ∈ Metric.ball (![1 / 2, 0] : Fin 2 → ℝ) (1 / 2)) (hy1 : y 1 ≠ 0) :
    strataSubspace unitSquare ![1 / 2, 0] < strataSubspace unitSquare y := by
  rw [strataSubspace_unitSquare_eq_top_of_mem_ball_bottomMidpoint hy hy1, lt_top_iff_ne_top]
  intro htop
  have hmem : (![0, 1] : Fin 2 → ℝ) ∈ strataSubspace unitSquare ![1 / 2, 0] := by
    rw [htop]; trivial
  rw [strataSubspace_unitSquare_bottomMidpoint, mem_span_e0_iff] at hmem; norm_num at hmem

/-- For any point $y \in B(![1/2, 0], 1/2)$ on the bottom edge ($y_1 = 0$),
$\mathrm{Str}_{\mathrm{unitSquare}}(y) = \mathrm{Str}_{\mathrm{unitSquare}}(![1/2, 0])$. -/
theorem strataSubspace_unitSquare_eq_of_mem_ball_bottomMidpoint {y : Fin 2 → ℝ}
    (hy : y ∈ Metric.ball (![1 / 2, 0] : Fin 2 → ℝ) (1 / 2)) (hy1 : y 1 = 0) :
    strataSubspace unitSquare y = strataSubspace unitSquare ![1 / 2, 0] := by
  obtain ⟨hy0, _⟩ := (mem_ball_fin2_iff (by norm_num : (0 : ℝ) < 1 / 2)).mp hy
  rw [abs_lt] at hy0; simp only [vec2_zero] at hy0
  rw [strataSubspace_unitSquare_of_bottomEdge ⟨by linarith, by linarith⟩ hy1,
    strataSubspace_unitSquare_bottomMidpoint]

/-! ### Section 3.8: Relative $(X, P)$-strata and $(X, P)$-singular points -/

/-- Given an affine subspace $P \subseteq \mathbb{R}^n$, a subset $X \subseteq \mathbb{R}^n$, and a
point $x \in P$, a nonzero vector $v \in P.\mathrm{direction}$ is an $(X, P)$-stratum at $x$ if
for all sufficiently small $s > 0$, $B(x, s) \cap L_v(X \cap B(x, s) \cap P) \subseteq X$. -/
def IsRelStratumAt (X : Set (Fin n → ℝ)) (P : AffineSubspace ℝ (Fin n → ℝ))
    (x v : Fin n → ℝ) : Prop :=
  x ∈ P ∧ v ∈ P.direction ∧ v ≠ 0 ∧
    ∃ r : ℝ, 0 < r ∧ ∀ s : ℝ, 0 < s → s ≤ r →
      Metric.ball x s ∩ lineHull v (X ∩ Metric.ball x s ∩ (P : Set (Fin n → ℝ))) ⊆ X

theorem isRelStratumAt_def (X : Set (Fin n → ℝ)) (P : AffineSubspace ℝ (Fin n → ℝ))
    (x v : Fin n → ℝ) :
    IsRelStratumAt X P x v ↔
      x ∈ P ∧ v ∈ P.direction ∧ v ≠ 0 ∧
        ∃ r : ℝ, 0 < r ∧ ∀ s : ℝ, 0 < s → s ≤ r →
          Metric.ball x s ∩ lineHull v (X ∩ Metric.ball x s ∩ (P : Set (Fin n → ℝ))) ⊆ X := by
  rfl

@[grind =] theorem isRelStratumAt_iff {X : Set (Fin n → ℝ)}
    {P : AffineSubspace ℝ (Fin n → ℝ)} {x v : Fin n → ℝ} :
    IsRelStratumAt X P x v ↔
      x ∈ P ∧ v ∈ P.direction ∧ v ≠ 0 ∧
        ∃ r : ℝ, 0 < r ∧ ∀ s : ℝ, 0 < s → s ≤ r →
          Metric.ball x s ∩ lineHull v (X ∩ Metric.ball x s ∩ (P : Set (Fin n → ℝ))) ⊆ X := by
  rfl

/-- A point $x \in P$ is $(X, P)$-singular if it has no $(X, P)$-stratum. -/
def IsRelSingularPoint (X : Set (Fin n → ℝ)) (P : AffineSubspace ℝ (Fin n → ℝ))
    (x : Fin n → ℝ) : Prop := x ∈ P ∧ ¬ ∃ v, IsRelStratumAt X P x v

theorem isRelSingularPoint_def (X : Set (Fin n → ℝ)) (P : AffineSubspace ℝ (Fin n → ℝ))
    (x : Fin n → ℝ) :
    IsRelSingularPoint X P x ↔ x ∈ P ∧ ¬ ∃ v, IsRelStratumAt X P x v := by rfl

@[grind =] theorem isRelSingularPoint_iff {X : Set (Fin n → ℝ)}
    {P : AffineSubspace ℝ (Fin n → ℝ)} {x : Fin n → ℝ} :
    IsRelSingularPoint X P x ↔ x ∈ P ∧ ¬ ∃ v, IsRelStratumAt X P x v := by rfl

/-- The vertical axis $P = \{x \in \mathbb{R}^2 \mid x_0 = 0\}$ as an affine subspace of
$\mathbb{R}^2$. -/
def verticalAxisSubspace : AffineSubspace ℝ (Fin 2 → ℝ) :=
  (Submodule.span ℝ ({![0, 1]} : Set (Fin 2 → ℝ))).toAffineSubspace

@[simp, grind =] theorem mem_verticalAxisSubspace_iff {x : Fin 2 → ℝ} :
    x ∈ verticalAxisSubspace ↔ x 0 = 0 := by
  change x ∈ Submodule.span ℝ ({![0, 1]} : Set (Fin 2 → ℝ)) ↔ x 0 = 0; exact mem_span_e1_iff

@[simp] theorem direction_verticalAxisSubspace :
    verticalAxisSubspace.direction = Submodule.span ℝ ({![0, 1]} : Set (Fin 2 → ℝ)) :=
  Submodule.toAffineSubspace_direction _

/-- The open lower half-plane $\{x \in \mathbb{R}^2 \mid x_1 < 0\}$. -/
def lowerHalfPlane : Set (Fin 2 → ℝ) := {x | x 1 < 0}

@[simp, grind =] theorem mem_lowerHalfPlane_iff {x : Fin 2 → ℝ} :
    x ∈ lowerHalfPlane ↔ x 1 < 0 := by rfl

/-- The origin `![0, 0]` is not `lowerHalfPlane`-singular, since `![1, 0]` is a stratum. -/
theorem isNonsingularPoint_lowerHalfPlane_origin :
    IsNonsingularPoint lowerHalfPlane ![0, 0] := by
  rw [isNonsingularPoint_iff_exists_ne_zero]
  refine ⟨![1, 0], mem_strataSubspace_iff.mpr (isStratumAt_iff.mpr
    ⟨1, zero_lt_one, fun z ⟨_, hzhull⟩ ↦ ?_⟩), fun h ↦ ?_⟩
  · obtain ⟨y, ⟨hyX, _⟩, α, rfl⟩ := mem_lineHull_iff.mp hzhull
    rw [mem_lowerHalfPlane_iff] at hyX ⊢; simpa using hyX
  · have h0 : (![1, 0] : Fin 2 → ℝ) 0 = (0 : Fin 2 → ℝ) 0 := by rw [h]
    norm_num at h0

/-- The origin `![0, 0]` is `(lowerHalfPlane, verticalAxisSubspace)`-singular. -/
theorem isRelSingularPoint_lowerHalfPlane_origin :
    IsRelSingularPoint lowerHalfPlane verticalAxisSubspace ![0, 0] := by
  rw [isRelSingularPoint_iff]
  refine ⟨by simp, ?_⟩
  rintro ⟨v, hv⟩
  obtain ⟨_, hvdir, hvne, r, hr, hsat⟩ := isRelStratumAt_iff.mp hv
  rw [direction_verticalAxisSubspace, mem_span_e1_iff] at hvdir
  have hv1 : v 1 ≠ 0 := fun hv1 ↦ hvne (fin2_ext hvdir hv1)
  let y : Fin 2 → ℝ := ![0, -(r / 2)]
  have hyX : y ∈ lowerHalfPlane := by simp [y, mem_lowerHalfPlane_iff, half_pos hr]
  have hyball : y ∈ Metric.ball (![0, 0] : Fin 2 → ℝ) r := by
    rw [mem_ball_fin2_iff hr]; simp [y, abs_of_pos (half_pos hr), half_lt_self hr, hr]
  have hyP : y ∈ (verticalAxisSubspace : Set (Fin 2 → ℝ)) := by
    change y ∈ verticalAxisSubspace; simp [y]
  have h0X := hsat r hr le_rfl ⟨Metric.mem_ball_self hr,
    mem_lineHull_iff.mpr ⟨y, ⟨⟨hyX, hyball⟩, hyP⟩, (r / 2) / v 1,
      fin2_ext (by simp [y, hvdir]) (by simp [y, div_mul_cancel₀ _ hv1])⟩⟩
  simp [mem_lowerHalfPlane_iff] at h0X

/-- Every nonzero point $x \in \mathrm{verticalAxisSubspace}$ admits `![0, 1]` as a
`(lowerHalfPlane, verticalAxisSubspace)`-stratum and is therefore not relatively singular. -/
theorem not_isRelSingularPoint_lowerHalfPlane_of_ne_origin {x : Fin 2 → ℝ}
    (hxP : x ∈ verticalAxisSubspace) (hx0 : x ≠ ![0, 0]) :
    ¬ IsRelSingularPoint lowerHalfPlane verticalAxisSubspace x := by
  rw [isRelSingularPoint_iff]
  intro hsing; apply hsing.2
  have hx1_ne : x 1 ≠ 0 := fun hx1 ↦ hx0 (fin2_ext (mem_verticalAxisSubspace_iff.mp hxP) hx1)
  refine ⟨![0, 1], isRelStratumAt_iff.mpr
    ⟨hxP, by rw [direction_verticalAxisSubspace, mem_span_e1_iff]; rfl, ?_,
      |x 1|, abs_pos.mpr hx1_ne, fun s hs0 hsr z ⟨hzball, hzhull⟩ ↦ ?_⟩⟩
  · intro h; have h1 : (![0, 1] : Fin 2 → ℝ) 1 = (0 : Fin 2 → ℝ) 1 := by rw [h]
    norm_num at h1
  · obtain ⟨y, ⟨⟨hyX, hyball⟩, _⟩, α, rfl⟩ := mem_lineHull_iff.mp hzhull
    obtain ⟨_, hy1⟩ := (mem_ball_fin2_iff hs0).mp hyball
    obtain ⟨_, hz1⟩ := (mem_ball_fin2_iff hs0).mp hzball
    rw [abs_lt] at hy1 hz1; rw [mem_lowerHalfPlane_iff] at hyX ⊢
    rcases lt_or_gt_of_ne hx1_ne with hneg | hpos
    · have h1 : s ≤ -x 1 := by simpa [abs_of_neg hneg] using hsr
      linarith
    · have h1 : s ≤ x 1 := by simpa [abs_of_pos hpos] using hsr
      linarith

/-- The union $\{x \in \mathbb{R}^2 \mid x_1 < 0 \lor x_0 = 0\}$ of the open lower half-plane
and the vertical axis. -/
def lowerHalfPlaneUnionVerticalAxis : Set (Fin 2 → ℝ) := {x | x 1 < 0 ∨ x 0 = 0}

@[simp, grind =] theorem mem_lowerHalfPlaneUnionVerticalAxis_iff {x : Fin 2 → ℝ} :
    x ∈ lowerHalfPlaneUnionVerticalAxis ↔ x 1 < 0 ∨ x 0 = 0 := by rfl

/-- The origin `![0, 0]` is `lowerHalfPlaneUnionVerticalAxis`-singular. -/
theorem isSingularPoint_lowerHalfPlaneUnionVerticalAxis_origin :
    IsSingularPoint lowerHalfPlaneUnionVerticalAxis ![0, 0] := by
  rw [isSingularPoint_iff, Submodule.eq_bot_iff]; intro v hv
  rw [mem_strataSubspace_iff] at hv
  have hv0 : v 0 = 0 := by
    by_contra hv0
    obtain ⟨α, hα, _, hpos, hneg⟩ := exists_pos_add_sub_smul_mem_of_isStratumAt (by simp) hv
    rw [mem_lowerHalfPlaneUnionVerticalAxis_iff] at hpos hneg
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      vec2_zero, vec2_one, zero_add, neg_mul] at hpos hneg
    have hαv0 : α * v 0 ≠ 0 := mul_ne_zero (ne_of_gt hα) hv0
    linarith [hpos.resolve_right hαv0, hneg.resolve_right (neg_ne_zero.mpr hαv0)]
  have hv1 : v 1 = 0 := by
    by_contra hv1; obtain ⟨r, hr, hsat⟩ := isStratumAt_iff.mp hv
    let y : Fin 2 → ℝ := ![r / 2, -(r / 2)]
    have hyX : y ∈ lowerHalfPlaneUnionVerticalAxis := by simp [y, half_pos hr]
    have hyball : y ∈ Metric.ball (![0, 0] : Fin 2 → ℝ) r := by
      rw [mem_ball_fin2_iff hr]; simp [y, abs_of_pos (half_pos hr), half_lt_self hr]
    let z : Fin 2 → ℝ := ![r / 2, r / 2]
    have hzball : z ∈ Metric.ball (![0, 0] : Fin 2 → ℝ) r := by
      rw [mem_ball_fin2_iff hr]; simp [z, abs_of_pos (half_pos hr), half_lt_self hr]
    have hzX := hsat ⟨hzball, mem_lineHull_iff.mpr ⟨y, ⟨hyX, hyball⟩, r / v 1,
      fin2_ext (by simp [z, y, hv0]) (by simp [z, y, div_mul_cancel₀ _ hv1]; ring)⟩⟩
    simp only [z, mem_lowerHalfPlaneUnionVerticalAxis_iff, vec2_zero, vec2_one] at hzX
    rcases hzX with h1 | h2 <;> linarith
  exact fin2_ext hv0 hv1

/-- The origin `![0, 0]` is not `(lowerHalfPlaneUnionVerticalAxis, verticalAxisSubspace)`-singular,
because `![0, 1]` is a relative stratum. -/
theorem not_isRelSingularPoint_lowerHalfPlaneUnionVerticalAxis_origin :
    ¬ IsRelSingularPoint lowerHalfPlaneUnionVerticalAxis verticalAxisSubspace ![0, 0] := by
  rw [isRelSingularPoint_iff]
  intro hsing; apply hsing.2
  refine ⟨![0, 1], isRelStratumAt_iff.mpr
    ⟨by simp, by rw [direction_verticalAxisSubspace, mem_span_e1_iff]; rfl,
      ?_, 1, zero_lt_one, fun s _ _ z ⟨_, hzhull⟩ ↦ ?_⟩⟩
  · intro h; have h1 : (![0, 1] : Fin 2 → ℝ) 1 = (0 : Fin 2 → ℝ) 1 := by rw [h]
    norm_num at h1
  · obtain ⟨y, ⟨⟨_, _⟩, hyP⟩, α, rfl⟩ := mem_lineHull_iff.mp hzhull
    rw [mem_lowerHalfPlaneUnionVerticalAxis_iff]
    exact Or.inr (by simp [mem_verticalAxisSubspace_iff.mp hyP])

/-! ### Section 5.1: Neighborhood classes, class strata, and directional adjacency -/

/-- A subset $E \subseteq \mathbb{R}^n$ is a $\sim_X$-neighborhood equivalence class if
$E = \mathrm{neighborhoodClass}\ X\ x$ for some $x \in \mathbb{R}^n$. -/
def IsNeighborhoodClass (X : Set (Fin n → ℝ)) (E : Set (Fin n → ℝ)) : Prop :=
  ∃ x, E = neighborhoodClass X x

theorem isNeighborhoodClass_def (X : Set (Fin n → ℝ)) (E : Set (Fin n → ℝ)) :
    IsNeighborhoodClass X E ↔ ∃ x, E = neighborhoodClass X x := by rfl

@[grind =] theorem isNeighborhoodClass_iff {X : Set (Fin n → ℝ)} {E : Set (Fin n → ℝ)} :
    IsNeighborhoodClass X E ↔ ∃ x, E = neighborhoodClass X x := by rfl

@[simp] theorem isNeighborhoodClass_neighborhoodClass (X : Set (Fin n → ℝ)) (x : Fin n → ℝ) :
    IsNeighborhoodClass X (neighborhoodClass X x) := isNeighborhoodClass_iff.mpr ⟨x, rfl⟩

theorem IsNeighborhoodClass.nonempty {X : Set (Fin n → ℝ)} {E : Set (Fin n → ℝ)}
    (hE : IsNeighborhoodClass X E) : E.Nonempty := by
  obtain ⟨x, rfl⟩ := isNeighborhoodClass_iff.mp hE; exact ⟨x, self_mem_neighborhoodClass X x⟩

theorem IsNeighborhoodClass.eq_neighborhoodClass_of_mem {X : Set (Fin n → ℝ)}
    {E : Set (Fin n → ℝ)} (hE : IsNeighborhoodClass X E) {x : Fin n → ℝ} (hx : x ∈ E) :
    E = neighborhoodClass X x := by
  obtain ⟨x₀, rfl⟩ := isNeighborhoodClass_iff.mp hE
  exact neighborhoodClass_eq_iff.mpr (mem_neighborhoodClass_iff.mp hx)

theorem IsNeighborhoodClass.sameNeighborhood_of_mem {X : Set (Fin n → ℝ)}
    {E : Set (Fin n → ℝ)} (hE : IsNeighborhoodClass X E) {x y : Fin n → ℝ}
    (hx : x ∈ E) (hy : y ∈ E) : SameNeighborhood X x y := by
  rw [hE.eq_neighborhoodClass_of_mem hx, mem_neighborhoodClass_iff] at hy; exact hy

theorem IsNeighborhoodClass.mem_of_sameNeighborhood {X : Set (Fin n → ℝ)}
    {E : Set (Fin n → ℝ)} (hE : IsNeighborhoodClass X E) {x y : Fin n → ℝ}
    (hx : x ∈ E) (hxy : SameNeighborhood X x y) : y ∈ E := by
  rw [hE.eq_neighborhoodClass_of_mem hx, mem_neighborhoodClass_iff]; exact hxy

/-- The common strata subspace $\mathrm{Str}_X(E) = \bigsqcup_{x \in E} \mathrm{Str}_X(x)$ of a
$\sim_X$-equivalence class $E$. -/
def classStrataSubspace (X : Set (Fin n → ℝ)) (E : Set (Fin n → ℝ)) :
    Submodule ℝ (Fin n → ℝ) := ⨆ x ∈ E, strataSubspace X x

theorem classStrataSubspace_def (X : Set (Fin n → ℝ)) (E : Set (Fin n → ℝ)) :
    classStrataSubspace X E = ⨆ x ∈ E, strataSubspace X x := by rfl

@[simp] theorem classStrataSubspace_neighborhoodClass (X : Set (Fin n → ℝ)) (x : Fin n → ℝ) :
    classStrataSubspace X (neighborhoodClass X x) = strataSubspace X x := by
  rw [classStrataSubspace_def]
  refine le_antisymm
    (iSup₂_le fun y hy ↦ by
      rw [strataSubspace_eq_of_sameNeighborhood (mem_neighborhoodClass_iff.mp hy)])
    (le_iSup₂_of_le x (self_mem_neighborhoodClass X x) le_rfl)

theorem IsNeighborhoodClass.classStrataSubspace_eq {X : Set (Fin n → ℝ)}
    {E : Set (Fin n → ℝ)} (hE : IsNeighborhoodClass X E) {x : Fin n → ℝ} (hx : x ∈ E) :
    classStrataSubspace X E = strataSubspace X x := by
  rw [hE.eq_neighborhoodClass_of_mem hx, classStrataSubspace_neighborhoodClass]

/-- The common dimension $\dim_X(E) = \mathrm{finrank}_{\mathbb{R}}(\mathrm{Str}_X(E))$ of a
$\sim_X$-equivalence class $E$. -/
noncomputable def classDim (X : Set (Fin n → ℝ)) (E : Set (Fin n → ℝ)) : ℕ :=
  Module.finrank ℝ (classStrataSubspace X E)

theorem classDim_def (X : Set (Fin n → ℝ)) (E : Set (Fin n → ℝ)) :
    classDim X E = Module.finrank ℝ (classStrataSubspace X E) := by rfl

@[simp] theorem classDim_neighborhoodClass (X : Set (Fin n → ℝ)) (x : Fin n → ℝ) :
    classDim X (neighborhoodClass X x) = pointDim X x := by
  rw [classDim_def, classStrataSubspace_neighborhoodClass, pointDim_def]

theorem IsNeighborhoodClass.classDim_eq {X : Set (Fin n → ℝ)} {E : Set (Fin n → ℝ)}
    (hE : IsNeighborhoodClass X E) {x : Fin n → ℝ} (hx : x ∈ E) :
    classDim X E = pointDim X x := by
  rw [hE.eq_neighborhoodClass_of_mem hx, classDim_neighborhoodClass]

/-- A point $y \in \mathbb{R}^n$ is $v$-adjacent to $E \subseteq \mathbb{R}^n$ if there exists
$\varepsilon > 0$ such that $y + \alpha v \in E$ for all $0 < \alpha \le \varepsilon$. -/
def IsPointDirAdjacent (E : Set (Fin n → ℝ)) (v y : Fin n → ℝ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ α : ℝ, 0 < α → α ≤ ε → y + α • v ∈ E

theorem isPointDirAdjacent_def (E : Set (Fin n → ℝ)) (v y : Fin n → ℝ) :
    IsPointDirAdjacent E v y ↔ ∃ ε : ℝ, 0 < ε ∧ ∀ α : ℝ, 0 < α → α ≤ ε → y + α • v ∈ E := by
  rfl

@[grind =] theorem isPointDirAdjacent_iff {E : Set (Fin n → ℝ)} {v y : Fin n → ℝ} :
    IsPointDirAdjacent E v y ↔ ∃ ε : ℝ, 0 < ε ∧ ∀ α : ℝ, 0 < α → α ≤ ε → y + α • v ∈ E := by
  rfl

/-- A class $F \subseteq \mathbb{R}^n$ is $v$-adjacent to $E \subseteq \mathbb{R}^n$ if there
exists a point $y \in F$ that is $v$-adjacent to $E$. -/
def IsClassDirAdjacent (F E : Set (Fin n → ℝ)) (v : Fin n → ℝ) : Prop :=
  ∃ y ∈ F, IsPointDirAdjacent E v y

theorem isClassDirAdjacent_def (F E : Set (Fin n → ℝ)) (v : Fin n → ℝ) :
    IsClassDirAdjacent F E v ↔ ∃ y ∈ F, IsPointDirAdjacent E v y := by rfl

@[grind =] theorem isClassDirAdjacent_iff {F E : Set (Fin n → ℝ)} {v : Fin n → ℝ} :
    IsClassDirAdjacent F E v ↔ ∃ y ∈ F, IsPointDirAdjacent E v y := by rfl

/-- If $y \sim_X z$, then for all sufficiently small displacements $\alpha v$, we have
$y + \alpha v \sim_X z + \alpha v$. -/
theorem sameNeighborhood_add_smul_of_sameNeighborhood {X : Set (Fin n → ℝ)}
    {y z : Fin n → ℝ} (hyz : SameNeighborhood X y z) (v : Fin n → ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ α : ℝ, 0 < α → α ≤ ε → SameNeighborhood X (y + α • v) (z + α • v) := by
  obtain ⟨r, hr, ht⟩ := sameNeighborhood_iff.mp hyz
  refine ⟨r / (2 * (‖v‖ + 1)), by positivity, fun α hα0 hαε ↦
    sameNeighborhood_iff.mpr ⟨r / 2, half_pos hr, fun u hu ↦ ?_⟩⟩
  have hαv : ‖α • v‖ < r / 2 := norm_smul_lt_half_of_le hr (le_of_lt hα0) hαε
  have hsum : ‖α • v + u‖ < r := by linarith [norm_add_le (α • v) u]
  simpa [add_assoc] using ht (α • v + u) hsum

/-- If the $\sim_X$-class $F$ is $v$-adjacent to the $\sim_X$-class $E$, then every element
$z \in F$ is $v$-adjacent to $E$ (`\label{le:congruence}`, Part 1). -/
theorem isPointDirAdjacent_of_mem_of_isClassDirAdjacent {X : Set (Fin n → ℝ)}
    {F E : Set (Fin n → ℝ)} {v z : Fin n → ℝ}
    (hF : IsNeighborhoodClass X F) (hE : IsNeighborhoodClass X E)
    (hAdj : IsClassDirAdjacent F E v) (hz : z ∈ F) :
    IsPointDirAdjacent E v z := by
  obtain ⟨y, hyF, hyAdj⟩ := isClassDirAdjacent_iff.mp hAdj
  obtain ⟨ε₁, hε₁, hyAdj'⟩ := isPointDirAdjacent_iff.mp hyAdj
  obtain ⟨ε₂, hε₂, hshift⟩ :=
    sameNeighborhood_add_smul_of_sameNeighborhood (hF.sameNeighborhood_of_mem hyF hz) v
  refine isPointDirAdjacent_iff.mpr ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun α hα0 hα ↦ ?_⟩
  exact hE.mem_of_sameNeighborhood
    (hyAdj' α hα0 (le_trans hα (min_le_left _ _)))
    (hshift α hα0 (le_trans hα (min_le_right _ _)))

/-- For any $\sim_X$-class $F$ and direction $v$, there exists at most one $\sim_X$-class $E$ such
that $F$ is $v$-adjacent to $E$ (`\label{le:congruence}`, Part 2). -/
theorem eq_of_isClassDirAdjacent {X : Set (Fin n → ℝ)}
    {F E₁ E₂ : Set (Fin n → ℝ)} {v : Fin n → ℝ}
    (hF : IsNeighborhoodClass X F) (hE₁ : IsNeighborhoodClass X E₁)
    (hE₂ : IsNeighborhoodClass X E₂)
    (h₁ : IsClassDirAdjacent F E₁ v) (h₂ : IsClassDirAdjacent F E₂ v) : E₁ = E₂ := by
  obtain ⟨y, hyF, hy₁⟩ := isClassDirAdjacent_iff.mp h₁
  obtain ⟨ε₁, hε₁, hy₁'⟩ := isPointDirAdjacent_iff.mp hy₁
  obtain ⟨ε₂, hε₂, hy₂'⟩ :=
    isPointDirAdjacent_iff.mp (isPointDirAdjacent_of_mem_of_isClassDirAdjacent hF hE₂ h₂ hyF)
  let α := min ε₁ ε₂; have hα : 0 < α := lt_min hε₁ hε₂
  rw [hE₁.eq_neighborhoodClass_of_mem (hy₁' α hα (min_le_left _ _)),
    hE₂.eq_neighborhoodClass_of_mem (hy₂' α hα (min_le_right _ _))]

/-- If $B(x, r) \cap L_v(X \cap B(x, r)) \subseteq X$, then every point $w \in L_v(x) \cap B(x, r)$
has the same $X$-neighborhood as $x$ ($x \sim_X w$). -/
theorem sameNeighborhood_of_mem_lineDir_of_mem_ball {X : Set (Fin n → ℝ)}
    {x w v : Fin n → ℝ} {r : ℝ}
    (hv : Metric.ball x r ∩ lineHull v (X ∩ Metric.ball x r) ⊆ X)
    (hw : w ∈ lineDir v x) (hball : w ∈ Metric.ball x r) :
    SameNeighborhood X x w := by
  obtain ⟨α, rfl⟩ := mem_lineDir_iff.mp hw; rw [Metric.mem_ball] at hball
  let t := r - dist (x + α • v) x
  refine sameNeighborhood_iff.mpr ⟨t, sub_pos.mpr hball, fun u hu ↦ ?_⟩
  have hxu : x + u ∈ Metric.ball x r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact lt_of_lt_of_le hu (sub_le_self r dist_nonneg)
  have hwu : (x + u) + α • v ∈ Metric.ball x r := by
    rw [Metric.mem_ball]
    have htri := dist_triangle (x + u + α • v) (x + α • v) x
    have hdu : dist (x + u + α • v) (x + α • v) = ‖u‖ := by rw [dist_eq_norm]; congr 1; abel
    linarith
  have hiff := ball_inter_lineHull_subset_iff.mp hv (x + u) hxu α hwu
  have hcomm : x + u + α • v = x + α • v + u := by abel
  rwa [hcomm] at hiff

/-- Every $\sim_X$-class $E$ is $v$-adjacent to itself along any stratum direction
$v \in \mathrm{Str}_X(E)$. -/
theorem isClassDirAdjacent_self {X : Set (Fin n → ℝ)} {E : Set (Fin n → ℝ)} {v : Fin n → ℝ}
    (hE : IsNeighborhoodClass X E) (hv : v ∈ classStrataSubspace X E) :
    IsClassDirAdjacent E E v := by
  obtain ⟨x, rfl⟩ := isNeighborhoodClass_iff.mp hE
  rw [classStrataSubspace_neighborhoodClass, mem_strataSubspace_iff, isStratumAt_iff] at hv
  obtain ⟨r, hr, hsat⟩ := hv
  refine isClassDirAdjacent_iff.mpr ⟨x, self_mem_neighborhoodClass X x,
    isPointDirAdjacent_iff.mpr ⟨r / (2 * (‖v‖ + 1)), by positivity,
      fun α hα0 hαε ↦ mem_neighborhoodClass_iff.mpr
        (sameNeighborhood_of_mem_lineDir_of_mem_ball hsat (add_smul_mem_lineDir v x α) ?_)⟩⟩
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
  exact lt_trans (norm_smul_lt_half_of_le hr (le_of_lt hα0) hαε) (half_lt_self hr)

/-- The union of the two coordinate axes $\{x \in \mathbb{R}^2 \mid x_0 = 0 \lor x_1 = 0\}$. -/
def unionAxes : Set (Fin 2 → ℝ) := {x | x 0 = 0 ∨ x 1 = 0}

@[simp, grind =] theorem mem_unionAxes_iff {x : Fin 2 → ℝ} :
    x ∈ unionAxes ↔ x 0 = 0 ∨ x 1 = 0 := by rfl

private theorem ball_subset_compl_unionAxes {x : Fin 2 → ℝ} (hx0 : x 0 ≠ 0) (hx1 : x 1 ≠ 0) :
    ∃ r > 0, Metric.ball x r ⊆ unionAxesᶜ := by
  let r := min |x 0| |x 1|
  have hr : 0 < r := lt_min (abs_pos.mpr hx0) (abs_pos.mpr hx1)
  refine ⟨r, hr, fun w hw hwX ↦ ?_⟩
  obtain ⟨hw0, hw1⟩ := (mem_ball_fin2_iff hr).mp hw
  have hr0 : r ≤ |x 0| := min_le_left _ _; have hr1 : r ≤ |x 1| := min_le_right _ _
  rcases mem_unionAxes_iff.mp hwX with h0 | h1
  · rw [h0, zero_sub, abs_neg] at hw0; linarith
  · rw [h1, zero_sub, abs_neg] at hw1; linarith

/-- Any point $x \in \mathbb{R}^2$ with $x_0 \ne 0$ and $x_1 \ne 0$ belongs to the
`unionAxes`-neighborhood class of `![1, 1]`. -/
theorem mem_neighborhoodClass_unionAxes_one_one {x : Fin 2 → ℝ}
    (hx0 : x 0 ≠ 0) (hx1 : x 1 ≠ 0) :
    x ∈ neighborhoodClass unionAxes ![1, 1] := by
  obtain ⟨r₁, hr₁, h₁⟩ := ball_subset_compl_unionAxes (x := ![1, 1]) one_ne_zero one_ne_zero
  obtain ⟨r₂, hr₂, h₂⟩ := ball_subset_compl_unionAxes hx0 hx1
  exact mem_neighborhoodClass_iff.mpr (sameNeighborhood_of_ball_subset_compl hr₁ hr₂ h₁ h₂)

/-- The punctured horizontal axis class `neighborhoodClass unionAxes ![1, 0]` is
`![1, 1]`-adjacent to the open complement class `neighborhoodClass unionAxes ![1, 1]`. -/
theorem isClassDirAdjacent_unionAxes_horizontal :
    IsClassDirAdjacent
      (neighborhoodClass unionAxes ![1, 0])
      (neighborhoodClass unionAxes ![1, 1]) ![1, 1] :=
  isClassDirAdjacent_iff.mpr ⟨![1, 0], self_mem_neighborhoodClass unionAxes ![1, 0],
    isPointDirAdjacent_iff.mpr ⟨1, zero_lt_one, fun _ hα0 _ ↦
      mem_neighborhoodClass_unionAxes_one_one (by simp; linarith) (by simp [ne_of_gt hα0])⟩⟩

/-- The punctured vertical axis class `neighborhoodClass unionAxes ![0, 1]` is also
`![1, 1]`-adjacent to the open complement class `neighborhoodClass unionAxes ![1, 1]`. -/
theorem isClassDirAdjacent_unionAxes_vertical :
    IsClassDirAdjacent
      (neighborhoodClass unionAxes ![0, 1])
      (neighborhoodClass unionAxes ![1, 1]) ![1, 1] :=
  isClassDirAdjacent_iff.mpr ⟨![0, 1], self_mem_neighborhoodClass unionAxes ![0, 1],
    isPointDirAdjacent_iff.mpr ⟨1, zero_lt_one, fun _ hα0 _ ↦
      mem_neighborhoodClass_unionAxes_one_one (by simp [ne_of_gt hα0]) (by simp; linarith)⟩⟩

/-- The punctured horizontal and vertical axis classes of `unionAxes` are distinct. -/
theorem neighborhoodClass_unionAxes_horizontal_ne_vertical :
    neighborhoodClass unionAxes ![1, 0] ≠ neighborhoodClass unionAxes ![0, 1] := by
  intro h; obtain ⟨r, hr, ht⟩ := sameNeighborhood_iff.mp (neighborhoodClass_eq_iff.mp h)
  let δ := min (r / 2) (1 / 2); have hδ : 0 < δ := lt_min (half_pos hr) (by norm_num)
  have hδr : δ < r := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr)
  have hnorm : ‖(![δ, 0] : Fin 2 → ℝ)‖ < r := by
    rw [norm_fin2_lt_iff hr]; simp [abs_of_pos hδ, hδr, hr]
  have h2 := (ht ![δ, 0] hnorm).mp (mem_unionAxes_iff.mpr (Or.inr (by simp)))
  simp only [mem_unionAxes_iff, Pi.add_apply, vec2_zero, vec2_one, zero_add, add_zero] at h2
  rcases h2 with ha | hb <;> linarith

/-! ### Section 5.2: Adherence along lines, open segments, and boundary adjacency -/

/-- If $y$ is $v$-adjacent to $E$, then $y$ lies in the topological closure of $L_v(y) \cap E$. -/
theorem IsPointDirAdjacent.mem_closure_lineDir_inter {E : Set (Fin n → ℝ)} {v y : Fin n → ℝ}
    (h : IsPointDirAdjacent E v y) : y ∈ closure (lineDir v y ∩ E) := by
  obtain ⟨ε, hε, hadj⟩ := isPointDirAdjacent_iff.mp h
  rw [Metric.mem_closure_iff]; intro r hr
  let α := min ε (r / (2 * (‖v‖ + 1))); have hα : 0 < α := lt_min hε (by positivity)
  refine ⟨y + α • v, ⟨add_smul_mem_lineDir v y α, hadj α hα (min_le_left _ _)⟩, ?_⟩
  rw [dist_eq_norm, sub_add_cancel_left, norm_neg]
  exact lt_trans (norm_smul_lt_half_of_le hr (le_of_lt hα) (min_le_right _ _)) (half_lt_self hr)

/-- If $E, F$ are $\sim_X$-classes and $y \in F$ lies in the closure of $L_v(y) \cap E$, then
$\mathrm{Str}_X(F) \le \mathrm{Str}_X(E)$ (`\label{le:adherence}`, Part 1). -/
theorem classStrataSubspace_le_of_mem_closure {X : Set (Fin n → ℝ)}
    {E F : Set (Fin n → ℝ)} {v y : Fin n → ℝ}
    (hE : IsNeighborhoodClass X E) (hF : IsNeighborhoodClass X F)
    (hyF : y ∈ F) (hycl : y ∈ closure (lineDir v y ∩ E)) :
    classStrataSubspace X F ≤ classStrataSubspace X E := by
  obtain ⟨r, hr, hsafe⟩ := exists_isSafeRadius X y
  obtain ⟨y', ⟨_, hy'E⟩, hy'dist⟩ := Metric.mem_closure_iff.mp hycl r hr
  have hy'ball : y' ∈ Metric.ball y r := by rwa [Metric.mem_ball, dist_comm]
  rw [hF.classStrataSubspace_eq hyF, hE.classStrataSubspace_eq hy'E]
  exact strataSubspace_le_of_mem_ball_isSafeRadius hsafe hy'ball

/-- If $E, F$ are distinct $\sim_X$-classes and $y \in F$ lies in the closure of $L_v(y) \cap E$,
then $v \notin \mathrm{Str}_X(F)$ (`\label{le:adherence}`, Part 2). -/
theorem not_mem_classStrataSubspace_of_mem_closure_of_ne {X : Set (Fin n → ℝ)}
    {E F : Set (Fin n → ℝ)} {v y : Fin n → ℝ}
    (hE : IsNeighborhoodClass X E) (hF : IsNeighborhoodClass X F)
    (hyF : y ∈ F) (hycl : y ∈ closure (lineDir v y ∩ E)) (hEF : E ≠ F) :
    v ∉ classStrataSubspace X F := by
  rw [hF.classStrataSubspace_eq hyF, mem_strataSubspace_iff, isStratumAt_iff]
  rintro ⟨r, hr, hsat⟩
  obtain ⟨y', ⟨hy'line, hy'E⟩, hy'dist⟩ := Metric.mem_closure_iff.mp hycl r hr
  have hy'ball : y' ∈ Metric.ball y r := by rwa [Metric.mem_ball, dist_comm]
  have hsim := sameNeighborhood_of_mem_lineDir_of_mem_ball hsat hy'line hy'ball
  apply hEF
  rw [hE.eq_neighborhoodClass_of_mem hy'E, hF.eq_neighborhoodClass_of_mem hyF,
    neighborhoodClass_eq_iff]
  exact hsim.symm

/-- If $E, F$ are distinct $\sim_X$-classes, $v \in \mathrm{Str}_X(E)$, and $y \in F$ lies in the
closure of $L_v(y) \cap E$, then $\dim_X(F) < \dim_X(E)$ (`\label{le:adherence}`, Part 3). -/
theorem classDim_lt_of_mem_closure_of_ne {X : Set (Fin n → ℝ)}
    {E F : Set (Fin n → ℝ)} {v y : Fin n → ℝ}
    (hE : IsNeighborhoodClass X E) (hF : IsNeighborhoodClass X F)
    (hv : v ∈ classStrataSubspace X E)
    (hyF : y ∈ F) (hycl : y ∈ closure (lineDir v y ∩ E)) (hEF : E ≠ F) :
    classDim X F < classDim X E := by
  have hle := classStrataSubspace_le_of_mem_closure hE hF hyF hycl
  have hnot := not_mem_classStrataSubspace_of_mem_closure_of_ne hE hF hyF hycl hEF
  rw [classDim_def, classDim_def]
  exact Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hle fun heq ↦ hnot (heq ▸ hv))

lemma mem_openSegment_lineDir {y v : Fin n → ℝ} {α β t : ℝ}
    (hα : -α < t) (hβ : t < β) :
    y + t • v ∈ openSegment ℝ (y - α • v) (y + β • v) := by
  have hsum_pos : 0 < α + β := by linarith
  have hne : α + β ≠ 0 := ne_of_gt hsum_pos
  let a := (β - t) / (α + β); let b := (t + α) / (α + β)
  refine ⟨a, b, div_pos (by linarith) hsum_pos, div_pos (by linarith) hsum_pos, ?_, ?_⟩
  · dsimp [a, b]; field_simp [hne]; ring
  · ext j; change a * (y j - α * v j) + b * (y j + β * v j) = y j + t * v j
    dsimp [a, b]; field_simp [hne]; ring

/-- For any $\sim_X$-class $E$, nonzero stratum $v \in \mathrm{Str}_X(E) \setminus \{0\}$, and
$y \in L_v(x) \cap E$, there exist $\alpha, \beta > 0$ such that the open segment
$(y - \alpha v, y + \beta v)$ contains $y$ and is contained in $L_v(x) \cap E$
(`\label{cor:open-ter}`, Part 1). -/
theorem exists_openSegment_in_lineDir_inter_class {X : Set (Fin n → ℝ)}
    {E : Set (Fin n → ℝ)} {x y v : Fin n → ℝ}
    (hE : IsNeighborhoodClass X E) (hv : v ∈ classStrataSubspace X E) (hv0 : v ≠ 0)
    (hy : y ∈ lineDir v x ∩ E) :
    ∃ α : ℝ, 0 < α ∧ ∃ β : ℝ, 0 < β ∧
      y ∈ openSegment ℝ (y - α • v) (y + β • v) ∧
        openSegment ℝ (y - α • v) (y + β • v) ⊆ lineDir v x ∩ E := by
  have hvy : v ∈ strataSubspace X y := by rwa [← hE.classStrataSubspace_eq hy.2]
  rw [mem_strataSubspace_iff, isStratumAt_iff] at hvy
  obtain ⟨r, hr, hsat⟩ := hvy; have hv_norm : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  let ε := r / (2 * ‖v‖); have hε : 0 < ε := div_pos hr (mul_pos zero_lt_two hv_norm)
  refine ⟨ε, hε, ε, hε, ?_, ?_⟩
  · simpa using mem_openSegment_lineDir (y := y) (v := v) (t := 0) (neg_lt_zero.mpr hε) hε
  · rintro w ⟨a, b, ha, hb, hab, rfl⟩
    have hw_eq : a • (y - ε • v) + b • (y + ε • v) = y + ((b - a) * ε) • v := by
      have h1 : a • y + b • y = y := by rw [← add_smul, hab, one_smul]
      calc
        a • (y - ε • v) + b • (y + ε • v)
          = (a • y + b • y) + (b • ε • v - a • ε • v) := by
            ext j; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
        _ = y + ((b - a) * ε) • v := by
          rw [h1, smul_smul, smul_smul, ← sub_smul]; congr 2; ring
    have hw_line : a • (y - ε • v) + b • (y + ε • v) ∈ lineDir v x := by
      rw [← lineDir_eq_of_mem hy.1, hw_eq]; exact add_smul_mem_lineDir v y ((b - a) * ε)
    refine ⟨hw_line, ?_⟩
    rw [hE.eq_neighborhoodClass_of_mem hy.2, mem_neighborhoodClass_iff, hw_eq]
    refine sameNeighborhood_of_mem_lineDir_of_mem_ball hsat
      (add_smul_mem_lineDir v y ((b - a) * ε)) ?_
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_mul, abs_of_pos hε]
    have hba : |b - a| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have h1 : |b - a| * ε * ‖v‖ ≤ 1 * ε * ‖v‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hba (le_of_lt hε)) (norm_nonneg _)
    have h2 : 1 * ε * ‖v‖ = r / 2 := by
      dsimp [ε]; have hne : ‖v‖ ≠ 0 := ne_of_gt hv_norm; field_simp [hne]
    linarith [half_lt_self hr]

/-- For any point $x \in \mathbb{R}^n$ and nonzero stratum
$v \in \mathrm{Str}_X(x) \setminus \{0\}$, there exist $y, z \in L_v(x)$ such that
$x \in \mathrm{openSegment}\ \mathbb{R}\ y\ z$ and
$\mathrm{openSegment}\ \mathbb{R}\ y\ z \subseteq \mathrm{neighborhoodClass}\ X\ x$
(`\label{lem:open-bis}`). -/
theorem exists_openSegment_subset_neighborhoodClass {X : Set (Fin n → ℝ)}
    {x v : Fin n → ℝ} (hv : v ∈ strataSubspace X x) (hv0 : v ≠ 0) :
    ∃ y ∈ lineDir v x, ∃ z ∈ lineDir v x,
      x ∈ openSegment ℝ y z ∧ openSegment ℝ y z ⊆ neighborhoodClass X x := by
  have hvE : v ∈ classStrataSubspace X (neighborhoodClass X x) := by
    rwa [classStrataSubspace_neighborhoodClass]
  obtain ⟨α, _, β, _, hxseg, hsub⟩ :=
    exists_openSegment_in_lineDir_inter_class
      (isNeighborhoodClass_neighborhoodClass X x) hvE hv0
      ⟨self_mem_lineDir v x, self_mem_neighborhoodClass X x⟩
  exact ⟨x - α • v, mem_lineDir_iff.mpr ⟨-α, by rw [neg_smul, ← sub_eq_add_neg]⟩,
    x + β • v, add_smul_mem_lineDir v x β, hxseg,
    Set.Subset.trans hsub Set.inter_subset_right⟩

/-- Left boundary adjacency (`\label{cor:open-ter}`): if $(y - \alpha v, y + \beta v) \subseteq E$
($\alpha, \beta > 0$) for a $\sim_X$-class $E$ and $v \in \mathrm{Str}_X(E)$, and the left endpoint
$y - \alpha v \notin E$, then $F = \mathrm{neighborhoodClass}\ X\ (y - \alpha v)$ satisfies
$F \ne E$, $F$ is $v$-adjacent to $E$, $v \notin \mathrm{Str}_X(F)$, and $\dim_X(F) < \dim_X(E)$. -/
theorem openSegment_boundary_left_adjacent {X : Set (Fin n → ℝ)}
    {E : Set (Fin n → ℝ)} {y v : Fin n → ℝ} {α β : ℝ}
    (hE : IsNeighborhoodClass X E) (hv : v ∈ classStrataSubspace X E)
    (hα : 0 < α) (hβ : 0 < β)
    (hseg : openSegment ℝ (y - α • v) (y + β • v) ⊆ E)
    (hnot : y - α • v ∉ E) :
    let F := neighborhoodClass X (y - α • v)
    F ≠ E ∧ IsClassDirAdjacent F E v ∧
      v ∉ classStrataSubspace X F ∧ classDim X F < classDim X E := by
  intro F
  have hFE : F ≠ E := fun h ↦ hnot (h ▸ self_mem_neighborhoodClass X (y - α • v))
  have hPointAdj : IsPointDirAdjacent E v (y - α • v) := by
    refine isPointDirAdjacent_iff.mpr ⟨(α + β) / 2, by linarith, fun t ht0 htle ↦ hseg ?_⟩
    have hshift : y - α • v + t • v = y + (t - α) • v := by rw [sub_smul]; abel
    rw [hshift]; exact mem_openSegment_lineDir (by linarith) (by linarith)
  have hClassAdj : IsClassDirAdjacent F E v :=
    isClassDirAdjacent_iff.mpr ⟨y - α • v, self_mem_neighborhoodClass X (y - α • v), hPointAdj⟩
  have hcl : y - α • v ∈ closure (lineDir v (y - α • v) ∩ E) :=
    hPointAdj.mem_closure_lineDir_inter
  have hF : IsNeighborhoodClass X F := isNeighborhoodClass_neighborhoodClass X (y - α • v)
  have hyF : y - α • v ∈ F := self_mem_neighborhoodClass X (y - α • v)
  exact ⟨hFE, hClassAdj,
    not_mem_classStrataSubspace_of_mem_closure_of_ne hE hF hyF hcl hFE.symm,
    classDim_lt_of_mem_closure_of_ne hE hF hv hyF hcl hFE.symm⟩

/-- Right boundary adjacency (`\label{cor:open-ter}`): if $(y - \alpha v, y + \beta v) \subseteq E$
($\alpha, \beta > 0$) for a $\sim_X$-class $E$ and $v \in \mathrm{Str}_X(E)$, and the right endpoint
$y + \beta v \notin E$, then $F = \mathrm{neighborhoodClass}\ X\ (y + \beta v)$ satisfies
$F \ne E$, $F$ is $(-v)$-adjacent to $E$, $v \notin \mathrm{Str}_X(F)$, and
$\dim_X(F) < \dim_X(E)$. -/
theorem openSegment_boundary_right_adjacent {X : Set (Fin n → ℝ)}
    {E : Set (Fin n → ℝ)} {y v : Fin n → ℝ} {α β : ℝ}
    (hE : IsNeighborhoodClass X E) (hv : v ∈ classStrataSubspace X E)
    (hα : 0 < α) (hβ : 0 < β)
    (hseg : openSegment ℝ (y - α • v) (y + β • v) ⊆ E)
    (hnot : y + β • v ∉ E) :
    let F := neighborhoodClass X (y + β • v)
    F ≠ E ∧ IsClassDirAdjacent F E (-v) ∧
      v ∉ classStrataSubspace X F ∧ classDim X F < classDim X E := by
  have heq : y - β • (-v) = y + β • v := by rw [smul_neg, sub_neg_eq_add]
  have hseg' : openSegment ℝ (y - β • (-v)) (y + α • (-v)) ⊆ E := by
    rw [heq, smul_neg, ← sub_eq_add_neg, openSegment_symm]; exact hseg
  have hnot' : y - β • (-v) ∉ E := by rwa [heq]
  obtain ⟨h1, h2, h3, h4⟩ :=
    openSegment_boundary_left_adjacent hE (Submodule.neg_mem _ hv) hβ hα hseg' hnot'
  rw [heq] at h1 h2 h3 h4; rw [Submodule.neg_mem_iff] at h3
  exact ⟨h1, h2, h3, h4⟩

/-- The parameter set $\{t \in \mathbb{R} \mid x + t v \in E\}$ of $L_v(x) \cap E$ is open in
$\mathbb{R}$ whenever $E$ is a $\sim_X$-class and $v \in \mathrm{Str}_X(E) \setminus \{0\}$. -/
theorem isOpen_lineDir_param_inter_class {X : Set (Fin n → ℝ)} {E : Set (Fin n → ℝ)}
    {x v : Fin n → ℝ} (hE : IsNeighborhoodClass X E) (hv : v ∈ classStrataSubspace X E)
    (hv0 : v ≠ 0) :
    IsOpen {t : ℝ | x + t • v ∈ E} := by
  rw [Metric.isOpen_iff]
  intro t ht
  have hy : x + t • v ∈ lineDir v x ∩ E := ⟨add_smul_mem_lineDir v x t, ht⟩
  obtain ⟨α, hα, β, hβ, _, hsub⟩ := exists_openSegment_in_lineDir_inter_class hE hv hv0 hy
  refine ⟨min α β, lt_min hα hβ, fun s hs ↦ ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
  have hs1 : -α < s - t := by linarith [min_le_left α β]
  have hs2 : s - t < β := by linarith [min_le_right α β]
  have heq : x + s • v = (x + t • v) + (s - t) • v := by rw [sub_smul]; abel
  rw [Set.mem_ofPred_eq, heq]
  exact (hsub (mem_openSegment_lineDir hs1 hs2)).2

private lemma image_Ioo_lineDir_eq_openSegment {x v : Fin n → ℝ} {a b : ℝ} (hab : a < b) :
    (fun t : ℝ ↦ x + t • v) '' Set.Ioo a b = openSegment ℝ (x + a • v) (x + b • v) := by
  ext w
  constructor
  · rintro ⟨t, ⟨hat, htb⟩, rfl⟩
    have hsum : 0 < b - a := sub_pos.mpr hab
    have hne : b - a ≠ 0 := ne_of_gt hsum
    refine ⟨(b - t) / (b - a), (t - a) / (b - a),
      div_pos (sub_pos.mpr htb) hsum, div_pos (sub_pos.mpr hat) hsum, ?_, ?_⟩
    · field_simp [hne]; ring
    · ext j
      change (b - t) / (b - a) * (x j + a * v j) + (t - a) / (b - a) * (x j + b * v j) =
        x j + t * v j
      field_simp [hne]; ring
  · rintro ⟨p, q, hp, hq, hpq, rfl⟩
    have ha' : a < p * a + q * b := by
      have h1 : p * a + q * a = a := by rw [← add_mul, hpq, one_mul]
      linarith [mul_lt_mul_of_pos_left hab hq]
    have hb' : p * a + q * b < b := by
      have h1 : p * b + q * b = b := by rw [← add_mul, hpq, one_mul]
      linarith [mul_lt_mul_of_pos_left hab hp]
    refine ⟨p * a + q * b, ⟨ha', hb'⟩, ?_⟩
    ext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hx : p * x j + q * x j = x j := by rw [← add_mul, hpq, one_mul]
    linarith

private lemma lineDir_param_injective {x v : Fin n → ℝ} (hv0 : v ≠ 0) :
    Function.Injective (fun t : ℝ ↦ x + t • v) := by
  intro s t h
  have hsub : (s - t) • v = 0 := by
    rw [sub_smul, sub_eq_zero]
    exact add_left_cancel h
  rcases smul_eq_zero.mp hsub with hst | hv
  · exact sub_eq_zero.mp hst
  · exact absurd hv hv0

private lemma sInf_not_mem_of_open_component {S : Set ℝ} (hS : IsOpen S) {t₀ : ℝ}
    (ht₀ : t₀ ∈ S) (hbdd : BddBelow (connectedComponentIn S t₀)) :
    sInf (connectedComponentIn S t₀) ∉ S := by
  set C := connectedComponentIn S t₀
  set a := sInf C
  have hne : C.Nonempty := ⟨t₀, mem_connectedComponentIn ht₀⟩
  intro haS
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hS a haS
  obtain ⟨l, hlC, hla⟩ := Real.lt_sInf_add_pos hne hε
  have hl_ball : l ∈ Metric.ball a ε := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [csInf_le hbdd hlC], by linarith⟩
  have hsub : Metric.ball a ε ⊆ connectedComponentIn S l :=
    (convex_ball a ε).isPreconnected.subset_connectedComponentIn hl_ball hball
  have hCeq : connectedComponentIn S l = C := (connectedComponentIn_eq hlC).symm
  have hmem : a - ε / 2 ∈ C := by
    rw [← hCeq]
    exact hsub (by
      rw [Metric.mem_ball, Real.dist_eq]
      simp [abs_of_pos (half_pos hε), half_lt_self hε])
  linarith [csInf_le hbdd hmem]

private lemma sSup_not_mem_of_open_component {S : Set ℝ} (hS : IsOpen S) {t₀ : ℝ}
    (ht₀ : t₀ ∈ S) (hbdd : BddAbove (connectedComponentIn S t₀)) :
    sSup (connectedComponentIn S t₀) ∉ S := by
  set C := connectedComponentIn S t₀
  set b := sSup C
  have hne : C.Nonempty := ⟨t₀, mem_connectedComponentIn ht₀⟩
  intro hbS
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hS b hbS
  obtain ⟨u, huC, hub⟩ := Real.add_neg_lt_sSup hne (neg_lt_zero.mpr hε)
  have hu_ball : u ∈ Metric.ball b ε := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith [le_csSup hbdd huC]⟩
  have hsub : Metric.ball b ε ⊆ connectedComponentIn S u :=
    (convex_ball b ε).isPreconnected.subset_connectedComponentIn hu_ball hball
  have hCeq : connectedComponentIn S u = C := (connectedComponentIn_eq huC).symm
  have hmem : b + ε / 2 ∈ C := by
    rw [← hCeq]
    exact hsub (by
      rw [Metric.mem_ball, Real.dist_eq]
      simp [abs_of_pos (half_pos hε), half_lt_self hε])
  linarith [le_csSup hbdd hmem]

/-- Corollary 5.6 (`\label{cor:open-ter}`), maximal disjoint open-segment decomposition: for any
$\sim_X$-class $E$, $x \in \mathbb{R}^n$, and $v \in \mathrm{Str}_X(E) \setminus \{0\}$, the
intersection $L_v(x) \cap E$ is the union of a pairwise disjoint family $\mathcal{S}$ of nonempty
maximal open segments of $L_v(x)$ (possibly unbounded in one or both directions). Every finite left
endpoint $x + a v$ belongs to a $\sim_X$-class $F \ne E$ that is $v$-adjacent to $E$ with
$v \notin \mathrm{Str}_X(F)$ and $\dim_X(F) < \dim_X(E)$, and every finite right endpoint
$x + b v$ belongs to a $\sim_X$-class $F \ne E$ that is $(-v)$-adjacent to $E$ with
$v \notin \mathrm{Str}_X(F)$ and $\dim_X(F) < \dim_X(E)$. -/
theorem lineDir_inter_class_eq_sUnion_disjoint_openSegments {X : Set (Fin n → ℝ)}
    {E : Set (Fin n → ℝ)} {x v : Fin n → ℝ}
    (hE : IsNeighborhoodClass X E) (hv : v ∈ classStrataSubspace X E) (hv0 : v ≠ 0) :
    ∃ 𝒮 : Set (Set (Fin n → ℝ)),
      𝒮.PairwiseDisjoint id ∧
      ⋃₀ 𝒮 = lineDir v x ∩ E ∧
      ∀ C ∈ 𝒮, C.Nonempty ∧
        (C = lineDir v x ∨
         (∃ a : ℝ, C = (fun t ↦ x + t • v) '' Set.Ioi a ∧
           let F := neighborhoodClass X (x + a • v)
           F ≠ E ∧ IsClassDirAdjacent F E v ∧
             v ∉ classStrataSubspace X F ∧ classDim X F < classDim X E) ∨
         (∃ b : ℝ, C = (fun t ↦ x + t • v) '' Set.Iio b ∧
           let F := neighborhoodClass X (x + b • v)
           F ≠ E ∧ IsClassDirAdjacent F E (-v) ∧
             v ∉ classStrataSubspace X F ∧ classDim X F < classDim X E) ∨
         (∃ a b : ℝ, a < b ∧ C = openSegment ℝ (x + a • v) (x + b • v) ∧
           (let F₁ := neighborhoodClass X (x + a • v)
            F₁ ≠ E ∧ IsClassDirAdjacent F₁ E v ∧
              v ∉ classStrataSubspace X F₁ ∧ classDim X F₁ < classDim X E) ∧
           (let F₂ := neighborhoodClass X (x + b • v)
            F₂ ≠ E ∧ IsClassDirAdjacent F₂ E (-v) ∧
              v ∉ classStrataSubspace X F₂ ∧ classDim X F₂ < classDim X E))) := by
  let γ : ℝ → (Fin n → ℝ) := fun t ↦ x + t • v
  have hγ_inj : Function.Injective γ := lineDir_param_injective hv0
  let S : Set ℝ := {t : ℝ | γ t ∈ E}
  have hS_open : IsOpen S := isOpen_lineDir_param_inter_class hE hv hv0
  let 𝒮 : Set (Set (Fin n → ℝ)) := (fun t ↦ γ '' connectedComponentIn S t) '' S
  refine ⟨𝒮, ?_, ?_, ?_⟩
  · rintro C₁ ⟨t₁, ht₁, rfl⟩ C₂ ⟨t₂, ht₂, rfl⟩ hne
    change Disjoint (γ '' connectedComponentIn S t₁) (γ '' connectedComponentIn S t₂)
    rw [Set.disjoint_image_iff hγ_inj]
    refine Set.disjoint_left.mpr fun s hs₁ hs₂ ↦ hne ?_
    have heq : connectedComponentIn S t₁ = connectedComponentIn S t₂ :=
      (connectedComponentIn_eq hs₁).trans (connectedComponentIn_eq hs₂).symm
    dsimp only
    rw [heq]
  · ext w
    simp only [Set.mem_sUnion, Set.mem_inter_iff, mem_lineDir_iff]
    constructor
    · rintro ⟨C, ⟨t₀, ht₀, rfl⟩, ⟨t, htC, rfl⟩⟩
      exact ⟨⟨t, rfl⟩, connectedComponentIn_subset S t₀ htC⟩
    · rintro ⟨⟨t, rfl⟩, htE⟩
      exact ⟨γ '' connectedComponentIn S t, ⟨t, htE, rfl⟩, ⟨t, mem_connectedComponentIn htE, rfl⟩⟩
  · rintro _ ⟨t₀, ht₀, rfl⟩
    dsimp only
    set K := connectedComponentIn S t₀
    have hK_ne : K.Nonempty := ⟨t₀, mem_connectedComponentIn ht₀⟩
    have hK_sub : K ⊆ S := connectedComponentIn_subset S t₀
    have hK_ord : K.OrdConnected :=
      (isPreconnected_connectedComponentIn (F := S) (x := t₀)).ordConnected
    have hleft_adj : ∀ a : ℝ, a ∉ S → ∀ t₁ ∈ K, a < t₁ → Set.Ioo a t₁ ⊆ K →
        let F := neighborhoodClass X (x + a • v)
        F ≠ E ∧ IsClassDirAdjacent F E v ∧
          v ∉ classStrataSubspace X F ∧ classDim X F < classDim X E := by
      intro a haS t₁ _ hat₁ hIoo
      let m := (a + t₁) / 2
      let δ := (t₁ - a) / 2
      have hδ : 0 < δ := half_pos (sub_pos.mpr hat₁)
      have hma : (x + m • v) - δ • v = x + a • v := by
        rw [add_sub_assoc, ← sub_smul]; congr 2; dsimp [m, δ]; ring
      have hmb : (x + m • v) + δ • v = x + t₁ • v := by
        rw [add_assoc, ← add_smul]; congr 2; dsimp [m, δ]; ring
      have hseg : openSegment ℝ ((x + m • v) - δ • v) ((x + m • v) + δ • v) ⊆ E := by
        rw [hma, hmb, ← image_Ioo_lineDir_eq_openSegment hat₁]
        rintro _ ⟨s, hs, rfl⟩
        exact hK_sub (hIoo hs)
      have hnot : (x + m • v) - δ • v ∉ E := by rwa [hma]
      simpa [hma] using openSegment_boundary_left_adjacent hE hv hδ hδ hseg hnot
    have hright_adj : ∀ b : ℝ, b ∉ S → ∀ t₁ ∈ K, t₁ < b → Set.Ioo t₁ b ⊆ K →
        let F := neighborhoodClass X (x + b • v)
        F ≠ E ∧ IsClassDirAdjacent F E (-v) ∧
          v ∉ classStrataSubspace X F ∧ classDim X F < classDim X E := by
      intro b hbS t₁ _ ht₁b hIoo
      let m := (t₁ + b) / 2
      let δ := (b - t₁) / 2
      have hδ : 0 < δ := half_pos (sub_pos.mpr ht₁b)
      have hma : (x + m • v) - δ • v = x + t₁ • v := by
        rw [add_sub_assoc, ← sub_smul]; congr 2; dsimp [m, δ]; ring
      have hmb : (x + m • v) + δ • v = x + b • v := by
        rw [add_assoc, ← add_smul]; congr 2; dsimp [m, δ]; ring
      have hseg : openSegment ℝ ((x + m • v) - δ • v) ((x + m • v) + δ • v) ⊆ E := by
        rw [hma, hmb, ← image_Ioo_lineDir_eq_openSegment ht₁b]
        rintro _ ⟨s, hs, rfl⟩
        exact hK_sub (hIoo hs)
      have hnot : (x + m • v) + δ • v ∉ E := by rwa [hmb]
      simpa [hmb] using openSegment_boundary_right_adjacent hE hv hδ hδ hseg hnot
    refine ⟨hK_ne.image γ, ?_⟩
    by_cases hlow : BddBelow K <;> by_cases hhigh : BddAbove K
    · right; right; right
      let a := sInf K; let b := sSup K
      have haS : a ∉ S := sInf_not_mem_of_open_component hS_open ht₀ hlow
      have hbS : b ∉ S := sSup_not_mem_of_open_component hS_open ht₀ hhigh
      have hK_eq : K = Set.Ioo a b := by
        ext r; constructor
        · intro hr
          have hal : a ≤ r := csInf_le hlow hr
          have hrb : r ≤ b := le_csSup hhigh hr
          exact ⟨lt_of_le_of_ne hal (fun h ↦ haS (hK_sub (h ▸ hr))),
            lt_of_le_of_ne hrb (fun h ↦ hbS (hK_sub (h ▸ hr)))⟩
        · rintro ⟨har, hrb⟩
          obtain ⟨l, hlK, hlr⟩ := exists_lt_of_csInf_lt hK_ne har
          obtain ⟨u, huK, hru⟩ := exists_lt_of_lt_csSup hK_ne hrb
          exact hK_ord.out hlK huK ⟨le_of_lt hlr, le_of_lt hru⟩
      have ht₀_mem : t₀ ∈ Set.Ioo a b := hK_eq ▸ mem_connectedComponentIn ht₀
      have hab : a < b := lt_trans ht₀_mem.1 ht₀_mem.2
      refine ⟨a, b, hab, ?_,
        hleft_adj a haS t₀ (mem_connectedComponentIn ht₀) ht₀_mem.1
          (fun s hs ↦ hK_eq ▸ ⟨hs.1, lt_trans hs.2 ht₀_mem.2⟩),
        hright_adj b hbS t₀ (mem_connectedComponentIn ht₀) ht₀_mem.2
          (fun s hs ↦ hK_eq ▸ ⟨lt_trans ht₀_mem.1 hs.1, hs.2⟩)⟩
      rw [hK_eq, image_Ioo_lineDir_eq_openSegment hab]
    · right; left
      let a := sInf K
      have haS : a ∉ S := sInf_not_mem_of_open_component hS_open ht₀ hlow
      have hK_eq : K = Set.Ioi a := by
        ext r; constructor
        · intro hr
          exact lt_of_le_of_ne (csInf_le hlow hr) (fun h ↦ haS (hK_sub (h ▸ hr)))
        · intro har
          obtain ⟨l, hlK, hlr⟩ := exists_lt_of_csInf_lt hK_ne har
          obtain ⟨u, huK, hru⟩ := not_bddAbove_iff.mp hhigh r
          exact hK_ord.out hlK huK ⟨le_of_lt hlr, le_of_lt hru⟩
      have ht₀_gt : t₀ ∈ Set.Ioi a := hK_eq ▸ mem_connectedComponentIn ht₀
      exact ⟨a, by rw [hK_eq],
        hleft_adj a haS t₀ (mem_connectedComponentIn ht₀) ht₀_gt
          (fun s hs ↦ hK_eq ▸ hs.1)⟩
    · right; right; left
      let b := sSup K
      have hbS : b ∉ S := sSup_not_mem_of_open_component hS_open ht₀ hhigh
      have hK_eq : K = Set.Iio b := by
        ext r; constructor
        · intro hr
          exact lt_of_le_of_ne (le_csSup hhigh hr) (fun h ↦ hbS (hK_sub (h ▸ hr)))
        · intro hrb
          obtain ⟨l, hlK, hlr⟩ := not_bddBelow_iff.mp hlow r
          obtain ⟨u, huK, hru⟩ := exists_lt_of_lt_csSup hK_ne hrb
          exact hK_ord.out hlK huK ⟨le_of_lt hlr, le_of_lt hru⟩
      have ht₀_lt : t₀ ∈ Set.Iio b := hK_eq ▸ mem_connectedComponentIn ht₀
      exact ⟨b, by rw [hK_eq],
        hright_adj b hbS t₀ (mem_connectedComponentIn ht₀) ht₀_lt
          (fun s hs ↦ hK_eq ▸ hs.2)⟩
    · left
      have hK_eq : K = Set.univ := by
        ext r; simp only [Set.mem_univ, iff_true]
        obtain ⟨l, hlK, hlr⟩ := not_bddBelow_iff.mp hlow r
        obtain ⟨u, huK, hru⟩ := not_bddAbove_iff.mp hhigh r
        exact hK_ord.out hlK huK ⟨le_of_lt hlr, le_of_lt hru⟩
      rw [hK_eq]
      ext w
      simp [γ, mem_lineDir_iff, eq_comm]

end Papers.arxiv_2002_04282
