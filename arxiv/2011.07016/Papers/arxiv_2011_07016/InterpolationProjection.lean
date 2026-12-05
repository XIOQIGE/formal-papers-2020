module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Riad Akrour, Asma Atamna, Jan Peters,
   "Convex Optimization with an Interpolation-based Projection and its Application to Deep
   Learning", arXiv:2011.07016 (v1), https://arxiv.org/abs/2011.07016v1. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Convex.Combination

/-!
# Interpolation-Based Projection and Gradient Descent

This module formalizes the mathematical foundations, projection operator, chain-rule gradient, and
optimization algorithm from Sections 2 and 3 of Riad Akrour, Asma Atamna, and Jan Peters,
*Convex Optimization with an Interpolation-based Projection and its Application to Deep Learning*
(`arXiv:2011.07016v1`).

Given a convex constraint function $h : E \to \mathbb{R}$ on a real vector space (or real inner
product space) $E$ and a strictly feasible anchor point $x_0 \in E$ satisfying $h(x_0) < 0$, the
feasible set is $\mathcal{C} = \{x \in E \mid h(x) \le 0\}$ and the interpolation-based projection
$g : E \to E$ is defined by
$$g(x) = \begin{cases}
  x & \text{if } h(x) \le 0, \\
  \eta_x x + (1 - \eta_x) x_0 & \text{if } h(x) > 0,
\end{cases} \qquad \eta_x = \frac{h(x_0)}{h(x_0) - h(x)}.$$

## Main declarations

* `Papers.arxiv_2011_07016.feasibleSet`: The sublevel feasible set
  $\mathcal{C} = \{x \in E \mid h(x) \le 0\}$, together with convexity `convex_feasibleSet`.
* `Papers.arxiv_2011_07016.IsSetProjection` and `Papers.arxiv_2011_07016.IsProjectionTo`:
  General set projections mapping a set into a subset thereof, and projections from an ambient
  space into a subset $\mathcal{C}$.
* `Papers.arxiv_2011_07016.pgdStep` and `Papers.arxiv_2011_07016.pgdTrajectory`:
  Projected Gradient Descent update $x_{k+1} = g(x_k - \alpha \nabla f(x_k))$ and its iterate
  sequence.
* `Papers.arxiv_2011_07016.interpWeight`, `Papers.arxiv_2011_07016.effInterpWeight`, and
  `Papers.arxiv_2011_07016.interpProj`: The closed-form interpolation weight
  $\eta_x = h(x_0) / (h(x_0) - h(x))$, the unified effective weight (`1` when $h(x) \le 0$ and
  $\eta_x$ when $h(x) > 0$), and the interpolation-based projection $g(x)$.
* `Papers.arxiv_2011_07016.interpProj_apply_le_zero`,
  `Papers.arxiv_2011_07016.isProjectionTo_interpProj`,
  `Papers.arxiv_2011_07016.isSetProjection_interpProj_euclidean`, and
  `Papers.arxiv_2011_07016.interpProj_apply_lt_zero_of_strictConvexOn`:
  Proof that $g$ maps every point of $E$ (and in particular $\mathbb{R}^d$) into $\mathcal{C}$
  whenever $h$ is convex and $h(x_0) < 0$, and strictly into the interior $h(g(x)) < 0$ when
  $h(x) > 0$ and $h$ is strictly convex.
* `Papers.arxiv_2011_07016.pgdTrajectory_sphere_mem_span_anchor`,
  `Papers.arxiv_2011_07016.interpProj_linear_ray_eq_boundary`,
  `Papers.arxiv_2011_07016.pgdStep_sphere_fixed_at_ray_boundary`,
  `Papers.arxiv_2011_07016.hasGradientAt_half_norm_sq`, and
  `Papers.arxiv_2011_07016.pgdTrajectory_sphere_fixed_at_ray_boundary`:
  Formal analysis of why naive Projected Gradient Descent with the interpolation projection traps
  iterates on the ray $\mathbb{R} \cdot x_0$ for the sphere objective $f(x) = \frac{1}{2}\|x\|^2$
  and stalls permanently at the ray boundary $a \cdot x_0$ under a linear constraint.
* `Papers.arxiv_2011_07016.compGradJacobianForm`,
  `Papers.arxiv_2011_07016.compGradMixingForm`,
  `Papers.arxiv_2011_07016.compGradJacobianForm_eq_compGradMixingForm`,
  `Papers.arxiv_2011_07016.hasFDerivAt_interpProj`, and
  `Papers.arxiv_2011_07016.hasGradientAt_comp_interpProj`:
  The Jacobian and linear-mixing expressions for $\nabla (f \circ g)(x)$ in the exterior region
  $h(x) > 0$, their algebraic equivalence, the Fréchet derivative of $g$, and the full chain-rule
  theorem `HasGradientAt (f ∘ interpProj h x₀) (compGradMixingForm h x₀ gradFgx gradHx x) x`.
* `Papers.arxiv_2011_07016.rescaledConstraint`, `Papers.arxiv_2011_07016.unrescaledStepSize`,
  `Papers.arxiv_2011_07016.algStepSize`, `Papers.arxiv_2011_07016.unrescaledAlgStep`,
  `Papers.arxiv_2011_07016.algStep`,
  `Papers.arxiv_2011_07016.algStep_eq_sub_beta_smul_gradient`,
  `Papers.arxiv_2011_07016.algStep_eq_sub_stepSize_smul_gradient_comp`,
  `Papers.arxiv_2011_07016.algIter`, `Papers.arxiv_2011_07016.algOptimalBeta`, and
  `Papers.arxiv_2011_07016.algReturnedAverage`:
  Constraint normalization $h / |h(x_0)|$, step-size schedule $\alpha_k$, iterate trajectory,
  explicit gradient execution of Algorithm 1 Lines 7 and 10, rescaling equivalence, optimal step
  size $\beta$, and feasibility of the returned ergodic average
  $\frac{1}{K}\sum_{k=0}^{K-1} g(x_k)$.

## Source correspondence

* `arXiv:2011.07016v1`, Section 2: Constrained convex program
  `\eqref{eq:pbm}`, feasible set $\mathcal{C} = \{x \mid h(x) \le 0\}$ (`feasibleSet`,
  `convex_feasibleSet`), Projected Gradient Descent `\eqref{eq:pgd}` (`pgdStep`, `pgdTrajectory`),
  and Definition 2.1 (, `IsSetProjection`, `IsProjectionTo`).
* `arXiv:2011.07016v1`, Section 3: Interpolation weight $\eta_x$ and projection
  $g(x)$ (`interpWeight`, `effInterpWeight`, `interpProj`), Proposition 3.1 (,
  `interpProj_apply_le_zero`, `isProjectionTo_interpProj`, `isSetProjection_interpProj_euclidean`),
  strict convexity remark (`interpProj_apply_lt_zero_of_strictConvexOn`), Figure 1
  (, `pgdTrajectory_sphere_mem_span_anchor`,
  `interpProj_linear_ray_eq_boundary`, `pgdStep_sphere_fixed_at_ray_boundary`,
  `hasGradientAt_half_norm_sq`, `pgdTrajectory_sphere_fixed_at_ray_boundary`), composition
  gradient descent `\eqref{eq:simpleform}` and chain-rule gradient `\eqref{eq:grad}`
  (`compGradJacobianForm`, `compGradMixingForm`, `compGradJacobianForm_eq_compGradMixingForm`,
  `mixingCoeff_nonneg_iff`, `hasFDerivAt_interpProj`, `hasGradientAt_comp_interpProj`), and
  Algorithm 1 (, `rescaledConstraint`, `algStepSize`, `algStep`,
  `algStep_eq_sub_beta_smul_gradient`, `algStep_eq_sub_stepSize_smul_gradient_comp`, `algIter`,
  `algOptimalBeta`, `algReturnedAverage`, `algReturnedAverage_mem_feasibleSet`).

## Formalization Notes

None.
-/

public section

open scoped RealInnerProductSpace Topology BigOperators
open Set Filter InnerProductSpace

namespace Papers.arxiv_2011_07016

/-! ### Section 2: Preliminaries, Feasible Set, Set Projections, and Projected Gradient Descent -/

/-- The feasible set $\mathcal{C} = \{x \in E \mid h(x) \le 0\}$ of the constrained problem. -/
def feasibleSet {E : Type*} (h : E → ℝ) : Set E := {x : E | h x ≤ 0}

/-- Definitional unfolding of `feasibleSet`. -/
theorem feasibleSet_def {E : Type*} (h : E → ℝ) : feasibleSet h = {x : E | h x ≤ 0} := by rfl

/-- Membership in `feasibleSet h` holds if and only if $h(x) \le 0$. -/
@[simp, grind =]
theorem mem_feasibleSet_iff {E : Type*} (h : E → ℝ) (x : E) : x ∈ feasibleSet h ↔ h x ≤ 0 := by rfl

/-- A point lies outside `feasibleSet h` if and only if $0 < h(x)$. -/
theorem notMem_feasibleSet_iff {E : Type*} (h : E → ℝ) (x : E) : x ∉ feasibleSet h ↔ 0 < h x := by
  simp [mem_feasibleSet_iff]

/-- If $h : E \to \mathbb{R}$ is convex on the ambient space, `feasibleSet h` is convex. -/
theorem convex_feasibleSet {E : Type*} [AddCommMonoid E] [Module ℝ E] {h : E → ℝ}
    (hconv : ConvexOn ℝ Set.univ h) : Convex ℝ (feasibleSet h) := by
  have hle : {x ∈ (Set.univ : Set E) | h x ≤ 0} = feasibleSet h := by ext x; simp [feasibleSet]
  exact hle ▸ hconv.convex_le 0

/-- Any point $x_0$ strictly satisfying $h(x_0) < 0$ belongs to `feasibleSet h`. -/
theorem anchor_mem_feasibleSet {E : Type*} {h : E → ℝ} {x₀ : E} (hx₀ : h x₀ < 0) :
    x₀ ∈ feasibleSet h := by exact hx₀.le

/-- If there exists $x_0$ with $h(x_0) < 0$, then `feasibleSet h` is nonempty. -/
theorem feasibleSet_nonempty_of_lt_zero {E : Type*} {h : E → ℝ} {x₀ : E} (hx₀ : h x₀ < 0) :
    (feasibleSet h).Nonempty := ⟨x₀, anchor_mem_feasibleSet hx₀⟩

/-- A mapping $g : \alpha \to \alpha$ is a projection from $S$ to $C \subseteq S$ if
$C \subseteq S$ and $g(x) \in C$ for all $x \in S$. -/
def IsSetProjection {α : Type*} (S C : Set α) (g : α → α) : Prop := C ⊆ S ∧ ∀ x ∈ S, g x ∈ C

/-- Definitional characterization of `IsSetProjection`. -/
theorem isSetProjection_def {α : Type*} (S C : Set α) (g : α → α) :
    IsSetProjection S C g ↔ C ⊆ S ∧ ∀ x ∈ S, g x ∈ C := by rfl

/-- A mapping $g : E \to E$ is a projection into $C \subseteq E$ if $g(x) \in C$ for all $x$. -/
def IsProjectionTo {E : Type*} (C : Set E) (g : E → E) : Prop := ∀ x : E, g x ∈ C

/-- Definitional characterization of `IsProjectionTo`. -/
theorem isProjectionTo_def {E : Type*} (C : Set E) (g : E → E) :
    IsProjectionTo C g ↔ ∀ x : E, g x ∈ C := by rfl

/-- A set projection from `Set.univ` to $C$ is equivalent to `IsProjectionTo C g`. -/
@[simp, grind =]
theorem isSetProjection_univ_iff {E : Type*} (C : Set E) (g : E → E) :
    IsSetProjection Set.univ C g ↔ IsProjectionTo C g := by simp [IsSetProjection, IsProjectionTo]

/-- Applying a projection $g$ into $C$ to any point $x$ yields an element of $C$. -/
theorem IsProjectionTo.apply_mem {E : Type*} {C : Set E} {g : E → E}
    (hg : IsProjectionTo C g) (x : E) : g x ∈ C := hg x

/-- The range of a projection $g$ into $C$ is contained in $C$. -/
theorem IsProjectionTo.range_subset {E : Type*} {C : Set E} {g : E → E}
    (hg : IsProjectionTo C g) : Set.range g ⊆ C := by rintro _ ⟨x, rfl⟩; exact hg x

/-- One step of Projected Gradient Descent (PGD), updating $x$ to $g(x - \alpha \nabla f(x))$. -/
def pgdStep {E : Type*} [AddCommGroup E] [Module ℝ E]
    (g : E → E) (gradF : E → E) (α : ℝ) (x : E) : E := g (x - α • gradF x)

/-- Definitional unfolding of `pgdStep`. -/
theorem pgdStep_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (g : E → E) (gradF : E → E) (α : ℝ) (x : E) : pgdStep g gradF α x = g (x - α • gradF x) := by
  rfl

/-- Every Projected Gradient Descent update lands in $C$ whenever $g$ projects into $C$. -/
theorem pgdStep_mem {E : Type*} [AddCommGroup E] [Module ℝ E] {C : Set E} {g : E → E}
    (hg : IsProjectionTo C g) (gradF : E → E) (α : ℝ) (x : E) : pgdStep g gradF α x ∈ C :=
  hg (x - α • gradF x)

/-- The Projected Gradient Descent trajectory $x_{k+1} = g(x_k - \alpha \nabla f(x_k))$. -/
def pgdTrajectory {E : Type*} [AddCommGroup E] [Module ℝ E]
    (g : E → E) (gradF : E → E) (α : ℝ) (x₀ : E) : ℕ → E
  | 0 => x₀
  | k + 1 => pgdStep g gradF α (pgdTrajectory g gradF α x₀ k)

/-- The initial point of `pgdTrajectory` at $k = 0$ is $x_0$. -/
@[simp, grind =]
theorem pgdTrajectory_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    (g : E → E) (gradF : E → E) (α : ℝ) (x₀ : E) : pgdTrajectory g gradF α x₀ 0 = x₀ := by rfl

/-- The $(k + 1)$-st iterate of `pgdTrajectory` applies `pgdStep` to the $k$-th iterate. -/
@[simp, grind =]
theorem pgdTrajectory_succ {E : Type*} [AddCommGroup E] [Module ℝ E]
    (g : E → E) (gradF : E → E) (α : ℝ) (x₀ : E) (k : ℕ) :
    pgdTrajectory g gradF α x₀ (k + 1) = pgdStep g gradF α (pgdTrajectory g gradF α x₀ k) := by rfl

/-- Every iterate of `pgdTrajectory` belongs to $C$ when $x_0 \in C$ and $g$ projects into $C$. -/
theorem pgdTrajectory_mem {E : Type*} [AddCommGroup E] [Module ℝ E] {C : Set E} {g : E → E}
    (hg : IsProjectionTo C g) (gradF : E → E) (α : ℝ) {x₀ : E} (hx₀ : x₀ ∈ C) :
    ∀ k : ℕ, pgdTrajectory g gradF α x₀ k ∈ C
  | 0 => hx₀
  | k + 1 => pgdStep_mem hg gradF α (pgdTrajectory g gradF α x₀ k)

/-! ### Section 3: Interpolation Weight and Interpolation-Based Projection -/

/-- The interpolation weight $\eta_x = \frac{h(x_0)}{h(x_0) - h(x)}$. -/
noncomputable def interpWeight {E : Type*} (h : E → ℝ) (x₀ x : E) : ℝ := h x₀ / (h x₀ - h x)

/-- Definitional unfolding of `interpWeight`. -/
theorem interpWeight_def {E : Type*} (h : E → ℝ) (x₀ x : E) :
    interpWeight h x₀ x = h x₀ / (h x₀ - h x) := by rfl

/-- Evaluating `interpWeight` at the anchor point $x = x_0$ gives $0$. -/
@[simp, grind =]
theorem interpWeight_self {E : Type*} (h : E → ℝ) (x₀ : E) : interpWeight h x₀ x₀ = 0 := by
  simp [interpWeight]

/-- The effective interpolation weight: $1$ when $h(x) \le 0$ and $\eta_x$ when $h(x) > 0$. -/
noncomputable def effInterpWeight {E : Type*} (h : E → ℝ) (x₀ x : E) : ℝ :=
  if h x ≤ 0 then 1 else interpWeight h x₀ x

/-- Definitional unfolding of `effInterpWeight`. -/
theorem effInterpWeight_def {E : Type*} (h : E → ℝ) (x₀ x : E) :
    effInterpWeight h x₀ x = if h x ≤ 0 then 1 else interpWeight h x₀ x := by rfl

/-- On the feasible set $h(x) \le 0$, the effective interpolation weight is $1$. -/
theorem effInterpWeight_of_le {E : Type*} {h : E → ℝ} {x₀ x : E} (hx : h x ≤ 0) :
    effInterpWeight h x₀ x = 1 := by simp [effInterpWeight, hx]

/-- Outside the feasible set ($h(x) > 0$), `effInterpWeight` equals `interpWeight`. -/
theorem effInterpWeight_of_gt {E : Type*} {h : E → ℝ} {x₀ x : E} (hx : 0 < h x) :
    effInterpWeight h x₀ x = interpWeight h x₀ x := by simp [effInterpWeight, not_le.mpr hx]

/-- At a strictly feasible anchor point $x_0$ ($h(x_0) < 0$), `effInterpWeight` is $1$. -/
@[simp, grind =]
theorem effInterpWeight_anchor {E : Type*} {h : E → ℝ} {x₀ : E} (hx₀ : h x₀ < 0) :
    effInterpWeight h x₀ x₀ = 1 := effInterpWeight_of_le hx₀.le

/-- The interpolation-based projection $g(x)$ onto $\mathcal{C} = \{x \mid h(x) \le 0\}$ using
anchor point $x_0$: returns $x$ if $h(x) \le 0$, and $\eta_x x + (1 - \eta_x) x_0$ otherwise. -/
noncomputable def interpProj {E : Type*} [AddCommGroup E] [Module ℝ E]
    (h : E → ℝ) (x₀ x : E) : E :=
  if h x ≤ 0 then x else interpWeight h x₀ x • x + (1 - interpWeight h x₀ x) • x₀

/-- Definitional unfolding of `interpProj`. -/
theorem interpProj_def {E : Type*} [AddCommGroup E] [Module ℝ E] (h : E → ℝ) (x₀ x : E) :
    interpProj h x₀ x =
      if h x ≤ 0 then x else interpWeight h x₀ x • x + (1 - interpWeight h x₀ x) • x₀ := by rfl

/-- For any feasible point $x$ ($h(x) \le 0$), `interpProj` acts as the identity. -/
theorem interpProj_of_le {E : Type*} [AddCommGroup E] [Module ℝ E] {h : E → ℝ} {x₀ x : E}
    (hx : h x ≤ 0) : interpProj h x₀ x = x := by simp [interpProj, hx]

/-- For any infeasible point $x$ ($h(x) > 0$), `interpProj` is $\eta_x x + (1 - \eta_x) x_0$. -/
theorem interpProj_of_gt {E : Type*} [AddCommGroup E] [Module ℝ E] {h : E → ℝ} {x₀ x : E}
    (hx : 0 < h x) :
    interpProj h x₀ x = interpWeight h x₀ x • x + (1 - interpWeight h x₀ x) • x₀ := by
  simp [interpProj, not_le.mpr hx]

/-- A feasible anchor point $x_0$ ($h(x_0) \le 0$) is a fixed point of `interpProj`. -/
@[simp, grind =]
theorem interpProj_anchor {E : Type*} [AddCommGroup E] [Module ℝ E] {h : E → ℝ} {x₀ : E}
    (hx₀ : h x₀ ≤ 0) : interpProj h x₀ x₀ = x₀ := interpProj_of_le hx₀

/-! ### Order Bounds and Algebraic Identities for the Interpolation Weight and Projection -/

private lemma denom_neg_of_anchor_neg_of_pos {E : Type*} {h : E → ℝ} {x₀ x : E}
    (hx₀ : h x₀ < 0) (hx : 0 < h x) : h x₀ - h x < 0 := sub_neg.mpr (hx₀.trans hx)

private lemma denom_ne_zero_of_anchor_neg_of_pos {E : Type*} {h : E → ℝ} {x₀ x : E}
    (hx₀ : h x₀ < 0) (hx : 0 < h x) : h x₀ - h x ≠ 0 :=
  (denom_neg_of_anchor_neg_of_pos hx₀ hx).ne

/-- When $h(x_0) < 0$ and $0 < h(x)$, the interpolation weight $\eta_x$ is strictly positive. -/
theorem interpWeight_pos {E : Type*} {h : E → ℝ} {x₀ x : E}
    (hx₀ : h x₀ < 0) (hx : 0 < h x) : 0 < interpWeight h x₀ x :=
  div_pos_of_neg_of_neg hx₀ (denom_neg_of_anchor_neg_of_pos hx₀ hx)

/-- When $h(x_0) < 0$ and $0 < h(x)$, the interpolation weight $\eta_x$ is nonnegative. -/
theorem interpWeight_nonneg {E : Type*} {h : E → ℝ} {x₀ x : E}
    (hx₀ : h x₀ < 0) (hx : 0 < h x) : 0 ≤ interpWeight h x₀ x := (interpWeight_pos hx₀ hx).le

/-- Explicit quotient formula for the complementary interpolation weight $1 - \eta_x$. -/
theorem one_sub_interpWeight_eq {E : Type*} {h : E → ℝ} {x₀ x : E}
    (hx₀ : h x₀ < 0) (hx : 0 < h x) : 1 - interpWeight h x₀ x = -h x / (h x₀ - h x) := by
  rw [interpWeight, one_sub_div (denom_ne_zero_of_anchor_neg_of_pos hx₀ hx)]; ring

/-- When $h(x_0) < 0$ and $0 < h(x)$, the complementary weight $1 - \eta_x$ is strictly positive. -/
theorem one_sub_interpWeight_pos {E : Type*} {h : E → ℝ} {x₀ x : E}
    (hx₀ : h x₀ < 0) (hx : 0 < h x) : 0 < 1 - interpWeight h x₀ x := by
  rw [one_sub_interpWeight_eq hx₀ hx]
  exact div_pos_of_neg_of_neg (neg_neg_of_pos hx) (denom_neg_of_anchor_neg_of_pos hx₀ hx)

/-- When $h(x_0) < 0$ and $0 < h(x)$, the complementary weight $1 - \eta_x$ is nonnegative. -/
theorem one_sub_interpWeight_nonneg {E : Type*} {h : E → ℝ} {x₀ x : E}
    (hx₀ : h x₀ < 0) (hx : 0 < h x) : 0 ≤ 1 - interpWeight h x₀ x :=
  (one_sub_interpWeight_pos hx₀ hx).le

/-- When $h(x_0) < 0$ and $0 < h(x)$, the interpolation weight $\eta_x$ is strictly less than 1. -/
theorem interpWeight_lt_one {E : Type*} {h : E → ℝ} {x₀ x : E}
    (hx₀ : h x₀ < 0) (hx : 0 < h x) : interpWeight h x₀ x < 1 :=
  sub_pos.mp (one_sub_interpWeight_pos hx₀ hx)

/-- When $h(x_0) < 0$ and $0 < h(x)$, $\eta_x \in (0, 1)$. -/
theorem interpWeight_mem_Ioo {E : Type*} {h : E → ℝ} {x₀ x : E}
    (hx₀ : h x₀ < 0) (hx : 0 < h x) : interpWeight h x₀ x ∈ Set.Ioo 0 1 :=
  ⟨interpWeight_pos hx₀ hx, interpWeight_lt_one hx₀ hx⟩

/-- Whenever $h(x_0) < 0$, the effective weight $\eta^{\mathrm{eff}}_x$ is strictly positive. -/
theorem effInterpWeight_pos {E : Type*} {h : E → ℝ} {x₀ : E} (hx₀ : h x₀ < 0) (x : E) :
    0 < effInterpWeight h x₀ x := by
  by_cases hx : h x ≤ 0
  · rw [effInterpWeight_of_le hx]; exact zero_lt_one
  · exact (effInterpWeight_of_gt (not_le.mp hx)).symm ▸ interpWeight_pos hx₀ (not_le.mp hx)

/-- Whenever $h(x_0) < 0$, the effective weight $\eta^{\mathrm{eff}}_x$ is nonnegative. -/
theorem effInterpWeight_nonneg {E : Type*} {h : E → ℝ} {x₀ : E} (hx₀ : h x₀ < 0) (x : E) :
    0 ≤ effInterpWeight h x₀ x := (effInterpWeight_pos hx₀ x).le

/-- Whenever $h(x_0) < 0$, the effective weight $\eta^{\mathrm{eff}}_x$ is at most $1$. -/
theorem effInterpWeight_le_one {E : Type*} {h : E → ℝ} {x₀ : E} (hx₀ : h x₀ < 0) (x : E) :
    effInterpWeight h x₀ x ≤ 1 := by
  by_cases hx : h x ≤ 0
  · rw [effInterpWeight_of_le hx]
  · rw [effInterpWeight_of_gt (not_le.mp hx)]; exact (interpWeight_lt_one hx₀ (not_le.mp hx)).le

/-- Whenever $h(x_0) < 0$, $1 - \eta^{\mathrm{eff}}_x \ge 0$ for every $x \in E$. -/
theorem one_sub_effInterpWeight_nonneg {E : Type*} {h : E → ℝ} {x₀ : E}
    (hx₀ : h x₀ < 0) (x : E) : 0 ≤ 1 - effInterpWeight h x₀ x :=
  sub_nonneg.mpr (effInterpWeight_le_one hx₀ x)

/-- Uniform affine combination representation of `interpProj` in terms of `effInterpWeight`. -/
theorem interpProj_eq_effInterpWeight {E : Type*} [AddCommGroup E] [Module ℝ E]
    (h : E → ℝ) (x₀ x : E) :
    interpProj h x₀ x = effInterpWeight h x₀ x • x + (1 - effInterpWeight h x₀ x) • x₀ := by
  by_cases hx : h x ≤ 0 <;> simp [interpProj, effInterpWeight, hx]

/-- Fundamental displacement identity $g(x) - x_0 = \eta^{\mathrm{eff}}_x (x - x_0)$. -/
theorem interpProj_sub_anchor {E : Type*} [AddCommGroup E] [Module ℝ E] (h : E → ℝ) (x₀ x : E) :
    interpProj h x₀ x - x₀ = effInterpWeight h x₀ x • (x - x₀) := by
  rw [interpProj_eq_effInterpWeight]; module

/-- When $h(x) \le 0$, the displacement from the anchor satisfies $g(x) - x_0 = x - x_0$. -/
theorem interpProj_sub_anchor_of_le {E : Type*} [AddCommGroup E] [Module ℝ E]
    {h : E → ℝ} {x₀ x : E} (hx : h x ≤ 0) : interpProj h x₀ x - x₀ = x - x₀ := by
  rw [interpProj_of_le hx]

/-- When $0 < h(x)$, the displacement from the anchor satisfies $g(x) - x_0 = \eta_x (x - x_0)$. -/
theorem interpProj_sub_anchor_of_gt {E : Type*} [AddCommGroup E] [Module ℝ E]
    {h : E → ℝ} {x₀ x : E} (hx : 0 < h x) :
    interpProj h x₀ x - x₀ = interpWeight h x₀ x • (x - x₀) := by
  rw [interpProj_sub_anchor, effInterpWeight_of_gt hx]

/-- When $h(x_0) < 0 < h(x)$, $x - g(x) = \frac{h(x)}{h(x) - h(x_0)} (x - x_0)$. -/
theorem interpProj_sub_self_of_gt {E : Type*} [AddCommGroup E] [Module ℝ E]
    {h : E → ℝ} {x₀ x : E} (hx₀ : h x₀ < 0) (hx : 0 < h x) :
    x - interpProj h x₀ x = (h x / (h x - h x₀)) • (x - x₀) := by
  have hsub : x - interpProj h x₀ x = (1 - interpWeight h x₀ x) • (x - x₀) := by
    rw [interpProj_of_gt hx]; module
  rw [hsub, one_sub_interpWeight_eq hx₀ hx]; congr 1
  rw [← neg_sub (h x) (h x₀), div_neg, neg_div, neg_neg]

/-- When $h(x_0) < 0 < h(x)$, $g(x) - x = \frac{h(x)}{h(x_0) - h(x)} (x - x_0)$. -/
theorem self_sub_interpProj_of_gt {E : Type*} [AddCommGroup E] [Module ℝ E]
    {h : E → ℝ} {x₀ x : E} (hx₀ : h x₀ < 0) (hx : 0 < h x) :
    interpProj h x₀ x - x = (h x / (h x₀ - h x)) • (x - x₀) := by
  have hsub : interpProj h x₀ x - x = -(1 - interpWeight h x₀ x) • (x - x₀) := by
    rw [interpProj_of_gt hx]; module
  rw [hsub, one_sub_interpWeight_eq hx₀ hx, neg_div, neg_neg]

/-- When $h(x_0) < 0 < h(x)$, $h(x_0)^{-1}(g(x) - x_0) = (h(x_0) - h(x))^{-1}(x - x_0)$. -/
theorem interpProj_sub_anchor_smul_inv {E : Type*} [AddCommGroup E] [Module ℝ E]
    {h : E → ℝ} {x₀ x : E} (hx₀ : h x₀ < 0) (hx : 0 < h x) :
    (h x₀)⁻¹ • (interpProj h x₀ x - x₀) = (h x₀ - h x)⁻¹ • (x - x₀) := by
  rw [interpProj_sub_anchor_of_gt hx, smul_smul, interpWeight]; congr 1
  rw [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hx₀.ne, one_mul]

/-! ### Proposition 3.1: Feasibility and Projection Properties of the Interpolation Projection -/

/-- Exact affine cancellation $\eta_x h(x) + (1 - \eta_x) h(x_0) = 0$ when $h(x_0) < 0 < h(x)$. -/
theorem interpWeight_combo_cancel {E : Type*} {h : E → ℝ} {x₀ x : E}
    (hx₀ : h x₀ < 0) (hx : 0 < h x) :
    interpWeight h x₀ x * h x + (1 - interpWeight h x₀ x) * h x₀ = 0 := by
  have hne : h x₀ - h x ≠ 0 := denom_ne_zero_of_anchor_neg_of_pos hx₀ hx
  rw [interpWeight]; field_simp; ring

/-- If $h : E \to \mathbb{R}$ is convex and $h(x_0) < 0$, then $h(g(x)) \le 0$ for all $x \in E$. -/
theorem interpProj_apply_le_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    {h : E → ℝ} {x₀ : E} (hconv : ConvexOn ℝ Set.univ h) (hx₀ : h x₀ < 0) (x : E) :
    h (interpProj h x₀ x) ≤ 0 := by
  by_cases hx : h x ≤ 0
  · rwa [interpProj_of_le hx]
  · have hxpos : 0 < h x := not_le.mp hx
    rw [interpProj_of_gt hxpos]
    have hle := hconv.2 (Set.mem_univ x) (Set.mem_univ x₀)
      (interpWeight_nonneg hx₀ hxpos) (one_sub_interpWeight_nonneg hx₀ hxpos) (add_sub_cancel _ _)
    simp only [smul_eq_mul] at hle
    exact hle.trans_eq (interpWeight_combo_cancel hx₀ hxpos)

/-- If $h : E \to \mathbb{R}$ is convex and $h(x_0) < 0$, then $g(x) \in \mathcal{C}$. -/
theorem interpProj_mem_feasibleSet {E : Type*} [AddCommGroup E] [Module ℝ E]
    {h : E → ℝ} {x₀ : E} (hconv : ConvexOn ℝ Set.univ h) (hx₀ : h x₀ < 0) (x : E) :
    interpProj h x₀ x ∈ feasibleSet h := interpProj_apply_le_zero hconv hx₀ x

/-- If $h : E \to \mathbb{R}$ is convex and $h(x_0) < 0$, `interpProj h x₀` projects into
`feasibleSet h`. -/
theorem isProjectionTo_interpProj {E : Type*} [AddCommGroup E] [Module ℝ E]
    {h : E → ℝ} {x₀ : E} (hconv : ConvexOn ℝ Set.univ h) (hx₀ : h x₀ < 0) :
    IsProjectionTo (feasibleSet h) (interpProj h x₀) := interpProj_mem_feasibleSet hconv hx₀

/-- Specialization to Euclidean space $\mathbb{R}^d$: when $h : \mathbb{R}^d \to \mathbb{R}$ is
convex and $h(x_0) < 0$, `interpProj h x₀` is a set projection from $\mathbb{R}^d$ to
$\mathcal{C}$. -/
theorem isSetProjection_interpProj_euclidean {d : ℕ}
    {h : EuclideanSpace ℝ (Fin d) → ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hconv : ConvexOn ℝ Set.univ h) (hx₀ : h x₀ < 0) :
    IsSetProjection Set.univ (feasibleSet h) (interpProj h x₀) :=
  (isSetProjection_univ_iff (feasibleSet h) (interpProj h x₀)).mpr
    (isProjectionTo_interpProj hconv hx₀)

/-- If $h : E \to \mathbb{R}$ is convex and $h(x_0) < 0$, then `interpProj h x₀` is idempotent. -/
@[simp, grind =]
theorem interpProj_idempotent {E : Type*} [AddCommGroup E] [Module ℝ E]
    {h : E → ℝ} {x₀ : E} (hconv : ConvexOn ℝ Set.univ h) (hx₀ : h x₀ < 0) (x : E) :
    interpProj h x₀ (interpProj h x₀ x) = interpProj h x₀ x :=
  interpProj_of_le (interpProj_apply_le_zero hconv hx₀ x)

/-- If $h : E \to \mathbb{R}$ is strictly convex and $h(x_0) < 0 < h(x)$, then $h(g(x)) < 0$. -/
theorem interpProj_apply_lt_zero_of_strictConvexOn {E : Type*} [AddCommGroup E] [Module ℝ E]
    {h : E → ℝ} {x₀ x : E} (hstrict : StrictConvexOn ℝ Set.univ h)
    (hx₀ : h x₀ < 0) (hx : 0 < h x) : h (interpProj h x₀ x) < 0 := by
  rw [interpProj_of_gt hx]
  have hne : x ≠ x₀ := by rintro rfl; exact (hx₀.trans hx).false
  have hlt := hstrict.2 (Set.mem_univ x) (Set.mem_univ x₀) hne
    (interpWeight_pos hx₀ hx) (one_sub_interpWeight_pos hx₀ hx) (add_sub_cancel _ _)
  simp only [smul_eq_mul] at hlt
  exact hlt.trans_eq (interpWeight_combo_cancel hx₀ hx)

/-! ### Constraint Rescaling Invariance (Algorithm 1, Line 2) -/

/-- The rescaled constraint function $\tilde{h}(x) = \frac{h(x)}{|h(x_0)|}$. -/
noncomputable def rescaledConstraint {E : Type*} (h : E → ℝ) (x₀ x : E) : ℝ := h x / |h x₀|

/-- Definitional unfolding of `rescaledConstraint`. -/
theorem rescaledConstraint_def {E : Type*} (h : E → ℝ) (x₀ x : E) :
    rescaledConstraint h x₀ x = h x / |h x₀| := by rfl

/-- At a strictly feasible anchor point $x_0$ ($h(x_0) < 0$), $\tilde{h}(x_0) = -1$. -/
@[simp, grind =]
theorem rescaledConstraint_anchor {E : Type*} {h : E → ℝ} {x₀ : E} (hx₀ : h x₀ < 0) :
    rescaledConstraint h x₀ x₀ = -1 := by
  rw [rescaledConstraint, abs_of_neg hx₀, div_neg, div_self hx₀.ne]

/-- At a strictly feasible anchor point $x_0$ ($h(x_0) < 0$), $\tilde{h}(x_0) < 0$. -/
theorem rescaledConstraint_anchor_lt_zero {E : Type*} {h : E → ℝ} {x₀ : E} (hx₀ : h x₀ < 0) :
    rescaledConstraint h x₀ x₀ < 0 := by rw [rescaledConstraint_anchor hx₀]; norm_num

/-- For $h(x_0) < 0$, $\tilde{h}(x) \le 0 \iff h(x) \le 0$. -/
theorem rescaledConstraint_le_zero_iff {E : Type*} {h : E → ℝ} {x₀ x : E} (hx₀ : h x₀ < 0) :
    rescaledConstraint h x₀ x ≤ 0 ↔ h x ≤ 0 := by
  rw [rescaledConstraint, div_nonpos_iff]
  have habs : 0 < |h x₀| := abs_pos.mpr hx₀.ne
  exact ⟨fun h => h.elim (fun ⟨_, hle⟩ => (not_lt_of_ge hle habs).elim) And.left,
    fun hle => Or.inr ⟨hle, habs.le⟩⟩

/-- For $h(x_0) < 0$, $0 < \tilde{h}(x) \iff 0 < h(x)$. -/
theorem rescaledConstraint_pos_iff {E : Type*} {h : E → ℝ} {x₀ x : E} (hx₀ : h x₀ < 0) :
    0 < rescaledConstraint h x₀ x ↔ 0 < h x := by
  rw [← not_le, ← not_le, rescaledConstraint_le_zero_iff hx₀]

/-- Rescaling $h$ by $|h(x_0)|$ preserves the feasible set $\mathcal{C}$. -/
@[simp, grind =]
theorem feasibleSet_rescaledConstraint {E : Type*} {h : E → ℝ} {x₀ : E} (hx₀ : h x₀ < 0) :
    feasibleSet (rescaledConstraint h x₀) = feasibleSet h := by
  ext x; exact rescaledConstraint_le_zero_iff hx₀

/-- Rescaling $h$ by $|h(x_0)|$ leaves the interpolation weight $\eta_x$ invariant. -/
@[simp, grind =]
theorem interpWeight_rescaledConstraint {E : Type*} {h : E → ℝ} {x₀ x : E} (hx₀ : h x₀ < 0) :
    interpWeight (rescaledConstraint h x₀) x₀ x = interpWeight h x₀ x := by
  simp only [interpWeight, rescaledConstraint, ← sub_div]
  exact div_div_div_cancel_right₀ (abs_ne_zero.mpr hx₀.ne) (h x₀) (h x₀ - h x)

/-- Rescaling $h$ by $|h(x_0)|$ leaves the effective interpolation weight invariant. -/
@[simp, grind =]
theorem effInterpWeight_rescaledConstraint {E : Type*} {h : E → ℝ} {x₀ x : E} (hx₀ : h x₀ < 0) :
    effInterpWeight (rescaledConstraint h x₀) x₀ x = effInterpWeight h x₀ x := by
  simp only [effInterpWeight, rescaledConstraint_le_zero_iff hx₀,
    interpWeight_rescaledConstraint hx₀]

/-- Rescaling $h$ by $|h(x_0)|$ leaves the interpolation-based projection $g(x)$ invariant. -/
@[simp, grind =]
theorem interpProj_rescaledConstraint {E : Type*} [AddCommGroup E] [Module ℝ E]
    {h : E → ℝ} {x₀ x : E} (hx₀ : h x₀ < 0) :
    interpProj (rescaledConstraint h x₀) x₀ x = interpProj h x₀ x := by
  simp only [interpProj, rescaledConstraint_le_zero_iff hx₀, interpWeight_rescaledConstraint hx₀]

/-- If $h$ is convex, then the rescaled constraint $\tilde{h}(x) = h(x) / |h(x_0)|$ is convex. -/
theorem convexOn_rescaledConstraint {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {h : E → ℝ} {x₀ : E} (hconv : ConvexOn ℝ Set.univ h) :
    ConvexOn ℝ Set.univ (rescaledConstraint h x₀) := by
  have heq : rescaledConstraint h x₀ = fun x => |h x₀|⁻¹ • h x := by
    ext x; simp [rescaledConstraint, div_eq_inv_mul]
  exact heq ▸ hconv.smul (inv_nonneg.mpr (abs_nonneg (h x₀)))

/-! ### Ray Trapping and Boundary Stalling of PGD with Interpolation Projection (Figure 1) -/

/-- The interpolation projection maps any scalar multiple $t \cdot x_0$ of the anchor point to a
scalar multiple $t' \cdot x_0$ on the same ray through the origin and $x_0$. -/
theorem interpProj_smul_anchor {E : Type*} [AddCommGroup E] [Module ℝ E]
    (h : E → ℝ) (x₀ : E) (t : ℝ) : ∃ t' : ℝ, interpProj h x₀ (t • x₀) = t' • x₀ := by
  by_cases hle : h (t • x₀) ≤ 0
  · exact ⟨t, interpProj_of_le hle⟩
  · refine ⟨interpWeight h x₀ (t • x₀) * t + (1 - interpWeight h x₀ (t • x₀)), ?_⟩
    rw [interpProj_of_gt (not_le.mp hle)]; module

/-- For the sphere objective $f(x) = \frac{1}{2}\|x\|^2$ ($\nabla f = \mathrm{id}$), every PGD
iterate with `interpProj h x₀` starting at $x_0$ remains on the ray $\mathbb{R} \cdot x_0$. -/
theorem pgdTrajectory_sphere_mem_span_anchor {E : Type*} [AddCommGroup E] [Module ℝ E]
    (h : E → ℝ) (x₀ : E) (α : ℝ) :
    ∀ k : ℕ, ∃ t : ℝ, pgdTrajectory (interpProj h x₀) id α x₀ k = t • x₀
  | 0 => ⟨1, (one_smul ℝ x₀).symm⟩
  | k + 1 => by
    obtain ⟨t, ht⟩ := pgdTrajectory_sphere_mem_span_anchor h x₀ α k
    rw [pgdTrajectory_succ, pgdStep, ht, id_eq]
    have hstep : t • x₀ - α • (t • x₀) = ((1 - α) * t) • x₀ := by module
    exact hstep ▸ interpProj_smul_anchor h x₀ ((1 - α) * t)

/-- For a linear constraint $h(x) = a - \varphi(x)$ with $\varphi(x_0) = 1$ and $a < 1$, any ray
point $t \cdot x_0$ with $t < a$ is projected by `interpProj` to $a \cdot x_0$. -/
theorem interpProj_linear_ray_eq_boundary {E : Type*} [AddCommGroup E] [Module ℝ E]
    (φ : E →ₗ[ℝ] ℝ) (x₀ : E) (a t : ℝ) (hφ : φ x₀ = 1) (ha : a < 1) (ht : t < a) :
    interpProj (fun x => a - φ x) x₀ (t • x₀) = a • x₀ := by
  let hLin : E → ℝ := fun x => a - φ x
  have hval : ∀ s : ℝ, hLin (s • x₀) = a - s := fun s => by simp [hLin, map_smul, hφ]
  have hgt : 0 < hLin (t • x₀) := by rw [hval t]; linarith
  change interpProj hLin x₀ (t • x₀) = a • x₀
  rw [interpProj_of_gt hgt]
  have hw : interpWeight hLin x₀ (t • x₀) = (a - 1) / (t - 1) := by
    have hx₀_eq : hLin x₀ = a - 1 := by simpa using hval 1
    rw [interpWeight, hx₀_eq, hval t]; ring
  rw [hw, smul_smul, ← add_smul]; congr 1
  have hne : t - 1 ≠ 0 := by linarith
  field_simp; ring

/-- For the sphere objective ($\nabla f = \mathrm{id}$) and linear constraint
$h(x) = a - \varphi(x)$ with $\varphi(x_0) = 1$ and $a \in (0, 1)$, PGD with step size $\alpha > 0$
stalls permanently at the ray boundary point $a \cdot x_0$. -/
theorem pgdStep_sphere_fixed_at_ray_boundary {E : Type*} [AddCommGroup E] [Module ℝ E]
    (φ : E →ₗ[ℝ] ℝ) (x₀ : E) (a α : ℝ)
    (hφ : φ x₀ = 1) (ha0 : 0 < a) (ha1 : a < 1) (hα : 0 < α) :
    pgdStep (interpProj (fun x => a - φ x) x₀) id α (a • x₀) = a • x₀ := by
  rw [pgdStep, id_eq]
  have hstep : a • x₀ - α • (a • x₀) = ((1 - α) * a) • x₀ := by module
  rw [hstep]
  exact interpProj_linear_ray_eq_boundary φ x₀ a ((1 - α) * a) hφ ha1 (by nlinarith)

/-- The sphere objective $f(x) = \frac{1}{2} \|x\|^2$ has gradient $\nabla f(x) = x$ everywhere. -/
theorem hasGradientAt_half_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (x : E) :
    HasGradientAt (fun y : E => (1 / 2 : ℝ) * ‖y‖ ^ 2) x x := by
  rw [hasGradientAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  refine Metric.eventually_nhds_iff.mpr ⟨2 * ε, by positivity, fun y hy => ?_⟩
  rw [dist_eq_norm] at hy
  have hid : (1 / 2 : ℝ) * ‖y‖ ^ 2 - (1 / 2 : ℝ) * ‖x‖ ^ 2 - ⟪x, y - x⟫_ℝ =
      (1 / 2 : ℝ) * ‖y - x‖ ^ 2 := by
    have hny : ‖y‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪x, y - x⟫_ℝ + ‖y - x‖ ^ 2 := by
      have hy_eq : y = x + (y - x) := (add_sub_cancel x y).symm
      conv_lhs => rw [hy_eq, norm_add_sq_real]
    linarith
  rw [hid, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  nlinarith [norm_nonneg (y - x)]

/-- Starting from the ray boundary point $a \cdot x_0$, every iterate of the sphere-objective PGD
trajectory stays fixed at $a \cdot x_0$. -/
theorem pgdTrajectory_sphere_fixed_at_ray_boundary {E : Type*} [AddCommGroup E] [Module ℝ E]
    (φ : E →ₗ[ℝ] ℝ) (x₀ : E) (a α : ℝ)
    (hφ : φ x₀ = 1) (ha0 : 0 < a) (ha1 : a < 1) (hα : 0 < α) :
    ∀ k : ℕ, pgdTrajectory (interpProj (fun x => a - φ x) x₀) id α (a • x₀) k = a • x₀
  | 0 => rfl
  | k + 1 => by
    rw [pgdTrajectory_succ, pgdTrajectory_sphere_fixed_at_ray_boundary φ x₀ a α hφ ha0 ha1 hα k]
    exact pgdStep_sphere_fixed_at_ray_boundary φ x₀ a α hφ ha0 ha1 hα

/-! ### Gradient of the Composition $f \circ g$ and Linear Mixing (Equations 2 and 3) -/

/-- The Jacobian-transpose expression for $\nabla (f \circ g)(x)$ when $h(x) > 0$. -/
noncomputable def compGradJacobianForm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (h : E → ℝ) (x₀ : E) (gradFgx gradHx x : E) : E :=
  interpWeight h x₀ x • (gradFgx + (⟪gradFgx, x - x₀⟫_ℝ / (h x₀ - h x)) • gradHx)

/-- Definitional unfolding of `compGradJacobianForm`. -/
theorem compGradJacobianForm_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (h : E → ℝ) (x₀ : E) (gradFgx gradHx x : E) :
    compGradJacobianForm h x₀ gradFgx gradHx x =
      interpWeight h x₀ x • (gradFgx + (⟪gradFgx, x - x₀⟫_ℝ / (h x₀ - h x)) • gradHx) := by rfl

/-- The linear-mixing expression for $\nabla (f \circ g)(x)$ when $h(x) > 0$. -/
noncomputable def compGradMixingForm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (h : E → ℝ) (x₀ : E) (gradFgx gradHx x : E) : E :=
  interpWeight h x₀ x • (gradFgx + (⟪gradFgx, interpProj h x₀ x - x₀⟫_ℝ / h x₀) • gradHx)

/-- Definitional unfolding of `compGradMixingForm`. -/
theorem compGradMixingForm_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (h : E → ℝ) (x₀ : E) (gradFgx gradHx x : E) :
    compGradMixingForm h x₀ gradFgx gradHx x =
      interpWeight h x₀ x • (gradFgx + (⟪gradFgx, interpProj h x₀ x - x₀⟫_ℝ / h x₀) • gradHx) := by
  rfl

/-- When $h(x_0) < 0 < h(x)$, `compGradJacobianForm` and `compGradMixingForm` coincide. -/
theorem compGradJacobianForm_eq_compGradMixingForm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {h : E → ℝ} {x₀ gradFgx gradHx x : E} (hx₀ : h x₀ < 0) (hx : 0 < h x) :
    compGradJacobianForm h x₀ gradFgx gradHx x = compGradMixingForm h x₀ gradFgx gradHx x := by
  simp only [compGradJacobianForm, compGradMixingForm, interpProj_sub_anchor_of_gt hx,
    inner_smul_right, interpWeight]
  congr 3
  have hx₀_ne : h x₀ ≠ 0 := hx₀.ne
  have hden_ne : h x₀ - h x ≠ 0 := denom_ne_zero_of_anchor_neg_of_pos hx₀ hx
  field_simp

/-- When $h(x_0) < 0$, the mixing coefficient $\langle \nabla f(g(x)), g(x) - x_0 \rangle / h(x_0)$
is nonnegative iff $\langle \nabla f(g(x)), g(x) - x_0 \rangle \le 0$. -/
theorem mixingCoeff_nonneg_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {h : E → ℝ} {x₀ gradFgx x : E} (hx₀ : h x₀ < 0) :
    0 ≤ ⟪gradFgx, interpProj h x₀ x - x₀⟫_ℝ / h x₀ ↔
      ⟪gradFgx, interpProj h x₀ x - x₀⟫_ℝ ≤ 0 := by
  rw [div_nonneg_iff]
  exact ⟨fun h => h.elim (fun ⟨_, hge⟩ => (not_lt_of_ge hge hx₀).elim) And.left,
    fun hle => Or.inr ⟨hle, hx₀.le⟩⟩

/-- When $h(x_0) < 0$, the mixing coefficient $\langle \nabla f(g(x)), g(x) - x_0 \rangle / h(x_0)$
is positive iff $\langle \nabla f(g(x)), g(x) - x_0 \rangle < 0$. -/
theorem mixingCoeff_pos_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {h : E → ℝ} {x₀ gradFgx x : E} (hx₀ : h x₀ < 0) :
    0 < ⟪gradFgx, interpProj h x₀ x - x₀⟫_ℝ / h x₀ ↔
      ⟪gradFgx, interpProj h x₀ x - x₀⟫_ℝ < 0 := by
  rw [div_pos_iff]
  exact ⟨fun h => h.elim (fun ⟨_, hgt⟩ => (hx₀.trans hgt).false.elim) And.left,
    fun hlt => Or.inr ⟨hlt, hx₀⟩⟩

/-- Fréchet derivative of $y \mapsto \eta_y$ at an exterior point $x$ ($h(x_0) < 0 < h(x)$). -/
theorem hasFDerivAt_interpWeight {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {h : E → ℝ} {x₀ gradHx x : E}
    (hx₀ : h x₀ < 0) (hx : 0 < h x) (hgradH : HasGradientAt h gradHx x) :
    HasFDerivAt (interpWeight h x₀)
      ((interpWeight h x₀ x / (h x₀ - h x)) • toDual ℝ E gradHx) x := by
  have hne : h x₀ - h x ≠ 0 := denom_ne_zero_of_anchor_neg_of_pos hx₀ hx
  have hsub : HasFDerivAt (fun y => h x₀ - h y) (0 - toDual ℝ E gradHx) x :=
    (hasFDerivAt_const (h x₀) x).sub hgradH.hasFDerivAt
  have hmul : HasFDerivAt (fun y => h x₀ • (h x₀ - h y)⁻¹)
      (h x₀ • ((-((h x₀ - h x) ^ 2)⁻¹) • (0 - toDual ℝ E gradHx))) x :=
    ((hasDerivAt_inv hne).comp_hasFDerivAt x hsub).const_smul (h x₀)
  have hfun : (fun y => h x₀ • (h x₀ - h y)⁻¹) = interpWeight h x₀ := by
    ext y; simp [interpWeight, div_eq_mul_inv]
  rw [hfun] at hmul
  refine hmul.congr_fderiv ?_
  ext v
  simp only [zero_sub, smul_neg, neg_apply, smul_apply, smul_eq_mul, interpWeight]
  field_simp

/-- Gradient of $y \mapsto \eta_y$ at an exterior point $x$ ($h(x_0) < 0 < h(x)$). -/
theorem hasGradientAt_interpWeight {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {h : E → ℝ} {x₀ gradHx x : E}
    (hx₀ : h x₀ < 0) (hx : 0 < h x) (hgradH : HasGradientAt h gradHx x) :
    HasGradientAt (interpWeight h x₀) ((interpWeight h x₀ x / (h x₀ - h x)) • gradHx) x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_smul]; exact hasFDerivAt_interpWeight hx₀ hx hgradH

/-- Fréchet derivative (Jacobian $J_x$) of `interpProj h x₀` when $h(x_0) < 0 < h(x)$. -/
theorem hasFDerivAt_interpProj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {h : E → ℝ} {x₀ gradHx x : E}
    (hx₀ : h x₀ < 0) (hx : 0 < h x) (hgradH : HasGradientAt h gradHx x) :
    HasFDerivAt (interpProj h x₀)
      (interpWeight h x₀ x • ContinuousLinearMap.id ℝ E +
        ((interpWeight h x₀ x / (h x₀ - h x)) • toDual ℝ E gradHx).smulRight (x - x₀)) x := by
  let gOut : E → E := fun y => x₀ + interpWeight h x₀ y • (y - x₀)
  have hlin : HasFDerivAt (fun y : E => y - x₀) (ContinuousLinearMap.id ℝ E) x := by
    simpa using (hasFDerivAt_id x).sub_const x₀
  have hsmul := (hasFDerivAt_interpWeight hx₀ hx hgradH).smul hlin
  have hgOut : HasFDerivAt gOut
      (interpWeight h x₀ x • ContinuousLinearMap.id ℝ E +
        ((interpWeight h x₀ x / (h x₀ - h x)) • toDual ℝ E gradHx).smulRight (x - x₀)) x := by
    convert (hasFDerivAt_const x₀ x).add hsmul using 1; exact (zero_add _).symm
  have hev : interpProj h x₀ =ᶠ[𝓝 x] gOut := by
    filter_upwards [hgradH.continuousAt.eventually (lt_mem_nhds hx)] with y hy
    rw [interpProj_of_gt hy]; dsimp [gOut]; module
  exact hgOut.congr_of_eventuallyEq hev

/-- Chain-rule theorem in Jacobian form for $f \circ g$ when $h(x_0) < 0 < h(x)$. -/
theorem hasGradientAt_comp_interpProj_jacobianForm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f h : E → ℝ} {x₀ gradFgx gradHx x : E}
    (hx₀ : h x₀ < 0) (hx : 0 < h x) (hgradH : HasGradientAt h gradHx x)
    (hgradF : HasGradientAt f gradFgx (interpProj h x₀ x)) :
    HasGradientAt (f ∘ interpProj h x₀) (compGradJacobianForm h x₀ gradFgx gradHx x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hgradF.hasFDerivAt.comp x (hasFDerivAt_interpProj hx₀ hx hgradH)).congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, toDual_apply_apply,
    map_add, map_smul, smul_eq_mul, compGradJacobianForm]
  ring

/-- Chain-rule theorem in linear-mixing form for $f \circ g$ when $h(x_0) < 0 < h(x)$. -/
theorem hasGradientAt_comp_interpProj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f h : E → ℝ} {x₀ gradFgx gradHx x : E}
    (hx₀ : h x₀ < 0) (hx : 0 < h x) (hgradH : HasGradientAt h gradHx x)
    (hgradF : HasGradientAt f gradFgx (interpProj h x₀ x)) :
    HasGradientAt (f ∘ interpProj h x₀) (compGradMixingForm h x₀ gradFgx gradHx x) x := by
  rw [← compGradJacobianForm_eq_compGradMixingForm hx₀ hx]
  exact hasGradientAt_comp_interpProj_jacobianForm hx₀ hx hgradH hgradF

/-! ### Step-Size Schedule, Iterate Trajectory, Rescaling Equivalence, and Return -/

/-- The unrescaled step size $\alpha(x) = \beta$ if $h(x) \le 0$, else $|h(x_0) - h(x)| \beta$. -/
noncomputable def unrescaledStepSize {E : Type*} (h : E → ℝ) (x₀ : E) (β : ℝ) (x : E) : ℝ :=
  if h x ≤ 0 then β else |h x₀ - h x| * β

/-- Definitional unfolding of `unrescaledStepSize`. -/
theorem unrescaledStepSize_def {E : Type*} (h : E → ℝ) (x₀ : E) (β : ℝ) (x : E) :
    unrescaledStepSize h x₀ β x = if h x ≤ 0 then β else |h x₀ - h x| * β := by rfl

/-- Inside the feasible set ($h(x) \le 0$), `unrescaledStepSize` equals $\beta$. -/
theorem unrescaledStepSize_of_le {E : Type*} {h : E → ℝ} {x₀ : E} {β : ℝ} {x : E}
    (hx : h x ≤ 0) : unrescaledStepSize h x₀ β x = β := by simp [unrescaledStepSize, hx]

/-- Outside the feasible set ($0 < h(x)$), `unrescaledStepSize` equals $|h(x_0) - h(x)| \beta$. -/
theorem unrescaledStepSize_of_gt {E : Type*} {h : E → ℝ} {x₀ : E} {β : ℝ} {x : E}
    (hx : 0 < h x) : unrescaledStepSize h x₀ β x = |h x₀ - h x| * β := by
  simp [unrescaledStepSize, not_le.mpr hx]

/-- The adaptive step size $\alpha(x)$ after normalizing $\tilde{h} = h / |h(x_0)|$. -/
noncomputable def algStepSize {E : Type*} (h : E → ℝ) (x₀ : E) (β : ℝ) (x : E) : ℝ :=
  if h x ≤ 0 then β else |rescaledConstraint h x₀ x₀ - rescaledConstraint h x₀ x| * β

/-- Definitional unfolding of `algStepSize`. -/
theorem algStepSize_def {E : Type*} (h : E → ℝ) (x₀ : E) (β : ℝ) (x : E) :
    algStepSize h x₀ β x =
      if h x ≤ 0 then β else |rescaledConstraint h x₀ x₀ - rescaledConstraint h x₀ x| * β := by rfl

/-- For $h(x_0) < 0$, `algStepSize` equals `unrescaledStepSize` on `rescaledConstraint h x₀`. -/
theorem algStepSize_eq_unrescaledStepSize_rescaledConstraint {E : Type*} {h : E → ℝ} {x₀ : E}
    (hx₀ : h x₀ < 0) (β : ℝ) (x : E) :
    algStepSize h x₀ β x = unrescaledStepSize (rescaledConstraint h x₀) x₀ β x := by
  simp only [algStepSize, unrescaledStepSize, rescaledConstraint_le_zero_iff hx₀]

/-- Inside the feasible set ($h(x) \le 0$), `algStepSize` equals $\beta$. -/
theorem algStepSize_of_le {E : Type*} {h : E → ℝ} {x₀ : E} {β : ℝ} {x : E}
    (hx : h x ≤ 0) : algStepSize h x₀ β x = β := by simp [algStepSize, hx]

/-- Outside the feasible set ($0 < h(x)$), `algStepSize` is $(|h(x_0) - h(x)| / |h(x_0)|) \beta$. -/
theorem algStepSize_of_gt {E : Type*} {h : E → ℝ} {x₀ : E} {β : ℝ} {x : E}
    (hx : 0 < h x) :
    algStepSize h x₀ β x = (|h x₀ - h x| / |h x₀|) * β := by
  simp only [algStepSize, not_le.mpr hx, ↓reduceIte, rescaledConstraint, ← sub_div, abs_div,
    abs_abs]

/-- When $h(x_0) < 0 < h(x)$, the product $\alpha(x) \eta_x$ equals $\beta$. -/
theorem algStepSize_mul_interpWeight {E : Type*} {h : E → ℝ} {x₀ x : E}
    (hx₀ : h x₀ < 0) (hx : 0 < h x) (β : ℝ) :
    algStepSize h x₀ β x * interpWeight h x₀ x = β := by
  rw [algStepSize_of_gt hx, interpWeight]
  have hden_neg : h x₀ - h x < 0 := denom_neg_of_anchor_neg_of_pos hx₀ hx
  rw [abs_of_neg hden_neg, abs_of_neg hx₀]
  have hx₀_ne : h x₀ ≠ 0 := hx₀.ne
  have hden_ne : h x₀ - h x ≠ 0 := hden_neg.ne
  field_simp

/-- When $h(x_0) < 0 < h(x)$, `unrescaledStepSize * interpWeight` equals $|h(x_0)| \beta$. -/
theorem unrescaledStepSize_mul_interpWeight {E : Type*} {h : E → ℝ} {x₀ x : E}
    (hx₀ : h x₀ < 0) (hx : 0 < h x) (β : ℝ) :
    unrescaledStepSize h x₀ β x * interpWeight h x₀ x = |h x₀| * β := by
  rw [unrescaledStepSize_of_gt hx, interpWeight]
  have hden_neg : h x₀ - h x < 0 := denom_neg_of_anchor_neg_of_pos hx₀ hx
  rw [abs_of_neg hden_neg, abs_of_neg hx₀]
  have hden_ne : h x₀ - h x ≠ 0 := hden_neg.ne
  field_simp

/-- When $h(x_0) < 0 < h(x)$, $\frac{\alpha_k \eta_k}{h(x_0) - h(x)} = -\beta \eta_k$ for the
unrescaled step size. -/
theorem unrescaledStepSize_mul_interpWeight_div_sub_eq_neg {E : Type*} {h : E → ℝ} {x₀ x : E}
    (hx₀ : h x₀ < 0) (hx : 0 < h x) (β : ℝ) :
    unrescaledStepSize h x₀ β x * interpWeight h x₀ x / (h x₀ - h x) =
      -(β * interpWeight h x₀ x) := by
  rw [unrescaledStepSize_mul_interpWeight hx₀ hx β, abs_of_neg hx₀, interpWeight]; ring

/-- Absolute-value identity $\left|\frac{\alpha_k \eta_k}{h(x_0) - h(x)}\right| = |\beta| \eta_k$
when $h(x_0) < 0 < h(x)$. -/
theorem abs_unrescaledStepSize_mul_interpWeight_div_sub {E : Type*} {h : E → ℝ} {x₀ x : E}
    (hx₀ : h x₀ < 0) (hx : 0 < h x) (β : ℝ) :
    |unrescaledStepSize h x₀ β x * interpWeight h x₀ x / (h x₀ - h x)| =
      |β| * interpWeight h x₀ x := by
  rw [unrescaledStepSize_mul_interpWeight_div_sub_eq_neg hx₀ hx β, abs_neg, abs_mul,
    abs_of_pos (interpWeight_pos hx₀ hx)]

/-- Key cancellation $\left|\frac{\alpha_k \eta_k}{h(x_0) - h(x)}\right| = \beta \eta_k$ when
$h(x_0) < 0 < h(x)$ and $0 \le \beta$. -/
theorem unrescaledStepSize_mul_interpWeight_div_sub {E : Type*} {h : E → ℝ} {x₀ x : E}
    (hx₀ : h x₀ < 0) (hx : 0 < h x) {β : ℝ} (hβ : 0 ≤ β) :
    |unrescaledStepSize h x₀ β x * interpWeight h x₀ x / (h x₀ - h x)| =
      β * interpWeight h x₀ x := by
  rw [abs_unrescaledStepSize_mul_interpWeight_div_sub hx₀ hx β, abs_of_nonneg hβ]

/-- One step of the unrescaled gradient descent for $f(x) = \langle c, x \rangle$. -/
noncomputable def unrescaledAlgStep {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c : E) (h : E → ℝ) (gradH : E → E) (x₀ : E) (β : ℝ) (x : E) : E :=
  if h x ≤ 0 then x - β • c
  else x - unrescaledStepSize h x₀ β x • compGradMixingForm h x₀ c (gradH x) x

/-- Definitional unfolding of `unrescaledAlgStep`. -/
theorem unrescaledAlgStep_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c : E) (h : E → ℝ) (gradH : E → E) (x₀ : E) (β : ℝ) (x : E) :
    unrescaledAlgStep c h gradH x₀ β x =
      if h x ≤ 0 then x - β • c
      else x - unrescaledStepSize h x₀ β x • compGradMixingForm h x₀ c (gradH x) x := by rfl

/-- Inside the feasible set ($h(x) \le 0$), `unrescaledAlgStep` steps to $x - \beta c$. -/
theorem unrescaledAlgStep_of_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {c : E} {h : E → ℝ} {gradH : E → E} {x₀ : E} {β : ℝ} {x : E} (hx : h x ≤ 0) :
    unrescaledAlgStep c h gradH x₀ β x = x - β • c := by simp [unrescaledAlgStep, hx]

/-- Outside the feasible set ($0 < h(x)$), `unrescaledAlgStep` uses `compGradMixingForm`. -/
theorem unrescaledAlgStep_of_gt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {c : E} {h : E → ℝ} {gradH : E → E} {x₀ : E} {β : ℝ} {x : E} (hx : 0 < h x) :
    unrescaledAlgStep c h gradH x₀ β x =
      x - unrescaledStepSize h x₀ β x • compGradMixingForm h x₀ c (gradH x) x := by
  simp [unrescaledAlgStep, not_le.mpr hx]

/-- Simplified form of `unrescaledAlgStep` when $h(x_0) < 0 < h(x)$. -/
theorem unrescaledAlgStep_of_gt_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {c : E} {h : E → ℝ} {gradH : E → E} {x₀ : E} {β : ℝ} {x : E}
    (hx₀ : h x₀ < 0) (hx : 0 < h x) :
    unrescaledAlgStep c h gradH x₀ β x =
      x - (|h x₀| * β) • (c + (⟪c, interpProj h x₀ x - x₀⟫_ℝ / h x₀) • gradH x) := by
  rw [unrescaledAlgStep_of_gt hx, compGradMixingForm, smul_smul,
    unrescaledStepSize_mul_interpWeight hx₀ hx β]

/-- The iterate sequence produced by `unrescaledAlgStep` starting at $x_0$. -/
noncomputable def unrescaledAlgIter {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c : E) (h : E → ℝ) (gradH : E → E) (x₀ : E) (β : ℝ) : ℕ → E
  | 0 => x₀
  | k + 1 => unrescaledAlgStep c h gradH x₀ β (unrescaledAlgIter c h gradH x₀ β k)

/-- The initial iterate of `unrescaledAlgIter` at $k = 0$ is $x_0$. -/
@[simp, grind =]
theorem unrescaledAlgIter_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c : E) (h : E → ℝ) (gradH : E → E) (x₀ : E) (β : ℝ) :
    unrescaledAlgIter c h gradH x₀ β 0 = x₀ := by rfl

/-- The $(k + 1)$-st iterate of `unrescaledAlgIter` applies `unrescaledAlgStep`. -/
@[simp, grind =]
theorem unrescaledAlgIter_succ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c : E) (h : E → ℝ) (gradH : E → E) (x₀ : E) (β : ℝ) (k : ℕ) :
    unrescaledAlgIter c h gradH x₀ β (k + 1) =
      unrescaledAlgStep c h gradH x₀ β (unrescaledAlgIter c h gradH x₀ β k) := by rfl

/-- One step of the rescaled interpolation-projected gradient descent for $f(x) = \langle c, x
\rangle$. -/
noncomputable def algStep {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c : E) (h : E → ℝ) (gradH : E → E) (x₀ : E) (β : ℝ) (x : E) : E :=
  if h x ≤ 0 then x - β • c
  else x - algStepSize h x₀ β x • compGradMixingForm h x₀ c (gradH x) x

/-- Definitional unfolding of `algStep`. -/
theorem algStep_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c : E) (h : E → ℝ) (gradH : E → E) (x₀ : E) (β : ℝ) (x : E) :
    algStep c h gradH x₀ β x =
      if h x ≤ 0 then x - β • c
      else x - algStepSize h x₀ β x • compGradMixingForm h x₀ c (gradH x) x := by rfl

/-- Inside the feasible set ($h(x) \le 0$), `algStep` performs $x - \beta c$. -/
theorem algStep_of_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {c : E} {h : E → ℝ} {gradH : E → E} {x₀ : E} {β : ℝ} {x : E} (hx : h x ≤ 0) :
    algStep c h gradH x₀ β x = x - β • c := by simp [algStep, hx]

/-- Outside the feasible set ($0 < h(x)$), `algStep` steps along `compGradMixingForm`. -/
theorem algStep_of_gt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {c : E} {h : E → ℝ} {gradH : E → E} {x₀ : E} {β : ℝ} {x : E} (hx : 0 < h x) :
    algStep c h gradH x₀ β x =
      x - algStepSize h x₀ β x • compGradMixingForm h x₀ c (gradH x) x := by
  simp [algStep, not_le.mpr hx]

/-- When $h(x_0) < 0 < h(x)$, `algStep` simplifies via $\alpha_k \eta_k = \beta$. -/
theorem algStep_of_gt_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {c : E} {h : E → ℝ} {gradH : E → E} {x₀ : E} {β : ℝ} {x : E}
    (hx₀ : h x₀ < 0) (hx : 0 < h x) :
    algStep c h gradH x₀ β x =
      x - β • (c + (⟪c, interpProj h x₀ x - x₀⟫_ℝ / h x₀) • gradH x) := by
  rw [algStep_of_gt hx, compGradMixingForm, smul_smul, algStepSize_mul_interpWeight hx₀ hx β]

/-- When $h(x) \le 0$ and $f(y) = \langle c, y \rangle$, `algStep` literally executes Algorithm 1
Line 7: $x - \beta \nabla f(x)$. -/
theorem algStep_eq_sub_beta_smul_gradient {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {c : E} {h : E → ℝ}
    {gradH : E → E} {x₀ : E} {β : ℝ} {x : E} (hf : ∀ y, f y = ⟪c, y⟫_ℝ) (hx : h x ≤ 0) :
    algStep c h gradH x₀ β x = x - β • gradient f x := by
  have hgf : HasGradientAt f c x := by
    have hfun : f = fun y => ⟪c, y⟫_ℝ := funext hf
    rw [hfun, hasGradientAt_iff_hasFDerivAt]
    exact (toDual ℝ E c).hasFDerivAt
  rw [algStep_of_le hx, hgf.gradient]

/-- When $h(x_0) < 0 < h(x)$, $f(y) = \langle c, y \rangle$, and $h$ has gradient `gradH x` at $x$,
`algStep` literally executes Algorithm 1 Line 10: $x - \alpha(x) \nabla (f \circ g)(x)$. -/
theorem algStep_eq_sub_stepSize_smul_gradient_comp {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {c : E} {h : E → ℝ}
    {gradH : E → E} {x₀ : E} {β : ℝ} {x : E} (hf : ∀ y, f y = ⟪c, y⟫_ℝ)
    (hx₀ : h x₀ < 0) (hx : 0 < h x) (hgradH : HasGradientAt h (gradH x) x) :
    algStep c h gradH x₀ β x = x - algStepSize h x₀ β x • gradient (f ∘ interpProj h x₀) x := by
  have hgf : HasGradientAt f c (interpProj h x₀ x) := by
    have hfun : f = fun y => ⟪c, y⟫_ℝ := funext hf
    rw [hfun, hasGradientAt_iff_hasFDerivAt]
    exact (toDual ℝ E c).hasFDerivAt
  have hcomp := hasGradientAt_comp_interpProj hx₀ hx hgradH hgf
  rw [algStep_of_gt hx, hcomp.gradient]

/-- The iterate sequence $x_k$ generated by `algStep` starting from $x_0$. -/
noncomputable def algIter {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c : E) (h : E → ℝ) (gradH : E → E) (x₀ : E) (β : ℝ) : ℕ → E
  | 0 => x₀
  | k + 1 => algStep c h gradH x₀ β (algIter c h gradH x₀ β k)

/-- The initial iterate of `algIter` at $k = 0$ is $x_0$. -/
@[simp, grind =]
theorem algIter_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c : E) (h : E → ℝ) (gradH : E → E) (x₀ : E) (β : ℝ) :
    algIter c h gradH x₀ β 0 = x₀ := by rfl

/-- The $(k + 1)$-st iterate of `algIter` is `algStep` applied to the $k$-th iterate. -/
@[simp, grind =]
theorem algIter_succ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c : E) (h : E → ℝ) (gradH : E → E) (x₀ : E) (β : ℝ) (k : ℕ) :
    algIter c h gradH x₀ β (k + 1) = algStep c h gradH x₀ β (algIter c h gradH x₀ β k) := by rfl

/-- Under rescaling $\tilde{h} = h / |h(x_0)|$ and $\nabla \tilde{h} = |h(x_0)|^{-1} \nabla h$,
`compGradMixingForm` is invariant. -/
theorem compGradMixingForm_rescaledConstraint {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {h : E → ℝ} {x₀ : E} (hx₀ : h x₀ < 0) (c : E) (gradH : E → E) (x : E) :
    compGradMixingForm (rescaledConstraint h x₀) x₀ c (|h x₀|⁻¹ • gradH x) x =
      compGradMixingForm h x₀ c (gradH x) x := by
  simp only [compGradMixingForm, interpWeight_rescaledConstraint hx₀,
    interpProj_rescaledConstraint hx₀, rescaledConstraint_anchor hx₀, smul_smul]
  congr 3; rw [abs_of_neg hx₀]; have hx₀_ne : h x₀ ≠ 0 := hx₀.ne; field_simp

/-- Equivalence between `algStep` on $(h, \nabla h)$ and `unrescaledAlgStep` on the rescaled
pair $(\tilde{h}, |h(x_0)|^{-1} \nabla h)$ when $h(x_0) < 0$. -/
theorem algStep_eq_unrescaledAlgStep_rescaled {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {h : E → ℝ} {x₀ : E} (hx₀ : h x₀ < 0) (c : E) (gradH : E → E)
    (β : ℝ) (x : E) :
    algStep c h gradH x₀ β x =
      unrescaledAlgStep c (rescaledConstraint h x₀) (fun y => |h x₀|⁻¹ • gradH y) x₀ β x := by
  simp only [algStep, unrescaledAlgStep, rescaledConstraint_le_zero_iff hx₀,
    algStepSize_eq_unrescaledStepSize_rescaledConstraint hx₀,
    compGradMixingForm_rescaledConstraint hx₀]

/-- Equivalence between `algIter` on $(h, \nabla h)$ and `unrescaledAlgIter` on the rescaled
pair $(\tilde{h}, |h(x_0)|^{-1} \nabla h)$ for all $k \in \mathbb{N}$ when $h(x_0) < 0$. -/
theorem algIter_eq_unrescaledAlgIter_rescaled {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {h : E → ℝ} {x₀ : E} (hx₀ : h x₀ < 0) (c : E) (gradH : E → E) (β : ℝ) :
    ∀ k : ℕ, algIter c h gradH x₀ β k =
      unrescaledAlgIter c (rescaledConstraint h x₀) (fun y => |h x₀|⁻¹ • gradH y) x₀ β k
  | 0 => rfl
  | k + 1 => by
    rw [algIter_succ, unrescaledAlgIter_succ,
      algIter_eq_unrescaledAlgIter_rescaled hx₀ c gradH β k,
      algStep_eq_unrescaledAlgStep_rescaled hx₀]

/-- The optimal base step size $\beta = \frac{R}{L(1 + H_0 R)\sqrt{K}}$. -/
noncomputable def algOptimalBeta (R L H₀ : ℝ) (K : ℕ) : ℝ :=
  R / (L * (1 + H₀ * R) * Real.sqrt K)

/-- Definitional unfolding of `algOptimalBeta`. -/
theorem algOptimalBeta_def (R L H₀ : ℝ) (K : ℕ) :
    algOptimalBeta R L H₀ K = R / (L * (1 + H₀ * R) * Real.sqrt K) := by rfl

/-- When $R > 0$, $L > 0$, $H_0 \ge 0$, and $K > 0$, `algOptimalBeta R L H₀ K` is positive. -/
theorem algOptimalBeta_pos {R L H₀ : ℝ} {K : ℕ}
    (hR : 0 < R) (hL : 0 < L) (hH₀ : 0 ≤ H₀) (hK : 0 < K) :
    0 < algOptimalBeta R L H₀ K := by
  rw [algOptimalBeta]
  have h1 : 0 < 1 + H₀ * R := by nlinarith
  exact div_pos hR (mul_pos (mul_pos hL h1) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hK)))

/-- The returned ergodic average $\frac{1}{K} \sum_{k=0}^{K-1} g(x_k)$. -/
noncomputable def algReturnedAverage {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c : E) (h : E → ℝ) (gradH : E → E) (x₀ : E) (β : ℝ) (K : ℕ) : E :=
  (K : ℝ)⁻¹ • ∑ k ∈ Finset.range K, interpProj h x₀ (algIter c h gradH x₀ β k)

/-- Definitional unfolding of `algReturnedAverage`. -/
theorem algReturnedAverage_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c : E) (h : E → ℝ) (gradH : E → E) (x₀ : E) (β : ℝ) (K : ℕ) :
    algReturnedAverage c h gradH x₀ β K =
      (K : ℝ)⁻¹ • ∑ k ∈ Finset.range K, interpProj h x₀ (algIter c h gradH x₀ β k) := by rfl

/-- When $h$ is convex, $h(x_0) < 0$, and $K > 0$, `algReturnedAverage` lies in `feasibleSet h`. -/
theorem algReturnedAverage_mem_feasibleSet {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {c : E} {h : E → ℝ} {gradH : E → E} {x₀ : E}
    (hconv : ConvexOn ℝ Set.univ h) (hx₀ : h x₀ < 0) (β : ℝ) {K : ℕ} (hK : 0 < K) :
    algReturnedAverage c h gradH x₀ β K ∈ feasibleSet h := by
  have hcm : algReturnedAverage c h gradH x₀ β K =
      (Finset.range K).centerMass (fun _ => (1 : ℝ))
        (fun k => interpProj h x₀ (algIter c h gradH x₀ β k)) := by
    simp [Finset.centerMass, algReturnedAverage]
  rw [hcm]
  refine (convex_feasibleSet hconv).centerMass_mem (fun _ _ => zero_le_one) (by simp [hK])
    (fun k _ => interpProj_mem_feasibleSet hconv hx₀ (algIter c h gradH x₀ β k))

/-- When $h$ is convex, $h(x_0) < 0$, and $K > 0$, $h(\bar{x}_K) \le 0$. -/
theorem apply_algReturnedAverage_le_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {c : E} {h : E → ℝ} {gradH : E → E} {x₀ : E}
    (hconv : ConvexOn ℝ Set.univ h) (hx₀ : h x₀ < 0) (β : ℝ) {K : ℕ} (hK : 0 < K) :
    h (algReturnedAverage c h gradH x₀ β K) ≤ 0 :=
  algReturnedAverage_mem_feasibleSet hconv hx₀ β hK

end Papers.arxiv_2011_07016
