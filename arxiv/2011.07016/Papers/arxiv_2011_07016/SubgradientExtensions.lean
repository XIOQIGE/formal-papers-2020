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

public import PaperLib.Optimization.FirstOrder.ProjectedSubgradient
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Papers.arxiv_2011_07016.ConvergenceAnalysis

/-!
# Subgradients, Multiple Constraints, Affine Elimination, and Epigraph Reformulation

This module formalizes Section 4.1 of Riad Akrour,
Asma Atamna, and Jan Peters, *Convex Optimization with an Interpolation-based Projection and its
Application to Deep Learning* (`arXiv:2011.07016v1`) on canonical upstream carriers.

## Main declarations

* `Papers.arxiv_2011_07016.hasGradientAt_mem_hilbertSubdiff`,
  `Papers.arxiv_2011_07016.norm_mem_hilbertSubdiff_le_of_lipschitz`,
  `Papers.arxiv_2011_07016.mem_hilbertSubdiff_rescaledConstraint`:
  Convex subgradient calculus using `Optimization.hilbertSubdiff` and
  `Optimization.IsSubdifferentiableOn` for Assumption A5.
* `Papers.arxiv_2011_07016.interpProj_mem_of_convex`,
  `Papers.arxiv_2011_07016.interpProj_apply_le_zero_of_convexOn`:
  Interpolation projection invariance and feasibility on general convex domains $D$.
* `Papers.arxiv_2011_07016.maxConstraint`,
  `Papers.arxiv_2011_07016.feasibleSet_maxConstraint`,
  `Papers.arxiv_2011_07016.convexOn_maxConstraint`,
  `Papers.arxiv_2011_07016.lipschitz_maxConstraint`,
  `Papers.arxiv_2011_07016.isSubdifferentiableOn_maxConstraint`,
  `Papers.arxiv_2011_07016.interpWeight_maxConstraint_eq_inf_of_pos`,
  `Papers.arxiv_2011_07016.interpWeight_maxConstraint_eq_inf'`, and
  `Papers.arxiv_2011_07016.interpWeight_maxConstraint_min_counterexample`:
  Aggregation of $M$ convex constraints via $h(x) = \max_{i \in I} h_i(x)$, violated-index repair
  of the minimum-weight formula, and a compiling counterexample showing why unviolated indices
  $h_i(x) \le h(x_0)$ must be excluded when $h(x) > 0$.
* `Papers.arxiv_2011_07016.algIter_subgradient_inner_le_zero`,
  `Papers.arxiv_2011_07016.algReturnedAverage_subgradient_convergence_bound`,
  `Papers.arxiv_2011_07016.algBestIterateValue_subgradient_convergence_bound`, and
  `Papers.arxiv_2011_07016.algReturnedAverage_maxConstraint_convergence_bound`:
  Convergence of Algorithm 1' under Assumption A5 and for multiple constraints.
* `Papers.arxiv_2011_07016.affineParam`,
  `Papers.arxiv_2011_07016.affine_eq_iff_exists_param`,
  `Papers.arxiv_2011_07016.affine_constrained_optimal_iff`, and
  `Papers.arxiv_2011_07016.affine_elimination_convergence_bound`:
  Nullspace elimination $x = F z + x_0$ of affine equality constraints $A x = b$ together with its
  inherited $\mathcal{O}(1/\sqrt{K})$ convergence guarantee.
* `Papers.arxiv_2011_07016.epigraphObjective`, `Papers.arxiv_2011_07016.epigraphCostVec`,
  `Papers.arxiv_2011_07016.epigraphConstraint`,
  `Papers.arxiv_2011_07016.epigraph_optimal_iff`, and
  `Papers.arxiv_2011_07016.epigraph_convergence_bound`:
  Epigraph reduction of nonlinear convex objectives $\min_{h(x) \le 0} f_0(x)$ on
  `WithLp 2 (E × ℝ)` together with its inherited $\mathcal{O}(1/\sqrt{K})$ convergence guarantee.

## Source correspondence

* `arXiv:2011.07016v1`, Section 4.1:
  Assumption A5, multiple inequality constraints (`maxConstraint`,
  `interpWeight_maxConstraint_eq_inf_of_pos`, `interpWeight_maxConstraint_eq_inf'`), Algorithm 1'
  convergence (`algIter_subgradient_inner_le_zero`,
  `algReturnedAverage_subgradient_convergence_bound`,
  `algReturnedAverage_maxConstraint_convergence_bound`), affine equality elimination (`affineParam`,
  `affine_eq_iff_exists_param`, `affine_constrained_optimal_iff`,
  `affine_elimination_convergence_bound`), and epigraph reformulation
  (`epigraphObjective`, `epigraphConstraint`, `epigraph_optimal_iff`, `epigraph_convergence_bound`).

## Formalization Notes

* Section 4.1 (line 386): The paper states $\eta_x = \min_{i \in \{1\dots M\}}
  \frac{h(x_0)}{h(x_0) - h_i(x)}$ over all indices $i \in \{1\dots M\}$, which fails whenever
  $x$ is infeasible ($h(x) > 0$) yet some constraint satisfies $h_i(x) \le h(x_0) < 0$. The
  violated-index restriction `interpWeight_maxConstraint_eq_inf_of_pos` (and full-set restriction
  `interpWeight_maxConstraint_eq_inf'`) repairs this statement, while
  `interpWeight_maxConstraint_min_counterexample` refutes the unrestricted formula on
  `EuclideanSpace ℝ (Fin 2)`.
-/

public section

open scoped RealInnerProductSpace Topology BigOperators
open Set Filter InnerProductSpace

namespace Papers.arxiv_2011_07016

/-! ### Section 4.1: Convex Subgradient Calculus on `Optimization.hilbertSubdiff` -/

/-- Under convexity of $h$, `HasGradientAt h gradHx x` places `gradHx` in
`Optimization.hilbertSubdiff h x`. -/
theorem hasGradientAt_mem_hilbertSubdiff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {h : E → ℝ} {gradHx x : E}
    (hconv : ConvexOn ℝ Set.univ h) (hgrad : HasGradientAt h gradHx x) :
    gradHx ∈ Optimization.hilbertSubdiff h x :=
  Optimization.mem_hilbertSubdiff_iff.mpr (convexOn_add_inner_sub_le hconv hgrad)

private lemma mem_hilbertSubdiff_inner_sub_le {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {h : E → ℝ} {v x : E}
    (hv : v ∈ Optimization.hilbertSubdiff h x) (y : E) :
    ⟪v, y - x⟫_ℝ ≤ h y - h x := by
  linarith [Optimization.mem_hilbertSubdiff_iff.mp hv y]

/-- If $v \in \partial h(x)$ and $x^* \in \mathcal{C}$ ($h(x^*) \le 0$), then
$h(x) + \langle v, x^* - x \rangle \le 0$. -/
theorem mem_hilbertSubdiff_add_inner_le_zero_of_mem_feasibleSet {E : Type*}
    [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] {h : E → ℝ} {v x x_star : E}
    (hv : v ∈ Optimization.hilbertSubdiff h x) (hx_star : x_star ∈ feasibleSet h) :
    h x + ⟪v, x_star - x⟫_ℝ ≤ 0 :=
  (Optimization.mem_hilbertSubdiff_iff.mp hv x_star).trans
    ((mem_feasibleSet_iff h x_star).mp hx_star)

/-- Every subgradient $v \in \partial h(x)$ of an $H$-Lipschitz function $h : E \to \mathbb{R}$
with $0 \le H$ satisfies $\|v\| \le H$. -/
theorem norm_mem_hilbertSubdiff_le_of_lipschitz {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {h : E → ℝ} {v x : E} {H : ℝ}
    (hv : v ∈ Optimization.hilbertSubdiff h x) (hH_nonneg : 0 ≤ H)
    (hH : ∀ u w : E, |h u - h w| ≤ H * ‖u - w‖) : ‖v‖ ≤ H := by
  by_cases hv0 : ‖v‖ = 0
  · simp [hv0, hH_nonneg]
  · have hpos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv0)
    have h1 : ⟪v, (x + v) - x⟫_ℝ ≤ h (x + v) - h x :=
      mem_hilbertSubdiff_inner_sub_le hv (x + v)
    rw [add_sub_cancel_left, real_inner_self_eq_norm_sq] at h1
    have h3 : |h (x + v) - h x| ≤ H * ‖(x + v) - x‖ := hH (x + v) x
    rw [add_sub_cancel_left] at h3
    have hsq : ‖v‖ * ‖v‖ ≤ H * ‖v‖ := by
      calc ‖v‖ * ‖v‖ = ‖v‖ ^ 2 := (sq ‖v‖).symm
        _ ≤ h (x + v) - h x := h1
        _ ≤ |h (x + v) - h x| := le_abs_self _
        _ ≤ H * ‖v‖ := h3
    exact le_of_mul_le_mul_right hsq hpos

/-- For an affine function $h(y) = \langle a, y \rangle + b$, $a \in \partial h(x)$ everywhere. -/
theorem mem_hilbertSubdiff_affine {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : E) (b : ℝ) (x : E) : a ∈ Optimization.hilbertSubdiff (fun y ↦ ⟪a, y⟫_ℝ + b) x := by
  rw [Optimization.mem_hilbertSubdiff_iff]
  intro y; rw [inner_sub_right]; linarith

private lemma mem_hilbertSubdiff_const_smul {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {h : E → ℝ} {v x : E} {c : ℝ} (hc : 0 ≤ c)
    (hv : v ∈ Optimization.hilbertSubdiff h x) :
    c • v ∈ Optimization.hilbertSubdiff (fun y ↦ c * h y) x := by
  rw [Optimization.mem_hilbertSubdiff_iff] at hv ⊢
  intro y; rw [real_inner_smul_left]; linarith [mul_le_mul_of_nonneg_left (hv y) hc]

/-- If $v \in \partial h(x)$, then $|h(x_0)|^{-1} v \in \partial \tilde{h}(x)$ for the rescaled
constraint $\tilde{h}(y) = h(y) / |h(x_0)|$. -/
theorem mem_hilbertSubdiff_rescaledConstraint {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {h : E → ℝ} {x₀ v x : E}
    (hv : v ∈ Optimization.hilbertSubdiff h x) :
    |h x₀|⁻¹ • v ∈ Optimization.hilbertSubdiff (rescaledConstraint h x₀) x := by
  have heq : rescaledConstraint h x₀ = fun y ↦ |h x₀|⁻¹ * h y := by
    ext y; rw [rescaledConstraint_def, div_eq_inv_mul]
  rw [heq]
  exact mem_hilbertSubdiff_const_smul (inv_nonneg.mpr (abs_nonneg (h x₀))) hv

/-! ### Domain-Restricted Convexity Helper for `interpProj` -/

/-- If $D$ is convex, $x_0 \in D$, $x \in D$, and $h(x_0) < 0$, then `interpProj h x₀ x ∈ D`. -/
theorem interpProj_mem_of_convex {E : Type*} [AddCommGroup E] [Module ℝ E]
    {D : Set E} (hD : Convex ℝ D) {h : E → ℝ} {x₀ x : E}
    (hx₀D : x₀ ∈ D) (hxD : x ∈ D) (hx₀ : h x₀ < 0) :
    interpProj h x₀ x ∈ D := by
  rw [interpProj_eq_effInterpWeight]
  exact hD hxD hx₀D (effInterpWeight_nonneg hx₀ x) (one_sub_effInterpWeight_nonneg hx₀ x)
    (add_sub_cancel _ _)

/-- If $h$ is convex on a domain $D$, $x_0 \in D$, $x \in D$, and $h(x_0) < 0$, then
$h(\mathrm{interpProj}\ h\ x_0\ x) \le 0$. -/
theorem interpProj_apply_le_zero_of_convexOn {E : Type*} [AddCommGroup E] [Module ℝ E]
    {D : Set E} {h : E → ℝ} (hconv : ConvexOn ℝ D h) {x₀ x : E}
    (hx₀D : x₀ ∈ D) (hxD : x ∈ D) (hx₀ : h x₀ < 0) :
    h (interpProj h x₀ x) ≤ 0 := by
  by_cases hx : h x ≤ 0
  · rwa [interpProj_of_le hx]
  · have hxpos : 0 < h x := not_le.mp hx
    rw [interpProj_of_gt hxpos]
    have hle := hconv.2 hxD hx₀D (interpWeight_nonneg hx₀ hxpos)
      (one_sub_interpWeight_nonneg hx₀ hxpos) (add_sub_cancel _ _)
    simp only [smul_eq_mul] at hle
    exact hle.trans_eq (interpWeight_combo_cancel hx₀ hxpos)

/-! ### Section 4.1: Multiple Inequality Constraints via Pointwise Maximum -/

/-- The aggregated maximum constraint $h(x) = \max_{i \in I} h_i(x)$ for a finite nonempty family
of constraints $\{h_i\}_{i \in I}$. -/
noncomputable def maxConstraint {ι E : Type*} (I : Finset ι) (hI : I.Nonempty)
    (h : ι → E → ℝ) (x : E) : ℝ :=
  I.sup' hI (fun i ↦ h i x)

/-- Definitional unfolding of `maxConstraint`. -/
theorem maxConstraint_def {ι E : Type*} (I : Finset ι) (hI : I.Nonempty)
    (h : ι → E → ℝ) (x : E) :
    maxConstraint I hI h x = I.sup' hI (fun i ↦ h i x) := by rfl

/-- Each individual constraint $h_i(x)$ ($i \in I$) is bounded above by
`maxConstraint I hI h x`. -/
theorem le_maxConstraint {ι E : Type*} {I : Finset ι} {hI : I.Nonempty} {h : ι → E → ℝ}
    {i : ι} (hi : i ∈ I) (x : E) : h i x ≤ maxConstraint I hI h x :=
  Finset.le_sup' (fun j ↦ h j x) hi

/-- `maxConstraint I hI h x ≤ c` holds if and only if $h_i(x) \le c$ for all $i \in I$. -/
theorem maxConstraint_le_iff {ι E : Type*} {I : Finset ι} {hI : I.Nonempty}
    {h : ι → E → ℝ} (x : E) (c : ℝ) :
    maxConstraint I hI h x ≤ c ↔ ∀ i ∈ I, h i x ≤ c :=
  Finset.sup'_le_iff hI (fun i ↦ h i x)

/-- `c < maxConstraint I hI h x` holds if and only if $c < h_i(x)$ for some $i \in I$. -/
theorem lt_maxConstraint_iff {ι E : Type*} {I : Finset ι} {hI : I.Nonempty}
    {h : ι → E → ℝ} (x : E) (c : ℝ) :
    c < maxConstraint I hI h x ↔ ∃ i ∈ I, c < h i x :=
  Finset.lt_sup'_iff hI

/-- `maxConstraint I hI h x < c` holds if and only if $h_i(x) < c$ for all $i \in I$. -/
theorem maxConstraint_lt_iff {ι E : Type*} {I : Finset ι} {hI : I.Nonempty}
    {h : ι → E → ℝ} (x : E) (c : ℝ) :
    maxConstraint I hI h x < c ↔ ∀ i ∈ I, h i x < c :=
  Finset.sup'_lt_iff hI

/-- At every point $x \in E$, `maxConstraint I hI h x` is attained by at least one $i \in I$. -/
theorem exists_mem_eq_maxConstraint {ι E : Type*} (I : Finset ι) (hI : I.Nonempty)
    (h : ι → E → ℝ) (x : E) : ∃ i ∈ I, h i x = maxConstraint I hI h x := by
  obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_sup' hI (fun j ↦ h j x)
  exact ⟨i, hi, heq.symm⟩

/-- The feasible set $\mathcal{C}' = \{x \in E \mid \max_{i \in I} h_i(x) \le 0\}$ coincides with
the intersection $\{x \in E \mid \forall i \in I,\, h_i(x) \le 0\}$. -/
@[simp, grind =]
theorem feasibleSet_maxConstraint {ι E : Type*} (I : Finset ι) (hI : I.Nonempty)
    (h : ι → E → ℝ) :
    feasibleSet (maxConstraint I hI h) = {x : E | ∀ i ∈ I, h i x ≤ 0} := by
  ext x; simp [mem_feasibleSet_iff, maxConstraint_le_iff]

/-- Pointwise membership characterization for `feasibleSet (maxConstraint I hI h)`. -/
theorem mem_feasibleSet_maxConstraint_iff {ι E : Type*} {I : Finset ι} {hI : I.Nonempty}
    {h : ι → E → ℝ} (x : E) :
    x ∈ feasibleSet (maxConstraint I hI h) ↔ ∀ i ∈ I, h i x ≤ 0 := by
  simp [feasibleSet_maxConstraint]

/-- If every $h_i$ ($i \in I$) is convex on $E$, then `maxConstraint I hI h` is convex on $E$. -/
theorem convexOn_maxConstraint {ι E : Type*} [AddCommMonoid E] [Module ℝ E]
    {I : Finset ι} {hI : I.Nonempty} {h : ι → E → ℝ}
    (hconv : ∀ i ∈ I, ConvexOn ℝ Set.univ (h i)) :
    ConvexOn ℝ Set.univ (maxConstraint I hI h) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  rw [maxConstraint_le_iff]; intro i hi
  have hle := (hconv i hi).2 (mem_univ x) (mem_univ y) ha hb hab
  simp only [smul_eq_mul] at hle ⊢
  have hx : a * h i x ≤ a * maxConstraint I hI h x :=
    mul_le_mul_of_nonneg_left (le_maxConstraint hi x) ha
  have hy : b * h i y ≤ b * maxConstraint I hI h y :=
    mul_le_mul_of_nonneg_left (le_maxConstraint hi y) hb
  linarith

/-- If every $h_i$ ($i \in I$) is $H$-Lipschitz, then `maxConstraint I hI h` is $H$-Lipschitz. -/
theorem lipschitz_maxConstraint {ι E : Type*} [SeminormedAddCommGroup E]
    {I : Finset ι} {hI : I.Nonempty} {h : ι → E → ℝ} {H : ℝ}
    (hH : ∀ i ∈ I, ∀ x y : E, |h i x - h i y| ≤ H * ‖x - y‖) (x y : E) :
    |maxConstraint I hI h x - maxConstraint I hI h y| ≤ H * ‖x - y‖ := by
  rw [abs_sub_le_iff]; constructor
  · rw [sub_le_iff_le_add, maxConstraint_le_iff]; intro i hi
    have h1 : h i x - h i y ≤ H * ‖x - y‖ := (le_abs_self _).trans (hH i hi x y)
    have h2 : h i y ≤ maxConstraint I hI h y := le_maxConstraint hi y
    linarith
  · rw [sub_le_iff_le_add, maxConstraint_le_iff]; intro i hi
    have habs := hH i hi x y; rw [abs_sub_comm] at habs
    have h1 : h i y - h i x ≤ H * ‖x - y‖ := (le_abs_self _).trans habs
    have h2 : h i x ≤ maxConstraint I hI h x := le_maxConstraint hi x
    linarith

/-- Any subgradient $v \in \partial h_i(x)$ of an active constraint $h_i(x) = \max_{j \in I} h_j(x)$
belongs to `Optimization.hilbertSubdiff (maxConstraint I hI h) x`. -/
theorem mem_hilbertSubdiff_maxConstraint {ι E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {I : Finset ι} {hI : I.Nonempty} {h : ι → E → ℝ}
    {i : ι} {x v : E} (hi : i ∈ I) (hactive : h i x = maxConstraint I hI h x)
    (hv : v ∈ Optimization.hilbertSubdiff (h i) x) :
    v ∈ Optimization.hilbertSubdiff (maxConstraint I hI h) x := by
  rw [Optimization.mem_hilbertSubdiff_iff] at hv ⊢
  intro y; rw [← hactive]; exact (hv y).trans (le_maxConstraint hi y)

/-- If every $h_i$ ($i \in I$) is everywhere subdifferentiable on `Set.univ`, then
`maxConstraint I hI h` is everywhere subdifferentiable on `Set.univ`. -/
theorem isSubdifferentiableOn_maxConstraint {ι E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {I : Finset ι} {hI : I.Nonempty} {h : ι → E → ℝ}
    (hsub : ∀ i ∈ I, Optimization.IsSubdifferentiableOn Set.univ (h i)) :
    Optimization.IsSubdifferentiableOn Set.univ (maxConstraint I hI h) := by
  intro x _
  obtain ⟨i, hi, hactive⟩ := exists_mem_eq_maxConstraint I hI h x
  obtain ⟨v, hv⟩ := hsub i hi x (mem_univ x)
  exact ⟨v, mem_hilbertSubdiff_maxConstraint hi hactive hv⟩

/-- Violated-index identity for the multi-constraint interpolation weight: whenever
$h(x_0) < 0$ and $x$ violates at least one constraint ($0 < h(x) = \max_{i \in I} h_i(x)$),
let $V = \{i \in I \mid 0 < h_i(x)\}$. Then $V$ is nonempty and
$\eta_x = \min_{i \in V} \frac{h(x_0)}{h(x_0) - h_i(x)}$. -/
theorem interpWeight_maxConstraint_eq_inf_of_pos {ι E : Type*} (I : Finset ι) (hI : I.Nonempty)
    (h : ι → E → ℝ) {x₀ x : E}
    (hx₀ : maxConstraint I hI h x₀ < 0) (hx : 0 < maxConstraint I hI h x) :
    ∃ hV : (I.filter (fun i ↦ 0 < h i x)).Nonempty,
      interpWeight (maxConstraint I hI h) x₀ x =
        (I.filter (fun i ↦ 0 < h i x)).inf' hV
          (fun i ↦ maxConstraint I hI h x₀ / (maxConstraint I hI h x₀ - h i x)) := by
  classical
  let m₀ := maxConstraint I hI h x₀
  let M := maxConstraint I hI h x
  obtain ⟨i_max, hi_max, hactive⟩ := exists_mem_eq_maxConstraint I hI h x
  have hV : (I.filter (fun i ↦ 0 < h i x)).Nonempty :=
    ⟨i_max, Finset.mem_filter.mpr ⟨hi_max, hactive.symm ▸ hx⟩⟩
  refine ⟨hV, le_antisymm ?_ ?_⟩
  · rw [Finset.le_inf'_iff]; intro i hi
    obtain ⟨hiI, hi_pos⟩ := Finset.mem_filter.mp hi
    have hhi : m₀ < h i x := hx₀.trans hi_pos
    have hle : h i x ≤ M := le_maxConstraint hiI x
    rw [interpWeight_def]; change m₀ / (m₀ - M) ≤ m₀ / (m₀ - h i x)
    rw [← neg_div_neg_eq m₀ (m₀ - M), neg_sub, ← neg_div_neg_eq m₀ (m₀ - h i x), neg_sub]
    exact div_le_div_of_nonneg_left (by linarith : 0 ≤ -m₀) (sub_pos.mpr hhi) (by linarith)
  · rw [interpWeight_def, ← hactive]
    exact Finset.inf'_le (fun j ↦ m₀ / (m₀ - h j x))
      (Finset.mem_filter.mpr ⟨hi_max, hactive.symm ▸ hx⟩)

/-- Full-index multi-constraint interpolation weight identity under the guard
$\forall i \in I,\, h(x_0) < h_i(x)$:
$\eta_x = \min_{i \in I} \frac{h(x_0)}{h(x_0) - h_i(x)}$. -/
theorem interpWeight_maxConstraint_eq_inf' {ι E : Type*} (I : Finset ι) (hI : I.Nonempty)
    (h : ι → E → ℝ) {x₀ x : E} (hx₀ : maxConstraint I hI h x₀ < 0)
    (hx : ∀ i ∈ I, maxConstraint I hI h x₀ < h i x) :
    interpWeight (maxConstraint I hI h) x₀ x =
      I.inf' hI (fun i ↦ maxConstraint I hI h x₀ / (maxConstraint I hI h x₀ - h i x)) := by
  let m₀ := maxConstraint I hI h x₀
  let M := maxConstraint I hI h x
  apply le_antisymm
  · rw [Finset.le_inf'_iff]; intro i hi
    have hhi : m₀ < h i x := hx i hi
    have hle : h i x ≤ M := le_maxConstraint hi x
    rw [interpWeight_def]; change m₀ / (m₀ - M) ≤ m₀ / (m₀ - h i x)
    rw [← neg_div_neg_eq m₀ (m₀ - M), neg_sub, ← neg_div_neg_eq m₀ (m₀ - h i x), neg_sub]
    exact div_le_div_of_nonneg_left (by linarith : 0 ≤ -m₀) (sub_pos.mpr hhi) (by linarith)
  · obtain ⟨i, hi, hactive⟩ := exists_mem_eq_maxConstraint I hI h x
    rw [interpWeight_def, ← hactive]
    exact Finset.inf'_le (fun j ↦ m₀ / (m₀ - h j x)) hi

/-- Compiling counterexample on `EuclideanSpace ℝ (Fin 2)` refuting the unrestricted minimum-weight
formula over all $i \in \{0, 1\}$: for $h_i(y) = y_i - 1$, anchor $x_0 = (0, 0)$, query point
$x = (2, -3)$, and linear objective $f(y) = -y_0$ satisfying Assumptions A1 and A3–A5, we have
$h(x_0) = -1 < 0$, $h(x) = 1 > 0$, $\eta_x = 1/2$ (matching the violated-index formula), whereas
$\min_{i \in \{0, 1\}} \frac{h(x_0)}{h(x_0) - h_i(x)} = -1/3 \ne 1/2$. -/
theorem interpWeight_maxConstraint_min_counterexample :
    let I : Finset (Fin 2) := Finset.univ
    let hI : I.Nonempty := Finset.univ_nonempty
    let e : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦
      WithLp.toLp 2 (fun j ↦ if j = i then (1 : ℝ) else 0)
    let hs : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun i y ↦ ⟪e i, y⟫_ℝ - 1
    let h := maxConstraint I hI hs
    let c : EuclideanSpace ℝ (Fin 2) := -(e 0)
    let x₀ : EuclideanSpace ℝ (Fin 2) := 0
    let x_star : EuclideanSpace ℝ (Fin 2) := e 0
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, -3]
    (ConvexOn ℝ Set.univ h ∧ Optimization.IsSubdifferentiableOn Set.univ h ∧
      (∀ u v, |h u - h v| ≤ 1 * ‖u - v‖) ∧ ‖c‖ ≤ 1 ∧ h x₀ < 0 ∧
      x_star ∈ feasibleSet h ∧ (∀ y ∈ feasibleSet h, ⟪c, x_star⟫_ℝ ≤ ⟪c, y⟫_ℝ) ∧
      ‖x₀ - x_star‖ ≤ 1) ∧
      0 < h x ∧ interpWeight h x₀ x = (1 / 2 : ℝ) ∧
      I.inf' hI (fun i ↦ h x₀ / (h x₀ - hs i x)) = (-1 / 3 : ℝ) ∧
      interpWeight h x₀ x ≠ I.inf' hI (fun i ↦ h x₀ / (h x₀ - hs i x)) := by
  intro I hI e hs h c x₀ x_star x
  have he_inner : ∀ i (y : EuclideanSpace ℝ (Fin 2)), ⟪e i, y⟫_ℝ = y i := fun i y ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, e]
  have he_norm : ∀ i, ‖e i‖ = 1 := fun i ↦ by
    rw [EuclideanSpace.norm_eq]
    fin_cases i <;> simp [e]
  have hs_val : ∀ i y, hs i y = y i - 1 := fun i y ↦ by simp [hs, he_inner]
  have hx0_val : h x₀ = -1 := by
    rw [show h x₀ = maxConstraint I hI hs x₀ by rfl, maxConstraint_def]
    refine le_antisymm ?_ ?_
    · rw [Finset.sup'_le_iff]; intro i _; simp [hs_val, x₀]
    · exact (Finset.le_sup' (fun j ↦ hs j x₀) (Finset.mem_univ (0 : Fin 2))).trans_eq' (by
        simp [hs_val, x₀])
  have hx_val : h x = 1 := by
    rw [show h x = maxConstraint I hI hs x by rfl, maxConstraint_def]
    refine le_antisymm ?_ ?_
    · rw [Finset.sup'_le_iff]; intro i _
      fin_cases i <;> simp [hs_val, x] <;> norm_num
    · refine le_trans ?_ (Finset.le_sup' (fun j ↦ hs j x) (Finset.mem_univ (0 : Fin 2)))
      simp [hs_val, x]; norm_num
  have hconv : ConvexOn ℝ Set.univ h := convexOn_maxConstraint fun i _ ↦
    ⟨convex_univ, fun u _ v _ a b _ _ _ ↦ by
      simp [hs, inner_add_right, real_inner_smul_right]; linarith⟩
  have hsub : Optimization.IsSubdifferentiableOn Set.univ h :=
    isSubdifferentiableOn_maxConstraint fun i _ y _ ↦ ⟨e i, mem_hilbertSubdiff_affine (e i) (-1) y⟩
  have hLip : ∀ u v, |h u - h v| ≤ 1 * ‖u - v‖ := lipschitz_maxConstraint fun i _ u v ↦ by
    have hdiff : hs i u - hs i v = ⟪e i, u - v⟫_ℝ := by simp [hs, inner_sub_right]
    rw [hdiff, one_mul]
    exact (abs_real_inner_le_norm (e i) (u - v)).trans_eq (by rw [he_norm i, one_mul])
  have hc_norm : ‖c‖ ≤ 1 := by dsimp [c]; rw [norm_neg, he_norm 0]
  have hx_star_mem : x_star ∈ feasibleSet h := by
    rw [mem_feasibleSet_maxConstraint_iff]; intro i _
    fin_cases i <;> simp [hs_val, x_star, e]
  have hx_star_opt : ∀ y ∈ feasibleSet h, ⟪c, x_star⟫_ℝ ≤ ⟪c, y⟫_ℝ := fun y hy ↦ by
    have hy0 : hs 0 y ≤ 0 := (mem_feasibleSet_maxConstraint_iff y).mp hy 0 (Finset.mem_univ 0)
    simp only [c, x_star, inner_neg_left, he_inner] at hy0 ⊢
    simpa [hs_val, e] using hy0
  have hx_star_R : ‖x₀ - x_star‖ ≤ 1 := by simp [x₀, x_star, he_norm 0]
  have hw : interpWeight h x₀ x = (1 / 2 : ℝ) := by
    rw [interpWeight_def, hx0_val, hx_val]; norm_num
  have hinf : I.inf' hI (fun i ↦ h x₀ / (h x₀ - hs i x)) = (-1 / 3 : ℝ) := by
    rw [hx0_val]
    refine le_antisymm ?_ ?_
    · refine (Finset.inf'_le _ (Finset.mem_univ (1 : Fin 2))).trans_eq ?_
      simp [hs_val, x]; norm_num
    · rw [Finset.le_inf'_iff]; intro i _
      fin_cases i <;> simp [hs_val, x] <;> norm_num
  refine ⟨⟨hconv, hsub, hLip, hc_norm, by linarith, hx_star_mem, hx_star_opt, hx_star_R⟩,
    by linarith, hw, hinf, ?_⟩
  rw [hw, hinf]; norm_num

/-! ### Section 4.1: Convergence of Algorithm 1' under Subgradient Assumption A5 -/

/-- One-step invariance of $\langle c, g(x) - x_0 \rangle \le 0$ for `algStep` with any vector
field `subgradH` satisfying $\|c\| \le L$ and $\|\mathrm{subgradH}(x)\| \le H$ when
$\beta L (H / |h(x_0)|) \le 1$. -/
theorem algStep_subgradient_inner_le_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {c : E} {h : E → ℝ} {subgradH : E → E} {x₀ x : E}
    {L H β : ℝ} (hL : ‖c‖ ≤ L) (hH : ‖subgradH x‖ ≤ H)
    (hx₀ : h x₀ < 0) (hβ_nonneg : 0 ≤ β) (hβ_le : β * L * (H / |h x₀|) ≤ 1)
    (hx_neg : ⟪c, interpProj h x₀ x - x₀⟫_ℝ ≤ 0) :
    ⟪c, interpProj h x₀ (algStep c h subgradH x₀ β x) - x₀⟫_ℝ ≤ 0 := by
  let x_next := algStep c h subgradH x₀ β x
  rw [interpProj_sub_anchor, real_inner_smul_right]
  refine mul_nonpos_of_nonneg_of_nonpos (effInterpWeight_nonneg hx₀ x_next) ?_
  by_cases hx : h x ≤ 0
  · have hstep : x_next - x₀ = (x - x₀) - β • c := by
      dsimp [x_next]; rw [algStep_of_le hx, sub_right_comm]
    rw [hstep, inner_sub_right, real_inner_smul_right]
    have hprev : ⟪c, x - x₀⟫_ℝ ≤ 0 := by rwa [interpProj_of_le hx] at hx_neg
    linarith [mul_nonneg hβ_nonneg (real_inner_self_nonneg : 0 ≤ ⟪c, c⟫_ℝ)]
  · have hxpos : 0 < h x := not_le.mp hx
    have hstep : x_next - x₀ =
        (x - x₀) - β • c - (β * (⟪c, interpProj h x₀ x - x₀⟫_ℝ / h x₀)) • subgradH x := by
      dsimp [x_next]; rw [algStep_of_gt_eq hx₀ hxpos, smul_add, smul_smul]; module
    rw [hstep, inner_sub_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right]
    have hfactor :
        ⟪c, x - x₀⟫_ℝ - β * ⟪c, c⟫_ℝ -
            β * (⟪c, interpProj h x₀ x - x₀⟫_ℝ / h x₀) * ⟪c, subgradH x⟫_ℝ =
          -β * ⟪c, c⟫_ℝ + ⟪c, interpProj h x₀ x - x₀⟫_ℝ *
            ((interpWeight h x₀ x)⁻¹ - (β / h x₀) * ⟪c, subgradH x⟫_ℝ) := by
      rw [interpProj_sub_anchor_of_gt hxpos, real_inner_smul_right]
      have hη_ne : interpWeight h x₀ x ≠ 0 := (interpWeight_pos hx₀ hxpos).ne'
      field_simp [hη_ne]; ring
    rw [hfactor]
    have hL_nonneg : 0 ≤ L := (norm_nonneg c).trans hL
    have hcs : |⟪c, subgradH x⟫_ℝ| ≤ L * H :=
      (abs_real_inner_le_norm c (subgradH x)).trans
        (mul_le_mul hL hH (norm_nonneg _) hL_nonneg)
    have hterm_abs : |(β / h x₀) * ⟪c, subgradH x⟫_ℝ| ≤ β * L * (H / |h x₀|) := by
      rw [abs_mul, abs_div, abs_of_nonneg hβ_nonneg]
      calc β / |h x₀| * |⟪c, subgradH x⟫_ℝ|
          ≤ β / |h x₀| * (L * H) :=
            mul_le_mul_of_nonneg_left hcs (div_nonneg hβ_nonneg (abs_nonneg _))
        _ = β * L * (H / |h x₀|) := by ring
    have hterm_le_one : (β / h x₀) * ⟪c, subgradH x⟫_ℝ ≤ 1 :=
      ((le_abs_self _).trans hterm_abs).trans hβ_le
    have hinv_gt_one : 1 < (interpWeight h x₀ x)⁻¹ :=
      one_lt_inv_iff₀.mpr ⟨interpWeight_pos hx₀ hxpos, interpWeight_lt_one hx₀ hxpos⟩
    have hprod_nonpos :
        ⟪c, interpProj h x₀ x - x₀⟫_ℝ *
          ((interpWeight h x₀ x)⁻¹ - (β / h x₀) * ⟪c, subgradH x⟫_ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hx_neg (by linarith)
    linarith [mul_nonneg hβ_nonneg (real_inner_self_nonneg : 0 ≤ ⟪c, c⟫_ℝ)]

/-- Subgradient invariant for `algIter c h subgradH x₀ β`: when $\|c\| \le L$, $h$ is convex and
$H$-Lipschitz ($0 \le H$), $\mathrm{subgradH}(x) \in \partial h(x)$ everywhere, $h(x_0) < 0$,
$0 \le \beta$, and $\beta L (H / |h(x_0)|) \le 1$, every iterate satisfies
$\langle c, g(x_k) - x_0 \rangle \le 0$. -/
theorem algIter_subgradient_inner_le_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {c : E} {h : E → ℝ} {subgradH : E → E} {x₀ : E}
    {L H β : ℝ} (hL : ‖c‖ ≤ L)
    (hsub : ∀ x : E, subgradH x ∈ Optimization.hilbertSubdiff h x)
    (hH_nonneg : 0 ≤ H) (hH : ∀ x y : E, |h x - h y| ≤ H * ‖x - y‖)
    (hx₀ : h x₀ < 0) (hβ_nonneg : 0 ≤ β) (hβ_le : β * L * (H / |h x₀|) ≤ 1) :
    ∀ k : ℕ, ⟪c, interpProj h x₀ (algIter c h subgradH x₀ β k) - x₀⟫_ℝ ≤ 0
  | 0 => by simp [interpProj_anchor hx₀.le]
  | k + 1 => by
    rw [algIter_succ]
    exact algStep_subgradient_inner_le_zero hL
      (norm_mem_hilbertSubdiff_le_of_lipschitz (hsub _) hH_nonneg hH) hx₀ hβ_nonneg hβ_le
      (algIter_subgradient_inner_le_zero hL hsub hH_nonneg hH hx₀ hβ_nonneg hβ_le k)

/-- One-step squared distance recurrence under a subgradient selection $\mathrm{subgradH}(x) \in
\partial h(x)$: $\|x_{k+1} - x^*\|^2 \le \|x_k - x^*\|^2 + \beta^2 L^2 (1 + H_0 R)^2 -
2 \beta \langle c, g(x_k) - x^* \rangle$. -/
theorem algStep_subgradient_sq_dist_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {c : E} {h : E → ℝ} {subgradH : E → E} {x₀ x x_star : E}
    {L H R β : ℝ} (hL : ‖c‖ ≤ L) (hconv : ConvexOn ℝ Set.univ h)
    (hsub : subgradH x ∈ Optimization.hilbertSubdiff h x) (hH : ‖subgradH x‖ ≤ H)
    (hx₀ : h x₀ < 0) (hx_star : x_star ∈ feasibleSet h)
    (hopt : ∀ y ∈ feasibleSet h, ⟪c, x_star⟫_ℝ ≤ ⟪c, y⟫_ℝ)
    (hR_nonneg : 0 ≤ R) (hR : ‖x₀ - x_star‖ ≤ R)
    (hβ_nonneg : 0 ≤ β) (hx_neg : ⟪c, interpProj h x₀ x - x₀⟫_ℝ ≤ 0) :
    ‖algStep c h subgradH x₀ β x - x_star‖ ^ 2 ≤
      ‖x - x_star‖ ^ 2 + β ^ 2 * (L * (1 + (H / |h x₀|) * R)) ^ 2 -
        2 * β * ⟪c, interpProj h x₀ x - x_star⟫_ℝ := by
  have hL_nonneg : 0 ≤ L := (norm_nonneg c).trans hL
  have hH_nonneg : 0 ≤ H := (norm_nonneg (subgradH x)).trans hH
  have hH₀_nonneg : 0 ≤ H / |h x₀| := div_nonneg hH_nonneg (abs_nonneg _)
  by_cases hx : h x ≤ 0
  · rw [algStep_of_le hx, interpProj_of_le hx]
    have hsub_eq : x - β • c - x_star = (x - x_star) - β • c := sub_right_comm x (β • c) x_star
    rw [hsub_eq, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_nonneg hβ_nonneg,
      real_inner_smul_right, real_inner_comm]
    have hnorm_c : (β * ‖c‖) ^ 2 ≤ β ^ 2 * (L * (1 + (H / |h x₀|) * R)) ^ 2 := by
      rw [mul_pow]
      refine mul_le_mul_of_nonneg_left (sq_le_sq.mpr ?_) (sq_nonneg β)
      rw [abs_of_nonneg (norm_nonneg c), abs_of_nonneg (mul_nonneg hL_nonneg (by positivity))]
      nlinarith [mul_nonneg hH₀_nonneg hR_nonneg]
    linarith
  · have hxpos : 0 < h x := not_le.mp hx
    let d := c + (⟪c, interpProj h x₀ x - x₀⟫_ℝ / h x₀) • subgradH x
    have hstep_eq : algStep c h subgradH x₀ β x - x_star = (x - x_star) - β • d := by
      rw [algStep_of_gt_eq hx₀ hxpos]; exact sub_right_comm x (β • d) x_star
    rw [hstep_eq, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_nonneg hβ_nonneg,
      real_inner_smul_right, real_inner_comm]
    have hinner_d : ⟪c, interpProj h x₀ x - x_star⟫_ℝ ≤ ⟪d, x - x_star⟫_ℝ := by
      dsimp [d]; rw [inner_add_left, real_inner_smul_left]
      have hx_decomp : x - x_star =
          (interpProj h x₀ x - x_star) - (h x / h x₀) • (interpProj h x₀ x - x₀) := by
        rw [interpProj_sub_anchor_of_gt hxpos, smul_smul]
        have hx₀_ne : h x₀ ≠ 0 := hx₀.ne
        have hden_ne : h x₀ - h x ≠ 0 := (sub_neg.mpr (hx₀.trans hxpos)).ne
        have hcoeff : h x / h x₀ * interpWeight h x₀ x = interpWeight h x₀ x - 1 := by
          rw [interpWeight_def]; field_simp; ring
        rw [hcoeff, interpProj_of_gt hxpos]; module
      have hc_decomp : ⟪c, x - x_star⟫_ℝ =
          ⟪c, interpProj h x₀ x - x_star⟫_ℝ - (h x / h x₀) * ⟪c, interpProj h x₀ x - x₀⟫_ℝ := by
        conv_lhs => rw [hx_decomp]
        rw [inner_sub_right, real_inner_smul_right]
      rw [hc_decomp]
      have hcomb :
          ⟪c, interpProj h x₀ x - x_star⟫_ℝ - (h x / h x₀) * ⟪c, interpProj h x₀ x - x₀⟫_ℝ +
              (⟪c, interpProj h x₀ x - x₀⟫_ℝ / h x₀) * ⟪subgradH x, x - x_star⟫_ℝ =
            ⟪c, interpProj h x₀ x - x_star⟫_ℝ +
              (⟪c, interpProj h x₀ x - x₀⟫_ℝ / h x₀) * (⟪subgradH x, x - x_star⟫_ℝ - h x) := by
        ring
      rw [hcomb]
      have hsub_ineq : h x + ⟪subgradH x, x_star - x⟫_ℝ ≤ 0 :=
        mem_hilbertSubdiff_add_inner_le_zero_of_mem_feasibleSet hsub hx_star
      have hsub_ge : 0 ≤ ⟪subgradH x, x - x_star⟫_ℝ - h x := by
        have hneg : ⟪subgradH x, x_star - x⟫_ℝ = -⟪subgradH x, x - x_star⟫_ℝ := by
          rw [← inner_neg_right, neg_sub]
        linarith
      linarith [mul_nonneg ((mixingCoeff_nonneg_iff hx₀).mpr hx_neg) hsub_ge]
    have hopt_gx : ⟪c, x_star⟫_ℝ ≤ ⟪c, interpProj h x₀ x⟫_ℝ :=
      hopt _ (interpProj_mem_feasibleSet hconv hx₀ x)
    have hinner_abs : |⟪c, interpProj h x₀ x - x₀⟫_ℝ| ≤ L * R := by
      rw [abs_of_nonpos hx_neg, ← inner_neg_right, neg_sub]
      have hle1 : ⟪c, x₀ - interpProj h x₀ x⟫_ℝ ≤ ⟪c, x₀ - x_star⟫_ℝ := by
        rw [inner_sub_right, inner_sub_right]; linarith
      exact hle1.trans ((real_inner_le_norm c (x₀ - x_star)).trans
        (mul_le_mul hL hR (norm_nonneg _) hL_nonneg))
    have hnorm_d : ‖d‖ ≤ L * (1 + (H / |h x₀|) * R) := by
      dsimp [d]
      calc ‖c + (⟪c, interpProj h x₀ x - x₀⟫_ℝ / h x₀) • subgradH x‖
          ≤ ‖c‖ + ‖(⟪c, interpProj h x₀ x - x₀⟫_ℝ / h x₀) • subgradH x‖ := norm_add_le _ _
        _ = ‖c‖ + (|⟪c, interpProj h x₀ x - x₀⟫_ℝ| / |h x₀|) * ‖subgradH x‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_div]
        _ ≤ L + ((L * R) / |h x₀|) * H := by
          have hdiv_le : |⟪c, interpProj h x₀ x - x₀⟫_ℝ| / |h x₀| ≤ (L * R) / |h x₀| :=
            div_le_div_of_nonneg_right hinner_abs (abs_nonneg _)
          have hmul_le := mul_le_mul hdiv_le hH (norm_nonneg _)
            (div_nonneg (mul_nonneg hL_nonneg hR_nonneg) (abs_nonneg _))
          linarith
        _ = L * (1 + (H / |h x₀|) * R) := by ring
    have hsq_d : (β * ‖d‖) ^ 2 ≤ β ^ 2 * (L * (1 + (H / |h x₀|) * R)) ^ 2 := by
      rw [mul_pow]
      refine mul_le_mul_of_nonneg_left (sq_le_sq.mpr ?_) (sq_nonneg β)
      rw [abs_of_nonneg (norm_nonneg d), abs_of_nonneg (mul_nonneg hL_nonneg (by positivity))]
      exact hnorm_d
    nlinarith

/-- Telescoping ergodic suboptimality bound under a subgradient selection $\mathrm{subgradH}(x) \in
\partial h(x)$ for any step size $0 < \beta$ satisfying $\beta L (H / |h(x_0)|) \le 1$. -/
theorem algReturnedAverage_subgradient_bound_of_stepSize {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : E → ℝ} {c : E} {h : E → ℝ} {subgradH : E → E}
    {x₀ x_star : E} {L H R β : ℝ} {K : ℕ}
    (hf : ∀ x : E, f x = ⟪c, x⟫_ℝ) (hL : ‖c‖ ≤ L)
    (hconv : ConvexOn ℝ Set.univ h)
    (hsub : ∀ x : E, subgradH x ∈ Optimization.hilbertSubdiff h x)
    (hH_nonneg : 0 ≤ H) (hH : ∀ x y : E, |h x - h y| ≤ H * ‖x - y‖)
    (hx₀ : h x₀ < 0) (hx_star : x_star ∈ feasibleSet h)
    (hopt : ∀ x ∈ feasibleSet h, f x_star ≤ f x)
    (hR_nonneg : 0 ≤ R) (hR : ‖x₀ - x_star‖ ≤ R)
    (hK : 0 < K) (hβ_pos : 0 < β) (hβ_le : β * L * (H / |h x₀|) ≤ 1) :
    f (algReturnedAverage c h subgradH x₀ β K) - f x_star ≤
      R ^ 2 / (2 * β * (K : ℝ)) + β * (L * (1 + (H / |h x₀|) * R)) ^ 2 / 2 := by
  let xSeq : ℕ → E := algIter c h subgradH x₀ β
  let A : ℝ := (L * (1 + (H / |h x₀|) * R)) ^ 2
  have hopt_inner : ∀ y ∈ feasibleSet h, ⟪c, x_star⟫_ℝ ≤ ⟪c, y⟫_ℝ := fun y hy ↦ by
    simpa [hf x_star, hf y] using hopt y hy
  have hstep : ∀ k : ℕ,
      2 * β * ⟪c, interpProj h x₀ (xSeq k) - x_star⟫_ℝ ≤
        (‖xSeq k - x_star‖ ^ 2 - ‖xSeq (k + 1) - x_star‖ ^ 2) + β ^ 2 * A := fun k ↦ by
    have hneg := algIter_subgradient_inner_le_zero hL hsub hH_nonneg hH hx₀ hβ_pos.le hβ_le k
    have hdist := algStep_subgradient_sq_dist_le hL hconv (hsub (xSeq k))
      (norm_mem_hilbertSubdiff_le_of_lipschitz (hsub (xSeq k)) hH_nonneg hH)
      hx₀ hx_star hopt_inner hR_nonneg hR hβ_pos.le hneg
    dsimp [xSeq, A] at hdist ⊢; rw [algIter_succ]; linarith
  have hsum_le := Finset.sum_le_sum (fun k (_ : k ∈ Finset.range K) ↦ hstep k)
  have htele :
      ∑ k ∈ Finset.range K, (‖xSeq k - x_star‖ ^ 2 - ‖xSeq (k + 1) - x_star‖ ^ 2) =
        ‖xSeq 0 - x_star‖ ^ 2 - ‖xSeq K - x_star‖ ^ 2 := by
    simpa using Finset.sum_range_sub' (fun k ↦ ‖xSeq k - x_star‖ ^ 2) K
  rw [Finset.sum_add_distrib, htele, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_le
  have hR_sq : ‖xSeq 0 - x_star‖ ^ 2 ≤ R ^ 2 := by
    dsimp [xSeq]; rw [algIter_zero]
    exact sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hR_nonneg]; exact hR)
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hK_ne : (K : ℝ) ≠ 0 := hK_pos.ne'
  have havg_eq :
      f (algReturnedAverage c h subgradH x₀ β K) - f x_star =
        (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, ⟪c, interpProj h x₀ (xSeq k) - x_star⟫_ℝ := by
    rw [hf, hf, algReturnedAverage_def, real_inner_smul_right, inner_sum]
    have hsum_sub :
        ∑ k ∈ Finset.range K, ⟪c, interpProj h x₀ (xSeq k) - x_star⟫_ℝ =
          (∑ k ∈ Finset.range K, ⟪c, interpProj h x₀ (xSeq k)⟫_ℝ) - (K : ℝ) * ⟪c, x_star⟫_ℝ := by
      simp [inner_sub_right, Finset.sum_sub_distrib]
    dsimp [xSeq] at hsum_sub ⊢; rw [hsum_sub]; field_simp [hK_ne]
  have hsum_inner_le :
      (2 * β) * ∑ k ∈ Finset.range K, ⟪c, interpProj h x₀ (xSeq k) - x_star⟫_ℝ ≤
        R ^ 2 + (K : ℝ) * (β ^ 2 * A) := by
    rw [← Finset.mul_sum] at hsum_le
    linarith [sq_nonneg ‖xSeq K - x_star‖]
  rw [havg_eq]
  have hdiv :
      (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, ⟪c, interpProj h x₀ (xSeq k) - x_star⟫_ℝ ≤
        (K : ℝ)⁻¹ * ((R ^ 2 + (K : ℝ) * (β ^ 2 * A)) / (2 * β)) :=
    mul_le_mul_of_nonneg_left ((le_div_iff₀' (by positivity)).mpr hsum_inner_le)
      (inv_nonneg.mpr hK_pos.le)
  refine hdiv.trans_eq ?_
  dsimp [A]; have hβ_ne : β ≠ 0 := hβ_pos.ne'; field_simp [hK_ne, hβ_ne]

/-- Subgradient convergence theorem: under a convex $H$-Lipschitz constraint $h$ with subgradient
selection $\mathrm{subgradH}(x) \in \partial h(x)$, $H_0 = H / |h(x_0)|$,
$K \ge \frac{R^2 H_0^2}{(1 + H_0 R)^2}$, and $\beta = \frac{R}{L (1 + H_0 R) \sqrt{K}}$, the
returned average $\bar{x}_K = \frac{1}{K}\sum_{k=0}^{K-1} g(x_k)$ lies in $\mathcal{C}$ and
satisfies $f(\bar{x}_K) - f(x^*) \le \frac{R L (1 + H_0 R)}{\sqrt{K}}$. -/
theorem algReturnedAverage_subgradient_convergence_bound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : E → ℝ} {c : E} {h : E → ℝ} {subgradH : E → E}
    {x₀ x_star : E} {L H R : ℝ} {K : ℕ}
    (hf : ∀ x : E, f x = ⟪c, x⟫_ℝ) (hL : ‖c‖ ≤ L)
    (hconv : ConvexOn ℝ Set.univ h)
    (hsub : ∀ x : E, subgradH x ∈ Optimization.hilbertSubdiff h x)
    (hH_nonneg : 0 ≤ H) (hH : ∀ x y : E, |h x - h y| ≤ H * ‖x - y‖)
    (hx₀ : h x₀ < 0) (hx_star : x_star ∈ feasibleSet h)
    (hopt : ∀ x ∈ feasibleSet h, f x_star ≤ f x)
    (hR_nonneg : 0 ≤ R) (hR : ‖x₀ - x_star‖ ≤ R)
    (hK : 0 < K) (hK_cond : (R * (H / |h x₀|) / (1 + (H / |h x₀|) * R)) ^ 2 ≤ (K : ℝ)) :
    let H₀ := H / |h x₀|
    let β := algOptimalBeta R L H₀ K
    algReturnedAverage c h subgradH x₀ β K ∈ feasibleSet h ∧
      f (algReturnedAverage c h subgradH x₀ β K) - f x_star ≤
        R * L * (1 + H₀ * R) / Real.sqrt (K : ℝ) := by
  dsimp only
  let H₀ := H / |h x₀|
  let β := algOptimalBeta R L H₀ K
  refine ⟨algReturnedAverage_mem_feasibleSet hconv hx₀ β hK, ?_⟩
  have hL_nonneg : 0 ≤ L := (norm_nonneg c).trans hL
  have hH₀_nonneg : 0 ≤ H₀ := div_nonneg hH_nonneg (abs_nonneg _)
  have h1HR_pos : 0 < 1 + H₀ * R := by positivity
  have hsqrtK_pos : 0 < Real.sqrt (K : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hK)
  by_cases hL0 : L = 0
  · have hc0 : c = 0 := norm_le_zero_iff.mp (hL0 ▸ hL)
    simp [hf, hc0, hL0]
  · have hL_pos : 0 < L := lt_of_le_of_ne hL_nonneg (Ne.symm hL0)
    by_cases hR0 : R = 0
    · have hx0_eq : x₀ = x_star := sub_eq_zero.mp (norm_le_zero_iff.mp (hR0 ▸ hR))
      have hβ0 : β = 0 := by
        change algOptimalBeta R L H₀ K = 0; rw [algOptimalBeta_def, hR0, zero_div]
      have hiter_const : ∀ k : ℕ, algIter c h subgradH x₀ β k = x₀ := fun k ↦ by
        induction k with
        | zero => exact algIter_zero c h subgradH x₀ β
        | succ k ih => rw [algIter_succ, ih, hβ0, algStep_of_le hx₀.le, zero_smul, sub_zero]
      have havg_eq : algReturnedAverage c h subgradH x₀ β K = x_star := by
        rw [algReturnedAverage_def]
        have hsum :
            ∑ k ∈ Finset.range K, interpProj h x₀ (algIter c h subgradH x₀ β k) =
              (K : ℝ) • x_star := by
          trans ∑ _k ∈ Finset.range K, x_star
          · refine Finset.sum_congr rfl (fun k _ ↦ ?_)
            rw [hiter_const k, interpProj_anchor hx₀.le, hx0_eq]
          · rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ]
        rw [hsum, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hK.ne'), one_smul]
      rw [havg_eq, sub_self, hR0]; simp
    · have hR_pos : 0 < R := lt_of_le_of_ne hR_nonneg (Ne.symm hR0)
      have hβ_pos : 0 < β := algOptimalBeta_pos hR_pos hL_pos hH₀_nonneg hK
      have hβ_le : β * L * H₀ ≤ 1 := by
        have hle_sqrt : R * H₀ / (1 + H₀ * R) ≤ Real.sqrt (K : ℝ) := by
          have hnonneg : 0 ≤ R * H₀ / (1 + H₀ * R) := by positivity
          have hsq := Real.sqrt_le_sqrt hK_cond
          rwa [Real.sqrt_sq hnonneg] at hsq
        change algOptimalBeta R L H₀ K * L * H₀ ≤ 1; rw [algOptimalBeta_def]
        have hL_ne : L ≠ 0 := hL_pos.ne'
        have h1HR_ne : 1 + H₀ * R ≠ 0 := h1HR_pos.ne'
        have hsqrtK_ne : Real.sqrt (K : ℝ) ≠ 0 := hsqrtK_pos.ne'
        have hrew : R / (L * (1 + H₀ * R) * Real.sqrt (K : ℝ)) * L * H₀ =
            (R * H₀ / (1 + H₀ * R)) / Real.sqrt (K : ℝ) := by
          field_simp [hL_ne, h1HR_ne, hsqrtK_ne]
        rw [hrew, div_le_one hsqrtK_pos]; exact hle_sqrt
      have hbound := algReturnedAverage_subgradient_bound_of_stepSize hf hL hconv hsub hH_nonneg
        hH hx₀ hx_star hopt hR_nonneg hR hK hβ_pos hβ_le
      refine hbound.trans_eq ?_
      change R ^ 2 / (2 * algOptimalBeta R L H₀ K * (K : ℝ)) +
          algOptimalBeta R L H₀ K * (L * (1 + H₀ * R)) ^ 2 / 2 =
        R * L * (1 + H₀ * R) / Real.sqrt (K : ℝ)
      rw [algOptimalBeta_def]
      have hL_ne : L ≠ 0 := hL_pos.ne'
      have hR_ne : R ≠ 0 := hR_pos.ne'
      have h1HR_ne : 1 + H₀ * R ≠ 0 := h1HR_pos.ne'
      have hsqrtK_ne : Real.sqrt (K : ℝ) ≠ 0 := hsqrtK_pos.ne'
      have hK_ne : (K : ℝ) ≠ 0 := (Nat.cast_pos.mpr hK).ne'
      have hK_eq_sq : Real.sqrt (K : ℝ) ^ 2 = (K : ℝ) := Real.sq_sqrt (Nat.cast_nonneg K)
      field_simp [hL_ne, hR_ne, h1HR_ne, hsqrtK_ne, hK_ne]; rw [hK_eq_sq]; ring

/-- Best-iterate convergence guarantee under subgradient Assumption A5. -/
theorem algBestIterateValue_subgradient_convergence_bound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : E → ℝ} {c : E} {h : E → ℝ} {subgradH : E → E}
    {x₀ x_star : E} {L H R : ℝ} {K : ℕ}
    (hf : ∀ x : E, f x = ⟪c, x⟫_ℝ) (hL : ‖c‖ ≤ L)
    (hconv : ConvexOn ℝ Set.univ h)
    (hsub : ∀ x : E, subgradH x ∈ Optimization.hilbertSubdiff h x)
    (hH_nonneg : 0 ≤ H) (hH : ∀ x y : E, |h x - h y| ≤ H * ‖x - y‖)
    (hx₀ : h x₀ < 0) (hx_star : x_star ∈ feasibleSet h)
    (hopt : ∀ x ∈ feasibleSet h, f x_star ≤ f x)
    (hR_nonneg : 0 ≤ R) (hR : ‖x₀ - x_star‖ ≤ R)
    (hK : 0 < K) (hK_cond : (R * (H / |h x₀|) / (1 + (H / |h x₀|) * R)) ^ 2 ≤ (K : ℝ)) :
    let H₀ := H / |h x₀|
    let β := algOptimalBeta R L H₀ K
    algBestIterateValue f c h subgradH x₀ β K hK - f x_star ≤
      R * L * (1 + H₀ * R) / Real.sqrt (K : ℝ) := by
  have hle := algBestIterateValue_le_algReturnedAverage hf h subgradH x₀
    (algOptimalBeta R L (H / |h x₀|) K) hK
  have havg := (algReturnedAverage_subgradient_convergence_bound hf hL hconv hsub hH_nonneg hH
    hx₀ hx_star hopt hR_nonneg hR hK hK_cond).2
  linarith

/-- End-to-end convergence guarantee for multiple convex inequality constraints
$h(x) = \max_{i \in I} h_i(x)$ for any subgradient oracle `subgradH` of `maxConstraint I hI hs`
when each $h_i$ is $H$-Lipschitz. -/
theorem algReturnedAverage_maxConstraint_convergence_bound {ι E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (I : Finset ι) (hI : I.Nonempty) (hs : ι → E → ℝ)
    {f : E → ℝ} {c : E} {subgradH : E → E} {x₀ x_star : E} {L H R : ℝ} {K : ℕ}
    (hf : ∀ x : E, f x = ⟪c, x⟫_ℝ) (hL : ‖c‖ ≤ L)
    (hsub : ∀ x : E, subgradH x ∈ Optimization.hilbertSubdiff (maxConstraint I hI hs) x)
    (hH_nonneg : 0 ≤ H) (hH : ∀ i ∈ I, ∀ x y : E, |hs i x - hs i y| ≤ H * ‖x - y‖)
    (hx₀ : ∀ i ∈ I, hs i x₀ < 0)
    (hx_star : ∀ i ∈ I, hs i x_star ≤ 0)
    (hopt : ∀ x, (∀ i ∈ I, hs i x ≤ 0) → f x_star ≤ f x)
    (hR_nonneg : 0 ≤ R) (hR : ‖x₀ - x_star‖ ≤ R)
    (hK : 0 < K)
    (hK_cond : (R * (H / |maxConstraint I hI hs x₀|) /
      (1 + (H / |maxConstraint I hI hs x₀|) * R)) ^ 2 ≤ (K : ℝ)) :
    let h := maxConstraint I hI hs
    let H₀ := H / |h x₀|
    let β := algOptimalBeta R L H₀ K
    (∀ i ∈ I, hs i (algReturnedAverage c h subgradH x₀ β K) ≤ 0) ∧
      f (algReturnedAverage c h subgradH x₀ β K) - f x_star ≤
        R * L * (1 + H₀ * R) / Real.sqrt (K : ℝ) := by
  let h := maxConstraint I hI hs
  have hsub_all : Optimization.IsSubdifferentiableOn Set.univ h := fun x _ ↦ ⟨subgradH x, hsub x⟩
  have hconv : ConvexOn ℝ Set.univ h := hsub_all.convexOn convex_univ
  have hx₀' : h x₀ < 0 := (maxConstraint_lt_iff x₀ 0).mpr hx₀
  have hx_star' : x_star ∈ feasibleSet h := (mem_feasibleSet_maxConstraint_iff x_star).mpr hx_star
  have hopt' : ∀ x ∈ feasibleSet h, f x_star ≤ f x := fun x hx ↦
    hopt x ((mem_feasibleSet_maxConstraint_iff x).mp hx)
  have hres := algReturnedAverage_subgradient_convergence_bound hf hL hconv hsub hH_nonneg
    (lipschitz_maxConstraint hH) hx₀' hx_star' hopt' hR_nonneg hR hK hK_cond
  exact ⟨(mem_feasibleSet_maxConstraint_iff _).mp hres.1, hres.2⟩

/-! ### Affine Equality Constraint Elimination -/

/-- The affine parameterization $x(z) = F z + x_0$ used to eliminate an affine equality constraint
$A x = b$ when $A x_0 = b$ and $\mathrm{range}(F) = \ker(A)$. -/
def affineParam {E₁ E : Type*} [AddCommGroup E₁] [Module ℝ E₁] [AddCommGroup E] [Module ℝ E]
    (F : E₁ →ₗ[ℝ] E) (x₀ : E) (z : E₁) : E := F z + x₀

/-- Definitional unfolding of `affineParam`. -/
theorem affineParam_def {E₁ E : Type*} [AddCommGroup E₁] [Module ℝ E₁]
    [AddCommGroup E] [Module ℝ E] (F : E₁ →ₗ[ℝ] E) (x₀ : E) (z : E₁) :
    affineParam F x₀ z = F z + x₀ := by rfl

/-- Evaluating `affineParam F x₀` at $z = 0$ returns the anchor solution $x_0$. -/
@[simp, grind =]
theorem affineParam_zero {E₁ E : Type*} [AddCommGroup E₁] [Module ℝ E₁]
    [AddCommGroup E] [Module ℝ E] (F : E₁ →ₗ[ℝ] E) (x₀ : E) :
    affineParam F x₀ 0 = x₀ := by simp [affineParam]

/-- Nullspace elimination equivalence: if $A x_0 = b$ and $\mathrm{range}(F) = \ker(A)$, then
$A x = b$ holds iff $x = F z + x_0$ for some $z \in E_1$. -/
theorem affine_eq_iff_exists_param {E₁ E E₂ : Type*} [AddCommGroup E₁] [Module ℝ E₁]
    [AddCommGroup E] [Module ℝ E] [AddCommGroup E₂] [Module ℝ E₂]
    {A : E →ₗ[ℝ] E₂} {F : E₁ →ₗ[ℝ] E} {x₀ : E} {b : E₂}
    (hx₀ : A x₀ = b) (hF : LinearMap.range F = LinearMap.ker A) (x : E) :
    A x = b ↔ ∃ z : E₁, affineParam F x₀ z = x := by
  have hker : A x = b ↔ x - x₀ ∈ LinearMap.ker A := by
    rw [LinearMap.mem_ker, map_sub, hx₀, sub_eq_zero]
  rw [hker, ← hF, LinearMap.mem_range]
  refine ⟨fun ⟨z, hz⟩ ↦ ⟨z, by rw [affineParam, hz, sub_add_cancel]⟩,
    fun ⟨z, hz⟩ ↦ ⟨z, by rw [← hz, affineParam, add_sub_cancel_right]⟩⟩

/-- Composing a convex constraint $h : E \to \mathbb{R}$ with `affineParam F x₀` preserves
convexity on the parameter space $E_1$. -/
theorem convexOn_comp_affineParam {E₁ E : Type*} [AddCommGroup E₁] [Module ℝ E₁]
    [AddCommGroup E] [Module ℝ E] {h : E → ℝ} (F : E₁ →ₗ[ℝ] E) (x₀ : E)
    (hconv : ConvexOn ℝ Set.univ h) :
    ConvexOn ℝ Set.univ (fun z ↦ h (affineParam F x₀ z)) := by
  refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
  have hlin : affineParam F x₀ (a • z₁ + b • z₂) =
      a • affineParam F x₀ z₁ + b • affineParam F x₀ z₂ := by
    calc F (a • z₁ + b • z₂) + x₀
        = a • F z₁ + b • F z₂ + (a + b) • x₀ := by rw [hab, one_smul, map_add, map_smul, map_smul]
      _ = a • (F z₁ + x₀) + b • (F z₂ + x₀) := by module
  dsimp only; rw [hlin]; exact hconv.2 (mem_univ _) (mem_univ _) ha hb hab

/-- Composing an $H$-Lipschitz constraint $h : E \to \mathbb{R}$ with a continuous linear
nullspace parameterization $F : E_1 \to_L E$ yields an $(H \|F\|)$-Lipschitz constraint on $E_1$. -/
theorem lipschitz_comp_affineParam {E₁ E : Type*} [SeminormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {h : E → ℝ} {H : ℝ}
    (F : E₁ →L[ℝ] E) (x₀ : E) (hH_nonneg : 0 ≤ H)
    (hH : ∀ x y : E, |h x - h y| ≤ H * ‖x - y‖) (z₁ z₂ : E₁) :
    |h (affineParam F.toLinearMap x₀ z₁) - h (affineParam F.toLinearMap x₀ z₂)| ≤
      (H * ‖F‖) * ‖z₁ - z₂‖ := by
  have hsub : affineParam F.toLinearMap x₀ z₁ - affineParam F.toLinearMap x₀ z₂ = F (z₁ - z₂) := by
    simp [affineParam, ← map_sub]
  calc |h (affineParam F.toLinearMap x₀ z₁) - h (affineParam F.toLinearMap x₀ z₂)|
      ≤ H * ‖affineParam F.toLinearMap x₀ z₁ - affineParam F.toLinearMap x₀ z₂‖ := hH _ _
    _ = H * ‖F (z₁ - z₂)‖ := by rw [hsub]
    _ ≤ H * (‖F‖ * ‖z₁ - z₂‖) := mul_le_mul_of_nonneg_left (F.le_opNorm (z₁ - z₂)) hH_nonneg
    _ = (H * ‖F‖) * ‖z₁ - z₂‖ := by ring

/-- Under the affine change of variables $x = F z + x_0$, a linear objective
$f(x) = \langle c, x \rangle$ becomes $\langle F^\dagger c, z \rangle + \langle c, x_0 \rangle$. -/
theorem inner_affineParam_eq_adjoint {E₁ E : Type*} [NormedAddCommGroup E₁]
    [InnerProductSpace ℝ E₁] [CompleteSpace E₁] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (F : E₁ →L[ℝ] E) (c x₀ : E) (z : E₁) :
    ⟪c, affineParam F.toLinearMap x₀ z⟫_ℝ = ⟪F.adjoint c, z⟫_ℝ + ⟪c, x₀⟫_ℝ := by
  simp only [affineParam, ContinuousLinearMap.coe_coe, inner_add_right,
    ContinuousLinearMap.adjoint_inner_left]

/-- Pullback of convex subgradients under `affineParam`: if $v \in \partial h(F z + x_0)$, then
$F^\dagger v \in \partial (h \circ \mathrm{affineParam}\ F\ x_0)(z)$. -/
theorem mem_hilbertSubdiff_comp_affineParam {E₁ E : Type*} [NormedAddCommGroup E₁]
    [InnerProductSpace ℝ E₁] [CompleteSpace E₁] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {h : E → ℝ} (F : E₁ →L[ℝ] E) (x₀ : E) {v : E} {z : E₁}
    (hv : v ∈ Optimization.hilbertSubdiff h (affineParam F.toLinearMap x₀ z)) :
    F.adjoint v ∈
      Optimization.hilbertSubdiff (fun w ↦ h (affineParam F.toLinearMap x₀ w)) z := by
  rw [Optimization.mem_hilbertSubdiff_iff] at hv ⊢
  intro w; rw [ContinuousLinearMap.adjoint_inner_left]
  have hdiff : F (w - z) = affineParam F.toLinearMap x₀ w - affineParam F.toLinearMap x₀ z := by
    simp [affineParam, map_sub]
  rw [hdiff]; exact hv (affineParam F.toLinearMap x₀ w)

/-- If $h$ is everywhere subdifferentiable on $E$, then $h \circ \mathrm{affineParam}\ F\ x_0$ is
everywhere subdifferentiable on $E_1$. -/
theorem isSubdifferentiableOn_comp_affineParam {E₁ E : Type*} [NormedAddCommGroup E₁]
    [InnerProductSpace ℝ E₁] [CompleteSpace E₁] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {h : E → ℝ} (F : E₁ →L[ℝ] E) (x₀ : E)
    (hsub : Optimization.IsSubdifferentiableOn Set.univ h) :
    Optimization.IsSubdifferentiableOn Set.univ (fun w ↦ h (affineParam F.toLinearMap x₀ w)) := by
  intro z _
  obtain ⟨v, hv⟩ := hsub (affineParam F.toLinearMap x₀ z) (mem_univ _)
  exact ⟨F.adjoint v, mem_hilbertSubdiff_comp_affineParam F x₀ hv⟩

/-- Equivalence of optimality between the affinely constrained program
$\min \{f_0(x) \mid h(x) \le 0,\, A x = b\}$ and the reduced program
$\min \{f_0(F z + x_0) \mid h(F z + x_0) \le 0\}$. -/
theorem affine_constrained_optimal_iff {E₁ E E₂ : Type*} [AddCommGroup E₁] [Module ℝ E₁]
    [AddCommGroup E] [Module ℝ E] [AddCommGroup E₂] [Module ℝ E₂]
    {A : E →ₗ[ℝ] E₂} {F : E₁ →ₗ[ℝ] E} {x₀ : E} {b : E₂}
    (hx₀ : A x₀ = b) (hF : LinearMap.range F = LinearMap.ker A)
    (f₀ h : E → ℝ) (z_star : E₁) :
    ((affineParam F x₀ z_star ∈ feasibleSet h ∧ A (affineParam F x₀ z_star) = b) ∧
      ∀ x, x ∈ feasibleSet h → A x = b → f₀ (affineParam F x₀ z_star) ≤ f₀ x) ↔
      (z_star ∈ feasibleSet (fun z ↦ h (affineParam F x₀ z)) ∧
        ∀ z ∈ feasibleSet (fun w ↦ h (affineParam F x₀ w)),
          f₀ (affineParam F x₀ z_star) ≤ f₀ (affineParam F x₀ z)) := by
  simp only [mem_feasibleSet_iff]
  constructor
  · rintro ⟨⟨hz_mem, _⟩, hopt⟩
    refine ⟨hz_mem, fun z hz ↦ hopt (affineParam F x₀ z) hz ?_⟩
    exact (affine_eq_iff_exists_param hx₀ hF (affineParam F x₀ z)).mpr ⟨z, rfl⟩
  · rintro ⟨hz_mem, hopt⟩
    have hAx : A (affineParam F x₀ z_star) = b :=
      (affine_eq_iff_exists_param hx₀ hF (affineParam F x₀ z_star)).mpr ⟨z_star, rfl⟩
    refine ⟨⟨hz_mem, hAx⟩, fun x hx_mem hx_eq ↦ ?_⟩
    obtain ⟨z, rfl⟩ := (affine_eq_iff_exists_param hx₀ hF x).mp hx_eq
    exact hopt z hx_mem

/-- End-to-end convergence guarantee for affine equality constraint elimination: applying
interpolation-projected subgradient descent in the nullspace coordinate $z \in E_1$ to
$h_{\mathrm{red}}(z) = h(F z + x_0)$ with objective $\langle F^\dagger c, z \rangle$ produces an
ergodic average $x_{\mathrm{avg}} = F z_{\mathrm{avg}} + x_0$ that is feasible for both $h(x) \le 0$
and $A x = b$, with $\mathcal{O}(1/\sqrt{K})$ suboptimality. -/
theorem affine_elimination_convergence_bound {E₁ E E₂ : Type*} [NormedAddCommGroup E₁]
    [InnerProductSpace ℝ E₁] [CompleteSpace E₁] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [AddCommGroup E₂] [Module ℝ E₂]
    {A : E →ₗ[ℝ] E₂} {F : E₁ →L[ℝ] E} {x₀ x_star : E} {b : E₂} {z_star : E₁}
    {f : E → ℝ} {c : E} {h : E → ℝ} {subgradH : E → E} {L H R : ℝ} {K : ℕ}
    (hAx₀ : A x₀ = b) (hF : LinearMap.range F.toLinearMap = LinearMap.ker A)
    (hf : ∀ x : E, f x = ⟪c, x⟫_ℝ) (hL : ‖c‖ ≤ L)
    (hconv : ConvexOn ℝ Set.univ h)
    (hsub : ∀ x : E, subgradH x ∈ Optimization.hilbertSubdiff h x)
    (hH_nonneg : 0 ≤ H) (hH : ∀ x y : E, |h x - h y| ≤ H * ‖x - y‖)
    (hx₀ : h x₀ < 0) (hx_star_mem : x_star ∈ feasibleSet h)
    (hz_star : affineParam F.toLinearMap x₀ z_star = x_star)
    (hopt : ∀ x ∈ feasibleSet h, A x = b → f x_star ≤ f x)
    (hR_nonneg : 0 ≤ R) (hR : ‖z_star‖ ≤ R)
    (hK : 0 < K)
    (hK_cond : (R * ((H * ‖F‖) / |h x₀|) / (1 + ((H * ‖F‖) / |h x₀|) * R)) ^ 2 ≤ (K : ℝ)) :
    let h_red : E₁ → ℝ := fun z ↦ h (affineParam F.toLinearMap x₀ z)
    let subgrad_red : E₁ → E₁ := fun z ↦ F.adjoint (subgradH (affineParam F.toLinearMap x₀ z))
    let H₀ := (H * ‖F‖) / |h x₀|
    let β := algOptimalBeta R (L * ‖F‖) H₀ K
    let z_avg := algReturnedAverage (F.adjoint c) h_red subgrad_red 0 β K
    let x_avg := affineParam F.toLinearMap x₀ z_avg
    x_avg ∈ feasibleSet h ∧ A x_avg = b ∧
      f x_avg - f x_star ≤ R * (L * ‖F‖) * (1 + H₀ * R) / Real.sqrt (K : ℝ) := by
  let h_red : E₁ → ℝ := fun z ↦ h (affineParam F.toLinearMap x₀ z)
  let subgrad_red : E₁ → E₁ := fun z ↦ F.adjoint (subgradH (affineParam F.toLinearMap x₀ z))
  let f_red : E₁ → ℝ := fun z ↦ ⟪F.adjoint c, z⟫_ℝ
  have hL_red : ‖F.adjoint c‖ ≤ L * ‖F‖ := by
    calc ‖F.adjoint c‖ ≤ ‖F.adjoint‖ * ‖c‖ := F.adjoint.le_opNorm c
      _ = ‖F‖ * ‖c‖ := by rw [LinearIsometryEquiv.norm_map]
      _ ≤ ‖F‖ * L := mul_le_mul_of_nonneg_left hL (norm_nonneg F)
      _ = L * ‖F‖ := mul_comm _ _
  have hconv_red : ConvexOn ℝ Set.univ h_red := convexOn_comp_affineParam F.toLinearMap x₀ hconv
  have hsub_red : ∀ z : E₁, subgrad_red z ∈ Optimization.hilbertSubdiff h_red z := fun z ↦
    mem_hilbertSubdiff_comp_affineParam F x₀ (hsub (affineParam F.toLinearMap x₀ z))
  have hH_red_nonneg : 0 ≤ H * ‖F‖ := mul_nonneg hH_nonneg (norm_nonneg F)
  have hH_red : ∀ z₁ z₂ : E₁, |h_red z₁ - h_red z₂| ≤ (H * ‖F‖) * ‖z₁ - z₂‖ :=
    lipschitz_comp_affineParam F x₀ hH_nonneg hH
  have hz₀ : h_red 0 < 0 := by simpa [h_red] using hx₀
  have hz_star_mem : z_star ∈ feasibleSet h_red := by
    rw [mem_feasibleSet_iff]; dsimp [h_red]; rw [hz_star]
    exact (mem_feasibleSet_iff h x_star).mp hx_star_mem
  have hopt_red : ∀ z ∈ feasibleSet h_red, f_red z_star ≤ f_red z := by
    intro z hz
    have hz_feas : affineParam F.toLinearMap x₀ z ∈ feasibleSet h :=
      (mem_feasibleSet_iff h _).mpr ((mem_feasibleSet_iff h_red z).mp hz)
    have hAx : A (affineParam F.toLinearMap x₀ z) = b :=
      (affine_eq_iff_exists_param hAx₀ hF _).mpr ⟨z, rfl⟩
    have hle := hopt (affineParam F.toLinearMap x₀ z) hz_feas hAx
    rw [hf, hf, ← hz_star, inner_affineParam_eq_adjoint, inner_affineParam_eq_adjoint] at hle
    dsimp [f_red]; linarith
  have hR_red : ‖(0 : E₁) - z_star‖ ≤ R := by simpa [zero_sub, norm_neg] using hR
  have hK_cond_red :
      (R * ((H * ‖F‖) / |h_red 0|) / (1 + ((H * ‖F‖) / |h_red 0|) * R)) ^ 2 ≤ (K : ℝ) := by
    simpa [h_red] using hK_cond
  have hres := algReturnedAverage_subgradient_convergence_bound
    (f := f_red) (c := F.adjoint c) (h := h_red) (subgradH := subgrad_red) (x₀ := 0)
    (x_star := z_star) (L := L * ‖F‖) (H := H * ‖F‖) (R := R) (K := K)
    (fun _ ↦ rfl) hL_red hconv_red hsub_red hH_red_nonneg hH_red hz₀ hz_star_mem hopt_red
    hR_nonneg hR_red hK hK_cond_red
  have hmem : affineParam F.toLinearMap x₀
      (algReturnedAverage (F.adjoint c) h_red subgrad_red 0
        (algOptimalBeta R (L * ‖F‖) ((H * ‖F‖) / |h x₀|) K) K) ∈ feasibleSet h := by
    simpa [h_red, mem_feasibleSet_iff] using hres.1
  have hAeq : A (affineParam F.toLinearMap x₀
      (algReturnedAverage (F.adjoint c) h_red subgrad_red 0
        (algOptimalBeta R (L * ‖F‖) ((H * ‖F‖) / |h x₀|) K) K)) = b :=
    (affine_eq_iff_exists_param hAx₀ hF _).mpr ⟨_, rfl⟩
  have hobj : f (affineParam F.toLinearMap x₀
      (algReturnedAverage (F.adjoint c) h_red subgrad_red 0
        (algOptimalBeta R (L * ‖F‖) ((H * ‖F‖) / |h x₀|) K) K)) - f x_star ≤
      R * (L * ‖F‖) * (1 + (H * ‖F‖) / |h x₀| * R) / Real.sqrt (K : ℝ) := by
    rw [hf, hf, ← hz_star, inner_affineParam_eq_adjoint, inner_affineParam_eq_adjoint]
    have hdiff :
        (⟪F.adjoint c, algReturnedAverage (F.adjoint c) h_red subgrad_red 0
          (algOptimalBeta R (L * ‖F‖) ((H * ‖F‖) / |h x₀|) K) K⟫_ℝ + ⟪c, x₀⟫_ℝ) -
        (⟪F.adjoint c, z_star⟫_ℝ + ⟪c, x₀⟫_ℝ) =
        f_red (algReturnedAverage (F.adjoint c) h_red subgrad_red 0
          (algOptimalBeta R (L * ‖F‖) ((H * ‖F‖) / |h_red 0|) K) K) - f_red z_star := by
      simp [f_red, h_red]
    rw [hdiff]
    simpa [h_red] using hres.2
  exact ⟨hmem, hAeq, hobj⟩

/-! ### Section 4.1: Epigraph Reformulation on `WithLp 2 (E × ℝ)` -/

/-- The unit direction vector $(0, 1)$ in `WithLp 2 (E × ℝ)` representing the linear epigraph
objective $\langle (0, 1), (x, t) \rangle = t$. -/
def epigraphCostVec {E : Type*} [Zero E] : WithLp 2 (E × ℝ) := WithLp.toLp 2 (0, 1)

/-- The linear epigraph objective $(x, t) \mapsto t$ on `WithLp 2 (E × ℝ)`. -/
def epigraphObjective {E : Type*} (p : WithLp 2 (E × ℝ)) : ℝ := (WithLp.ofLp p).2

/-- Definitional unfolding of `epigraphObjective`. -/
theorem epigraphObjective_def {E : Type*} (p : WithLp 2 (E × ℝ)) :
    epigraphObjective p = (WithLp.ofLp p).2 := by rfl

/-- `epigraphObjective` is the linear inner product $\langle (0, 1), p \rangle$ on
`WithLp 2 (E × ℝ)`. -/
theorem epigraphObjective_eq_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : WithLp 2 (E × ℝ)) :
    epigraphObjective p = ⟪(epigraphCostVec : WithLp 2 (E × ℝ)), p⟫_ℝ := by
  rw [epigraphObjective, epigraphCostVec, WithLp.prod_inner_apply]
  simp

/-- The epigraph objective cost vector $(0, 1)$ has unit Euclidean norm $1$. -/
@[simp, grind =]
theorem norm_epigraphCostVec {E : Type*} [NormedAddCommGroup E] :
    ‖(epigraphCostVec : WithLp 2 (E × ℝ))‖ = 1 := by
  have hsq : ‖(epigraphCostVec : WithLp 2 (E × ℝ))‖ ^ 2 = 1 ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp [epigraphCostVec]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

/-- The combined epigraph constraint $\tilde{h}(x, t) = \max(f_0(x) - t, h(x))$ on
`WithLp 2 (E × ℝ)`. -/
def epigraphConstraint {E : Type*} (f₀ h : E → ℝ) (p : WithLp 2 (E × ℝ)) : ℝ :=
  max (f₀ (WithLp.ofLp p).1 - (WithLp.ofLp p).2) (h (WithLp.ofLp p).1)

/-- Definitional unfolding of `epigraphConstraint`. -/
theorem epigraphConstraint_def {E : Type*} (f₀ h : E → ℝ) (p : WithLp 2 (E × ℝ)) :
    epigraphConstraint f₀ h p =
      max (f₀ (WithLp.ofLp p).1 - (WithLp.ofLp p).2) (h (WithLp.ofLp p).1) := by rfl

/-- A pair $(x, t)$ is feasible for `epigraphConstraint f₀ h` iff $f_0(x) \le t$ and
$x \in \mathrm{feasibleSet}(h)$. -/
theorem epigraph_feasible_iff {E : Type*} (f₀ h : E → ℝ) (p : WithLp 2 (E × ℝ)) :
    p ∈ feasibleSet (epigraphConstraint f₀ h) ↔
      f₀ (WithLp.ofLp p).1 ≤ (WithLp.ofLp p).2 ∧ (WithLp.ofLp p).1 ∈ feasibleSet h := by
  simp [mem_feasibleSet_iff, epigraphConstraint, max_le_iff]

/-- If $f_0$ and $h$ are convex on $E$, then `epigraphConstraint f₀ h` is convex on
`WithLp 2 (E × ℝ)`. -/
theorem convexOn_epigraphConstraint {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f₀ h : E → ℝ} (hf₀ : ConvexOn ℝ Set.univ f₀) (hh : ConvexOn ℝ Set.univ h) :
    ConvexOn ℝ Set.univ (epigraphConstraint f₀ h) := by
  refine ⟨convex_univ, fun p₁ _ p₂ _ a b ha hb hab ↦ ?_⟩
  simp only [epigraphConstraint, WithLp.ofLp_add, WithLp.ofLp_smul, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul, max_le_iff]
  have h1 := hf₀.2 (mem_univ (WithLp.ofLp p₁).1) (mem_univ (WithLp.ofLp p₂).1) ha hb hab
  have h2 := hh.2 (mem_univ (WithLp.ofLp p₁).1) (mem_univ (WithLp.ofLp p₂).1) ha hb hab
  simp only [smul_eq_mul] at h1 h2
  have hm1₁ : f₀ (WithLp.ofLp p₁).1 - (WithLp.ofLp p₁).2 ≤
      max (f₀ (WithLp.ofLp p₁).1 - (WithLp.ofLp p₁).2) (h (WithLp.ofLp p₁).1) := le_max_left _ _
  have hm1₂ : f₀ (WithLp.ofLp p₂).1 - (WithLp.ofLp p₂).2 ≤
      max (f₀ (WithLp.ofLp p₂).1 - (WithLp.ofLp p₂).2) (h (WithLp.ofLp p₂).1) := le_max_left _ _
  have hm2₁ : h (WithLp.ofLp p₁).1 ≤
      max (f₀ (WithLp.ofLp p₁).1 - (WithLp.ofLp p₁).2) (h (WithLp.ofLp p₁).1) := le_max_right _ _
  have hm2₂ : h (WithLp.ofLp p₂).1 ≤
      max (f₀ (WithLp.ofLp p₂).1 - (WithLp.ofLp p₂).2) (h (WithLp.ofLp p₂).1) := le_max_right _ _
  exact ⟨by nlinarith, by nlinarith⟩

/-- If $f_0$ is $H_0$-Lipschitz and $h$ is $H_1$-Lipschitz ($H_0, H_1 \ge 0$), then
`epigraphConstraint f₀ h` is $\max(\sqrt{H_0^2 + 1}, H_1)$-Lipschitz on `WithLp 2 (E × ℝ)`. -/
theorem lipschitz_epigraphConstraint {E : Type*} [NormedAddCommGroup E]
    {f₀ h : E → ℝ} {H₀ H₁ : ℝ} (hH₀ : 0 ≤ H₀) (hH₁ : 0 ≤ H₁)
    (hf₀ : ∀ x y : E, |f₀ x - f₀ y| ≤ H₀ * ‖x - y‖)
    (hh : ∀ x y : E, |h x - h y| ≤ H₁ * ‖x - y‖)
    (p q : WithLp 2 (E × ℝ)) :
    |epigraphConstraint f₀ h p - epigraphConstraint f₀ h q| ≤
      max (Real.sqrt (H₀ ^ 2 + 1)) H₁ * ‖p - q‖ := by
  have hfst_eq : (p - q).fst = (WithLp.ofLp p).1 - (WithLp.ofLp q).1 := rfl
  have hsnd_eq : (p - q).snd = (WithLp.ofLp p).2 - (WithLp.ofLp q).2 := rfl
  have hfst : ‖(WithLp.ofLp p).1 - (WithLp.ofLp q).1‖ ≤ ‖p - q‖ := by
    have hsq : ‖(p - q).fst‖ ^ 2 ≤ ‖p - q‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]; linarith [sq_nonneg ‖(p - q).snd‖]
    rw [← hfst_eq]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have ha1 : |(f₀ (WithLp.ofLp p).1 - (WithLp.ofLp p).2) -
      (f₀ (WithLp.ofLp q).1 - (WithLp.ofLp q).2)| ≤ Real.sqrt (H₀ ^ 2 + 1) * ‖p - q‖ := by
    have hdiff : (f₀ (WithLp.ofLp p).1 - (WithLp.ofLp p).2) -
        (f₀ (WithLp.ofLp q).1 - (WithLp.ofLp q).2) =
        (f₀ (WithLp.ofLp p).1 - f₀ (WithLp.ofLp q).1) -
          ((WithLp.ofLp p).2 - (WithLp.ofLp q).2) := by ring
    have h1 : |f₀ (WithLp.ofLp p).1 - f₀ (WithLp.ofLp q).1| ≤
        H₀ * ‖(p - q).fst‖ := by
      rw [hfst_eq]; exact hf₀ (WithLp.ofLp p).1 (WithLp.ofLp q).1
    have h2 : |(WithLp.ofLp p).2 - (WithLp.ofLp q).2| = ‖(p - q).snd‖ := by
      rw [← hsnd_eq, Real.norm_eq_abs]
    have htri : |f₀ (WithLp.ofLp p).1 - f₀ (WithLp.ofLp q).1 -
        ((WithLp.ofLp p).2 - (WithLp.ofLp q).2)| ≤
        H₀ * ‖(p - q).fst‖ + ‖(p - q).snd‖ :=
      (abs_sub _ _).trans (add_le_add h1 h2.le)
    have hcs : H₀ * ‖(p - q).fst‖ + ‖(p - q).snd‖ ≤
        Real.sqrt (H₀ ^ 2 + 1) * ‖p - q‖ := by
      have hsq_cs :
          (H₀ * ‖(p - q).fst‖ + ‖(p - q).snd‖) ^ 2 ≤
            (H₀ ^ 2 + 1) * ‖p - q‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]
        nlinarith [sq_nonneg (H₀ * ‖(p - q).snd‖ - ‖(p - q).fst‖)]
      have hle := Real.sqrt_le_sqrt hsq_cs
      rw [Real.sqrt_sq (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_sq (norm_nonneg _)] at hle
      exact hle
    exact hdiff ▸ htri.trans hcs
  have ha2 : |h (WithLp.ofLp p).1 - h (WithLp.ofLp q).1| ≤ H₁ * ‖p - q‖ :=
    (hh _ _).trans (mul_le_mul_of_nonneg_left hfst hH₁)
  let H := max (Real.sqrt (H₀ ^ 2 + 1)) H₁
  have hmax1 : |f₀ (WithLp.ofLp p).1 - (WithLp.ofLp p).2 -
      (f₀ (WithLp.ofLp q).1 - (WithLp.ofLp q).2)| ≤ H * ‖p - q‖ :=
    ha1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hmax2 : |h (WithLp.ofLp p).1 - h (WithLp.ofLp q).1| ≤ H * ‖p - q‖ :=
    ha2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  let c₁ := f₀ (WithLp.ofLp q).1 - (WithLp.ofLp q).2
  let c₂ := h (WithLp.ofLp q).1
  let d₁ := f₀ (WithLp.ofLp p).1 - (WithLp.ofLp p).2
  let d₂ := h (WithLp.ofLp p).1
  rw [abs_sub_le_iff]; constructor
  · rw [epigraphConstraint, epigraphConstraint, sub_le_iff_le_add, max_le_iff]
    exact ⟨by linarith [(le_abs_self _).trans hmax1, le_max_left c₁ c₂],
      by linarith [(le_abs_self _).trans hmax2, le_max_right c₁ c₂]⟩
  · rw [epigraphConstraint, epigraphConstraint, sub_le_iff_le_add, max_le_iff]
    rw [abs_sub_comm] at hmax1 hmax2
    exact ⟨by linarith [(le_abs_self _).trans hmax1, le_max_left d₁ d₂],
      by linarith [(le_abs_self _).trans hmax2, le_max_right d₁ d₂]⟩

/-- If $f_0$ and $h$ are everywhere subdifferentiable on $E$, then `epigraphConstraint f₀ h` is
everywhere subdifferentiable on `WithLp 2 (E × ℝ)`. -/
theorem isSubdifferentiableOn_epigraphConstraint {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f₀ h : E → ℝ}
    (hf₀ : Optimization.IsSubdifferentiableOn Set.univ f₀)
    (hh : Optimization.IsSubdifferentiableOn Set.univ h) :
    Optimization.IsSubdifferentiableOn Set.univ (epigraphConstraint f₀ h) := by
  intro p _
  by_cases hcase : h (WithLp.ofLp p).1 ≤ f₀ (WithLp.ofLp p).1 - (WithLp.ofLp p).2
  · obtain ⟨vf, hvf⟩ := hf₀ (WithLp.ofLp p).1 (mem_univ _)
    refine ⟨WithLp.toLp 2 (vf, -1), Optimization.mem_hilbertSubdiff_iff.mpr fun q ↦ ?_⟩
    have hf₀_q := Optimization.mem_hilbertSubdiff_iff.mp hvf (WithLp.ofLp q).1
    have hmax_p : epigraphConstraint f₀ h p = f₀ (WithLp.ofLp p).1 - (WithLp.ofLp p).2 :=
      max_eq_left hcase
    rw [hmax_p, WithLp.prod_inner_apply]
    simp only [WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub, RCLike.inner_apply, conj_trivial]
    have hle : f₀ (WithLp.ofLp q).1 - (WithLp.ofLp q).2 ≤ epigraphConstraint f₀ h q :=
      le_max_left _ _
    linarith
  · obtain ⟨vh, hvh⟩ := hh (WithLp.ofLp p).1 (mem_univ _)
    refine ⟨WithLp.toLp 2 (vh, 0), Optimization.mem_hilbertSubdiff_iff.mpr fun q ↦ ?_⟩
    have hh_q := Optimization.mem_hilbertSubdiff_iff.mp hvh (WithLp.ofLp q).1
    have hmax_p : epigraphConstraint f₀ h p = h (WithLp.ofLp p).1 :=
      max_eq_right (le_of_lt (not_le.mp hcase))
    rw [hmax_p, WithLp.prod_inner_apply]
    simp only [WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub, RCLike.inner_apply, conj_trivial]
    have hle : h (WithLp.ofLp q).1 ≤ epigraphConstraint f₀ h q := le_max_right _ _
    linarith

/-- If $h(x_0) < 0$ and $f_0(x_0) < t_0$, then `(x₀, t₀)` is a strictly feasible anchor point for
`epigraphConstraint f₀ h`. -/
theorem epigraph_strictly_feasible_of_lt {E : Type*} {f₀ h : E → ℝ} {x₀ : E} {t₀ : ℝ}
    (hx₀ : h x₀ < 0) (ht₀ : f₀ x₀ < t₀) :
    epigraphConstraint f₀ h (WithLp.toLp 2 (x₀, t₀)) < 0 := by
  simp [epigraphConstraint, sub_neg.mpr ht₀, hx₀]

/-- Equivalence of global optimality between $\min_{h(x) \le 0} f_0(x)$ and the linear-objective
epigraph problem $\min_{\mathrm{epigraphConstraint}(x, t) \le 0} t$. -/
theorem epigraph_optimal_iff {E : Type*} {f₀ h : E → ℝ} {x_star : E}
    (hx_star : x_star ∈ feasibleSet h) :
    WithLp.toLp 2 (x_star, f₀ x_star) ∈ feasibleSet (epigraphConstraint f₀ h) ∧
      ((∀ x ∈ feasibleSet h, f₀ x_star ≤ f₀ x) ↔
        ∀ p ∈ feasibleSet (epigraphConstraint f₀ h),
          epigraphObjective (WithLp.toLp 2 (x_star, f₀ x_star)) ≤ epigraphObjective p) := by
  simp only [epigraph_feasible_iff, epigraphObjective]
  refine ⟨⟨le_rfl, hx_star⟩, fun hopt p ⟨hfp, hp⟩ ↦ (hopt (WithLp.ofLp p).1 hp).trans hfp,
    fun hepi x hx ↦ hepi (WithLp.toLp 2 (x, f₀ x)) ⟨le_rfl, hx⟩⟩

/-- Convergence of interpolation-projected subgradient descent applied to the epigraph
reformulation of a nonlinear convex optimization problem $\min_{h(x) \le 0} f_0(x)$ for any
subgradient oracle `subgrad_epi` of `epigraphConstraint f₀ h` when $f_0$ and $h$ are Lipschitz. -/
theorem epigraph_convergence_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f₀ h : E → ℝ} {subgrad_epi : WithLp 2 (E × ℝ) → WithLp 2 (E × ℝ)}
    {x₀ x_star : E} {t₀ H₀ H₁ R : ℝ} {K : ℕ}
    (hsub_epi : ∀ p : WithLp 2 (E × ℝ),
      subgrad_epi p ∈ Optimization.hilbertSubdiff (epigraphConstraint f₀ h) p)
    (hH₀_nonneg : 0 ≤ H₀) (hH₁_nonneg : 0 ≤ H₁)
    (hf₀_lip : ∀ x y : E, |f₀ x - f₀ y| ≤ H₀ * ‖x - y‖)
    (hh_lip : ∀ x y : E, |h x - h y| ≤ H₁ * ‖x - y‖)
    (hx₀ : h x₀ < 0) (ht₀ : f₀ x₀ < t₀)
    (hx_star : x_star ∈ feasibleSet h)
    (hopt : ∀ x ∈ feasibleSet h, f₀ x_star ≤ f₀ x)
    (hR_nonneg : 0 ≤ R)
    (hR : ‖WithLp.toLp 2 (x₀, t₀) - WithLp.toLp 2 (x_star, f₀ x_star)‖ ≤ R)
    (hK : 0 < K)
    (hH_cond : let H := max (Real.sqrt (H₀ ^ 2 + 1)) H₁
      let p₀ : WithLp 2 (E × ℝ) := WithLp.toLp 2 (x₀, t₀)
      let H_epi := H / |epigraphConstraint f₀ h p₀|
      (R * H_epi / (1 + H_epi * R)) ^ 2 ≤ (K : ℝ)) :
    let h_epi := epigraphConstraint f₀ h
    let p₀ : WithLp 2 (E × ℝ) := WithLp.toLp 2 (x₀, t₀)
    let H := max (Real.sqrt (H₀ ^ 2 + 1)) H₁
    let H_epi := H / |h_epi p₀|
    let β := algOptimalBeta R 1 H_epi K
    let p_avg := algReturnedAverage epigraphCostVec h_epi subgrad_epi p₀ β K
    (WithLp.ofLp p_avg).1 ∈ feasibleSet h ∧
      f₀ (WithLp.ofLp p_avg).1 ≤ epigraphObjective p_avg ∧
      f₀ (WithLp.ofLp p_avg).1 - f₀ x_star ≤ R * (1 + H_epi * R) / Real.sqrt (K : ℝ) := by
  let h_epi := epigraphConstraint f₀ h
  let p₀ : WithLp 2 (E × ℝ) := WithLp.toLp 2 (x₀, t₀)
  have hsub_all : Optimization.IsSubdifferentiableOn Set.univ h_epi :=
    fun p _ ↦ ⟨subgrad_epi p, hsub_epi p⟩
  have hepi_conv : ConvexOn ℝ Set.univ h_epi := hsub_all.convexOn convex_univ
  have hp₀ : h_epi p₀ < 0 := epigraph_strictly_feasible_of_lt hx₀ ht₀
  have hp_star := epigraph_optimal_iff (f₀ := f₀) (h := h) hx_star
  have hres := algReturnedAverage_subgradient_convergence_bound
    (f := epigraphObjective) (c := (epigraphCostVec : WithLp 2 (E × ℝ))) (h := h_epi)
    (subgradH := subgrad_epi) (x₀ := p₀) (x_star := WithLp.toLp 2 (x_star, f₀ x_star))
    (L := 1) (H := max (Real.sqrt (H₀ ^ 2 + 1)) H₁) (R := R) (K := K)
    epigraphObjective_eq_inner norm_epigraphCostVec.le hepi_conv hsub_epi
    (by positivity) (lipschitz_epigraphConstraint hH₀_nonneg hH₁_nonneg hf₀_lip hh_lip)
    hp₀ hp_star.1 (hp_star.2.mp hopt) hR_nonneg hR hK hH_cond
  obtain ⟨hf_le, hx_mem⟩ := (epigraph_feasible_iff f₀ h _).mp hres.1
  have hobj : epigraphObjective
      (algReturnedAverage epigraphCostVec h_epi subgrad_epi p₀
        (algOptimalBeta R 1 (max (Real.sqrt (H₀ ^ 2 + 1)) H₁ / |h_epi p₀|) K) K) -
      f₀ x_star ≤
      R * (1 + (max (Real.sqrt (H₀ ^ 2 + 1)) H₁ / |h_epi p₀|) * R) / Real.sqrt (K : ℝ) := by
    simpa only [epigraphObjective, WithLp.ofLp_toLp, mul_one] using hres.2
  rw [← epigraphObjective_def] at hf_le
  exact ⟨hx_mem, hf_le, (sub_le_sub_right hf_le (f₀ x_star)).trans hobj⟩

end Papers.arxiv_2011_07016
