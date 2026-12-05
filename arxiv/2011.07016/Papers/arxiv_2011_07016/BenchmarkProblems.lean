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

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Analysis.SpecialFunctions.LambertW
public import PaperLib.Optimization.Conic.Spectrahedron
public import Papers.arxiv_2011_07016.SubgradientExtensions

import Mathlib.Analysis.Matrix.PosDef

/-!
# Appendix A Benchmark Convex Problem Classes and Joint Non-Vacuity

This module formalizes the five convex optimization problem classes from Appendix A of Riad Akrour,
Asma Atamna, and Jan Peters, *Convex Optimization with an Interpolation-based Projection and its
Application to Deep Learning* (`arXiv:2011.07016v1`), together with concrete intended-domain
non-vacuity theorems under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2011_07016.normConstraint`,
  `Papers.arxiv_2011_07016.isSubdifferentiableOn_normConstraint`,
  `Papers.arxiv_2011_07016.normConstraint_opt_val`, and
  `Papers.arxiv_2011_07016.normConstraint_opt_min`:
  Appendix A `Norm` problem $\min_{\|x\|_2 \le 1} \langle c, x \rangle$ with optimum $x^* = -c$.
* `Papers.arxiv_2011_07016.linConstraint`,
  `Papers.arxiv_2011_07016.lipschitz_linConstraint`,
  `Papers.arxiv_2011_07016.isSubdifferentiableOn_linConstraint`,
  `Papers.arxiv_2011_07016.linConstraint_zero_optimal`, and
  `Papers.arxiv_2011_07016.linConstraint_c_mem_and_zero_optimal`:
  Appendix A `Lin` polyhedral problem and sign-flipping generation keeping $c$ feasible and $0$
  optimal.
* `Papers.arxiv_2011_07016.socConstraint`,
  `Papers.arxiv_2011_07016.socConstraint_boundary_zero`,
  `Papers.arxiv_2011_07016.convexOn_socConstraint`,
  `Papers.arxiv_2011_07016.lipschitz_socConstraint`, and
  `Papers.arxiv_2011_07016.isSubdifferentiableOn_socConstraint`:
  Appendix A `SOC` second-order cone constraint $\|A x + b\|_2 \le \langle z, x \rangle + d$.
* `Papers.arxiv_2011_07016.isSymm_symmetrize`,
  `Papers.arxiv_2011_07016.sdpConstraint`,
  `Papers.arxiv_2011_07016.sdpConstraint_le_zero_iff_mem_psdCone`,
  `Papers.arxiv_2011_07016.sdpConstraint_lt_zero_iff_mem_interior_psdCone`,
  `Papers.arxiv_2011_07016.neg_outerSelf_mem_hilbertSubdiff_sdpConstraint`,
  `Papers.arxiv_2011_07016.isSubdifferentiableOn_sdpConstraint`,
  `Papers.arxiv_2011_07016.convexOn_sdpConstraint`,
  `Papers.arxiv_2011_07016.lipschitz_sdpConstraint`,
  `Papers.arxiv_2011_07016.sdpLmiConstraint`,
  `Papers.arxiv_2011_07016.convexOn_sdpLmiConstraint`,
  `Papers.arxiv_2011_07016.isSubdifferentiableOn_sdpLmiConstraint_euclidean`, and
  `Papers.arxiv_2011_07016.lipschitz_sdpLmiConstraint_euclidean`:
  Appendix A `SDP` constraint $-\lambda_{\min}(A)$ via canonical
  `Matrix.IsHermitian.minEigenvalue` on `Matrix.SymmFrobenius n`, conic equivalence with
  `ProperCone.psdCone n` and `Matrix.spectrahedron (-C) A`, and the explicit subgradient
  $-v v^\top \in \partial (-\lambda_{\min})(A)$.
* `Papers.arxiv_2011_07016.expConstraint`,
  `Papers.arxiv_2011_07016.exists_lambertW_one`,
  `Papers.arxiv_2011_07016.expConstraint_min_at_zero`,
  `Papers.arxiv_2011_07016.expConstraint_min_at_zero_lambertW`,
  `Papers.arxiv_2011_07016.expConstraint_zero_lt_zero`, and
  `Papers.arxiv_2011_07016.expConstraint_zero_lt_zero_lambertW`:
  Appendix A `Exp` problem using canonical `Real.lambertW 1` with global minimizer and strict
  feasibility at $0$.
* `Papers.arxiv_2011_07016.joint_assumptions_inhabited_euclidean` and
  `Papers.arxiv_2011_07016.sdp_joint_assumptions_inhabited`:
  Concrete non-vacuity of Assumptions A1–A5 on $\mathbb{R}^d$ and `Matrix.SymmFrobenius (Fin 2)`.
* `Papers.arxiv_2011_07016.lemma_neg_unrescaled_bound_counterexample`:
  Counterexample on `EuclideanSpace ℝ (Fin 1)` showing that the unrescaled step-size bound
  $\beta \le 1/(LH)$ in Lemma 4.1 fails at $k = 2$ when $|h(x_0)| < 1$
  unless rescaled to $\beta \le 1/(LH_0) = |h(x_0)|/(LH)$.

## Source correspondence

* `arXiv:2011.07016v1`, Appendix A: `Norm` (`normConstraint`, `normConstraint_opt_min`), `Lin`
  (`linConstraint`, `linConstraint_zero_optimal`, `linConstraint_c_mem_and_zero_optimal`), `SOC`
  (`socConstraint`, `socConstraint_boundary_zero`, `convexOn_socConstraint`,
  `lipschitz_socConstraint`, `isSubdifferentiableOn_socConstraint`), `SDP` (`isSymm_symmetrize`,
  `sdpConstraint`, `neg_outerSelf_mem_hilbertSubdiff_sdpConstraint`, `sdpLmiConstraint`,
  `isSubdifferentiableOn_sdpLmiConstraint_euclidean`, `lipschitz_sdpLmiConstraint_euclidean`), and
  `Exp` (`expConstraint`, `exists_lambertW_one`, `expConstraint_min_at_zero_lambertW`,
  `expConstraint_zero_lt_zero_lambertW`).
* `arXiv:2011.07016v1`, Section 4, Lemma 4.1:
  `lemma_neg_unrescaled_bound_counterexample`.

## Formalization Notes

* Section 4, Lemma 4.1: `lemma_neg_unrescaled_bound_counterexample` exhibits
  a $1$-dimensional instance with $|h(x_0)| = 1/20 < 1$ and $\beta = 1 = 1/(LH)$ where
  $\langle \nabla f(g(x_2)), g(x_2) - x_0 \rangle = 8 > 0$.
  See `README.md#formalization-notes`.
-/

public section

open scoped RealInnerProductSpace Topology BigOperators
open Set Filter InnerProductSpace

namespace Papers.arxiv_2011_07016

/-! ### Appendix A: Norm, Linear, and Second-Order Cone Classes (`Norm`, `Lin`, `SOC`) -/

/-- The unit $\ell_2$-norm ball constraint $h_{\mathrm{norm}}(x) = \|x\| - 1$ (`Norm`). -/
def normConstraint {E : Type*} [SeminormedAddCommGroup E] (x : E) : ℝ := ‖x‖ - 1

/-- Definitional unfolding of `normConstraint`. -/
theorem normConstraint_def {E : Type*} [SeminormedAddCommGroup E] (x : E) :
    normConstraint x = ‖x‖ - 1 := by rfl

/-- Membership in `feasibleSet normConstraint` holds iff $\|x\| \le 1$. -/
theorem mem_feasibleSet_normConstraint_iff {E : Type*} [SeminormedAddCommGroup E] (x : E) :
    x ∈ feasibleSet normConstraint ↔ ‖x‖ ≤ 1 := by simp [mem_feasibleSet_iff, normConstraint]

/-- Evaluating `normConstraint` at the origin $0 \in E$ gives $-1$. -/
@[simp, grind =]
theorem normConstraint_zero {E : Type*} [SeminormedAddCommGroup E] :
    normConstraint (0 : E) = -1 := by simp [normConstraint]

/-- The origin $0 \in E$ is a strictly feasible anchor point for `normConstraint`. -/
theorem normConstraint_zero_lt_zero {E : Type*} [SeminormedAddCommGroup E] :
    normConstraint (0 : E) < 0 := by rw [normConstraint_zero]; norm_num

/-- `normConstraint` is convex on any real normed vector space $E$. -/
theorem convexOn_normConstraint {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] :
    ConvexOn ℝ Set.univ (normConstraint : E → ℝ) :=
  ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
    simp only [normConstraint, smul_eq_mul]
    have hnorm : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ :=
      (norm_add_le _ _).trans_eq (by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg ha, abs_of_nonneg hb])
    nlinarith⟩

/-- `normConstraint` is $1$-Lipschitz on $E$. -/
theorem lipschitz_normConstraint {E : Type*} [SeminormedAddCommGroup E] (x y : E) :
    |normConstraint x - normConstraint y| ≤ 1 * ‖x - y‖ := by
  simpa [normConstraint] using abs_norm_sub_norm_le x y

/-- `normConstraint` is everywhere subdifferentiable on $E$. -/
theorem isSubdifferentiableOn_normConstraint {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] :
    Optimization.IsSubdifferentiableOn Set.univ (normConstraint : E → ℝ) :=
  fun x _ ↦ by
  by_cases hx : x = 0
  · subst hx
    refine ⟨0, Optimization.mem_hilbertSubdiff_iff.mpr fun y ↦ ?_⟩
    simp [normConstraint, norm_nonneg]
  · refine ⟨‖x‖⁻¹ • x, Optimization.mem_hilbertSubdiff_iff.mpr fun y ↦ ?_⟩
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    rw [normConstraint_def, normConstraint_def, real_inner_smul_left, inner_sub_right,
      real_inner_self_eq_norm_sq]
    have hinv : ‖x‖⁻¹ * ‖x‖ ^ 2 = ‖x‖ := by field_simp [hxpos.ne']
    have hcs : ‖x‖⁻¹ * ⟪x, y⟫_ℝ ≤ ‖y‖ := by
      have h1 := real_inner_le_norm x y
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hxpos.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hxpos.ne', one_mul] at h2
    linarith [hinv, hcs]

/-- For any unit vector $\|c\| = 1$, $x^* = -c$ belongs to `feasibleSet normConstraint`. -/
theorem normConstraint_opt_mem {E : Type*} [SeminormedAddCommGroup E] {c : E} (hc : ‖c‖ = 1) :
    -c ∈ feasibleSet normConstraint := by rw [mem_feasibleSet_normConstraint_iff, norm_neg, hc]

/-- For any unit vector $\|c\| = 1$, $\langle c, -c \rangle = -1$. -/
theorem normConstraint_opt_val {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {c : E} (hc : ‖c‖ = 1) : ⟪c, -c⟫_ℝ = -1 := by
  rw [inner_neg_right, real_inner_self_eq_norm_sq, hc, one_pow]

/-- For any unit vector $\|c\| = 1$, $x^* = -c$ globally minimizes $f(x) = \langle c, x \rangle$
over `feasibleSet normConstraint`. -/
theorem normConstraint_opt_min {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {c : E} (hc : ‖c‖ = 1) {x : E} (hx : x ∈ feasibleSet normConstraint) :
    ⟪c, -c⟫_ℝ ≤ ⟪c, x⟫_ℝ := by
  rw [normConstraint_opt_val hc]
  have hx_norm : ‖x‖ ≤ 1 := (mem_feasibleSet_normConstraint_iff x).mp hx
  have hcs : |⟪c, x⟫_ℝ| ≤ 1 := by
    calc |⟪c, x⟫_ℝ| ≤ ‖c‖ * ‖x‖ := abs_real_inner_le_norm c x
      _ ≤ 1 * 1 := by rw [hc]; linarith
      _ = 1 := one_mul 1
  exact neg_le_of_abs_le hcs

/-- The polyhedral linear program constraint
$h_{\mathrm{lin}}(x) = \max_{i \in I} \langle a_i, x \rangle$. -/
noncomputable def linConstraint {ι E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (I : Finset ι) (hI : I.Nonempty) (a : ι → E) (x : E) : ℝ :=
  maxConstraint I hI (fun i y ↦ ⟪a i, y⟫_ℝ) x

/-- Definitional unfolding of `linConstraint`. -/
theorem linConstraint_def {ι E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (I : Finset ι) (hI : I.Nonempty) (a : ι → E) (x : E) :
    linConstraint I hI a x = maxConstraint I hI (fun i y ↦ ⟪a i, y⟫_ℝ) x := by rfl

/-- `linConstraint I hI a` is convex on $E$. -/
theorem convexOn_linConstraint {ι E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (I : Finset ι) (hI : I.Nonempty) (a : ι → E) :
    ConvexOn ℝ Set.univ (linConstraint I hI a) := by
  refine convexOn_maxConstraint (fun i _ ↦ ⟨convex_univ, fun x _ y _ u v _ _ _ ↦ ?_⟩)
  simp [inner_add_right, real_inner_smul_right]

/-- `linConstraint I hI a` is $H$-Lipschitz with $H = \max_{i \in I} \|a_i\|$. -/
theorem lipschitz_linConstraint {ι E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (I : Finset ι) (hI : I.Nonempty) (a : ι → E) (x y : E) :
    |linConstraint I hI a x - linConstraint I hI a y| ≤
      (I.sup' hI (fun i ↦ ‖a i‖)) * ‖x - y‖ := by
  refine lipschitz_maxConstraint (fun i hi u v ↦ ?_) x y
  rw [← inner_sub_right]
  exact (abs_real_inner_le_norm (a i) (u - v)).trans
    (mul_le_mul_of_nonneg_right (Finset.le_sup' (fun j ↦ ‖a j‖) hi) (norm_nonneg _))

/-- `linConstraint I hI a` is everywhere subdifferentiable on $E$. -/
theorem isSubdifferentiableOn_linConstraint {ι E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (I : Finset ι) (hI : I.Nonempty) (a : ι → E) :
    Optimization.IsSubdifferentiableOn Set.univ (linConstraint I hI a) :=
  isSubdifferentiableOn_maxConstraint fun i _ x _ ↦
    ⟨a i, Optimization.mem_hilbertSubdiff_iff.mpr fun y ↦ by rw [inner_sub_right]; linarith⟩

/-- The origin $0 \in E$ is feasible for `linConstraint I hI a`. -/
theorem linConstraint_zero_mem_feasibleSet {ι E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (I : Finset ι) (hI : I.Nonempty) (a : ι → E) :
    (0 : E) ∈ feasibleSet (linConstraint I hI a) := by
  change (0 : E) ∈ feasibleSet (maxConstraint I hI (fun i y ↦ ⟪a i, y⟫_ℝ))
  rw [mem_feasibleSet_maxConstraint_iff]; intro i _; simp

/-- When some constraint index $i_1 \in I$ has normal vector $a_{i_1} = -c$, $x^* = 0$ globally
minimizes $\langle c, x \rangle$ over `feasibleSet (linConstraint I hI a)`. -/
theorem linConstraint_zero_optimal {ι E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {I : Finset ι} {hI : I.Nonempty} {a : ι → E} {c : E} {i₁ : ι}
    (hi₁ : i₁ ∈ I) (ha₁ : a i₁ = -c) {x : E} (hx : x ∈ feasibleSet (linConstraint I hI a)) :
    ⟪c, (0 : E)⟫_ℝ ≤ ⟪c, x⟫_ℝ := by
  rw [inner_zero_right]
  have hx_i₁ : ⟪a i₁, x⟫_ℝ ≤ 0 := (mem_feasibleSet_maxConstraint_iff x).mp hx i₁ hi₁
  rw [ha₁, inner_neg_left] at hx_i₁; linarith

/-- Sign-flipping constraint normal generation (`Lin`): given $a_{i_1} = -c$, flipping $a_i$ to
$-a_i$ whenever $\langle a_i, c \rangle > 0$ preserves $a'_{i_1} = -c$ and ensures $c$ is
feasible while $0$ remains optimal. -/
noncomputable def linFlipSigns {ι E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c : E) (a : ι → E) (i : ι) : E :=
  if 0 < ⟪a i, c⟫_ℝ then -a i else a i

/-- Definitional unfolding of `linFlipSigns`. -/
theorem linFlipSigns_def {ι E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c : E) (a : ι → E) (i : ι) :
    linFlipSigns c a i = if 0 < ⟪a i, c⟫_ℝ then -a i else a i := by rfl

/-- Under `linFlipSigns` with $a_{i_1} = -c$, `c` is feasible and $0$ minimizes $\langle c, x
\rangle$ over `feasibleSet (linConstraint I hI (linFlipSigns c a))`. -/
theorem linConstraint_c_mem_and_zero_optimal {ι E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {I : Finset ι} (hI : I.Nonempty) (a : ι → E) (c : E) {i₁ : ι}
    (hi₁ : i₁ ∈ I) (ha₁ : a i₁ = -c) :
    linFlipSigns c a i₁ = -c ∧ c ∈ feasibleSet (linConstraint I hI (linFlipSigns c a)) ∧
      ∀ x ∈ feasibleSet (linConstraint I hI (linFlipSigns c a)), ⟪c, (0 : E)⟫_ℝ ≤ ⟪c, x⟫_ℝ := by
  have h1 : linFlipSigns c a i₁ = -c := by
    have hnonpos : ¬ 0 < -⟪c, c⟫_ℝ := not_lt.mpr (neg_nonpos.mpr real_inner_self_nonneg)
    simp [linFlipSigns, ha₁, inner_neg_left]
  have hmem : c ∈ feasibleSet (linConstraint I hI (linFlipSigns c a)) := by
    change c ∈ feasibleSet (maxConstraint I hI (fun i y ↦ ⟪linFlipSigns c a i, y⟫_ℝ))
    rw [mem_feasibleSet_maxConstraint_iff]; intro i _
    by_cases hpos : 0 < ⟪a i, c⟫_ℝ
    · simp [linFlipSigns, hpos, inner_neg_left]; linarith
    · simp only [linFlipSigns_def, hpos, ↓reduceIte]; exact not_lt.mp hpos
  exact ⟨h1, hmem, fun x hx ↦ linConstraint_zero_optimal hi₁ h1 hx⟩

/-- A single second-order cone constraint
$h_{\mathrm{soc}}(x) = \|A x + b\| - \langle z, x \rangle - d$. -/
def socConstraint {E F : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (A : E →L[ℝ] F) (b : F) (z : E) (d : ℝ) (x : E) : ℝ := ‖A x + b‖ - ⟪z, x⟫_ℝ - d

/-- Definitional unfolding of `socConstraint`. -/
theorem socConstraint_def {E F : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (A : E →L[ℝ] F) (b : F) (z : E) (d : ℝ) (x : E) :
    socConstraint A b z d x = ‖A x + b‖ - ⟪z, x⟫_ℝ - d := by rfl

/-- `socConstraint A b z d x ≤ 0` holds iff $\|A x + b\| \le \langle z, x \rangle + d$. -/
theorem socConstraint_le_zero_iff {E F : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (A : E →L[ℝ] F) (b : F) (z : E) (d : ℝ) (x : E) :
    socConstraint A b z d x ≤ 0 ↔ ‖A x + b‖ ≤ ⟪z, x⟫_ℝ + d := by
  rw [socConstraint]; constructor <;> intro h <;> linarith

/-- Setting $d = \|A x_0 + b\| - \langle z, x_0 \rangle$ places $x_0$ on the boundary
$h_{\mathrm{soc}}(x_0) = 0$ (Appendix A `SOC` calibration). -/
theorem socConstraint_boundary_zero {E F : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (A : E →L[ℝ] F) (b : F) (z : E) (x₀ : E) :
    socConstraint A b z (‖A x₀ + b‖ - ⟪z, x₀⟫_ℝ) x₀ = 0 := by
  simp [socConstraint]

/-- Adding any positive slack beyond $\|A x_0 + b\| - \langle z, x_0 \rangle$ makes $x_0$ strictly
feasible ($h_{\mathrm{soc}}(x_0) < 0$). -/
theorem socConstraint_lt_zero_of_gt {E F : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (A : E →L[ℝ] F) (b : F) (z : E) {d : ℝ} {x₀ : E} (hd : ‖A x₀ + b‖ - ⟪z, x₀⟫_ℝ < d) :
    socConstraint A b z d x₀ < 0 := by
  rw [socConstraint]; linarith

/-- `socConstraint A b z d` is convex on $E$. -/
theorem convexOn_socConstraint {E F : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (A : E →L[ℝ] F) (b : F) (z : E) (d : ℝ) :
    ConvexOn ℝ Set.univ (socConstraint A b z d) := by
  refine ⟨convex_univ, fun x _ y _ u v hu hv huv ↦ ?_⟩
  simp only [socConstraint, smul_eq_mul, inner_add_right, real_inner_smul_right]
  have hlin : A (u • x + v • y) + b = u • (A x + b) + v • (A y + b) := by
    calc A (u • x + v • y) + b
        = u • A x + v • A y + (u + v) • b := by rw [huv, one_smul, map_add, map_smul, map_smul]
      _ = u • (A x + b) + v • (A y + b) := by module
  have hnorm : ‖A (u • x + v • y) + b‖ ≤ u * ‖A x + b‖ + v * ‖A y + b‖ := by
    rw [hlin]
    exact (norm_add_le _ _).trans_eq (by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg hu, abs_of_nonneg hv])
  have hd : (u + v) * d = d := by rw [huv, one_mul]
  linarith

/-- `socConstraint A b z d` is $(\|A\| + \|z\|)$-Lipschitz on $E$. -/
theorem lipschitz_socConstraint {E F : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (A : E →L[ℝ] F) (b : F) (z : E) (d : ℝ) (x y : E) :
    |socConstraint A b z d x - socConstraint A b z d y| ≤ (‖A‖ + ‖z‖) * ‖x - y‖ := by
  have hrew : socConstraint A b z d x - socConstraint A b z d y =
      (‖A x + b‖ - ‖A y + b‖) - ⟪z, x - y⟫_ℝ := by
    simp only [socConstraint, inner_sub_right]; ring
  rw [hrew]
  have h1 : |‖A x + b‖ - ‖A y + b‖| ≤ ‖A‖ * ‖x - y‖ := by
    calc |‖A x + b‖ - ‖A y + b‖|
        ≤ ‖(A x + b) - (A y + b)‖ := abs_norm_sub_norm_le _ _
      _ = ‖A (x - y)‖ := by rw [add_sub_add_right_eq_sub, ← map_sub]
      _ ≤ ‖A‖ * ‖x - y‖ := A.le_opNorm (x - y)
  have h2 : |⟪z, x - y⟫_ℝ| ≤ ‖z‖ * ‖x - y‖ := abs_real_inner_le_norm z (x - y)
  calc |(‖A x + b‖ - ‖A y + b‖) - ⟪z, x - y⟫_ℝ|
      ≤ |‖A x + b‖ - ‖A y + b‖| + |⟪z, x - y⟫_ℝ| := abs_sub _ _
    _ ≤ ‖A‖ * ‖x - y‖ + ‖z‖ * ‖x - y‖ := add_le_add h1 h2
    _ = (‖A‖ + ‖z‖) * ‖x - y‖ := by ring

/-- `socConstraint A b z d` is everywhere subdifferentiable on $E$. -/
theorem isSubdifferentiableOn_socConstraint {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] (A : E →L[ℝ] F) (b : F) (z : E) (d : ℝ) :
    Optimization.IsSubdifferentiableOn Set.univ (socConstraint A b z d) := by
  intro x _
  let u : F := A x + b
  by_cases hu : u = 0
  · refine ⟨-z, Optimization.mem_hilbertSubdiff_iff.mpr fun y ↦ ?_⟩
    simp only [socConstraint, u, hu, norm_zero, inner_neg_left, inner_sub_right]
    linarith [norm_nonneg (A y + b)]
  · refine ⟨A.adjoint (‖u‖⁻¹ • u) - z, Optimization.mem_hilbertSubdiff_iff.mpr fun y ↦ ?_⟩
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have hnorm_le : ‖A x + b‖ + ⟪‖u‖⁻¹ • u, (A y + b) - u⟫_ℝ ≤ ‖A y + b‖ := by
      change ‖u‖ + ⟪‖u‖⁻¹ • u, (A y + b) - u⟫_ℝ ≤ ‖A y + b‖
      rw [real_inner_smul_left, inner_sub_right, real_inner_self_eq_norm_sq]
      have h1 : ‖u‖⁻¹ * ⟪u, A y + b⟫_ℝ ≤ ‖A y + b‖ := by
        have hle := mul_le_mul_of_nonneg_left (real_inner_le_norm u (A y + b))
          (inv_nonneg.mpr hu_pos.le)
        rwa [← mul_assoc, inv_mul_cancel₀ hu_pos.ne', one_mul] at hle
      have h2 : ‖u‖⁻¹ * ‖u‖ ^ 2 = ‖u‖ := by field_simp [hu_pos.ne']
      linarith
    have hadj : ⟪A.adjoint (‖u‖⁻¹ • u), y - x⟫_ℝ = ⟪‖u‖⁻¹ • u, (A y + b) - u⟫_ℝ := by
      rw [ContinuousLinearMap.adjoint_inner_left, map_sub]
      congr 1; simp [u]
    rw [socConstraint_def, socConstraint_def, inner_sub_left, hadj, inner_sub_right z y x]
    linarith

/-! ### Appendix A: Semidefinite Constraint (`SDP`) on `Matrix.SymmFrobenius` -/

/-- Symmetrizing any real square matrix $B$ as $\frac{1}{2}(B + B^\top)$ yields a symmetric matrix
(Appendix A `SDP` matrix generation). -/
theorem isSymm_symmetrize {n : Type*} (B : Matrix n n ℝ) :
    ((1 / 2 : ℝ) • (B + B.transpose)).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  ring

/-- Every unit vector $v$ satisfies
`A.isHermitian_toMatrix.minEigenvalue ≤ ⟪Matrix.SymmFrobenius.outerSelf v, A⟫_ℝ`. -/
theorem minEigenvalue_le_inner_outerSelf {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (A : Matrix.SymmFrobenius n) {v : EuclideanSpace ℝ n} (hv : ‖v‖ = 1) :
    A.isHermitian_toMatrix.minEigenvalue ≤ ⟪Matrix.SymmFrobenius.outerSelf v, A⟫_ℝ := by
  have h := A.isHermitian_toMatrix.minEigenvalue_mul_norm_sq_le_re_inner v
  rw [hv, one_pow, mul_one, RCLike.re_to_real,
    ← Matrix.SymmFrobenius.inner_outerSelf_eq_toEuclideanLin] at h
  exact h

/-- Every symmetric matrix $A$ has a unit eigenvector $v$ attaining
`A.isHermitian_toMatrix.minEigenvalue = ⟪Matrix.SymmFrobenius.outerSelf v, A⟫_ℝ`. -/
theorem exists_unit_eigenvector_minEigenvalue {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (A : Matrix.SymmFrobenius n) :
    ∃ v : EuclideanSpace ℝ n, ‖v‖ = 1 ∧
      A.isHermitian_toMatrix.minEigenvalue = ⟪Matrix.SymmFrobenius.outerSelf v, A⟫_ℝ := by
  let hA := A.isHermitian_toMatrix
  let b := hA.eigenvectorBasis
  obtain ⟨i₀, hi₀⟩ := hA.isLeast_range_eigenvalues_minEigenvalue.1
  have hnorm_b : ‖b i₀‖ = 1 := b.orthonormal.1 i₀
  refine ⟨b i₀, hnorm_b, ?_⟩
  rw [Matrix.SymmFrobenius.inner_outerSelf_eq_toEuclideanLin]
  have hTb : Matrix.toEuclideanLin A.toMatrix (b i₀) = (hA.eigenvalues i₀) • b i₀ := by
    apply PiLp.ext; intro j
    simpa [Matrix.toLpLin_apply] using congrFun (hA.mulVec_eigenvectorBasis i₀) j
  rw [hTb, real_inner_smul_right, real_inner_self_eq_norm_sq, hnorm_b, one_pow, mul_one, hi₀]

/-- The semidefinite constraint $h_{\mathrm{sdp}}(A) = -\lambda_{\min}(A)$ defined directly via
canonical `Matrix.IsHermitian.minEigenvalue`. -/
noncomputable def sdpConstraint {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (A : Matrix.SymmFrobenius n) : ℝ := -A.isHermitian_toMatrix.minEigenvalue

/-- Definitional unfolding of `sdpConstraint`. -/
theorem sdpConstraint_def {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (A : Matrix.SymmFrobenius n) :
    sdpConstraint A = -A.isHermitian_toMatrix.minEigenvalue := by rfl

/-- `sdpConstraint A ≤ 0` holds iff `A ∈ ProperCone.psdCone n` (`A.toMatrix.PosSemidef`). -/
theorem sdpConstraint_le_zero_iff_mem_psdCone {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (A : Matrix.SymmFrobenius n) :
    sdpConstraint A ≤ 0 ↔ A ∈ ProperCone.psdCone n := by
  rw [sdpConstraint_def, neg_nonpos, ProperCone.mem_psdCone_iff,
    A.isHermitian_toMatrix.posSemidef_iff_minEigenvalue_nonneg]

/-- `sdpConstraint A < 0` holds iff `A ∈ interior (ProperCone.psdCone n)` (`A.toMatrix.PosDef`). -/
theorem sdpConstraint_lt_zero_iff_mem_interior_psdCone {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] (A : Matrix.SymmFrobenius n) :
    sdpConstraint A < 0 ↔ A ∈ interior (ProperCone.psdCone n : Set (Matrix.SymmFrobenius n)) := by
  rw [sdpConstraint_def, neg_lt_zero, ProperCone.mem_interior_psdCone_iff,
    A.isHermitian_toMatrix.posDef_iff_minEigenvalue_pos]

/-- If $v$ is a unit eigenvector attaining $\lambda_{\min}(A)$, then
$-v v^\top \in \partial (-\lambda_{\min})(A)$ (`Optimization.hilbertSubdiff sdpConstraint A`). -/
theorem neg_outerSelf_mem_hilbertSubdiff_sdpConstraint {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {A : Matrix.SymmFrobenius n} {v : EuclideanSpace ℝ n} (hv : ‖v‖ = 1)
    (hmin : A.isHermitian_toMatrix.minEigenvalue = ⟪Matrix.SymmFrobenius.outerSelf v, A⟫_ℝ) :
    -Matrix.SymmFrobenius.outerSelf v ∈ Optimization.hilbertSubdiff sdpConstraint A := by
  rw [Optimization.mem_hilbertSubdiff_iff]; intro B
  have hB : B.isHermitian_toMatrix.minEigenvalue ≤ ⟪Matrix.SymmFrobenius.outerSelf v, B⟫_ℝ :=
    minEigenvalue_le_inner_outerSelf B hv
  rw [sdpConstraint_def, sdpConstraint_def, hmin, inner_neg_left, inner_sub_right]
  linarith

/-- `sdpConstraint` is everywhere subdifferentiable on `Matrix.SymmFrobenius n`. -/
theorem isSubdifferentiableOn_sdpConstraint {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] :
    Optimization.IsSubdifferentiableOn Set.univ (sdpConstraint : Matrix.SymmFrobenius n → ℝ) :=
  fun A _ ↦ by
  obtain ⟨v, hv, hmin⟩ := exists_unit_eigenvector_minEigenvalue A
  exact ⟨-Matrix.SymmFrobenius.outerSelf v,
    neg_outerSelf_mem_hilbertSubdiff_sdpConstraint hv hmin⟩

/-- `sdpConstraint` is convex on `Matrix.SymmFrobenius n`. -/
theorem convexOn_sdpConstraint {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] :
    ConvexOn ℝ Set.univ (sdpConstraint : Matrix.SymmFrobenius n → ℝ) :=
  isSubdifferentiableOn_sdpConstraint.convexOn convex_univ

/-- `sdpConstraint` is $1$-Lipschitz in the Frobenius norm on `Matrix.SymmFrobenius n`. -/
theorem lipschitz_sdpConstraint {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (A B : Matrix.SymmFrobenius n) :
    |sdpConstraint A - sdpConstraint B| ≤ 1 * ‖A - B‖ := by
  obtain ⟨vA, hvA, hminA⟩ := exists_unit_eigenvector_minEigenvalue A
  obtain ⟨vB, hvB, hminB⟩ := exists_unit_eigenvector_minEigenvalue B
  have hsubA := Optimization.mem_hilbertSubdiff_iff.mp
    (neg_outerSelf_mem_hilbertSubdiff_sdpConstraint hvA hminA) B
  have hsubB := Optimization.mem_hilbertSubdiff_iff.mp
    (neg_outerSelf_mem_hilbertSubdiff_sdpConstraint hvB hminB) A
  have hnormA : ‖-Matrix.SymmFrobenius.outerSelf vA‖ = 1 := by
    rw [norm_neg, Matrix.SymmFrobenius.norm_outerSelf, hvA, one_pow]
  have hnormB : ‖-Matrix.SymmFrobenius.outerSelf vB‖ = 1 := by
    rw [norm_neg, Matrix.SymmFrobenius.norm_outerSelf, hvB, one_pow]
  have h1 : sdpConstraint A - sdpConstraint B ≤ 1 * ‖A - B‖ := by
    have hle := real_inner_le_norm (-Matrix.SymmFrobenius.outerSelf vA) (A - B)
    have hneg : ⟪-Matrix.SymmFrobenius.outerSelf vA, A - B⟫_ℝ =
        -⟪-Matrix.SymmFrobenius.outerSelf vA, B - A⟫_ℝ := by
      rw [← inner_neg_right, neg_sub]
    rw [hnormA] at hle; linarith
  have h2 : sdpConstraint B - sdpConstraint A ≤ 1 * ‖A - B‖ := by
    have hle := real_inner_le_norm (-Matrix.SymmFrobenius.outerSelf vB) (B - A)
    have hneg : ⟪-Matrix.SymmFrobenius.outerSelf vB, B - A⟫_ℝ =
        -⟪-Matrix.SymmFrobenius.outerSelf vB, A - B⟫_ℝ := by
      rw [← inner_neg_right, neg_sub]
    rw [hnormB, norm_sub_rev] at hle; linarith
  exact abs_sub_le_iff.mpr ⟨h1, h2⟩

/-- LMI constraint function $h(x) = -\lambda_{\min}\!\left(\sum_i x_i A_i - C\right)$ bridging
`sdpConstraint` to `Matrix.lmiEval` and `Matrix.spectrahedron`. -/
noncomputable def sdpLmiConstraint {n ι : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    [Fintype ι] (C : Matrix n n ℝ) (A : ι → Matrix n n ℝ) (hC : C.IsSymm)
    (hA : ∀ i, (A i).IsSymm) (x : ι → ℝ) : ℝ :=
  sdpConstraint (Matrix.SymmFrobenius.ofIsSymm (Matrix.lmiEval (-C) A x)
    (Matrix.isSymm_lmiEval hC.neg hA x))

/-- `sdpLmiConstraint C A hC hA x ≤ 0` holds iff `x ∈ Matrix.spectrahedron (-C) A`. -/
theorem sdpLmiConstraint_le_zero_iff_mem_spectrahedron {n ι : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] [Fintype ι] (C : Matrix n n ℝ) (A : ι → Matrix n n ℝ) (hC : C.IsSymm)
    (hA : ∀ i, (A i).IsSymm) (x : ι → ℝ) :
    sdpLmiConstraint C A hC hA x ≤ 0 ↔ x ∈ Matrix.spectrahedron (-C) A := by
  rw [sdpLmiConstraint, sdpConstraint_le_zero_iff_mem_psdCone, ProperCone.mem_psdCone_iff,
    Matrix.SymmFrobenius.toMatrix_ofIsSymm, Matrix.mem_spectrahedron_iff]

/-- Any Slater strictly feasible point `x₀` for `Matrix.IsLmiStrictlyFeasible (-C) A` satisfies
`sdpLmiConstraint C A hC hA x₀ < 0`. -/
theorem sdpLmiConstraint_lt_zero_of_isLmiStrictlyFeasible {n ι : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] [Fintype ι] {C : Matrix n n ℝ} {A : ι → Matrix n n ℝ} (hC : C.IsSymm)
    (hA : ∀ i, (A i).IsSymm) (hSlater : Matrix.IsLmiStrictlyFeasible (-C) A) :
    ∃ x₀ : ι → ℝ, sdpLmiConstraint C A hC hA x₀ < 0 := by
  obtain ⟨x₀, hx₀⟩ := hSlater
  refine ⟨x₀, ?_⟩
  rw [sdpLmiConstraint, sdpConstraint_lt_zero_iff_mem_interior_psdCone,
    ProperCone.mem_interior_psdCone_iff, Matrix.SymmFrobenius.toMatrix_ofIsSymm]
  exact hx₀

/-- `sdpLmiConstraint C A hC hA` is convex on `ι → ℝ`. -/
theorem convexOn_sdpLmiConstraint {n ι : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    [Fintype ι] (C : Matrix n n ℝ) (A : ι → Matrix n n ℝ) (hC : C.IsSymm)
    (hA : ∀ i, (A i).IsSymm) :
    ConvexOn ℝ Set.univ (sdpLmiConstraint C A hC hA) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  let Mx := Matrix.SymmFrobenius.ofIsSymm (Matrix.lmiEval (-C) A x)
    (Matrix.isSymm_lmiEval hC.neg hA x)
  let My := Matrix.SymmFrobenius.ofIsSymm (Matrix.lmiEval (-C) A y)
    (Matrix.isSymm_lmiEval hC.neg hA y)
  have hcomb : Matrix.SymmFrobenius.ofIsSymm (Matrix.lmiEval (-C) A (a • x + b • y))
      (Matrix.isSymm_lmiEval hC.neg hA (a • x + b • y)) = a • Mx + b • My := by
    apply Matrix.SymmFrobenius.toMatrix_injective
    simp only [Mx, My, map_add, map_smul, Matrix.SymmFrobenius.toMatrix_ofIsSymm,
      Matrix.lmiEval_affine_combo hab]
  change sdpConstraint (Matrix.SymmFrobenius.ofIsSymm (Matrix.lmiEval (-C) A (a • x + b • y))
    (Matrix.isSymm_lmiEval hC.neg hA (a • x + b • y))) ≤
    a • sdpConstraint Mx + b • sdpConstraint My
  rw [hcomb]
  exact convexOn_sdpConstraint.2 (Set.mem_univ Mx) (Set.mem_univ My) ha hb hab

/-- `sdpLmiConstraint C A hC hA` is everywhere subdifferentiable on `EuclideanSpace ℝ ι`, with
subgradient coordinates $g_i = -\langle v v^\top, A_i \rangle_F$ for a unit minimum eigenvector $v$
of $\sum_i x_i A_i - C$. -/
theorem isSubdifferentiableOn_sdpLmiConstraint_euclidean {n ι : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] [Fintype ι] (C : Matrix n n ℝ) (A : ι → Matrix n n ℝ) (hC : C.IsSymm)
    (hA : ∀ i, (A i).IsSymm) :
    Optimization.IsSubdifferentiableOn Set.univ
      (fun x : EuclideanSpace ℝ ι ↦ sdpLmiConstraint C A hC hA (WithLp.ofLp x)) := by
  intro x _
  let Mx := Matrix.SymmFrobenius.ofIsSymm (Matrix.lmiEval (-C) A (WithLp.ofLp x))
    (Matrix.isSymm_lmiEval hC.neg hA (WithLp.ofLp x))
  obtain ⟨v, hv, hmin⟩ := exists_unit_eigenvector_minEigenvalue Mx
  let g : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i : ι ↦
    -⟪Matrix.SymmFrobenius.outerSelf v, Matrix.SymmFrobenius.ofIsSymm (A i) (hA i)⟫_ℝ
  refine ⟨g, Optimization.mem_hilbertSubdiff_iff.mpr fun y ↦ ?_⟩
  let My := Matrix.SymmFrobenius.ofIsSymm (Matrix.lmiEval (-C) A (WithLp.ofLp y))
    (Matrix.isSymm_lmiEval hC.neg hA (WithLp.ofLp y))
  have hsub := Optimization.mem_hilbertSubdiff_iff.mp
    (neg_outerSelf_mem_hilbertSubdiff_sdpConstraint hv hmin) My
  have hdiff : My - Mx = ∑ i : ι, (y i - x i) • Matrix.SymmFrobenius.ofIsSymm (A i) (hA i) := by
    apply Matrix.SymmFrobenius.toMatrix_injective
    simp only [Mx, My, map_sub, map_sum, map_smul, Matrix.SymmFrobenius.toMatrix_ofIsSymm,
      Matrix.lmiEval_def, sub_smul, Finset.sum_sub_distrib]
    abel
  have hinner : ⟪g, y - x⟫_ℝ = ⟪-Matrix.SymmFrobenius.outerSelf v, My - Mx⟫_ℝ := by
    rw [hdiff, inner_sum, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [g, dotProduct, star_trivial, PiLp.sub_apply, inner_neg_left, real_inner_smul_right]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hinner]
  exact hsub

/-- `sdpLmiConstraint C A hC hA` is Lipschitz on `EuclideanSpace ℝ ι` with constant
$\sqrt{\sum_i \|A_i\|_F^2}$. -/
theorem lipschitz_sdpLmiConstraint_euclidean {n ι : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    [Fintype ι] (C : Matrix n n ℝ) (A : ι → Matrix n n ℝ) (hC : C.IsSymm)
    (hA : ∀ i, (A i).IsSymm) (x y : EuclideanSpace ℝ ι) :
    |sdpLmiConstraint C A hC hA (WithLp.ofLp x) - sdpLmiConstraint C A hC hA (WithLp.ofLp y)| ≤
      Real.sqrt (∑ i : ι, ‖Matrix.SymmFrobenius.ofIsSymm (A i) (hA i)‖ ^ 2) * ‖x - y‖ := by
  let Mx := Matrix.SymmFrobenius.ofIsSymm (Matrix.lmiEval (-C) A (WithLp.ofLp x))
    (Matrix.isSymm_lmiEval hC.neg hA (WithLp.ofLp x))
  let My := Matrix.SymmFrobenius.ofIsSymm (Matrix.lmiEval (-C) A (WithLp.ofLp y))
    (Matrix.isSymm_lmiEval hC.neg hA (WithLp.ofLp y))
  have h1 : |sdpLmiConstraint C A hC hA (WithLp.ofLp x) -
      sdpLmiConstraint C A hC hA (WithLp.ofLp y)| ≤ ‖Mx - My‖ := by
    simpa [sdpLmiConstraint, Mx, My] using lipschitz_sdpConstraint Mx My
  have hdiff : Mx - My = ∑ i : ι, (x i - y i) • Matrix.SymmFrobenius.ofIsSymm (A i) (hA i) := by
    apply Matrix.SymmFrobenius.toMatrix_injective
    simp only [Mx, My, map_sub, map_sum, map_smul, Matrix.SymmFrobenius.toMatrix_ofIsSymm,
      Matrix.lmiEval_def, sub_smul, Finset.sum_sub_distrib]
    abel
  have h2 : ‖Mx - My‖ ≤
      ∑ i : ι, |x i - y i| * ‖Matrix.SymmFrobenius.ofIsSymm (A i) (hA i)‖ := by
    rw [hdiff]
    calc ‖∑ i : ι, (x i - y i) • Matrix.SymmFrobenius.ofIsSymm (A i) (hA i)‖
        ≤ ∑ i : ι, ‖(x i - y i) • Matrix.SymmFrobenius.ofIsSymm (A i) (hA i)‖ :=
          norm_sum_le _ _
      _ = ∑ i : ι, |x i - y i| * ‖Matrix.SymmFrobenius.ofIsSymm (A i) (hA i)‖ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs]
  have hcs_sq :
      (∑ i : ι, |x i - y i| * ‖Matrix.SymmFrobenius.ofIsSymm (A i) (hA i)‖) ^ 2 ≤
        (∑ i : ι, ‖Matrix.SymmFrobenius.ofIsSymm (A i) (hA i)‖ ^ 2) * ‖x - y‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i : ι ↦ ‖Matrix.SymmFrobenius.ofIsSymm (A i) (hA i)‖) (fun i : ι ↦ |x i - y i|)
    simpa [mul_comm, Real.norm_eq_abs, sq_abs] using hcs
  have h3 : ∑ i : ι, |x i - y i| * ‖Matrix.SymmFrobenius.ofIsSymm (A i) (hA i)‖ ≤
      Real.sqrt (∑ i : ι, ‖Matrix.SymmFrobenius.ofIsSymm (A i) (hA i)‖ ^ 2) * ‖x - y‖ := by
    have hsum_nonneg :
        0 ≤ ∑ i : ι, |x i - y i| * ‖Matrix.SymmFrobenius.ofIsSymm (A i) (hA i)‖ :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (abs_nonneg _) (norm_nonneg _)
    have hA_nonneg : 0 ≤ ∑ i : ι, ‖Matrix.SymmFrobenius.ofIsSymm (A i) (hA i)‖ ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    have hsqrt := Real.sqrt_le_sqrt hcs_sq
    rw [Real.sqrt_sq hsum_nonneg, Real.sqrt_mul hA_nonneg, Real.sqrt_sq (norm_nonneg _)] at hsqrt
    exact hsqrt
  exact h1.trans (h2.trans h3)

/-! ### Appendix A: Exponential Constraint (`Exp`) and Lambert $W(1)$ -/

/-- The exponential constraint
$h_{\mathrm{exp}}(b, x) = \frac{1}{2}\|x - b\|_2^2 + \sum_{i=0}^{d-1} \exp(x_i - b_i) - d$ on
`EuclideanSpace ℝ (Fin d)` (`Exp`). -/
noncomputable def expConstraint {d : ℕ} (b x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2 : ℝ) * ‖x - b‖ ^ 2 + (∑ i : Fin d, Real.exp (x i - b i)) - (d : ℝ)

/-- Definitional unfolding of `expConstraint`. -/
theorem expConstraint_def {d : ℕ} (b x : EuclideanSpace ℝ (Fin d)) :
    expConstraint b x =
      (1 / 2 : ℝ) * ‖x - b‖ ^ 2 + (∑ i : Fin d, Real.exp (x i - b i)) - (d : ℝ) := by rfl

/-- Coordinatewise sum expansion of `expConstraint b x`. -/
theorem expConstraint_eq_sum {d : ℕ} (b x : EuclideanSpace ℝ (Fin d)) :
    expConstraint b x =
      (∑ i : Fin d, ((1 / 2 : ℝ) * (x i - b i) ^ 2 + Real.exp (x i - b i))) - (d : ℝ) := by
  rw [expConstraint, EuclideanSpace.norm_sq_eq]
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, Finset.mul_sum, ← Finset.sum_add_distrib]

/-- Canonical Lambert $W(1)$ (`Real.lambertW 1`) is positive and satisfies $W(1) \exp(W(1)) = 1$. -/
theorem exists_lambertW_one : ∃ w : ℝ, 0 < w ∧ w * Real.exp w = 1 :=
  ⟨Real.lambertW 1, Real.lambertW_pos zero_lt_one,
    Real.lambertW_mul_exp (by linarith [Real.exp_pos (-1 : ℝ)])⟩

/-- `expConstraint b` is everywhere subdifferentiable (and convex) on `EuclideanSpace ℝ (Fin d)`. -/
theorem isSubdifferentiableOn_expConstraint {d : ℕ} (b : EuclideanSpace ℝ (Fin d)) :
    Optimization.IsSubdifferentiableOn Set.univ (expConstraint b) := fun x _ ↦ by
  refine ⟨WithLp.toLp 2 (fun i : Fin d ↦ (x i - b i) + Real.exp (x i - b i)),
    Optimization.mem_hilbertSubdiff_iff.mpr fun y ↦ ?_⟩
  rw [expConstraint_eq_sum, expConstraint_eq_sum, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, star_trivial, PiLp.sub_apply]
  have hsum :
      ∑ i : Fin d, ((1 / 2 : ℝ) * (x i - b i) ^ 2 + Real.exp (x i - b i) +
        (y i - x i) * ((x i - b i) + Real.exp (x i - b i))) ≤
      ∑ i : Fin d, ((1 / 2 : ℝ) * (y i - b i) ^ 2 + Real.exp (y i - b i)) :=
    Finset.sum_le_sum fun i _ ↦ by
      have hquad : (1 / 2 : ℝ) * (x i - b i) ^ 2 + (y i - x i) * (x i - b i) ≤
          (1 / 2 : ℝ) * (y i - b i) ^ 2 := by
        linarith [sq_nonneg (y i - x i)]
      have hexp_mul := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (y i - x i))
        (Real.exp_pos (x i - b i)).le
      have hexp_add : Real.exp (x i - b i) * Real.exp (y i - x i) = Real.exp (y i - b i) := by
        rw [← Real.exp_add]; congr 1; ring
      linarith [hexp_mul, hexp_add]
  have hsep :
      ∑ i : Fin d, ((1 / 2 : ℝ) * (x i - b i) ^ 2 + Real.exp (x i - b i) +
        (y i - x i) * ((x i - b i) + Real.exp (x i - b i))) =
      (∑ i : Fin d, ((1 / 2 : ℝ) * (x i - b i) ^ 2 + Real.exp (x i - b i))) +
        ∑ i : Fin d, (y i - x i) * ((x i - b i) + Real.exp (x i - b i)) :=
    Finset.sum_add_distrib
  linarith [hsum, hsep]

/-- `expConstraint b` is convex on `EuclideanSpace ℝ (Fin d)`. -/
theorem convexOn_expConstraint {d : ℕ} (b : EuclideanSpace ℝ (Fin d)) :
    ConvexOn ℝ Set.univ (expConstraint b) :=
  (isSubdifferentiableOn_expConstraint b).convexOn convex_univ

/-- When every entry of $b$ equals $w$ satisfying $w \exp(w) = 1$,
the origin $0 \in \mathbb{R}^d$ globally minimizes `expConstraint b` on $\mathbb{R}^d$. -/
theorem expConstraint_min_at_zero {d : ℕ} {w : ℝ} (hw : w * Real.exp w = 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    expConstraint (WithLp.toLp 2 (fun _ : Fin d ↦ w)) 0 ≤
      expConstraint (WithLp.toLp 2 (fun _ : Fin d ↦ w)) x := by
  let b : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ : Fin d ↦ w)
  change expConstraint b 0 ≤ expConstraint b x
  rw [expConstraint_eq_sum, expConstraint_eq_sum]
  have hw_eq : Real.exp (-w) = w := by
    have hne : Real.exp w ≠ 0 := (Real.exp_pos w).ne'
    rw [Real.exp_neg]; apply mul_right_cancel₀ hne; rw [inv_mul_cancel₀ hne, hw]
  have hw_pos : 0 < w := hw_eq ▸ Real.exp_pos (-w)
  refine sub_le_sub_right (Finset.sum_le_sum fun i _ ↦ ?_) (d : ℝ)
  simp only [b, PiLp.zero_apply, zero_sub]
  have hexp_ge : (x i + 1) * w ≤ Real.exp (x i - w) := by
    rw [sub_eq_add_neg, Real.exp_add, hw_eq]
    exact mul_le_mul_of_nonneg_right (Real.add_one_le_exp (x i)) hw_pos.le
  have hsq_nonneg : 0 ≤ (1 / 2 : ℝ) * (x i) ^ 2 := by positivity
  linarith [hw_eq]

/-- With $b = (W(1), \dots, W(1))$ via canonical `Real.lambertW 1`, the origin $0 \in \mathbb{R}^d$
globally minimizes `expConstraint b`. -/
theorem expConstraint_min_at_zero_lambertW {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    expConstraint (WithLp.toLp 2 (fun _ : Fin d ↦ Real.lambertW 1)) 0 ≤
      expConstraint (WithLp.toLp 2 (fun _ : Fin d ↦ Real.lambertW 1)) x :=
  expConstraint_min_at_zero (Real.lambertW_mul_exp (by linarith [Real.exp_pos (-1 : ℝ)])) x

/-- For $d \ge 1$ (`[NeZero d]`) and $w \exp(w) = 1$, the origin
$0 \in \mathbb{R}^d$ is strictly feasible for `expConstraint b` ($h_{\mathrm{exp}}(b, 0) < 0$). -/
theorem expConstraint_zero_lt_zero {d : ℕ} [NeZero d] {w : ℝ} (hw : w * Real.exp w = 1) :
    expConstraint (WithLp.toLp 2 (fun _ : Fin d ↦ w)) 0 < 0 := by
  let b : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ : Fin d ↦ w)
  change expConstraint b 0 < 0; rw [expConstraint_eq_sum]
  have hw_eq : Real.exp (-w) = w := by
    have hne : Real.exp w ≠ 0 := (Real.exp_pos w).ne'
    rw [Real.exp_neg]; apply mul_right_cancel₀ hne; rw [inv_mul_cancel₀ hne, hw]
  have hw_pos : 0 < w := hw_eq ▸ Real.exp_pos (-w)
  have hw_quad : w ^ 2 + w ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp w) hw_pos.le
    nlinarith [hw]
  have hterm_lt : (1 / 2 : ℝ) * (-w) ^ 2 + Real.exp (-w) < 1 := by
    rw [hw_eq]; linarith [sq_pos_of_pos hw_pos]
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  simp only [b, PiLp.zero_apply, zero_sub, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  nlinarith

/-- For $d \ge 1$ (`[NeZero d]`) and $b = (W(1), \dots, W(1))$ using canonical `Real.lambertW 1`,
the origin $0 \in \mathbb{R}^d$ is strictly feasible ($h_{\mathrm{exp}}(b, 0) < 0$). -/
theorem expConstraint_zero_lt_zero_lambertW {d : ℕ} [NeZero d] :
    expConstraint (WithLp.toLp 2 (fun _ : Fin d ↦ Real.lambertW 1)) 0 < 0 :=
  expConstraint_zero_lt_zero (Real.lambertW_mul_exp (by linarith [Real.exp_pos (-1 : ℝ)]))

/-! ### Joint Intended-Domain Non-Vacuity Checks -/

/-- Joint intended-domain non-vacuity on `EuclideanSpace ℝ (Fin d)` ($d \ge 1$): there exist
nondegenerate $c \ne 0$, $x_0 \ne x^*$, $L, H, R > 0$, $f(x) = \langle c, x \rangle$, and $h$
simultaneously satisfying the convexity, Lipschitz, gradient-subgradient, strict anchor
feasibility, and optimality hypotheses. -/
theorem joint_assumptions_inhabited_euclidean (d : ℕ) [NeZero d] :
    ∃ (c x₀ x_star : EuclideanSpace ℝ (Fin d))
      (f h : EuclideanSpace ℝ (Fin d) → ℝ)
      (gradH : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (L H R : ℝ),
      c ≠ 0 ∧ x₀ ≠ x_star ∧ 0 < L ∧ 0 < H ∧ 0 < R ∧
      (∀ x, f x = ⟪c, x⟫_ℝ) ∧ ‖c‖ ≤ L ∧ ConvexOn ℝ Set.univ h ∧
      (∀ x, HasGradientAt h (gradH x) x) ∧
      (∀ x, gradH x ∈ Optimization.hilbertSubdiff h x) ∧
      (∀ x y, |h x - h y| ≤ H * ‖x - y‖) ∧ h x₀ < 0 ∧ x_star ∈ feasibleSet h ∧
      (∀ x ∈ feasibleSet h, f x_star ≤ f x) ∧ ‖x₀ - x_star‖ ≤ R := by
  let i₀ : Fin d := ⟨0, NeZero.pos d⟩
  let e₀ : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 (fun i : Fin d ↦ if i = i₀ then (1 : ℝ) else 0)
  have he₀_norm : ‖e₀‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [e₀]
  let c : EuclideanSpace ℝ (Fin d) := -e₀
  let x₀ : EuclideanSpace ℝ (Fin d) := 0
  let x_star : EuclideanSpace ℝ (Fin d) := e₀
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ⟪c, x⟫_ℝ
  let h : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ⟪e₀, x⟫_ℝ - 1
  let gradH : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun _ ↦ e₀
  refine ⟨c, x₀, x_star, f, h, gradH, 1, 1, 1, ?_, ?_, zero_lt_one, zero_lt_one, zero_lt_one,
    fun _ ↦ rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hc
    have hnorm : ‖c‖ = 1 := by dsimp [c]; rw [norm_neg, he₀_norm]
    rw [hc, norm_zero] at hnorm; exact zero_ne_one hnorm
  · intro hx
    have hnorm : ‖x_star‖ = 1 := he₀_norm
    rw [← hx, norm_zero] at hnorm; exact zero_ne_one hnorm
  · dsimp [c]; rw [norm_neg, he₀_norm]
  · refine ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩
    dsimp [h]; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]; linarith
  · intro x; dsimp [h, gradH]; rw [hasGradientAt_iff_hasFDerivAt]
    exact ((toDual ℝ (EuclideanSpace ℝ (Fin d)) e₀).hasFDerivAt).sub_const (1 : ℝ)
  · intro x; dsimp [h, gradH]; simpa [sub_eq_add_neg] using mem_hilbertSubdiff_affine e₀ (-1) x
  · intro x y; dsimp [h]
    have hsub : (⟪e₀, x⟫_ℝ - 1) - (⟪e₀, y⟫_ℝ - 1) = ⟪e₀, x - y⟫_ℝ := by
      rw [inner_sub_right]; ring
    rw [hsub, one_mul]
    calc |⟪e₀, x - y⟫_ℝ| ≤ ‖e₀‖ * ‖x - y‖ := abs_real_inner_le_norm e₀ (x - y)
      _ = ‖x - y‖ := by rw [he₀_norm, one_mul]
  · dsimp [h, x₀]; rw [inner_zero_right, zero_sub]; exact neg_one_lt_zero
  · rw [mem_feasibleSet_iff]; dsimp [h, x_star]
    rw [real_inner_self_eq_norm_sq, he₀_norm]; norm_num
  · intro x hx; rw [mem_feasibleSet_iff] at hx; dsimp [h] at hx; dsimp [f, c, x_star]
    rw [inner_neg_left, inner_neg_left, real_inner_self_eq_norm_sq, he₀_norm]; linarith
  · dsimp [x₀, x_star]; rw [zero_sub, norm_neg, he₀_norm]

/-- Concrete non-vacuity of the convexity, subdifferentiability, Lipschitz, strict anchor
feasibility, and optimality hypotheses for `sdpConstraint` on `Matrix.SymmFrobenius (Fin 2)` with
anchor $x_0 = I_2$ and nontrivial minimizer $x^* = E_{11}$ (`c = E_{00}`). -/
theorem sdp_joint_assumptions_inhabited :
    ∃ (c x₀ x_star : Matrix.SymmFrobenius (Fin 2)),
      c ≠ 0 ∧ x₀ ≠ x_star ∧
      ConvexOn ℝ Set.univ (sdpConstraint : Matrix.SymmFrobenius (Fin 2) → ℝ) ∧
      Optimization.IsSubdifferentiableOn Set.univ
        (sdpConstraint : Matrix.SymmFrobenius (Fin 2) → ℝ) ∧
      (∀ A B : Matrix.SymmFrobenius (Fin 2), |sdpConstraint A - sdpConstraint B| ≤ 1 * ‖A - B‖) ∧
      sdpConstraint x₀ < 0 ∧ x_star ∈ feasibleSet sdpConstraint ∧
      (∀ A ∈ feasibleSet sdpConstraint, ⟪c, x_star⟫_ℝ ≤ ⟪c, A⟫_ℝ) := by
  let x₀ : Matrix.SymmFrobenius (Fin 2) :=
    Matrix.SymmFrobenius.symmSingle 0 0 + Matrix.SymmFrobenius.symmSingle 1 1
  let c : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.symmSingle 0 0
  let x_star : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.symmSingle 1 1
  have hx₀_psd : x₀.toMatrix.PosDef := by
    have heq : x₀.toMatrix = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [x₀, Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
    rw [heq]; exact Matrix.PosDef.one
  have hx_star_psd : x_star ∈ ProperCone.psdCone (Fin 2) :=
    ProperCone.symmSingle_self_mem_psdCone 1
  have hc_ne : c ≠ 0 := Matrix.SymmFrobenius.symmSingle_ne_zero 0 0
  have hne : x₀ ≠ x_star := fun h ↦ by
    have h00 : x₀.toMatrix 0 0 = x_star.toMatrix 0 0 := by rw [h]
    simp [x₀, x_star, Matrix.SymmFrobenius.toMatrix_symmSingle_apply] at h00
  refine ⟨c, x₀, x_star, hc_ne, hne, convexOn_sdpConstraint, isSubdifferentiableOn_sdpConstraint,
    lipschitz_sdpConstraint, ?_, ?_, fun A hA ↦ ?_⟩
  · rw [sdpConstraint_lt_zero_iff_mem_interior_psdCone, ProperCone.mem_interior_psdCone_iff]
    exact hx₀_psd
  · rw [mem_feasibleSet_iff, sdpConstraint_le_zero_iff_mem_psdCone]; exact hx_star_psd
  · rw [mem_feasibleSet_iff, sdpConstraint_le_zero_iff_mem_psdCone,
      ProperCone.mem_psdCone_iff] at hA
    have h00 : c.toMatrix * x_star.toMatrix = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [c, x_star, Matrix.mul_apply, Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
    have hlhs : ⟪c, x_star⟫_ℝ = 0 := by
      rw [Matrix.SymmFrobenius.inner_eq_trace_mul, h00, Matrix.trace_zero]
    rw [hlhs, Matrix.SymmFrobenius.inner_symmSingle_self_left]
    have h0 := hA.dotProduct_mulVec_nonneg ![1, 0]
    simpa [Matrix.mulVec, dotProduct, Matrix.vecHead, Matrix.vecTail] using h0

/-! ### Counterexample to the Unrescaled Step-Size Bound in Lemma 4.1 -/

private noncomputable def counterexamplePhi (u : ℝ) : ℝ :=
  if u ≤ 4 / 5 then -1 / 20
  else if u ≤ 1 then (5 / 2) * (u - 4 / 5) ^ 2 - 1 / 20
  else (u - 1) + 1 / 20

private noncomputable def counterexamplePhiDeriv (u : ℝ) : ℝ :=
  if u ≤ 4 / 5 then 0
  else if u ≤ 1 then 5 * (u - 4 / 5)
  else 1

private lemma counterexamplePhi_taylor_bounds (u v : ℝ) :
    0 ≤ counterexamplePhi v - counterexamplePhi u - counterexamplePhiDeriv u * (v - u) ∧
      counterexamplePhi v - counterexamplePhi u - counterexamplePhiDeriv u * (v - u) ≤
        (5 / 2) * (v - u) ^ 2 := by
  dsimp [counterexamplePhi, counterexamplePhiDeriv]
  split_ifs with hu1 hv1 hv2 hu2 hv3 hv4 hu3 hv5 <;> constructor <;> nlinarith [sq_nonneg (v - u)]

private lemma convexOn_counterexamplePhi : ConvexOn ℝ Set.univ counterexamplePhi := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  set z : ℝ := a * x + b * y
  have hm1 := mul_nonneg ha (counterexamplePhi_taylor_bounds z x).1
  have hm2 := mul_nonneg hb (counterexamplePhi_taylor_bounds z y).1
  have hlin : a * (x - z) + b * (y - z) = 0 := by
    dsimp [z]
    calc a * (x - (a * x + b * y)) + b * (y - (a * x + b * y))
        = (1 - (a + b)) * (a * x + b * y) := by ring
      _ = 0 := by rw [hab, sub_self, zero_mul]
  have hsum : a * counterexamplePhi x + b * counterexamplePhi y - counterexamplePhi z =
      a * (counterexamplePhi x - counterexamplePhi z - counterexamplePhiDeriv z * (x - z)) +
        b * (counterexamplePhi y - counterexamplePhi z - counterexamplePhiDeriv z * (y - z)) +
        counterexamplePhiDeriv z * (a * (x - z) + b * (y - z)) := by
    calc a * counterexamplePhi x + b * counterexamplePhi y - counterexamplePhi z
        = a * counterexamplePhi x + b * counterexamplePhi y -
            (a + b) * counterexamplePhi z := by rw [hab, one_mul]
      _ = a * (counterexamplePhi x - counterexamplePhi z - counterexamplePhiDeriv z * (x - z)) +
            b * (counterexamplePhi y - counterexamplePhi z - counterexamplePhiDeriv z * (y - z)) +
            counterexamplePhiDeriv z * (a * (x - z) + b * (y - z)) := by ring
  rw [hlin, mul_zero, add_zero] at hsum
  linarith

private lemma lipschitz_counterexamplePhi_of_le {u v : ℝ} (huv : u ≤ v) :
    |counterexamplePhi u - counterexamplePhi v| ≤ v - u := by
  have hmid : ∀ x y : ℝ, 4 / 5 ≤ x → x ≤ y → y ≤ 1 →
      |counterexamplePhi x - counterexamplePhi y| ≤ y - x := by
    intro x y hx hxy hy
    have hval : ∀ z : ℝ, 4 / 5 ≤ z → z ≤ 1 →
        counterexamplePhi z = (5 / 2) * (z - 4 / 5) ^ 2 - 1 / 20 := by
      intro z hz1 hz2
      rcases eq_or_lt_of_le hz1 with rfl | hgt
      · norm_num [counterexamplePhi]
      · simp [counterexamplePhi, not_le.mpr hgt, hz2]
    rw [hval x hx (hxy.trans hy), hval y (hx.trans hxy) hy]
    have hdiff : ((5 / 2) * (x - 4 / 5) ^ 2 - 1 / 20) - ((5 / 2) * (y - 4 / 5) ^ 2 - 1 / 20) =
        -((5 / 2) * ((x - 4 / 5) + (y - 4 / 5)) * (y - x)) := by ring
    have hc_nonneg : 0 ≤ (5 / 2 : ℝ) * ((x - 4 / 5) + (y - 4 / 5)) := by linarith
    have hc_le : (5 / 2 : ℝ) * ((x - 4 / 5) + (y - 4 / 5)) ≤ 1 := by linarith
    have hprod_nonneg : 0 ≤ (5 / 2 : ℝ) * ((x - 4 / 5) + (y - 4 / 5)) * (y - x) :=
      mul_nonneg hc_nonneg (sub_nonneg.mpr hxy)
    rw [hdiff, abs_neg, abs_of_nonneg hprod_nonneg]
    nlinarith
  have htop : ∀ x y : ℝ, 1 ≤ x → x ≤ y →
      |counterexamplePhi x - counterexamplePhi y| ≤ y - x := by
    intro x y hx hxy
    have hval : ∀ z : ℝ, 1 ≤ z → counterexamplePhi z = (z - 1) + 1 / 20 := by
      intro z hz
      rcases eq_or_lt_of_le hz with rfl | hgt
      · norm_num [counterexamplePhi]
      · have h1 : ¬ z ≤ 4 / 5 := by linarith
        simp [counterexamplePhi, h1, not_le.mpr hgt]
    rw [hval x hx, hval y (hx.trans hxy)]
    have hdiff : ((x - 1) + 1 / 20) - ((y - 1) + 1 / 20) = -(y - x) := by ring
    rw [hdiff, abs_neg, abs_of_nonneg (sub_nonneg.mpr hxy)]
  by_cases hu1 : u ≤ 4 / 5
  · by_cases hv1 : v ≤ 4 / 5
    · simp [counterexamplePhi, hu1, hv1, huv]
    · have hv1' : 4 / 5 ≤ v := le_of_not_ge hv1
      by_cases hv2 : v ≤ 1
      · have h1 : counterexamplePhi u = counterexamplePhi (4 / 5) := by
          simp [counterexamplePhi, hu1]
        rw [h1]
        exact (hmid (4 / 5) v le_rfl hv1' hv2).trans (by linarith)
      · have hv2' : 1 ≤ v := le_of_not_ge hv2
        have h1 : counterexamplePhi u = counterexamplePhi (4 / 5) := by
          simp [counterexamplePhi, hu1]
        rw [h1]
        calc |counterexamplePhi (4 / 5) - counterexamplePhi v|
            ≤ |counterexamplePhi (4 / 5) - counterexamplePhi 1| +
                |counterexamplePhi 1 - counterexamplePhi v| := abs_sub_le _ _ _
          _ ≤ (1 - 4 / 5) + (v - 1) := add_le_add
              (hmid (4 / 5) 1 le_rfl (by norm_num) le_rfl) (htop 1 v le_rfl hv2')
          _ ≤ v - u := by linarith
  · have hu1' : 4 / 5 ≤ u := le_of_not_ge hu1
    by_cases hv2 : v ≤ 1
    · exact hmid u v hu1' huv hv2
    · have hv2' : 1 ≤ v := le_of_not_ge hv2
      by_cases hu2 : u ≤ 1
      · calc |counterexamplePhi u - counterexamplePhi v|
            ≤ |counterexamplePhi u - counterexamplePhi 1| +
                |counterexamplePhi 1 - counterexamplePhi v| := abs_sub_le _ _ _
          _ ≤ (1 - u) + (v - 1) := add_le_add (hmid u 1 hu1' hu2 le_rfl) (htop 1 v le_rfl hv2')
          _ = v - u := by ring
      · exact htop u v (le_of_not_ge hu2) huv

private lemma lipschitz_counterexamplePhi (u v : ℝ) :
    |counterexamplePhi u - counterexamplePhi v| ≤ 1 * |u - v| := by
  rw [one_mul]
  rcases le_total u v with huv | hvu
  · rw [abs_sub_comm u v, abs_of_nonneg (sub_nonneg.mpr huv)]
    exact lipschitz_counterexamplePhi_of_le huv
  · rw [abs_sub_comm (counterexamplePhi u), abs_of_nonneg (sub_nonneg.mpr hvu)]
    exact lipschitz_counterexamplePhi_of_le hvu

/-- Counterexample showing that if the step size $\beta$ is only bounded by the unrescaled
quantity $1/(LH)$ rather than the rescaled bound $1/(LH_0) = |h(x_0)|/(LH)$, then
$\langle \nabla f(g(x_k)), g(x_k) - x_0 \rangle \le 0$ can fail already at $k = 2$:
on `EuclideanSpace ℝ (Fin 1)` with $L = H = 1$, $h(x_0) = -1/20$, and $\beta = 1 = 1/(LH)$,
we obtain $\langle \nabla f(g(x_2)), g(x_2) - x_0 \rangle = 8 > 0$. -/
theorem lemma_neg_unrescaled_bound_counterexample :
    ∃ (c x₀ : EuclideanSpace ℝ (Fin 1))
      (f h : EuclideanSpace ℝ (Fin 1) → ℝ)
      (gradH : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (L H β : ℝ),
      0 < L ∧ 0 < H ∧ 0 < β ∧ β ≤ 1 / (L * H) ∧
      (∀ x, f x = ⟪c, x⟫_ℝ) ∧
      ‖c‖ ≤ L ∧
      ConvexOn ℝ Set.univ h ∧
      (∀ x, HasGradientAt h (gradH x) x) ∧
      (∀ x, gradH x = gradient h x) ∧
      (∀ x y, |h x - h y| ≤ H * ‖x - y‖) ∧
      h x₀ < 0 ∧
      0 < ⟪gradient f (interpProj h x₀ (algIter c h (gradient h) x₀ β 2)),
        interpProj h x₀ (algIter c h (gradient h) x₀ β 2) - x₀⟫_ℝ := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
  have he₀_zero : e₀ 0 = 1 := rfl
  have he₀_norm : ‖e₀‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [e₀]
  have he₀_inner : ⟪e₀, e₀⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, he₀_norm, one_pow]
  let c : EuclideanSpace ℝ (Fin 1) := -e₀
  let x₀ : EuclideanSpace ℝ (Fin 1) := 0
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ ⟪c, x⟫_ℝ
  let h : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ counterexamplePhi (x 0)
  let gradH : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun x ↦ (counterexamplePhiDeriv (x 0)) • e₀
  have hgradH : ∀ x, HasGradientAt h (gradH x) x := by
    intro x
    rw [hasGradientAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε hε
    refine Metric.eventually_nhds_iff.mpr ⟨(2 / 5 : ℝ) * ε, by positivity, fun y hy ↦ ?_⟩
    rw [dist_eq_norm] at hy
    have hnorm_sq : ‖y - x‖ ^ 2 = (y 0 - x 0) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
    have hinner : ⟪gradH x, y - x⟫_ℝ = counterexamplePhiDeriv (x 0) * (y 0 - x 0) := by
      dsimp [gradH]
      rw [real_inner_smul_left, EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, e₀]
    have ht := counterexamplePhi_taylor_bounds (x 0) (y 0)
    have hrem_nonneg : 0 ≤ h y - h x - ⟪gradH x, y - x⟫_ℝ := by
      dsimp [h]; rw [hinner]; exact ht.1
    rw [Real.norm_eq_abs, abs_of_nonneg hrem_nonneg]
    calc h y - h x - ⟪gradH x, y - x⟫_ℝ
        ≤ (5 / 2) * (y 0 - x 0) ^ 2 := by dsimp [h]; rw [hinner]; exact ht.2
      _ = ((5 / 2) * ‖y - x‖) * ‖y - x‖ := by rw [← hnorm_sq]; ring
      _ ≤ ε * ‖y - x‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  have hgradH_eq : ∀ x, gradH x = gradient h x := fun x ↦ (hgradH x).gradient.symm
  have hgrad_fun : gradient h = gradH := funext fun x ↦ (hgradH_eq x).symm
  have hgrad_f : ∀ y, gradient f y = c := fun y ↦ by
    have hgf : HasGradientAt f c y := by
      rw [hasGradientAt_iff_hasFDerivAt]
      exact (toDual ℝ (EuclideanSpace ℝ (Fin 1)) c).hasFDerivAt
    exact hgf.gradient
  refine ⟨c, x₀, f, h, gradH, 1, 1, 1, zero_lt_one, zero_lt_one, zero_lt_one, by norm_num,
    fun _ ↦ rfl, ?_, ?_, hgradH, hgradH_eq, ?_, ?_, ?_⟩
  · dsimp [c]; rw [norm_neg, he₀_norm]
  · refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    dsimp [h]
    exact convexOn_counterexamplePhi.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
  · intro x y
    have hnorm : ‖x - y‖ = |x 0 - y 0| := by
      rw [EuclideanSpace.norm_eq]
      simp [Real.sqrt_sq_eq_abs]
    dsimp [h]; rw [one_mul, hnorm]
    simpa [one_mul] using lipschitz_counterexamplePhi (x 0) (y 0)
  · dsimp [h, x₀]; norm_num [counterexamplePhi]
  · rw [hgrad_fun, hgrad_f]
    have hx₀_val : h x₀ = -1 / 20 := by dsimp [h, x₀]; norm_num [counterexamplePhi]
    have hstep1 : algIter c h gradH x₀ 1 1 = e₀ := by
      rw [algIter_succ, algIter_zero, algStep_of_le (by linarith)]
      dsimp [x₀, c]; simp
    have hx₁_val : h e₀ = 1 / 20 := by dsimp [h]; norm_num [counterexamplePhi, he₀_zero]
    have hx₁_pos : 0 < h e₀ := by linarith
    have hgrad_e₀ : gradH e₀ = e₀ := by
      dsimp [gradH]; norm_num [counterexamplePhiDeriv, he₀_zero]
    have hw_e₀ : interpWeight h x₀ e₀ = 1 / 2 := by
      rw [interpWeight_def, hx₀_val, hx₁_val]; norm_num
    have hp_e₀ : interpProj h x₀ e₀ = (1 / 2 : ℝ) • e₀ := by
      rw [interpProj_of_gt hx₁_pos, hw_e₀]
      dsimp [x₀]; rw [smul_zero, add_zero]
    have hs_e₀ : algStepSize h x₀ 1 e₀ = 2 := by
      rw [algStepSize_of_gt hx₁_pos, hx₀_val, hx₁_val]; norm_num
    have hmix_e₀ : compGradMixingForm h x₀ c (gradH e₀) e₀ = (9 / 2 : ℝ) • e₀ := by
      rw [compGradMixingForm_def, hp_e₀, hx₀_val, hgrad_e₀]
      dsimp [x₀, c]
      have hinner : ⟪-e₀, (1 / 2 : ℝ) • e₀ - 0⟫_ℝ = -1 / 2 := by
        rw [sub_zero, inner_neg_left, real_inner_smul_right, he₀_inner]; norm_num
      rw [hinner]
      have hcoeff : (-1 / 2 : ℝ) / (-1 / 20 : ℝ) = 10 := by norm_num
      rw [hcoeff, show interpWeight h 0 e₀ = 1 / 2 from hw_e₀]
      module
    have hstep2 : algIter c h gradH x₀ 1 2 = (-8 : ℝ) • e₀ := by
      rw [algIter_succ, hstep1, algStep_of_gt hx₁_pos, hs_e₀, hmix_e₀]
      module
    have hx₂_val : h ((-8 : ℝ) • e₀) ≤ 0 := by
      dsimp [h]; rw [he₀_zero]; norm_num [counterexamplePhi]
    rw [hstep2, interpProj_of_le hx₂_val]
    dsimp [x₀, c]
    rw [sub_zero, inner_neg_left, real_inner_smul_right, he₀_inner]
    norm_num


end Papers.arxiv_2011_07016
