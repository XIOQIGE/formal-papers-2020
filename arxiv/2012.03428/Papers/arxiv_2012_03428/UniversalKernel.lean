module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanqiang Zhou, Dewei Li, Yugeng Xi, Yunwen
   Xu, "Data-driven approximation for feasible regions in nonlinear model predictive control",
   arXiv:2012.03428, https://arxiv.org/abs/2012.03428. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import TauCeti.Analysis.PositiveDefinite.Kernel.Kolmogorov
public import TauCeti.Analysis.PositiveDefinite.Kernel.Universal
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Topology.UrysohnsLemma
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Universal Kernels, Compact-Subset Separation, and the Gaussian RBF Kernel

This module formalizes the reproducing-kernel Hilbert space (RKHS) and universal-kernel theory
used for kernel-based support vector machine (SVM) learning of feasible-region boundaries in
Yuanqiang Zhou, Dewei Li, Yugeng Xi, and Yunwen Xu, *"Data-driven approximation for feasible
regions in nonlinear model predictive control"*, `arXiv:2012.03428` (2020-12-06).

Built on `TauCeti.IsUniversalKernel` and the canonical Kolmogorov feature-space decomposition
(`Matrix.PosSemidef.KolmogorovSpace`, `Matrix.PosSemidef.kolmogorovFeature`), this module proves:

1. **Uniform approximation and separation of disjoint compact subsets**:
   the continuous-section span `kernelSectionSpan` of a universal kernel on a compact space
   approximates every continuous real-valued function uniformly (`exists_uniform_approx`), and on
   any compact Hausdorff space every universal kernel separates all pairs of disjoint compact
   subsets (`SeparatesCompactSubsets`, `separatesCompactSubsets_of_isUniversalKernel`), yielding
   bounded strict margin separators both in `kernelSectionSpan` (`exists_strict_separator`) and as
   linear forms `x ↦ ⟪ρ, Γ(x)⟫_ℝ` in the Kolmogorov RKHS (`exists_kolmogorov_margin_separator`).
2. **Gaussian radial basis function (RBF) kernel on `EuclideanSpace ℝ (Fin n)`**:
   the Gaussian RBF kernel `K(x, y) = exp(-‖x - y‖² / (2 σ²))` (`gaussianRBFKernel`) is jointly
   continuous (`continuous_uncurry_gaussianRBFKernel`), Mercer positive semidefinite
   (`posSemidef_gaussianRBFKernel`), induces a `(1 / σ)`-Lipschitz Kolmogorov feature map for
   `σ > 0` (`lipschitz_kolmogorovFeature_gaussianRBFKernel`), and restricts to a universal kernel on
   every compact subset `X ⊆ EuclideanSpace ℝ (Fin n)` with nonempty interior
   (`isUniversalKernel_gaussianRBFKernel_subtype`).

## Main declarations

* `Papers.arxiv_2012_03428.kernelSectionSpan`,
  `Papers.arxiv_2012_03428.kernelSectionSpan_def`,
  `Papers.arxiv_2012_03428.section_mem_kernelSectionSpan`,
  `Papers.arxiv_2012_03428.isUniversalKernel_iff_dense_kernelSectionSpan`:
  continuous-section subspace in `C(α, ℝ)` bridging to `TauCeti.IsUniversalKernel`.
* `Papers.arxiv_2012_03428.exists_uniform_approx`: uniform `ε`-approximation of every continuous
  function `φ : C(α, ℝ)` by `kernelSectionSpan` on a compact space.
* `Papers.arxiv_2012_03428.SeparatesCompactSubsets`,
  `Papers.arxiv_2012_03428.separatesCompactSubsets_def`,
  `Papers.arxiv_2012_03428.separatesCompactSubsets_iff`: `±1` uniform separation of disjoint
  compact subsets by kernel sections (Steinwart 2001, Definition 3).
* `Papers.arxiv_2012_03428.separatesCompactSubsets_of_isUniversalKernel`,
  `Papers.arxiv_2012_03428.exists_strict_separator`: every universal kernel on a compact
  Hausdorff space separates all disjoint compact subsets and admits a bounded unit-margin separator.
* `Papers.arxiv_2012_03428.exists_kolmogorov_inner_eq_of_mem_kernelSectionSpan`,
  `Papers.arxiv_2012_03428.exists_kolmogorov_margin_separator`: realization of kernel-section
  separators as inner products `x ↦ ⟪ρ, Γ(x)⟫_ℝ` in `Matrix.PosSemidef.KolmogorovSpace`.
* `Papers.arxiv_2012_03428.gaussianRBFKernel`,
  `Papers.arxiv_2012_03428.gaussianRBFKernel_def`,
  `Papers.arxiv_2012_03428.gaussianRBFKernel_self`,
  `Papers.arxiv_2012_03428.gaussianRBFKernel_comm`,
  `Papers.arxiv_2012_03428.gaussianRBFKernel_pos`,
  `Papers.arxiv_2012_03428.gaussianRBFKernel_le_one`,
  `Papers.arxiv_2012_03428.continuous_uncurry_gaussianRBFKernel`: the Gaussian RBF kernel on
  `EuclideanSpace ℝ (Fin n)` and its basic analytic properties.
* `Papers.arxiv_2012_03428.posSemidef_gaussianRBFKernel`: positive semidefiniteness of
  `gaussianRBFKernel σ`.
* `Papers.arxiv_2012_03428.lipschitz_kolmogorovFeature_gaussianRBFKernel`: `(1 / σ)`-Lipschitz
  bound for the canonical Kolmogorov feature map of `gaussianRBFKernel σ` when `0 < σ`.
* `Papers.arxiv_2012_03428.isUniversalKernel_gaussianRBFKernel_subtype`: universality of
  `gaussianRBFKernel σ` restricted to any compact `X ⊆ EuclideanSpace ℝ (Fin n)` with nonempty
  interior for `0 < σ`.
* `Papers.arxiv_2012_03428.not_posSemidef_norm_sub_sq_div`: counterexample showing the
  unexponentiated squared distance quotient `‖x - y‖² / (2 σ²)` is not positive semidefinite on
  any domain with two distinct points when `σ ≠ 0`.

## Source correspondence

* Section 3.1 (`root.tex`, lines 382–386): Gaussian RBF kernel
  `gaussianRBFKernel`, `posSemidef_gaussianRBFKernel`,
  `lipschitz_kolmogorovFeature_gaussianRBFKernel`, and
  `isUniversalKernel_gaussianRBFKernel_subtype`.
* Section 3.3, Definition 5 (`\label{universal:kernel}`, lines 433–436 and 440–441):
  `TauCeti.IsUniversalKernel`, `kernelSectionSpan`, and `exists_uniform_approx`.
* Section 3.3, Proposition 1 (`\label{universal:kernel:property}`, lines 437–439) and Eq. (23)
  (`\label{kernel:function}`, lines 445–450): `SeparatesCompactSubsets`,
  `separatesCompactSubsets_of_isUniversalKernel`, `exists_strict_separator`, and
  `exists_kolmogorov_margin_separator`.

## Formalization notes

* In Section 3.1 (`root.tex`, line 384, unnumbered display), the Gaussian kernel citing Steinwart
  (2001) is printed as `Γ(x_k) Γ(x) = ‖x_k - x‖² / (2 σ²)`, omitting `exp(- · )`. Whenever the
  domain contains two distinct points and `σ ≠ 0`, `(x, y) ↦ ‖x - y‖² / (2 σ²)` vanishes on the
  diagonal while taking strictly positive off-diagonal values, so it is not positive semidefinite
  (`not_posSemidef_norm_sub_sq_div`) and cannot be realized as an inner product
  `⟪Γ(x_k), Γ(x)⟫_ℝ`. We formalize the intended Gaussian RBF kernel
  `exp(-‖x - y‖² / (2 σ²))` (`gaussianRBFKernel`).
-/

@[expose] public section

namespace Papers.arxiv_2012_03428

open TauCeti
open scoped InnerProductSpace Topology

/-! ### 1. Universal kernels, uniform approximation, and compact-subset separation -/

section UniversalSeparation

/-- The `ℝ`-submodule of `C(α, ℝ)` spanned by the continuous kernel sections `y ↦ k z y`. -/
def kernelSectionSpan {α : Type*} [TopologicalSpace α] (k : α → α → ℝ) : Submodule ℝ C(α, ℝ) :=
  Submodule.span ℝ {f : C(α, ℝ) | ∃ z, ⇑f = k z}

/-- Unfolding identity for `kernelSectionSpan`. -/
theorem kernelSectionSpan_def {α : Type*} [TopologicalSpace α] (k : α → α → ℝ) :
    kernelSectionSpan k = Submodule.span ℝ {f : C(α, ℝ) | ∃ z, ⇑f = k z} :=
  rfl

/-- Every continuous kernel section `k z` belongs to `kernelSectionSpan k`. -/
theorem section_mem_kernelSectionSpan {α : Type*} [TopologicalSpace α] {k : α → α → ℝ}
    (z : α) (hz : Continuous (k z)) : (⟨k z, hz⟩ : C(α, ℝ)) ∈ kernelSectionSpan k :=
  Submodule.subset_span ⟨z, rfl⟩

/-- A real-valued kernel `k` is universal if and only if `kernelSectionSpan k` is dense in
`C(α, ℝ)`. -/
theorem isUniversalKernel_iff_dense_kernelSectionSpan {α : Type*} [TopologicalSpace α]
    {k : α → α → ℝ} : IsUniversalKernel k ↔ Dense (kernelSectionSpan k : Set C(α, ℝ)) := by
  rw [isUniversalKernel_def, kernelSectionSpan_def]

/-- On a compact topological space, every continuous real-valued function can be uniformly
approximated within any `ε > 0` by a finite linear combination of continuous sections of a
universal kernel. -/
theorem exists_uniform_approx {α : Type*} [TopologicalSpace α] [CompactSpace α]
    {k : α → α → ℝ} (hk : IsUniversalKernel k) (φ : C(α, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ h ∈ kernelSectionSpan k, ∀ x : α, |φ x - h x| < ε := by
  have hdense : Dense (kernelSectionSpan k : Set C(α, ℝ)) :=
    isUniversalKernel_iff_dense_kernelSectionSpan.mp hk
  obtain ⟨h, hball, hh⟩ := Metric.dense_iff.mp hdense φ ε hε
  refine ⟨h, hh, fun x ↦ ?_⟩
  have hdist : dist φ h < ε := dist_comm h φ ▸ Metric.mem_ball.mp hball
  have hpt := (ContinuousMap.dist_lt_iff hε).mp hdist x
  simpa only [Real.dist_eq] using hpt

/-- A kernel `k : α → α → ℝ` separates all compact subsets of `α` when for every pair of disjoint
compact sets `A, B ⊆ α` and every tolerance `ε > 0`, some element of `kernelSectionSpan k` is
uniformly within `ε` of `1` on `A` and within `ε` of `-1` on `B`. -/
def SeparatesCompactSubsets {α : Type*} [TopologicalSpace α] (k : α → α → ℝ) : Prop :=
  ∀ ⦃A B : Set α⦄, IsCompact A → IsCompact B → Disjoint A B →
    ∀ ⦃ε : ℝ⦄, 0 < ε →
      ∃ h ∈ kernelSectionSpan k, (∀ x ∈ A, |h x - 1| < ε) ∧ (∀ x ∈ B, |h x - (-1)| < ε)

/-- Unfolding identity for `SeparatesCompactSubsets`. -/
theorem separatesCompactSubsets_def {α : Type*} [TopologicalSpace α] (k : α → α → ℝ) :
    SeparatesCompactSubsets k =
      ∀ ⦃A B : Set α⦄, IsCompact A → IsCompact B → Disjoint A B →
        ∀ ⦃ε : ℝ⦄, 0 < ε →
          ∃ h ∈ kernelSectionSpan k, (∀ x ∈ A, |h x - 1| < ε) ∧ (∀ x ∈ B, |h x - (-1)| < ε) :=
  rfl

@[simp, grind =]
theorem separatesCompactSubsets_iff {α : Type*} [TopologicalSpace α] {k : α → α → ℝ} :
    SeparatesCompactSubsets k ↔
      ∀ ⦃A B : Set α⦄, IsCompact A → IsCompact B → Disjoint A B →
        ∀ ⦃ε : ℝ⦄, 0 < ε →
          ∃ h ∈ kernelSectionSpan k, (∀ x ∈ A, |h x - 1| < ε) ∧ (∀ x ∈ B, |h x - (-1)| < ε) :=
  Iff.rfl

/-- Every universal kernel on a compact Hausdorff space separates all disjoint compact subsets. -/
theorem separatesCompactSubsets_of_isUniversalKernel {α : Type*} [TopologicalSpace α]
    [CompactSpace α] [T2Space α] {k : α → α → ℝ} (hk : IsUniversalKernel k) :
    SeparatesCompactSubsets k := by
  intro A B hA hB hAB ε hε
  obtain ⟨f, hfB, hfA, -⟩ :=
    exists_continuous_zero_one_of_isClosed hB.isClosed hA.isClosed hAB.symm
  let φ : C(α, ℝ) := (2 : ℝ) • f - 1
  obtain ⟨h, hh, happrox⟩ := exists_uniform_approx hk φ hε
  refine ⟨h, hh, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hφA : φ x = 1 := by
      simp only [φ, ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_eq_mul,
        ContinuousMap.one_apply, hfA hx, Pi.one_apply]
      norm_num
    have hx' := happrox x
    rw [hφA, abs_sub_comm] at hx'
    exact hx'
  · have hφB : φ x = -1 := by
      simp only [φ, ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_eq_mul,
        ContinuousMap.one_apply, hfB hx, Pi.zero_apply]
      norm_num
    have hx' := happrox x
    rw [hφB, abs_sub_comm] at hx'
    exact hx'

/-- On a compact Hausdorff space, for any disjoint compact subsets `A` and `B`, a universal kernel
induces a function `h ∈ kernelSectionSpan k` satisfying `1 ≤ h x` on `A`, `h x ≤ -1` on `B`, and
`|h x| ≤ 2` everywhere. -/
theorem exists_strict_separator {α : Type*} [TopologicalSpace α]
    [CompactSpace α] [T2Space α] {k : α → α → ℝ} (hk : IsUniversalKernel k)
    {A B : Set α} (hA : IsCompact A) (hB : IsCompact B) (hAB : Disjoint A B) :
    ∃ h ∈ kernelSectionSpan k,
      (∀ x ∈ A, 1 ≤ h x) ∧ (∀ x ∈ B, h x ≤ -1) ∧ ∀ x : α, |h x| ≤ 2 := by
  obtain ⟨f, hfB, hfA, hfIcc⟩ :=
    exists_continuous_zero_one_of_isClosed hB.isClosed hA.isClosed hAB.symm
  let g : C(α, ℝ) := (3 : ℝ) • f - (3 / 2 : ℝ) • (1 : C(α, ℝ))
  obtain ⟨h, hh, happrox⟩ := exists_uniform_approx hk g (by norm_num : (0 : ℝ) < 1 / 2)
  refine ⟨h, hh, fun x hx ↦ ?_, fun x hx ↦ ?_, fun x ↦ ?_⟩
  · have hgA : g x = 3 / 2 := by
      simp only [g, ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_eq_mul,
        ContinuousMap.one_apply, hfA hx, Pi.one_apply]
      norm_num
    have hx' := abs_lt.mp (happrox x)
    linarith
  · have hgB : g x = -(3 / 2) := by
      simp only [g, ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_eq_mul,
        ContinuousMap.one_apply, hfB hx, Pi.zero_apply]
      norm_num
    have hx' := abs_lt.mp (happrox x)
    linarith
  · obtain ⟨hf0, hf1⟩ := hfIcc x
    have hg_eval : g x = 3 * f x - 3 / 2 := by
      simp only [g, ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_eq_mul,
        ContinuousMap.one_apply]
      ring
    have hx' := abs_lt.mp (happrox x)
    rw [abs_le]
    constructor <;> linarith

/-- Every function in `kernelSectionSpan K` of a positive-semidefinite real kernel `K` is
represented pointwise as `x ↦ ⟪ρ, kolmogorovFeature hK x⟫_ℝ` for some vector `ρ` in the canonical
Kolmogorov Hilbert space. -/
theorem exists_kolmogorov_inner_eq_of_mem_kernelSectionSpan {X : Type*} [TopologicalSpace X]
    {K : X → X → ℝ} (hK : Matrix.PosSemidef K) {h : C(X, ℝ)} (hh : h ∈ kernelSectionSpan K) :
    ∃ ρ : Matrix.PosSemidef.KolmogorovSpace hK,
      ∀ x : X, ⟪ρ, Matrix.PosSemidef.kolmogorovFeature hK x⟫_ℝ = h x := by
  rw [kernelSectionSpan_def] at hh
  induction hh using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨z, hz⟩ := hf
    refine ⟨Matrix.PosSemidef.kolmogorovFeature hK z, fun x ↦ ?_⟩
    rw [Matrix.PosSemidef.inner_kolmogorovFeature, ← congrFun hz x]
  | zero =>
    exact ⟨0, fun x ↦ by simp⟩
  | add f₁ f₂ _ _ ih₁ ih₂ =>
    obtain ⟨ρ₁, hρ₁⟩ := ih₁
    obtain ⟨ρ₂, hρ₂⟩ := ih₂
    refine ⟨ρ₁ + ρ₂, fun x ↦ ?_⟩
    rw [inner_add_left, hρ₁ x, hρ₂ x, ContinuousMap.add_apply]
  | smul c f _ ih =>
    obtain ⟨ρ, hρ⟩ := ih
    refine ⟨c • ρ, fun x ↦ ?_⟩
    rw [real_inner_smul_left, hρ x, ContinuousMap.smul_apply, smul_eq_mul]

/-- For a positive-semidefinite universal kernel `K` on a compact Hausdorff space `X` and any
disjoint compact subsets `A, B ⊆ X`, there exists an RKHS weight vector `ρ` in the canonical
Kolmogorov space of `K` achieving unit margin separation (`1 ≤ ⟪ρ, Γ(x)⟫_ℝ` on `A`,
`⟪ρ, Γ(x)⟫_ℝ ≤ -1` on `B`) with uniform bound `|⟪ρ, Γ(x)⟫_ℝ| ≤ 2` on `X`. -/
theorem exists_kolmogorov_margin_separator {X : Type*}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] {K : X → X → ℝ}
    (hK : Matrix.PosSemidef K) (hKu : IsUniversalKernel K)
    {A B : Set X} (hA : IsCompact A) (hB : IsCompact B) (hAB : Disjoint A B) :
    ∃ ρ : Matrix.PosSemidef.KolmogorovSpace hK,
      (∀ x ∈ A, 1 ≤ ⟪ρ, Matrix.PosSemidef.kolmogorovFeature hK x⟫_ℝ) ∧
      (∀ x ∈ B, ⟪ρ, Matrix.PosSemidef.kolmogorovFeature hK x⟫_ℝ ≤ -1) ∧
      ∀ x : X, |⟪ρ, Matrix.PosSemidef.kolmogorovFeature hK x⟫_ℝ| ≤ 2 := by
  obtain ⟨h, hh, hA', hB', hbound⟩ := exists_strict_separator hKu hA hB hAB
  obtain ⟨ρ, hρ⟩ := exists_kolmogorov_inner_eq_of_mem_kernelSectionSpan hK hh
  refine ⟨ρ, fun x hx ↦ ?_, fun x hx ↦ ?_, fun x ↦ ?_⟩
  · rw [hρ x]; exact hA' x hx
  · rw [hρ x]; exact hB' x hx
  · rw [hρ x]; exact hbound x

end UniversalSeparation

/-! ### 2. Gaussian RBF kernel on Euclidean space -/

section GaussianRBF

/-- The Gaussian radial basis function (RBF) kernel on `EuclideanSpace ℝ (Fin n)` with bandwidth
parameter `σ`: `K(x, y) = exp(-‖x - y‖² / (2 σ²))`. -/
noncomputable def gaussianRBFKernel {n : ℕ} (σ : ℝ) (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.exp (-‖x - y‖ ^ 2 / (2 * σ ^ 2))

/-- Unfolding identity for `gaussianRBFKernel`. -/
theorem gaussianRBFKernel_def {n : ℕ} (σ : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    gaussianRBFKernel σ x y = Real.exp (-‖x - y‖ ^ 2 / (2 * σ ^ 2)) :=
  rfl

@[simp, grind =]
theorem gaussianRBFKernel_self {n : ℕ} (σ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    gaussianRBFKernel σ x x = 1 := by
  simp [gaussianRBFKernel]

/-- Symmetry of the Gaussian RBF kernel. -/
theorem gaussianRBFKernel_comm {n : ℕ} (σ : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    gaussianRBFKernel σ x y = gaussianRBFKernel σ y x := by
  rw [gaussianRBFKernel_def, gaussianRBFKernel_def, norm_sub_rev]

/-- Strict positivity of the Gaussian RBF kernel. -/
theorem gaussianRBFKernel_pos {n : ℕ} (σ : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    0 < gaussianRBFKernel σ x y :=
  Real.exp_pos _

/-- The Gaussian RBF kernel is bounded above by `1`. -/
theorem gaussianRBFKernel_le_one {n : ℕ} (σ : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    gaussianRBFKernel σ x y ≤ 1 := by
  rw [gaussianRBFKernel_def, Real.exp_le_one_iff, neg_div]
  exact neg_nonpos.mpr (div_nonneg (sq_nonneg _) (by positivity))

/-- Joint continuity of the Gaussian RBF kernel on `EuclideanSpace ℝ (Fin n)`. -/
theorem continuous_uncurry_gaussianRBFKernel {n : ℕ} (σ : ℝ) :
    Continuous (Function.uncurry (gaussianRBFKernel (n := n) σ)) := by
  have heq : Function.uncurry (gaussianRBFKernel (n := n) σ) =
      fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        Real.exp (-‖p.1 - p.2‖ ^ 2 / (2 * σ ^ 2)) := rfl
  rw [heq]
  exact Real.continuous_exp.comp
    (((continuous_fst.sub continuous_snd).norm.pow 2).neg.div_const (2 * σ ^ 2))

/-- Pointwise exponential of a real positive-semidefinite kernel is positive semidefinite. -/
private theorem posSemidef_exp_of_posSemidef {α : Type*} {K : α → α → ℝ}
    (hK : Matrix.PosSemidef K) : Matrix.PosSemidef (fun x y ↦ Real.exp (K x y)) := by
  let T : ℕ → Matrix α α ℝ := fun m ↦ (m.factorial : ℝ)⁻¹ • (fun a b : α ↦ K a b ^ m)
  have hterm (m : ℕ) : (T m).PosSemidef :=
    (hK.hadamard_pow m).smul (by positivity)
  let E : Matrix α α ℝ := fun x y ↦ Real.exp (K x y)
  have hsum : HasSum T E :=
    Pi.hasSum.mpr fun x ↦ Pi.hasSum.mpr fun y ↦ by
      change HasSum (fun m : ℕ ↦ (m.factorial : ℝ)⁻¹ * K x y ^ m) (Real.exp (K x y))
      rw [Real.exp_eq_exp_ℝ]
      simpa only [div_eq_inv_mul] using NormedSpace.expSeries_div_hasSum_exp (K x y)
  exact _root_.PosSemidef.of_hasSum hsum hterm

/-- Scaled Euclidean inner-product kernel `(x, y) ↦ ⟪x, y⟫_ℝ / σ²` is positive semidefinite. -/
private theorem posSemidef_inner_div_sq {n : ℕ} (σ : ℝ) :
    Matrix.PosSemidef (fun x y : EuclideanSpace ℝ (Fin n) ↦ ⟪x, y⟫_ℝ / σ ^ 2) := by
  let F : Fin n → Matrix (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) ℝ :=
    fun i x y ↦ (x i / σ) * (y i / σ)
  have hcoord (i : Fin n) : (F i).PosSemidef := by
    simpa only [F, star_trivial] using
      posSemidef_rankOne (fun x : EuclideanSpace ℝ (Fin n) ↦ x i / σ)
  have hsum : (∑ i : Fin n, F i).PosSemidef :=
    Finset.sum_induction F Matrix.PosSemidef (fun _ _ hA hB ↦ hA.add hB)
      Matrix.PosSemidef.zero (fun i _ ↦ hcoord i)
  have heq : (fun x y : EuclideanSpace ℝ (Fin n) ↦ ⟪x, y⟫_ℝ / σ ^ 2 :
      Matrix (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) ℝ) = ∑ i : Fin n, F i := by
    ext x y
    rw [Matrix.sum_apply x y Finset.univ F]
    simp only [F, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [heq]
  exact hsum

/-- The Gaussian RBF kernel on `EuclideanSpace ℝ (Fin n)` is Mercer positive semidefinite for
every bandwidth parameter `σ : ℝ`. -/
theorem posSemidef_gaussianRBFKernel {n : ℕ} (σ : ℝ) :
    Matrix.PosSemidef (gaussianRBFKernel (n := n) σ) := by
  by_cases hσ : σ = 0
  · subst hσ
    have heq : gaussianRBFKernel (n := n) 0 = fun _ _ ↦ (1 : ℝ) := by
      ext x y
      simp [gaussianRBFKernel]
    rw [heq]
    exact posSemidef_const_one
  · let g : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ Real.exp (-‖x‖ ^ 2 / (2 * σ ^ 2))
    let G : Matrix (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) ℝ := fun x y ↦ g x * g y
    let E : Matrix (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) ℝ :=
      fun x y ↦ Real.exp (⟪x, y⟫_ℝ / σ ^ 2)
    have hg : G.PosSemidef := by
      simpa only [G, star_trivial] using posSemidef_rankOne g
    have hexp : E.PosSemidef := posSemidef_exp_of_posSemidef (posSemidef_inner_div_sq σ)
    have heq : (gaussianRBFKernel (n := n) σ :
        Matrix (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) ℝ) = G.hadamard E := by
      ext x y
      rw [Matrix.hadamard_apply]
      simp only [gaussianRBFKernel_def, G, E, g]
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      have hnorm := norm_sub_sq_real x y
      have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
      field_simp [hσ2]
      linarith
    rw [heq]
    exact hg.hadamard hexp

/-- For `0 < σ`, the canonical Kolmogorov feature map of `gaussianRBFKernel σ` is
`(1 / σ)`-Lipschitz on `EuclideanSpace ℝ (Fin n)`. -/
theorem lipschitz_kolmogorovFeature_gaussianRBFKernel {n : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    ‖Matrix.PosSemidef.kolmogorovFeature (posSemidef_gaussianRBFKernel σ) x -
      Matrix.PosSemidef.kolmogorovFeature (posSemidef_gaussianRBFKernel σ) y‖ ≤
      (1 / σ) * ‖x - y‖ := by
  set hK := posSemidef_gaussianRBFKernel (n := n) σ
  have hsq : ‖Matrix.PosSemidef.kolmogorovFeature hK x -
      Matrix.PosSemidef.kolmogorovFeature hK y‖ ^ 2 ≤ ((1 / σ) * ‖x - y‖) ^ 2 := by
    rw [Matrix.PosSemidef.norm_kolmogorovFeature_sub_sq hK x y]
    simp only [RCLike.re_to_real, gaussianRBFKernel_self]
    rw [gaussianRBFKernel_def]
    have hexp := Real.add_one_le_exp (-‖x - y‖ ^ 2 / (2 * σ ^ 2))
    have hbound : 1 - 2 * Real.exp (-‖x - y‖ ^ 2 / (2 * σ ^ 2)) + 1 ≤
        2 * (‖x - y‖ ^ 2 / (2 * σ ^ 2)) := by
      have hexp' : 1 - Real.exp (-‖x - y‖ ^ 2 / (2 * σ ^ 2)) ≤ ‖x - y‖ ^ 2 / (2 * σ ^ 2) := by
        linarith [neg_div (2 * σ ^ 2) (‖x - y‖ ^ 2)]
      linarith
    refine hbound.trans_eq ?_
    have hσ0 : σ ≠ 0 := hσ.ne'
    field_simp [hσ0]
  have hnonneg : 0 ≤ (1 / σ) * ‖x - y‖ := by positivity
  exact abs_le_of_sq_le_sq' hsq hnonneg |>.2

/-! #### Universality of the Gaussian RBF kernel on compact sets with nonempty interior -/

/-- Coordinate-shift continuous map `x ↦ x_i - (x₀)_i` on `X ⊆ EuclideanSpace ℝ (Fin n)`. -/
private noncomputable def coordShift {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (x₀ : EuclideanSpace ℝ (Fin n)) (i : Fin n) : C(↥X, ℝ) :=
  ⟨fun x ↦ x.1 i - x₀ i,
    ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).comp continuous_subtype_val).sub
      continuous_const⟩

/-- Exponentially tilted continuous function `x ↦ Ψ(x) exp(⟪v, x - x₀⟫_ℝ / σ²)` on `↥X`. -/
private noncomputable def expTilt {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (σ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (Ψ : C(↥X, ℝ))
    (v : EuclideanSpace ℝ (Fin n)) : C(↥X, ℝ) :=
  ⟨fun x ↦ Ψ x * Real.exp (⟪v, x.1 - x₀⟫_ℝ / σ ^ 2),
    Ψ.continuous.mul <| Real.continuous_exp.comp <|
      (continuous_const.inner (continuous_subtype_val.sub continuous_const)).div_const (σ ^ 2)⟩

/-- Difference-quotient step: if `expTilt σ x₀ Ψ v` belongs to a closed submodule `M ≤ C(↥X, ℝ)`
for all `‖v‖ < r`, then the same holds after multiplying `Ψ` by any coordinate shift
`coordShift x₀ i`. -/
private theorem expTilt_coordShift_mul_mem {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    [CompactSpace ↥X] {σ r : ℝ} (hσ : 0 < σ) {x₀ : EuclideanSpace ℝ (Fin n)}
    {M : Submodule ℝ C(↥X, ℝ)} (hM : IsClosed (M : Set C(↥X, ℝ)))
    {Ψ : C(↥X, ℝ)} (hΨ : ∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ < r → expTilt σ x₀ Ψ v ∈ M)
    (i : Fin n) {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ < r) :
    expTilt σ x₀ (coordShift x₀ i * Ψ) v ∈ M := by
  let ξ : C(↥X, ℝ) := coordShift x₀ i
  let F : C(↥X, ℝ) := expTilt σ x₀ Ψ v
  have htarget : expTilt σ x₀ (ξ * Ψ) v = ξ * F := by
    ext x
    simp only [expTilt, F, ContinuousMap.coe_mk, ContinuousMap.mul_apply]
    ring
  rw [htarget, ← SetLike.mem_coe, ← hM.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  have hr_pos : 0 < (r - ‖v‖) / σ ^ 2 := div_pos (sub_pos.mpr hv) (sq_pos_of_pos hσ)
  have hξ_pos : 0 < 1 / (‖ξ‖ + 1) := div_pos one_pos (by positivity)
  have hD_pos : 0 < (‖F‖ + 1) * (‖ξ‖ ^ 2 + 1) := by positivity
  have hε_pos : 0 < ε / ((‖F‖ + 1) * (‖ξ‖ ^ 2 + 1)) := div_pos hε hD_pos
  set δ := min ((r - ‖v‖) / σ ^ 2) (min (1 / (‖ξ‖ + 1)) (ε / ((‖F‖ + 1) * (‖ξ‖ ^ 2 + 1))))
  have hδ_pos : 0 < δ := lt_min hr_pos (lt_min hξ_pos hε_pos)
  set h := δ / 2
  have hh_pos : 0 < h := half_pos hδ_pos
  have hh_lt_δ : h < δ := half_lt_self hδ_pos
  have hh_ball : h < (r - ‖v‖) / σ ^ 2 := hh_lt_δ.trans_le (min_le_left _ _)
  have hh_ξ : h ≤ 1 / (‖ξ‖ + 1) :=
    hh_lt_δ.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hh_ε : h < ε / ((‖F‖ + 1) * (‖ξ‖ ^ 2 + 1)) :=
    hh_lt_δ.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  let v' : EuclideanSpace ℝ (Fin n) := v + EuclideanSpace.single i (h * σ ^ 2)
  have hv' : ‖v'‖ < r := by
    have hsingle : ‖EuclideanSpace.single i (h * σ ^ 2)‖ = h * σ ^ 2 := by
      rw [PiLp.norm_single, Real.norm_of_nonneg (by positivity)]
    have htri : ‖v'‖ ≤ ‖v‖ + h * σ ^ 2 := (norm_add_le _ _).trans_eq (by rw [hsingle])
    have hstep : h * σ ^ 2 < r - ‖v‖ := (lt_div_iff₀ (sq_pos_of_pos hσ)).mp hh_ball
    linarith
  let q : C(↥X, ℝ) := h⁻¹ • (expTilt σ x₀ Ψ v' - F)
  have hq_mem : q ∈ M := M.smul_mem h⁻¹ (M.sub_mem (hΨ v' hv') (hΨ v hv))
  refine ⟨q, hq_mem, (ContinuousMap.dist_lt_iff hε).mpr fun x ↦ ?_⟩
  have hF_v' : expTilt σ x₀ Ψ v' x = F x * Real.exp (h * ξ x) := by
    simp only [expTilt, F, ξ, coordShift, v', ContinuousMap.coe_mk]
    rw [inner_add_left, EuclideanSpace.inner_single_left, conj_trivial]
    have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ.ne'
    have hexp_arg : (⟪v, x.1 - x₀⟫_ℝ + h * σ ^ 2 * (x.1 - x₀) i) / σ ^ 2 =
        ⟪v, x.1 - x₀⟫_ℝ / σ ^ 2 + h * (x.1 i - x₀ i) := by
      simp only [PiLp.sub_apply]
      field_simp [hσ2]
    rw [hexp_arg, Real.exp_add, mul_assoc]
  have hdiff : (ξ * F) x - q x = -(F x * ((Real.exp (h * ξ x) - 1 - h * ξ x) / h)) := by
    simp only [q, ContinuousMap.mul_apply, ContinuousMap.smul_apply, ContinuousMap.sub_apply,
      smul_eq_mul, hF_v']
    have hh_ne : h ≠ 0 := hh_pos.ne'
    field_simp [hh_ne]
    ring
  rw [Real.dist_eq, hdiff, abs_neg, abs_mul, abs_div, abs_of_pos hh_pos]
  have hξx : |ξ x| ≤ ‖ξ‖ := by
    simpa only [Real.norm_eq_abs] using ξ.norm_coe_le_norm x
  have hFx : |F x| ≤ ‖F‖ := by
    simpa only [Real.norm_eq_abs] using F.norm_coe_le_norm x
  have hz_le_one : |h * ξ x| ≤ 1 := by
    rw [abs_mul, abs_of_pos hh_pos]
    have h1 : h * (‖ξ‖ + 1) ≤ 1 := (le_div_iff₀ (by positivity)).mp hh_ξ
    nlinarith [norm_nonneg ξ]
  have htaylor : |Real.exp (h * ξ x) - 1 - h * ξ x| ≤ (h * ξ x) ^ 2 :=
    Real.abs_exp_sub_one_sub_id_le hz_le_one
  have hquot : |Real.exp (h * ξ x) - 1 - h * ξ x| / h ≤ h * ‖ξ‖ ^ 2 := by
    have hsq_le : (h * ξ x) ^ 2 ≤ h ^ 2 * ‖ξ‖ ^ 2 := by
      have hsqx : (ξ x) ^ 2 ≤ ‖ξ‖ ^ 2 :=
        sq_le_sq.mpr (by simpa [abs_of_nonneg (norm_nonneg ξ)] using hξx)
      nlinarith [sq_nonneg h]
    calc
      |Real.exp (h * ξ x) - 1 - h * ξ x| / h ≤ (h ^ 2 * ‖ξ‖ ^ 2) / h :=
        div_le_div_of_nonneg_right (htaylor.trans hsq_le) hh_pos.le
      _ = h * ‖ξ‖ ^ 2 := by field_simp [hh_pos.ne']
  have hprod : |F x| * (|Real.exp (h * ξ x) - 1 - h * ξ x| / h) ≤
      h * ((‖F‖ + 1) * (‖ξ‖ ^ 2 + 1)) := by
    calc
      |F x| * (|Real.exp (h * ξ x) - 1 - h * ξ x| / h) ≤ ‖F‖ * (h * ‖ξ‖ ^ 2) :=
        mul_le_mul hFx hquot (by positivity) (norm_nonneg F)
      _ ≤ h * ((‖F‖ + 1) * (‖ξ‖ ^ 2 + 1)) := by nlinarith [norm_nonneg F, sq_nonneg ‖ξ‖]
  exact hprod.trans_lt ((lt_div_iff₀ hD_pos).mp hh_ε)

/-- Auxiliary universality lemma assuming `CompactSpace ↥X` directly as a typeclass. -/
private theorem isUniversalKernel_gaussianRBFKernel_of_compactSpace {n : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {X : Set (EuclideanSpace ℝ (Fin n))} [CompactSpace ↥X] (hXint : (interior X).Nonempty) :
    IsUniversalKernel (fun a b : ↥X ↦ gaussianRBFKernel σ a.1 b.1) := by
  let kX : ↥X → ↥X → ℝ := fun a b ↦ gaussianRBFKernel σ a.1 b.1
  rw [isUniversalKernel_iff_dense_kernelSectionSpan, Submodule.dense_iff_topologicalClosure_eq_top,
    Submodule.eq_top_iff']
  let M : Submodule ℝ C(↥X, ℝ) := (kernelSectionSpan kX).topologicalClosure
  have hM_closed : IsClosed (M : Set C(↥X, ℝ)) :=
    (kernelSectionSpan kX).isClosed_topologicalClosure
  obtain ⟨x₀, hx₀⟩ := hXint
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx₀)
  let w : C(↥X, ℝ) :=
    ⟨fun x ↦ Real.exp (-‖x.1 - x₀‖ ^ 2 / (2 * σ ^ 2)),
      Real.continuous_exp.comp
        (((continuous_subtype_val.sub continuous_const).norm.pow 2).neg.div_const (2 * σ ^ 2))⟩
  let wInv : C(↥X, ℝ) :=
    ⟨fun x ↦ Real.exp (‖x.1 - x₀‖ ^ 2 / (2 * σ ^ 2)),
      Real.continuous_exp.comp
        (((continuous_subtype_val.sub continuous_const).norm.pow 2).div_const (2 * σ ^ 2))⟩
  let S : Set C(↥X, ℝ) := {Ψ | ∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ < r → expTilt σ x₀ Ψ v ∈ M}
  have hw_mem_S : w ∈ S := by
    intro v hv
    have hzX : x₀ + v ∈ X := hball (by simpa [Metric.mem_ball, dist_eq_norm] using hv)
    let z : ↥X := ⟨x₀ + v, hzX⟩
    have hsec_cont : Continuous (kX z) := by
      change Continuous fun x : ↥X ↦ Real.exp (-‖z.1 - x.1‖ ^ 2 / (2 * σ ^ 2))
      exact Real.continuous_exp.comp
        (((continuous_const.sub continuous_subtype_val).norm.pow 2).neg.div_const (2 * σ ^ 2))
    have hsec_mem : (⟨kX z, hsec_cont⟩ : C(↥X, ℝ)) ∈ M :=
      (kernelSectionSpan kX).le_topologicalClosure (section_mem_kernelSectionSpan z hsec_cont)
    have heq : expTilt σ x₀ w v =
        Real.exp (‖v‖ ^ 2 / (2 * σ ^ 2)) • (⟨kX z, hsec_cont⟩ : C(↥X, ℝ)) := by
      ext x
      simp only [expTilt, w, kX, z, gaussianRBFKernel_def, ContinuousMap.coe_mk,
        ContinuousMap.smul_apply, smul_eq_mul]
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      have hsub : x₀ + v - x.1 = v - (x.1 - x₀) := by abel
      rw [hsub]
      have hnorm := norm_sub_sq_real v (x.1 - x₀)
      have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ.ne'
      field_simp [hσ2]
      linarith
    rw [heq]
    exact M.smul_mem _ hsec_mem
  let A₀ : Subalgebra ℝ C(↥X, ℝ) :=
    { carrier := {P | ∀ Ψ ∈ S, P * Ψ ∈ S}
      mul_mem' := fun {P Q} hP hQ Ψ hΨ ↦ by
        rw [mul_assoc]
        exact hP (Q * Ψ) (hQ Ψ hΨ)
      one_mem' := fun Ψ hΨ ↦ by simpa only [one_mul] using hΨ
      add_mem' := fun {P Q} hP hQ Ψ hΨ v hv ↦ by
        have hadd : expTilt σ x₀ ((P + Q) * Ψ) v =
            expTilt σ x₀ (P * Ψ) v + expTilt σ x₀ (Q * Ψ) v := by
          ext x
          simp only [expTilt, ContinuousMap.coe_mk, ContinuousMap.add_apply,
            ContinuousMap.mul_apply]
          ring
        rw [hadd]
        exact M.add_mem (hP Ψ hΨ v hv) (hQ Ψ hΨ v hv)
      zero_mem' := fun Ψ _ v _ ↦ by
        have hzero : expTilt σ x₀ (0 * Ψ) v = 0 := by
          ext x
          simp [expTilt]
        rw [hzero]
        exact M.zero_mem
      algebraMap_mem' := fun c Ψ hΨ v hv ↦ by
        have hsmul : expTilt σ x₀ (algebraMap ℝ C(↥X, ℝ) c * Ψ) v =
            c • expTilt σ x₀ Ψ v := by
          ext x
          simp [expTilt, mul_assoc]
        rw [hsmul]
        exact M.smul_mem c (hΨ v hv) }
  have hcoord_mem : ∀ i : Fin n, coordShift x₀ i ∈ A₀ := fun i Ψ hΨ _ hv ↦
    expTilt_coordShift_mul_mem hσ hM_closed hΨ i hv
  have hsep : A₀.SeparatesPoints := by
    intro x y hxy
    have hval : x.1 ≠ y.1 := Subtype.coe_ne_coe.mpr hxy
    have hex : ∃ i : Fin n, x.1 i ≠ y.1 i := by
      by_contra! hall
      exact hval (PiLp.ext hall)
    obtain ⟨i, hi⟩ := hex
    refine ⟨coordShift x₀ i, ⟨coordShift x₀ i, hcoord_mem i, rfl⟩, ?_⟩
    simp only [coordShift, ContinuousMap.coe_mk, ne_eq, sub_left_inj]
    exact hi
  have hA₀_dense : A₀.topologicalClosure = ⊤ :=
    ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A₀ hsep
  intro g
  rw [show g ∈ M ↔ g ∈ (M : Set C(↥X, ℝ)) from Iff.rfl, ← hM_closed.closure_eq,
    Metric.mem_closure_iff]
  intro ε hε
  have hmem_top : wInv * g ∈ A₀.topologicalClosure := hA₀_dense ▸ Algebra.mem_top
  obtain ⟨P, hP_A₀, hP_dist⟩ := Metric.mem_closure_iff.mp hmem_top ε hε
  have hPw_M : P * w ∈ M := by
    have h0 : expTilt σ x₀ (P * w) 0 = P * w := by
      ext x
      simp [expTilt]
    rw [← h0]
    exact hP_A₀ w hw_mem_S 0 (by simpa only [norm_zero] using hr)
  refine ⟨P * w, hPw_M, (ContinuousMap.dist_lt_iff hε).mpr fun x ↦ ?_⟩
  have hw_pos : 0 ≤ w x := (Real.exp_pos _).le
  have hw_le_one : w x ≤ 1 := by
    simp only [w, ContinuousMap.coe_mk, Real.exp_le_one_iff, neg_div]
    exact neg_nonpos.mpr (div_nonneg (sq_nonneg _) (by positivity))
  have hw_inv : w x * wInv x = 1 := by
    simp only [w, wInv, ContinuousMap.coe_mk, ← Real.exp_add, neg_div]
    simp
  have hpt : |(wInv * g) x - P x| < ε := by
    simpa only [Real.dist_eq] using (ContinuousMap.dist_lt_iff hε).mp hP_dist x
  have hrew : g x - (P * w) x = w x * ((wInv * g) x - P x) := by
    simp only [ContinuousMap.mul_apply]
    calc
      g x - P x * w x = 1 * g x - P x * w x := by ring
      _ = (w x * wInv x) * g x - P x * w x := by rw [hw_inv]
      _ = w x * (wInv x * g x - P x) := by ring
  rw [Real.dist_eq, hrew, abs_mul, abs_of_nonneg hw_pos]
  calc
    w x * |(wInv * g) x - P x| ≤ 1 * |(wInv * g) x - P x| :=
      mul_le_mul_of_nonneg_right hw_le_one (abs_nonneg _)
    _ = |(wInv * g) x - P x| := one_mul _
    _ < ε := hpt

/-- For `0 < σ` and any compact subset `X ⊆ EuclideanSpace ℝ (Fin n)` with nonempty interior, the
restriction of `gaussianRBFKernel σ` to `↥X` is a universal kernel. -/
theorem isUniversalKernel_gaussianRBFKernel_subtype {n : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {X : Set (EuclideanSpace ℝ (Fin n))} (hX : IsCompact X) (hXint : (interior X).Nonempty) :
    IsUniversalKernel (fun a b : ↥X ↦ gaussianRBFKernel σ a.1 b.1) :=
  @isUniversalKernel_gaussianRBFKernel_of_compactSpace n σ hσ X
    (isCompact_iff_compactSpace.mp hX) hXint

/-- Whenever a subset `X ⊆ EuclideanSpace ℝ (Fin n)` contains two distinct points `a ≠ b` and
`σ ≠ 0`, the unexponentiated squared-distance quotient `(x, y) ↦ ‖x - y‖² / (2 σ²)` is not
positive semidefinite (and hence cannot equal `⟪Γ(x), Γ(y)⟫_ℝ` for any feature map `Γ`). -/
theorem not_posSemidef_norm_sub_sq_div {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {σ : ℝ} (hσ : σ ≠ 0) {a b : ↥X} (hab : a ≠ b) :
    ¬ Matrix.PosSemidef (fun x y : ↥X ↦ ‖x.1 - y.1‖ ^ 2 / (2 * σ ^ 2)) := by
  intro hpos
  let v : Fin 2 → ↥X := ![a, b]
  let c : Fin 2 → ℝ := ![1, -1]
  have hquad := (posSemidef_iff_finite_sum.mp hpos).2 v c
  have hsum :
      (∑ i : Fin 2, ∑ j : Fin 2,
          star (c i) * (‖(v i).1 - (v j).1‖ ^ 2 / (2 * σ ^ 2)) * c j) =
        -(‖a.1 - b.1‖ ^ 2 / σ ^ 2) := by
    simp only [Fin.sum_univ_two, v, c, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, star_trivial, sub_self, norm_zero]
    rw [norm_sub_rev b.1 a.1]
    have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
    field_simp [hσ2]
    ring
  rw [hsum] at hquad
  have hab_pos : 0 < ‖a.1 - b.1‖ ^ 2 / σ ^ 2 :=
    div_pos (sq_pos_of_pos (norm_sub_pos_iff.mpr (Subtype.coe_ne_coe.mpr hab)))
      (sq_pos_of_ne_zero hσ)
  linarith

end GaussianRBF

end Papers.arxiv_2012_03428
