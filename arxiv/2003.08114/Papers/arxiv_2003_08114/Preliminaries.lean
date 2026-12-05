module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sokol Bush Kaliaj, "Another proof of the
   analytic Hahn-Banach Theorem", arXiv:2003.08114, https://arxiv.org/abs/2003.08114v1. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Analysis.RCLike.Extend
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.ContinuousMap.Compact

import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.LinearAlgebra.Projection
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Preliminaries on Hyperplanes, Convex Functionals, and Hahn-Banach Theorems

This module formalizes Section 1 ("Introduction and Preliminaries") of Sokol Bush Kaliaj,
*Another proof of the analytic Hahn-Banach Theorem* (`arXiv:2003.08114v1`), in Lean with standard
axioms:

1. **Affine hyperplanes (`IsHyperplane`)**: Maximal proper nonempty affine subspaces (linear
   manifolds) of a module `L` over `Φ`, together with characterizations via coatomicity of the
   direction submodule, level sets `{x | f x = c}` of nonzero linear functionals over fields, the
   normalized representation `{x | f x = 1}` for hyperplanes avoiding `0`, and closed hyperplanes
   as level sets of nonzero continuous linear functionals (`StrongDual Φ L`) on topological vector
   spaces over `ℝ` or `ℂ` (`[RCLike Φ]`).
2. **Convex functionals (`IsConvexFunctional`)**: Real-valued functionals satisfying
   `φ (t • x + (1 - t) • y) ≤ t * φ x + (1 - t) * φ y` for `0 < t < 1`, midpoint and subadditivity
   consequences, equivalence with `ConvexOn ℝ Set.univ φ`, and convexity of `Φ`-seminorms
   (`seminorm_isConvexFunctional`).
3. **Geometric and analytic Hahn-Banach formulations**: Separation of a nonempty affine subspace
   from a disjoint nonempty open convex set by a closed hyperplane
   (`exists_closed_hyperplane_separating_open_convex`), dominated linear extension under a
   `Φ`-seminorm (`exists_extension_dominated_by_seminorm`), and an unconditional concrete
   infinite-dimensional separation witness in `C(Set.Icc (0 : ℝ) 1, ℂ)`.

## Main declarations

- `Papers.arxiv_2003_08114.IsHyperplane`
- `Papers.arxiv_2003_08114.isHyperplane_iff_direction_isCoatom`
- `Papers.arxiv_2003_08114.isHyperplane_iff_exists_linearMap`
- `Papers.arxiv_2003_08114.IsHyperplane.exists_linearMap_eq_one`
- `Papers.arxiv_2003_08114.isClosed_and_isHyperplane_iff_exists_strongDual`
- `Papers.arxiv_2003_08114.IsConvexFunctional`
- `Papers.arxiv_2003_08114.isConvexFunctional_iff_convexOn_univ`
- `Papers.arxiv_2003_08114.IsConvexFunctional.two_mul_le_add_sub`
- `Papers.arxiv_2003_08114.IsConvexFunctional.map_add_le_of_nonneg_homog`
- `Papers.arxiv_2003_08114.seminorm_isConvexFunctional`
- `Papers.arxiv_2003_08114.exists_closed_hyperplane_separating_open_convex`
- `Papers.arxiv_2003_08114.exists_extension_dominated_by_seminorm`
- `Papers.arxiv_2003_08114.not_finiteDimensional_evalZero_direction`
- `Papers.arxiv_2003_08114.exists_closed_hyperplane_separating_evalZero_ball`

## Source correspondence

`main.tex` (`arXiv:2003.08114v1`, Section 1, lines 90–166):
- Hyperplanes and linear manifolds (following H. H. Schaefer, *Topological Vector Spaces*, Ch. I,
  §1.4 and Ch. II, §3): `IsHyperplane`, `isHyperplane_iff_direction_isCoatom`,
  `isHyperplane_iff_exists_linearMap`, `IsHyperplane.exists_linearMap_eq_one`,
  `isClosed_and_isHyperplane_iff_exists_strongDual`.
-  (lines 100–105): `exists_closed_hyperplane_separating_open_convex`.
-  (lines 107–128): `exists_extension_dominated_by_seminorm`.
- Convex functionals and seminorm convexity (lines 149–166): `IsConvexFunctional`,
  `isConvexFunctional_iff_convexOn_univ`, `seminorm_isConvexFunctional`.

## Formalization Notes

None.
-/

public section

open scoped Pointwise

namespace Papers.arxiv_2003_08114

/-! ### 1. Affine Hyperplanes and Linear Functionals -/

/-- An affine subspace `H` of a module `L` over `Φ` is a **hyperplane** if it is nonempty and
maximal among proper affine subspaces (`IsCoatom H`). -/
def IsHyperplane (Φ : Type*) {L : Type*} [Ring Φ] [AddCommGroup L] [Module Φ L]
    (H : AffineSubspace Φ L) : Prop :=
  (H : Set L).Nonempty ∧ IsCoatom H

/-- Definitional unfolding of `IsHyperplane`. -/
theorem isHyperplane_def (Φ : Type*) {L : Type*} [Ring Φ] [AddCommGroup L] [Module Φ L]
    (H : AffineSubspace Φ L) :
    IsHyperplane Φ H = ((H : Set L).Nonempty ∧ IsCoatom H) := by
  rfl

/-- Characterization of `IsHyperplane` as nonemptiness together with `IsCoatom`. -/
@[simp, grind =]
theorem isHyperplane_iff {Φ L : Type*} [Ring Φ] [AddCommGroup L] [Module Φ L]
    {H : AffineSubspace Φ L} :
    IsHyperplane Φ H ↔ (H : Set L).Nonempty ∧ IsCoatom H := by
  rfl

/-- Every hyperplane is nonempty as a subset of `L`. -/
theorem IsHyperplane.nonempty {Φ L : Type*} [Ring Φ] [AddCommGroup L] [Module Φ L]
    {H : AffineSubspace Φ L} (hH : IsHyperplane Φ H) :
    (H : Set L).Nonempty :=
  hH.1

/-- Every hyperplane is a coatom in the lattice of affine subspaces. -/
theorem IsHyperplane.isCoatom {Φ L : Type*} [Ring Φ] [AddCommGroup L] [Module Φ L]
    {H : AffineSubspace Φ L} (hH : IsHyperplane Φ H) :
    IsCoatom H :=
  hH.2

/-- The empty affine subspace `⊥` is not a hyperplane. -/
theorem not_isHyperplane_bot (Φ : Type*) {L : Type*} [Ring Φ] [AddCommGroup L] [Module Φ L] :
    ¬ IsHyperplane Φ (⊥ : AffineSubspace Φ L) := by
  rintro ⟨⟨x, hx⟩, -⟩
  simp at hx

/-- The improper affine subspace `⊤` is not a hyperplane. -/
theorem not_isHyperplane_top (Φ : Type*) {L : Type*} [Ring Φ] [AddCommGroup L] [Module Φ L] :
    ¬ IsHyperplane Φ (⊤ : AffineSubspace Φ L) := by
  rintro ⟨-, hco⟩
  exact hco.1 rfl

/-- A subsingleton module admits no hyperplanes. -/
theorem not_isHyperplane_of_subsingleton (Φ : Type*) {L : Type*} [Ring Φ] [AddCommGroup L]
    [Module Φ L] [Subsingleton L] (H : AffineSubspace Φ L) :
    ¬ IsHyperplane Φ H := by
  rintro ⟨⟨x, hx⟩, hco⟩
  exact hco.1 (eq_top_iff.mpr fun y _ ↦ Subsingleton.elim x y ▸ hx)

/-- An affine subspace is a hyperplane if and only if it is nonempty and its direction submodule is
a coatom in `Submodule Φ L`. -/
theorem isHyperplane_iff_direction_isCoatom {Φ L : Type*} [Ring Φ] [AddCommGroup L] [Module Φ L]
    {H : AffineSubspace Φ L} :
    IsHyperplane Φ H ↔ (H : Set L).Nonempty ∧ IsCoatom H.direction := by
  refine ⟨fun ⟨hH_ne, hco⟩ ↦ ⟨hH_ne, ?_⟩, fun ⟨hH_ne, hco_dir⟩ ↦ ⟨hH_ne, ?_⟩⟩
  · have ⟨x₀, hx₀⟩ := hH_ne
    refine ⟨fun hdir_top ↦ hco.1 ((AffineSubspace.direction_eq_top_iff_of_nonempty hH_ne).mp
      hdir_top), fun W hW ↦ ?_⟩
    have hHK : H < AffineSubspace.mk' x₀ W := by
      simpa [AffineSubspace.mk'_eq hx₀] using (AffineSubspace.mk'_strictMono x₀) hW
    have hK_top : AffineSubspace.mk' x₀ W = ⊤ := hco.2 _ hHK
    simpa [AffineSubspace.direction_mk'] using congrArg AffineSubspace.direction hK_top
  · have ⟨x₀, hx₀⟩ := hH_ne
    refine ⟨fun htop ↦ hco_dir.1 (by simp [htop]), fun K hHK ↦ ?_⟩
    have hx₀K : x₀ ∈ K := hHK.le hx₀
    have hdir_le : H.direction ≤ K.direction := AffineSubspace.direction_le hHK.le
    have hdir_lt : H.direction < K.direction := lt_of_le_of_ne hdir_le fun hdir_eq ↦
      hHK.ne (AffineSubspace.ext_of_direction_eq hdir_eq ⟨x₀, hx₀, hx₀K⟩)
    have hK_dir_top : K.direction = ⊤ := hco_dir.2 _ hdir_lt
    exact (AffineSubspace.direction_eq_top_iff_of_nonempty ⟨x₀, hx₀K⟩).mp hK_dir_top

/-- Affine level set `{x : L | f x = c}` packaged as an `AffineSubspace Φ L`. -/
private def affineLevelSet {Φ L : Type*} [Ring Φ] [AddCommGroup L] [Module Φ L]
    (f : Module.Dual Φ L) (c : Φ) : AffineSubspace Φ L where
  carrier := {x : L | f x = c}
  smul_vsub_vadd_mem' r p₁ p₂ p₃ hp₁ hp₂ hp₃ := by
    change f (r • (p₁ - p₂) + p₃) = c
    rw [map_add, map_smul, map_sub, hp₁, hp₂, hp₃, sub_self, smul_zero, zero_add]

@[simp]
private lemma coe_affineLevelSet {Φ L : Type*} [Ring Φ] [AddCommGroup L] [Module Φ L]
    (f : Module.Dual Φ L) (c : Φ) :
    (affineLevelSet f c : Set L) = {x : L | f x = c} :=
  rfl

/-- Over a field, a submodule is a coatom if and only if it is the kernel of a nonzero linear
functional. -/
private lemma submodule_isCoatom_iff_exists_dual {Φ L : Type*} [Field Φ] [AddCommGroup L]
    [Module Φ L] {W : Submodule Φ L} :
    IsCoatom W ↔ ∃ f : Module.Dual Φ L, f ≠ 0 ∧ LinearMap.ker f = W := by
  refine ⟨fun hW ↦ ?_, ?_⟩
  · obtain ⟨v, -, hvW⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr hW.1)
    have hv0 : v ≠ 0 := fun hv ↦ hvW (hv ▸ W.zero_mem)
    let ι : Φ →ₗ[Φ] L := LinearMap.toSpanSingleton Φ L v
    have hι_inj : Function.Injective ι := smul_left_injective Φ hv0
    have hCompl : IsCompl (LinearMap.range ι) W := by
      rw [← LinearMap.span_singleton_eq_range Φ L v]
      exact (Submodule.isCompl_span_singleton_of_isCoatom_of_notMem hW hvW).symm
    let f : Module.Dual Φ L := LinearMap.linearProjOfIsCompl W ι hι_inj hCompl
    have hf1 : f v = 1 := by
      simpa [f, ι] using LinearMap.linearProjOfIsCompl_apply_left W ι hι_inj hCompl (1 : Φ)
    have hf0 : f ≠ 0 := fun h0 ↦ (one_ne_zero (α := Φ)) (by simpa [h0] using hf1.symm)
    exact ⟨f, hf0, LinearMap.ker_linearProjOfIsCompl W ι hι_inj hCompl⟩
  · rintro ⟨f, hf0, rfl⟩
    have hv : ∃ v : L, f v ≠ 0 := by
      by_contra! hall
      exact hf0 (LinearMap.ext hall)
    obtain ⟨v, hfv⟩ := hv
    refine ⟨fun htop ↦ hfv (LinearMap.mem_ker.mp (htop.symm ▸ Submodule.mem_top)), fun U hU ↦ ?_⟩
    obtain ⟨u, huU, huf⟩ := IsConcreteLE.exists_of_lt hU
    have hfu : f u ≠ 0 := LinearMap.mem_ker.not.mp huf
    refine eq_top_iff.mpr fun x _ ↦ ?_
    have hy : x - (f x * (f u)⁻¹) • u ∈ LinearMap.ker f := by
      rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hfu,
        mul_one, sub_self]
    have hsum : (x - (f x * (f u)⁻¹) • u) + (f x * (f u)⁻¹) • u = x := sub_add_cancel _ _
    exact hsum ▸ U.add_mem (hU.le hy) (U.smul_mem _ huU)

/-- Over a field, an affine subspace `H` is a hyperplane if and only if it is a level set
`{x : L | f x = c}` of some nonzero linear functional `f : Module.Dual Φ L`. -/
theorem isHyperplane_iff_exists_linearMap {Φ L : Type*} [Field Φ] [AddCommGroup L] [Module Φ L]
    {H : AffineSubspace Φ L} :
    IsHyperplane Φ H ↔
      ∃ (f : Module.Dual Φ L) (c : Φ), f ≠ 0 ∧ (H : Set L) = {x : L | f x = c} := by
  rw [isHyperplane_iff_direction_isCoatom]
  refine ⟨fun ⟨⟨x₀, hx₀⟩, hW⟩ ↦ ?_, ?_⟩
  · obtain ⟨f, hf0, hker⟩ := submodule_isCoatom_iff_exists_dual.mp hW
    refine ⟨f, f x₀, hf0, ?_⟩
    ext x
    have hmk : H = AffineSubspace.mk' x₀ H.direction := (AffineSubspace.mk'_eq hx₀).symm
    change x ∈ H ↔ f x = f x₀
    rw [hmk, AffineSubspace.mem_mk', ← hker, LinearMap.mem_ker, vsub_eq_sub, map_sub, sub_eq_zero]
  · rintro ⟨f, c, hf0, hH_eq⟩
    have hv : ∃ v : L, f v ≠ 0 := by
      by_contra! hall
      exact hf0 (LinearMap.ext hall)
    obtain ⟨v, hfv⟩ := hv
    let x₀ : L := (c * (f v)⁻¹) • v
    have hfx₀ : f x₀ = c := by
      simp [x₀, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hfv]
    have hx₀ : x₀ ∈ H := by
      change x₀ ∈ (H : Set L)
      rw [hH_eq]
      exact hfx₀
    refine ⟨⟨x₀, hx₀⟩, submodule_isCoatom_iff_exists_dual.mpr ⟨f, hf0, ?_⟩⟩
    ext u
    rw [LinearMap.mem_ker, ← AffineSubspace.vadd_mem_iff_mem_direction u hx₀]
    change f u = 0 ↔ (u +ᵥ x₀) ∈ (H : Set L)
    rw [hH_eq, Set.mem_ofPred_eq, vadd_eq_add, map_add, hfx₀, add_eq_right]

/-- Every hyperplane not passing through the origin has the normalized representation
`{x : L | f x = 1}` for a nonzero linear functional `f : Module.Dual Φ L`. -/
theorem IsHyperplane.exists_linearMap_eq_one {Φ L : Type*} [Field Φ] [AddCommGroup L]
    [Module Φ L] {H : AffineSubspace Φ L} (hH : IsHyperplane Φ H) (h0 : (0 : L) ∉ (H : Set L)) :
    ∃ f : Module.Dual Φ L, f ≠ 0 ∧ (H : Set L) = {x : L | f x = 1} := by
  obtain ⟨g, c, hg0, hH_eq⟩ := isHyperplane_iff_exists_linearMap.mp hH
  have hc : c ≠ 0 := by
    rintro rfl
    apply h0
    rw [hH_eq]
    exact map_zero g
  refine ⟨c⁻¹ • g, smul_ne_zero (inv_ne_zero hc) hg0, ?_⟩
  rw [hH_eq]
  ext x
  simp only [Set.mem_ofPred_eq, LinearMap.smul_apply, smul_eq_mul]
  exact ⟨fun hx ↦ by rw [hx, inv_mul_cancel₀ hc], fun hx ↦ by
    have hmul := congrArg (c * ·) hx
    simpa [← mul_assoc, mul_inv_cancel₀ hc] using hmul⟩

/-- In a topological vector space over `ℝ` or `ℂ` (`[RCLike Φ]`), an affine subspace is a closed
hyperplane if and only if it is a level set `{x : L | f x = c}` of a nonzero continuous linear
functional `f : StrongDual Φ L`. -/
theorem isClosed_and_isHyperplane_iff_exists_strongDual {Φ L : Type*} [RCLike Φ]
    [AddCommGroup L] [TopologicalSpace L] [IsTopologicalAddGroup L] [Module Φ L]
    [ContinuousSMul Φ L] {H : AffineSubspace Φ L} :
    IsClosed (H : Set L) ∧ IsHyperplane Φ H ↔
      ∃ (f : StrongDual Φ L) (c : Φ), f ≠ 0 ∧ (H : Set L) = {x : L | f x = c} := by
  refine ⟨fun ⟨hClosed, hH⟩ ↦ ?_, ?_⟩
  · obtain ⟨f₀, c, hf₀_ne, hH_eq⟩ := isHyperplane_iff_exists_linearMap.mp hH
    obtain ⟨x₀, hx₀⟩ := hH.nonempty
    have hfx₀ : f₀ x₀ = c := by
      rw [hH_eq] at hx₀
      exact hx₀
    have hker_eq : (LinearMap.ker f₀ : Set L) = (· + x₀) ⁻¹' (H : Set L) := by
      ext u
      change u ∈ LinearMap.ker f₀ ↔ u + x₀ ∈ (H : Set L)
      rw [LinearMap.mem_ker, hH_eq, Set.mem_ofPred_eq, map_add, hfx₀, add_eq_right]
    have hker_closed : IsClosed (LinearMap.ker f₀ : Set L) := by
      rw [hker_eq]
      exact hClosed.preimage (by fun_prop)
    let f : StrongDual Φ L := ⟨f₀, (LinearMap.continuous_iff_isClosed_ker f₀).mpr hker_closed⟩
    have hf_ne : f ≠ 0 := fun h0 ↦ hf₀_ne (congrArg ContinuousLinearMap.toLinearMap h0)
    exact ⟨f, c, hf_ne, hH_eq⟩
  · rintro ⟨f, c, hf_ne, hH_eq⟩
    have hClosed : IsClosed (H : Set L) := by
      rw [hH_eq]
      exact isClosed_singleton.preimage f.continuous
    have hf₀_ne : f.toLinearMap ≠ 0 :=
      fun h0 ↦ hf_ne (ContinuousLinearMap.ext fun x ↦ LinearMap.congr_fun h0 x)
    exact ⟨hClosed, isHyperplane_iff_exists_linearMap.mpr ⟨f.toLinearMap, c, hf₀_ne, hH_eq⟩⟩

/-- Every singleton `{c}` in `ℝ` (viewed as `affineSpan ℝ {c}`) is an `ℝ`-hyperplane. -/
theorem isHyperplane_singleton_real (c : ℝ) :
    IsHyperplane ℝ (affineSpan ℝ ({c} : Set ℝ)) := by
  refine isHyperplane_iff_exists_linearMap.mpr ⟨LinearMap.id, c, ?_, ?_⟩
  · intro hid
    exact (one_ne_zero (α := ℝ)) (by simpa using LinearMap.congr_fun hid (1 : ℝ))
  · ext x
    simp

/-! ### 2. Convex Functionals and Seminorms -/

/-- A function `φ : L → ℝ` on a real vector space `L` is a **convex functional** if
`φ (t • x + (1 - t) • y) ≤ t * φ x + (1 - t) * φ y` for all `x, y : L` and `0 < t < 1`. -/
def IsConvexFunctional {L : Type*} [AddCommGroup L] [Module ℝ L] (φ : L → ℝ) : Prop :=
  ∀ x y : L, ∀ ⦃t : ℝ⦄, 0 < t → t < 1 → φ (t • x + (1 - t) • y) ≤ t * φ x + (1 - t) * φ y

/-- Definitional unfolding of `IsConvexFunctional`. -/
theorem isConvexFunctional_def {L : Type*} [AddCommGroup L] [Module ℝ L] (φ : L → ℝ) :
    IsConvexFunctional φ =
      (∀ x y : L, ∀ ⦃t : ℝ⦄, 0 < t → t < 1 →
        φ (t • x + (1 - t) • y) ≤ t * φ x + (1 - t) * φ y) := by
  rfl

/-- Characterization of `IsConvexFunctional` via strict convex combinations. -/
@[simp, grind =]
theorem isConvexFunctional_iff {L : Type*} [AddCommGroup L] [Module ℝ L] {φ : L → ℝ} :
    IsConvexFunctional φ ↔
      ∀ x y : L, ∀ ⦃t : ℝ⦄, 0 < t → t < 1 →
        φ (t • x + (1 - t) • y) ≤ t * φ x + (1 - t) * φ y := by
  rfl

/-- Direct eliminator applying `IsConvexFunctional` at weights `t` and `1 - t` with `0 < t < 1`. -/
theorem IsConvexFunctional.apply_combo_le {L : Type*} [AddCommGroup L] [Module ℝ L]
    {φ : L → ℝ} (hφ : IsConvexFunctional φ) (x y : L) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    φ (t • x + (1 - t) • y) ≤ t * φ x + (1 - t) * φ y :=
  hφ x y ht0 ht1

/-- Midpoint inequality for a convex functional: `2 * φ x ≤ φ (x + u) + φ (x - u)`. -/
theorem IsConvexFunctional.two_mul_le_add_sub {L : Type*} [AddCommGroup L] [Module ℝ L]
    {φ : L → ℝ} (hφ : IsConvexFunctional φ) (x u : L) :
    2 * φ x ≤ φ (x + u) + φ (x - u) := by
  have hcombo : (1 / 2 : ℝ) • (x + u) + (1 - 1 / 2 : ℝ) • (x - u) = x := by
    have hhalf : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
    rw [hhalf, ← smul_add, add_add_sub_cancel, ← two_smul ℝ x, smul_smul]
    norm_num
  have hle := hφ.apply_combo_le (x + u) (x - u) (t := 1 / 2) (by norm_num) (by norm_num)
  rw [hcombo] at hle
  linarith

/-- A real-valued functional on `L` satisfies `IsConvexFunctional` if and only if it is convex on
`Set.univ` in the sense of `ConvexOn ℝ Set.univ φ`. -/
theorem isConvexFunctional_iff_convexOn_univ {L : Type*} [AddCommGroup L] [Module ℝ L]
    {φ : L → ℝ} :
    IsConvexFunctional φ ↔ ConvexOn ℝ Set.univ φ := by
  refine ⟨fun hφ ↦ ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩, fun hconv x y t ht0 ht1 ↦ ?_⟩
  · rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      simp [hb1]
    · rcases eq_or_lt_of_le hb with rfl | hb_pos
      · have ha1 : a = 1 := by linarith
        simp [ha1]
      · have hb_eq : b = 1 - a := by linarith
        have ha_lt1 : a < 1 := by linarith
        subst hb_eq
        simpa [smul_eq_mul] using hφ x y ha_pos ha_lt1
  · simpa [smul_eq_mul] using
      hconv.2 trivial trivial ht0.le (sub_nonneg.mpr ht1.le) (add_sub_cancel t 1)

/-- Convert `IsConvexFunctional φ` into `ConvexOn ℝ Set.univ φ`. -/
theorem IsConvexFunctional.convexOn_univ {L : Type*} [AddCommGroup L] [Module ℝ L]
    {φ : L → ℝ} (hφ : IsConvexFunctional φ) :
    ConvexOn ℝ Set.univ φ :=
  isConvexFunctional_iff_convexOn_univ.mp hφ

/-- Convert `ConvexOn ℝ Set.univ φ` into `IsConvexFunctional φ`. -/
theorem isConvexFunctional_of_convexOn_univ {L : Type*} [AddCommGroup L] [Module ℝ L]
    {φ : L → ℝ} (hφ : ConvexOn ℝ Set.univ φ) :
    IsConvexFunctional φ :=
  isConvexFunctional_iff_convexOn_univ.mpr hφ

/-- Every nonnegatively homogeneous convex functional is subadditive. -/
theorem IsConvexFunctional.map_add_le_of_nonneg_homog {L : Type*} [AddCommGroup L] [Module ℝ L]
    {φ : L → ℝ} (hφ : IsConvexFunctional φ)
    (hhom : ∀ (x : L) ⦃t : ℝ⦄, 0 ≤ t → φ (t • x) = t * φ x) :
    ∀ x y : L, φ (x + y) ≤ φ x + φ y := by
  intro x y
  have hcombo : (1 / 2 : ℝ) • ((2 : ℝ) • x) + (1 - 1 / 2 : ℝ) • ((2 : ℝ) • y) = x + y := by
    simp [smul_smul]
    norm_num
  have hle := hφ.apply_combo_le ((2 : ℝ) • x) ((2 : ℝ) • y) (t := 1 / 2) (by norm_num) (by norm_num)
  rw [hcombo, hhom x (by norm_num), hhom y (by norm_num)] at hle
  linarith

/-- Every `Φ`-seminorm on a vector space over `ℝ` or `ℂ` (`[RCLike Φ]`) is a convex functional. -/
theorem seminorm_isConvexFunctional {Φ L : Type*} [RCLike Φ] [AddCommGroup L]
    [Module ℝ L] [Module Φ L] [IsScalarTower ℝ Φ L] (p : Seminorm Φ L) :
    IsConvexFunctional p := by
  have hsmul (r : ℝ) (z : L) : r • z = (r : Φ) • z := by
    rw [← smul_one_smul Φ r z]
    simp
  intro x y t ht0 ht1
  calc
    p (t • x + (1 - t) • y)
      ≤ p (t • x) + p ((1 - t) • y) := map_add_le_add p _ _
    _ = ‖(t : Φ)‖ * p x + ‖((1 - t : ℝ) : Φ)‖ * p y := by
        rw [hsmul t x, hsmul (1 - t) y, map_smul_eq_mul, map_smul_eq_mul]
    _ = t * p x + (1 - t) * p y := by
        rw [RCLike.norm_ofReal, RCLike.norm_ofReal, abs_of_pos ht0,
          abs_of_pos (sub_pos.mpr ht1)]

/-! ### 3. Geometric and Analytic Hahn-Banach Theorems -/

/-- Geometric Hahn-Banach separation theorem: in any topological vector space `L` over `ℝ` or `ℂ`
(`[RCLike Φ]`), given a nonempty affine subspace `M` and a nonempty open convex set `G` disjoint
from `M`, there exists a closed hyperplane `H` in `L` containing `M` and disjoint from `G`. -/
theorem exists_closed_hyperplane_separating_open_convex {Φ L : Type*} [RCLike Φ]
    [AddCommGroup L] [TopologicalSpace L] [IsTopologicalAddGroup L]
    [Module ℝ L] [Module Φ L] [IsScalarTower ℝ Φ L] [ContinuousSMul Φ L]
    (M : AffineSubspace Φ L) (hM : (M : Set L).Nonempty)
    {G : Set L} (hG_ne : G.Nonempty) (hG_conv : Convex ℝ G) (hG_open : IsOpen G)
    (hdisj : Disjoint (M : Set L) G) :
    ∃ H : AffineSubspace Φ L,
      IsClosed (H : Set L) ∧ IsHyperplane Φ H ∧ M ≤ H ∧ Disjoint (H : Set L) G := by
  have : ContinuousSMul ℝ L := IsScalarTower.continuousSMul Φ
  obtain ⟨x₀, hx₀⟩ := hM
  obtain ⟨g₀, hg₀⟩ := hG_ne
  let M₀ : Submodule Φ L := M.direction
  let G₀ : Set L := (-x₀) +ᵥ G
  have hG₀_conv : Convex ℝ G₀ := hG_conv.vadd _
  have hG₀_open : IsOpen G₀ := hG_open.vadd _
  have hM₀_conv : Convex ℝ (M₀ : Set L) := (M₀.restrictScalars ℝ).convex
  have hdisj₀ : Disjoint G₀ (M₀ : Set L) := by
    rw [Set.disjoint_left]
    rintro z ⟨y, hyG, rfl⟩ hzM₀
    have hyM : (-x₀ +ᵥ y) +ᵥ x₀ ∈ M := AffineSubspace.vadd_mem_of_mem_direction hzM₀ hx₀
    have hy_eq : (-x₀ +ᵥ y) +ᵥ x₀ = y := by
      simp [vadd_eq_add]
    rw [hy_eq] at hyM
    exact Set.disjoint_left.mp hdisj hyM hyG
  obtain ⟨f₀, u, hf₀_G₀, hf₀_M₀⟩ :=
    geometric_hahn_banach_open hG₀_conv hG₀_open hM₀_conv hdisj₀
  have hu_le : u ≤ 0 := by
    simpa using hf₀_M₀ 0 M₀.zero_mem
  have hf₀_vanish : ∀ b ∈ M₀, f₀ b = 0 := by
    intro b hb
    by_contra hb0
    have hmem : ((u - 1) * (f₀ b)⁻¹) • b ∈ M₀ := (M₀.restrictScalars ℝ).smul_mem _ hb
    have hle := hf₀_M₀ _ hmem
    rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hb0, mul_one] at hle
    linarith
  have hf₀_neg : ∀ y ∈ G, f₀ (-x₀ + y) < 0 := fun y hyG ↦
    (hf₀_G₀ (-x₀ + y) ⟨y, hyG, rfl⟩).trans_le hu_le
  let f : StrongDual Φ L := f₀.extendRCLike
  have hf_ne : f ≠ 0 := by
    intro hf0
    have hre : RCLike.re (f (-x₀ + g₀)) = 0 := by simp [hf0]
    rw [StrongDual.re_extendRCLike_apply] at hre
    exact (hf₀_neg g₀ hg₀).ne hre
  have hf_M₀ : ∀ b ∈ M₀, f b = 0 := by
    intro b hb
    rw [StrongDual.extendRCLike_apply, hf₀_vanish b hb, hf₀_vanish _ (M₀.smul_mem _ hb)]
    simp
  let H : AffineSubspace Φ L := affineLevelSet f.toLinearMap (f x₀)
  have hClosedHyp : IsClosed (H : Set L) ∧ IsHyperplane Φ H :=
    isClosed_and_isHyperplane_iff_exists_strongDual.mpr ⟨f, f x₀, hf_ne, rfl⟩
  refine ⟨H, hClosedHyp.1, hClosedHyp.2, ?_, ?_⟩
  · intro x hx
    have hsub : x - x₀ ∈ M₀ := AffineSubspace.vsub_mem_direction hx hx₀
    have hfsub : f (x - x₀) = 0 := hf_M₀ _ hsub
    change f x = f x₀
    rwa [map_sub, sub_eq_zero] at hfsub
  · rw [Set.disjoint_left]
    intro y hyH hyG
    have hfy : f y = f x₀ := hyH
    have hf_diff : f (-x₀ + y) = 0 := by
      rw [map_add, map_neg, hfy, neg_add_cancel]
    have hre : f₀ (-x₀ + y) = 0 := by
      rw [← StrongDual.re_extendRCLike_apply (𝕜 := Φ), show f₀.extendRCLike = f from rfl, hf_diff,
        map_zero]
    exact (hf₀_neg y hyG).ne hre

/-- Analytic Hahn-Banach dominated extension theorem: for any subspace `M` of a vector space `L`
over `ℝ` or `ℂ` (`[RCLike Φ]`), any `Φ`-seminorm `p` on `L`, and any linear functional
`g : Module.Dual Φ M` dominated by `p` (`∀ x : M, ‖g x‖ ≤ p x`), there exists a linear functional
`f : Module.Dual Φ L` extending `g` and dominated by `p` on all of `L`. -/
theorem exists_extension_dominated_by_seminorm {Φ L : Type*} [RCLike Φ]
    [AddCommGroup L] [Module Φ L] (M : Submodule Φ L) (p : Seminorm Φ L)
    (g : Module.Dual Φ M) (hg : ∀ x : M, ‖g x‖ ≤ p x) :
    ∃ f : Module.Dual Φ L, (∀ x : M, f x = g x) ∧ ∀ x : L, ‖f x‖ ≤ p x :=
  Module.Dual.exists_extension_of_le_seminorm M g hg

/-! ### 4. Concrete Infinite-Dimensional Separation Benchmark in `C([0, 1], ℂ)` -/

/-- The subspace of continuous functions `h : C(Set.Icc (0 : ℝ) 1, ℂ)` vanishing at `0`, packaged
as a `ℂ`-submodule. -/
private def evalZeroSubmodule : Submodule ℂ C(Set.Icc (0 : ℝ) 1, ℂ) where
  carrier := {h : C(Set.Icc (0 : ℝ) 1, ℂ) | h ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ = 0}
  add_mem' {f g} hf hg := by
    change f _ + g _ = 0
    rw [hf, hg, add_zero]
  zero_mem' := rfl
  smul_mem' c {f} hf := by
    change c * f _ = 0
    rw [hf, mul_zero]

private lemma affineSpan_evalZero_eq :
    affineSpan ℂ {h : C(Set.Icc (0 : ℝ) 1, ℂ) | h ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ = 0} =
      evalZeroSubmodule.toAffineSubspace :=
  evalZeroSubmodule.toAffineSubspace.affineSpan_coe

/-- Midpoint of `[(n + 2)⁻¹, (n + 1)⁻¹]` inside `[0, 1]`, used to construct disjointly supported
tent functions in `C(Set.Icc (0 : ℝ) 1, ℂ)`. -/
private noncomputable def tentMid (n : ℕ) : ℝ :=
  (((n : ℝ) + 2)⁻¹ + ((n : ℝ) + 1)⁻¹) / 2

/-- Half-width of `[(n + 2)⁻¹, (n + 1)⁻¹]`. -/
private noncomputable def tentRad (n : ℕ) : ℝ :=
  (((n : ℝ) + 1)⁻¹ - ((n : ℝ) + 2)⁻¹) / 2

private lemma tentRad_pos (n : ℕ) : 0 < tentRad n := by
  unfold tentRad
  have hlt : ((n : ℝ) + 2)⁻¹ < ((n : ℝ) + 1)⁻¹ :=
    inv_strictAnti₀ (by positivity) (by linarith)
  linarith

private lemma tentMid_mem_Icc (n : ℕ) : tentMid n ∈ Set.Icc (0 : ℝ) 1 := by
  unfold tentMid
  have h1 : (0 : ℝ) ≤ ((n : ℝ) + 2)⁻¹ := by positivity
  have h2 : ((n : ℝ) + 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have h3 : (0 : ℝ) ≤ ((n : ℝ) + 1)⁻¹ := by positivity
  have h4 : ((n : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  exact ⟨by linarith, by linarith⟩

/-- Continuous tent function supported on `[(n + 2)⁻¹, (n + 1)⁻¹]` and vanishing at `0`. -/
private noncomputable def tentMap (n : ℕ) : C(Set.Icc (0 : ℝ) 1, ℂ) where
  toFun t := Complex.ofReal (max 0 (tentRad n - |(t : ℝ) - tentMid n|))
  continuous_toFun := by fun_prop

private lemma tentMap_mem_evalZeroSubmodule (n : ℕ) : tentMap n ∈ evalZeroSubmodule := by
  change Complex.ofReal (max 0 (tentRad n - |(0 : ℝ) - tentMid n|)) = 0
  have hmid_pos : 0 < tentMid n := by
    unfold tentMid
    positivity
  have hle : tentRad n - |(0 : ℝ) - tentMid n| ≤ 0 := by
    rw [zero_sub, abs_neg, abs_of_pos hmid_pos]
    unfold tentRad tentMid
    have hpos : (0 : ℝ) < ((n : ℝ) + 2)⁻¹ := by positivity
    linarith
  rw [max_eq_left hle, Complex.ofReal_zero]

private lemma tentMap_apply_self (n : ℕ) :
    tentMap n ⟨tentMid n, tentMid_mem_Icc n⟩ = Complex.ofReal (tentRad n) := by
  change Complex.ofReal (max 0 (tentRad n - |tentMid n - tentMid n|)) = _
  rw [sub_self, abs_zero, sub_zero, max_eq_right (tentRad_pos n).le]

private lemma tentMap_apply_ne {n k : ℕ} (hne : n ≠ k) :
    tentMap n ⟨tentMid k, tentMid_mem_Icc k⟩ = 0 := by
  change Complex.ofReal (max 0 (tentRad n - |tentMid k - tentMid n|)) = 0
  have hle : tentRad n - |tentMid k - tentMid n| ≤ 0 := by
    rcases lt_trichotomy k n with hkn | rfl | hnk
    · have hk1 : (k : ℝ) + 1 ≤ n := by exact_mod_cast hkn
      have hinv1 : ((n : ℝ) + 1)⁻¹ ≤ ((k : ℝ) + 2)⁻¹ :=
        inv_anti₀ (by positivity) (by linarith)
      have hinv2 : ((k : ℝ) + 2)⁻¹ < ((k : ℝ) + 1)⁻¹ :=
        inv_strictAnti₀ (by positivity) (by linarith)
      have hdiff_nonneg : 0 ≤ tentMid k - tentMid n := by
        unfold tentMid
        have hn : ((n : ℝ) + 2)⁻¹ < ((n : ℝ) + 1)⁻¹ :=
          inv_strictAnti₀ (by positivity) (by linarith)
        linarith
      rw [abs_of_nonneg hdiff_nonneg]
      unfold tentRad tentMid
      linarith
    · exact absurd rfl hne
    · have hn1 : (n : ℝ) + 1 ≤ k := by exact_mod_cast hnk
      have hinv1 : ((k : ℝ) + 1)⁻¹ ≤ ((n : ℝ) + 2)⁻¹ :=
        inv_anti₀ (by positivity) (by linarith)
      have hinv2 : ((k : ℝ) + 2)⁻¹ < ((k : ℝ) + 1)⁻¹ :=
        inv_strictAnti₀ (by positivity) (by linarith)
      have hdiff_nonpos : tentMid k - tentMid n ≤ 0 := by
        unfold tentMid
        have hn : ((n : ℝ) + 2)⁻¹ < ((n : ℝ) + 1)⁻¹ :=
          inv_strictAnti₀ (by positivity) (by linarith)
        linarith
      rw [abs_of_nonpos hdiff_nonpos]
      unfold tentRad tentMid
      linarith
  rw [max_eq_left hle, Complex.ofReal_zero]

/-- The affine subspace `{h : C([0, 1], ℂ) | h 0 = 0}` has infinite-dimensional direction over
`ℂ`. -/
theorem not_finiteDimensional_evalZero_direction :
    ¬ FiniteDimensional ℂ
      (affineSpan ℂ
        {h : C(Set.Icc (0 : ℝ) 1, ℂ) | h ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ = 0}).direction := by
  rw [affineSpan_evalZero_eq, Submodule.toAffineSubspace_direction]
  intro hfin
  have hli : LinearIndependent ℂ (fun n : ℕ ↦ (⟨tentMap n, tentMap_mem_evalZeroSubmodule n⟩ :
      evalZeroSubmodule)) := by
    rw [linearIndependent_iff']
    intro s c hsum j hj
    have heval : (∑ i ∈ s, c i • tentMap i) ⟨tentMid j, tentMid_mem_Icc j⟩ = 0 := by
      have hval : (↑(∑ i ∈ s, c i • (⟨tentMap i, tentMap_mem_evalZeroSubmodule i⟩ :
          evalZeroSubmodule)) : C(Set.Icc (0 : ℝ) 1, ℂ)) = 0 := by
        rw [hsum, Submodule.coe_zero]
      simpa [Submodule.coe_sum, Submodule.coe_smul] using
        DFunLike.congr_fun hval ⟨tentMid j, tentMid_mem_Icc j⟩
    rw [ContinuousMap.coe_sum, Finset.sum_apply] at heval
    have hsum_eq :
        (∑ i ∈ s, (c i • tentMap i) ⟨tentMid j, tentMid_mem_Icc j⟩) =
          c j * Complex.ofReal (tentRad j) := by
      rw [Finset.sum_eq_single j]
      · simp [tentMap_apply_self]
      · intro i _ hij
        simp [tentMap_apply_ne hij]
      · intro hj_not
        exact absurd hj hj_not
    rw [hsum_eq, mul_eq_zero] at heval
    have hrad_ne : Complex.ofReal (tentRad j) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (tentRad_pos j).ne'
    exact heval.resolve_right hrad_ne
  have : Finite ℕ := hli.finite
  exact not_finite ℕ

/-- Concrete infinite-dimensional intended-domain benchmark for
`exists_closed_hyperplane_separating_open_convex`: in `C(Set.Icc (0 : ℝ) 1, ℂ)`, there exists a
closed `ℂ`-hyperplane containing the infinite-dimensional subspace `{h | h 0 = 0}` and disjoint
from the open unit ball around the constant function `2`. -/
theorem exists_closed_hyperplane_separating_evalZero_ball :
    ∃ H : AffineSubspace ℂ C(Set.Icc (0 : ℝ) 1, ℂ),
      IsClosed (H : Set C(Set.Icc (0 : ℝ) 1, ℂ)) ∧
      IsHyperplane ℂ H ∧
      affineSpan ℂ
        {h : C(Set.Icc (0 : ℝ) 1, ℂ) | h ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ = 0} ≤ H ∧
      Disjoint (H : Set C(Set.Icc (0 : ℝ) 1, ℂ))
        (Metric.ball (2 : C(Set.Icc (0 : ℝ) 1, ℂ)) 1) := by
  rw [affineSpan_evalZero_eq]
  refine exists_closed_hyperplane_separating_open_convex
    evalZeroSubmodule.toAffineSubspace ⟨0, evalZeroSubmodule.zero_mem⟩
    (Metric.nonempty_ball.mpr zero_lt_one)
    (convex_ball (2 : C(Set.Icc (0 : ℝ) 1, ℂ)) 1)
    Metric.isOpen_ball ?_
  rw [Set.disjoint_left]
  intro h hh0 hh_ball
  let z₀ : Set.Icc (0 : ℝ) 1 := ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
  have hz₀ : h z₀ = 0 := hh0
  have hdist_lt : dist h (2 : C(Set.Icc (0 : ℝ) 1, ℂ)) < 1 := Metric.mem_ball.mp hh_ball
  have hdist_pt : dist (h z₀) ((2 : C(Set.Icc (0 : ℝ) 1, ℂ)) z₀) ≤
      dist h (2 : C(Set.Icc (0 : ℝ) 1, ℂ)) :=
    ContinuousMap.dist_apply_le_dist z₀
  have htwo : ((2 : C(Set.Icc (0 : ℝ) 1, ℂ)) z₀) = (2 : ℂ) := rfl
  rw [hz₀, htwo, dist_zero_left] at hdist_pt
  have hnorm2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  linarith

end Papers.arxiv_2003_08114
