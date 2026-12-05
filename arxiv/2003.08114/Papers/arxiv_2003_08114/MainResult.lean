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

public import Mathlib.Topology.Algebra.FilterBasis
public import Mathlib.Topology.Semicontinuity.Defs
public import Papers.arxiv_2003_08114.Preliminaries

import Mathlib.Analysis.LocallyConvex.BalancedCoreHull
import Mathlib.Analysis.Normed.Module.Seminorm.Norm
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Convex-Functional Continuity and Another Proof of the Analytic Hahn-Banach Theorem

This module formalizes Section 2 ("The Main Result") of Sokol Bush Kaliaj,
*Another proof of the analytic Hahn-Banach Theorem* (`arXiv:2003.08114v1`), in Lean with standard
axioms:

1. **Continuity of convex functionals
   (`continuous_iff_upperSemicontinuous_of_isConvexFunctional`)**:
   On any real topological vector space `L`, a convex functional `φ : L → ℝ` is continuous if and
   only if it is upper semicontinuous, proved using circled (`Balanced ℝ`) `0`-neighborhoods and the
   midpoint inequality `2 * φ x₀ ≤ φ (x₀ + u) + φ (x₀ - u)`.
2. **Symmetrized sublevel `ModuleFilterBasis` (`symmSublevelFilterBasis`)**:
   For any nonnegatively homogeneous convex functional `φ : L → ℝ` on an algebraic real vector
   space `L`, the symmetrized sublevel sets
   `symmSublevelSet φ n = {x | φ x < 1 / (n + 1)} ∩ -{x | φ x < 1 / (n + 1)}` satisfy
   `V_{2n+1} + V_{2n+1} ⊆ V_n` (`symmSublevelSet_add_subset`), are circled
   (`balanced_symmSublevelSet`) and radial (`absorbent_symmSublevelSet`), and form a
   `0`-neighborhood base for a vector space topology under which `φ` is upper semicontinuous and
   hence continuous (`upperSemicontinuous_of_symmSublevelFilterBasis`,
   `continuous_of_symmSublevelFilterBasis`).
3. **Real convex-dominated extension via geometric separation
   (`exists_extension_le_of_isConvexFunctional`)**:
   Equipping `L` with the `symmSublevelFilterBasis` topology makes `{p : L × ℝ | φ p.1 - p.2 < 1}`
   a nonempty open convex set disjoint from the affine manifold `{(x, t) ∈ M × ℝ | g x - t = 1}`;
   separating them by a closed hyperplane yields a linear extension `f : Module.Dual ℝ L` of `g`
   satisfying `∀ x : L, f x ≤ φ x`.
4. **Complex analytic Hahn-Banach theorem (`exists_complex_extension_dominated_by_seminorm`)**:
   Restricting scalars from `ℂ` to `ℝ`, extending `x ↦ (g x).re` under the convex functional `p`,
   reconstructing `f x = f₀ x - I * f₀ (I • x)`, and rescaling by unit complex phases establishes
   the complex seminorm-dominated extension theorem.
5. **Infinite-dimensional intended-domain witnesses**:
   An asymmetric sublinear supremum functional `supFunctional` on `C(Set.Icc (0 : ℝ) 1, ℝ)` yielding
   a positive normalized linear functional, and a norm-preserving complex extension from the
   infinite-dimensional periodic subspace `{h : C(Set.Icc (0 : ℝ) 1, ℂ) | h 0 = h 1}` to all of
   `C(Set.Icc (0 : ℝ) 1, ℂ)`.

## Main declarations

- `Papers.arxiv_2003_08114.continuous_iff_upperSemicontinuous_of_isConvexFunctional`
- `Papers.arxiv_2003_08114.sublevelSet`
- `Papers.arxiv_2003_08114.symmSublevelSet`
- `Papers.arxiv_2003_08114.symmSublevelSet_add_subset`
- `Papers.arxiv_2003_08114.balanced_symmSublevelSet`
- `Papers.arxiv_2003_08114.absorbent_symmSublevelSet`
- `Papers.arxiv_2003_08114.symmSublevelFilterBasis`
- `Papers.arxiv_2003_08114.upperSemicontinuous_of_symmSublevelFilterBasis`
- `Papers.arxiv_2003_08114.continuous_of_symmSublevelFilterBasis`
- `Papers.arxiv_2003_08114.exists_extension_le_of_isConvexFunctional`
- `Papers.arxiv_2003_08114.exists_complex_extension_dominated_by_seminorm`
- `Papers.arxiv_2003_08114.supFunctional`
- `Papers.arxiv_2003_08114.not_finiteDimensional_continuousMap_real`
- `Papers.arxiv_2003_08114.exists_positive_extension_le_supFunctional`
- `Papers.arxiv_2003_08114.periodicIccSubmodule`
- `Papers.arxiv_2003_08114.not_finiteDimensional_periodicIccSubmodule`
- `Papers.arxiv_2003_08114.exists_complex_extension_from_periodicIccSubmodule`

## Source correspondence

`main.tex` (`arXiv:2003.08114v1`, Section 2, lines 182–461):
-  (lines 198–237):
  `continuous_iff_upperSemicontinuous_of_isConvexFunctional`.
- Symmetrized sublevel `0`-neighborhood base in the proof of
  (lines 269–305): `sublevelSet`, `symmSublevelSet`, `symmSublevelSet_add_subset`,
  `balanced_symmSublevelSet`, `absorbent_symmSublevelSet`, `symmSublevelFilterBasis`,
  `upperSemicontinuous_of_symmSublevelFilterBasis`, `continuous_of_symmSublevelFilterBasis`.
-  (lines 242–398): `exists_extension_le_of_isConvexFunctional`.
-  (lines 405–461): `exists_complex_extension_dominated_by_seminorm`.

## Formalization Notes

None.
-/

public section

open Filter Set
open scoped Pointwise Topology

namespace Papers.arxiv_2003_08114

/-! ### 1. Continuity vs. Upper Semicontinuity of Convex Functionals -/

/-- On a topological vector space `L` over `ℝ`, a convex functional `φ : L → ℝ` is continuous if
and only if it is upper semicontinuous. -/
theorem continuous_iff_upperSemicontinuous_of_isConvexFunctional {L : Type*}
    [AddCommGroup L] [TopologicalSpace L] [IsTopologicalAddGroup L]
    [Module ℝ L] [ContinuousSMul ℝ L]
    {φ : L → ℝ} (hφ : IsConvexFunctional φ) :
    Continuous φ ↔ UpperSemicontinuous φ := by
  refine ⟨fun hcont ↦ hcont.upperSemicontinuous, fun husc ↦ ?_⟩
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [Metric.continuousAt_iff']
  intro ε hε
  have hlt : φ x₀ < φ x₀ + ε := lt_add_of_pos_right (φ x₀) hε
  have h_nhds_x₀ : {x : L | φ x < φ x₀ + ε} ∈ 𝓝 x₀ := husc x₀ (φ x₀ + ε) hlt
  have h_trans_zero : Tendsto (fun u : L ↦ x₀ + u) (𝓝 0) (𝓝 x₀) :=
    Continuous.tendsto' (by fun_prop) 0 x₀ (add_zero x₀)
  have h_nhds_zero : {u : L | φ (x₀ + u) < φ x₀ + ε} ∈ 𝓝 (0 : L) :=
    h_trans_zero h_nhds_x₀
  obtain ⟨U, ⟨hU_nhds, hU_bal⟩, hU_sub⟩ := (nhds_basis_balanced ℝ L).mem_iff.mp h_nhds_zero
  have h_sub_nhds : {x : L | x - x₀ ∈ U} ∈ 𝓝 x₀ := by
    have h_sub_tendsto : Tendsto (fun x : L ↦ x - x₀) (𝓝 x₀) (𝓝 0) :=
      Continuous.tendsto' (by fun_prop) x₀ 0 (sub_self x₀)
    exact h_sub_tendsto hU_nhds
  filter_upwards [h_sub_nhds] with x hx
  let u : L := x - x₀
  have hu : u ∈ U := hx
  have hneg_u : -u ∈ U := by
    have h1 : ‖(-1 : ℝ)‖ ≤ 1 := by norm_num
    simpa using hU_bal.smul_mem h1 hu
  have h_add_lt : φ (x₀ + u) < φ x₀ + ε := hU_sub hu
  have h_sub_lt : φ (x₀ - u) < φ x₀ + ε := by
    rw [sub_eq_add_neg]
    exact hU_sub hneg_u
  have h_mid : 2 * φ x₀ ≤ φ (x₀ + u) + φ (x₀ - u) := hφ.two_mul_le_add_sub x₀ u
  have h_lower : φ x₀ - ε < φ (x₀ + u) := by linarith
  have hx_eq : x₀ + u = x := add_sub_cancel x₀ x
  rw [hx_eq] at h_add_lt h_lower
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-! ### 2. Symmetrized Sublevel Filter Base and Induced Vector Space Topology -/

/-- Open sublevel set `{x : L | φ x < 1 / (n + 1)}` of `φ : L → ℝ` at positive reciprocal scale
`(n + 1)⁻¹`. -/
def sublevelSet {L : Type*} (φ : L → ℝ) (n : ℕ) : Set L :=
  {x : L | φ x < 1 / ((n : ℝ) + 1)}

/-- Definitional unfolding of `sublevelSet`. -/
theorem sublevelSet_def {L : Type*} (φ : L → ℝ) (n : ℕ) :
    sublevelSet φ n = {x : L | φ x < 1 / ((n : ℝ) + 1)} := by
  rfl

/-- Membership characterization for `sublevelSet`. -/
@[simp, grind =]
theorem mem_sublevelSet_iff {L : Type*} {φ : L → ℝ} {n : ℕ} {x : L} :
    x ∈ sublevelSet φ n ↔ φ x < 1 / ((n : ℝ) + 1) := by
  rfl

/-- Symmetrized sublevel set `sublevelSet φ n ∩ -sublevelSet φ n` of `φ : L → ℝ`. -/
def symmSublevelSet {L : Type*} [Neg L] (φ : L → ℝ) (n : ℕ) : Set L :=
  sublevelSet φ n ∩ -sublevelSet φ n

/-- Definitional unfolding of `symmSublevelSet`. -/
theorem symmSublevelSet_def {L : Type*} [Neg L] (φ : L → ℝ) (n : ℕ) :
    symmSublevelSet φ n = sublevelSet φ n ∩ -sublevelSet φ n := by
  rfl

/-- Membership characterization for `symmSublevelSet`. -/
@[simp, grind =]
theorem mem_symmSublevelSet_iff {L : Type*} [Neg L] {φ : L → ℝ} {n : ℕ} {x : L} :
    x ∈ symmSublevelSet φ n ↔ φ x < 1 / ((n : ℝ) + 1) ∧ φ (-x) < 1 / ((n : ℝ) + 1) := by
  rfl

private lemma apply_zero_of_nonneg_homog {L : Type*} [AddCommGroup L] [Module ℝ L]
    {φ : L → ℝ} (hφ_hom : ∀ (x : L) ⦃t : ℝ⦄, 0 ≤ t → φ (t • x) = t * φ x) :
    φ 0 = 0 := by
  simpa using hφ_hom 0 le_rfl

/-- Every symmetrized sublevel set of a nonnegatively homogeneous functional contains `0`. -/
theorem zero_mem_symmSublevelSet {L : Type*} [AddCommGroup L] [Module ℝ L]
    {φ : L → ℝ} (hφ_hom : ∀ (x : L) ⦃t : ℝ⦄, 0 ≤ t → φ (t • x) = t * φ x) (n : ℕ) :
    (0 : L) ∈ symmSublevelSet φ n := by
  have h0 : φ 0 = 0 := apply_zero_of_nonneg_homog hφ_hom
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  rw [mem_symmSublevelSet_iff, neg_zero, h0]
  exact ⟨hpos, hpos⟩

/-- Antitonicity of `symmSublevelSet φ` in the index `n`. -/
theorem symmSublevelSet_antitone {L : Type*} [Neg L] (φ : L → ℝ) :
    Antitone (symmSublevelSet φ) := by
  intro m n hmn x hx
  have hle : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := by
    have hmn_real : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  exact ⟨hx.1.trans_le hle, hx.2.trans_le hle⟩

/-- Negation invariance of `symmSublevelSet`. -/
theorem neg_mem_symmSublevelSet {L : Type*} [InvolutiveNeg L] {φ : L → ℝ} {n : ℕ} {x : L}
    (hx : x ∈ symmSublevelSet φ n) :
    -x ∈ symmSublevelSet φ n := by
  simpa [neg_neg] using hx.symm

/-- Additive halving inclusion `V_{2n+1} + V_{2n+1} ⊆ V_n` for the symmetrized sublevel sets of a
nonnegatively homogeneous convex functional. -/
theorem symmSublevelSet_add_subset {L : Type*} [AddCommGroup L] [Module ℝ L]
    {φ : L → ℝ} (hφ_conv : IsConvexFunctional φ)
    (hφ_hom : ∀ (x : L) ⦃t : ℝ⦄, 0 ≤ t → φ (t • x) = t * φ x) (n : ℕ) :
    symmSublevelSet φ (2 * n + 1) + symmSublevelSet φ (2 * n + 1) ⊆ symmSublevelSet φ n := by
  have hsubadd := hφ_conv.map_add_le_of_nonneg_homog hφ_hom
  have hscale :
      1 / (((2 * n + 1 : ℕ) : ℝ) + 1) + 1 / (((2 * n + 1 : ℕ) : ℝ) + 1) =
        1 / ((n : ℝ) + 1) := by
    have hden : (((2 * n + 1 : ℕ) : ℝ) + 1) = 2 * ((n : ℝ) + 1) := by
      push_cast
      ring
    have hn_ne : ((n : ℝ) + 1) ≠ 0 := by positivity
    rw [hden]
    field_simp
    ring
  rintro _ ⟨x, hx, y, hy, rfl⟩
  rw [mem_symmSublevelSet_iff] at hx hy ⊢
  refine ⟨?_, ?_⟩
  · calc
      φ (x + y) ≤ φ x + φ y := hsubadd x y
      _ < 1 / (((2 * n + 1 : ℕ) : ℝ) + 1) + 1 / (((2 * n + 1 : ℕ) : ℝ) + 1) :=
          add_lt_add hx.1 hy.1
      _ = 1 / ((n : ℝ) + 1) := hscale
  · rw [neg_add]
    calc
      φ (-x + -y) ≤ φ (-x) + φ (-y) := hsubadd (-x) (-y)
      _ < 1 / (((2 * n + 1 : ℕ) : ℝ) + 1) + 1 / (((2 * n + 1 : ℕ) : ℝ) + 1) :=
          add_lt_add hx.2 hy.2
      _ = 1 / ((n : ℝ) + 1) := hscale

/-- Every symmetrized sublevel set of a nonnegatively homogeneous functional is circled
(`Balanced ℝ`). -/
theorem balanced_symmSublevelSet {L : Type*} [AddCommGroup L] [Module ℝ L]
    {φ : L → ℝ} (hφ_hom : ∀ (x : L) ⦃t : ℝ⦄, 0 ≤ t → φ (t • x) = t * φ x) (n : ℕ) :
    Balanced ℝ (symmSublevelSet φ n) := by
  rw [balanced_iff_smul_mem]
  intro r hr x hx
  rw [Real.norm_eq_abs] at hr
  have hc_pos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have hpos_smul : ∀ {y : L}, φ y < 1 / ((n : ℝ) + 1) →
      ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 → φ (t • y) < 1 / ((n : ℝ) + 1) := by
    intro y hy t ht0 ht1
    rw [hφ_hom y ht0]
    rcases le_or_gt (φ y) 0 with hy_nonpos | hy_pos
    · exact (mul_nonpos_of_nonneg_of_nonpos ht0 hy_nonpos).trans_lt hc_pos
    · exact (mul_le_of_le_one_left hy_pos.le ht1).trans_lt hy
  rw [mem_symmSublevelSet_iff] at hx ⊢
  rcases le_total 0 r with hr0 | hr0
  · have hr1 : r ≤ 1 := (le_abs_self r).trans hr
    refine ⟨hpos_smul hx.1 hr0 hr1, ?_⟩
    rw [← smul_neg]
    exact hpos_smul hx.2 hr0 hr1
  · have hnr0 : 0 ≤ -r := neg_nonneg.mpr hr0
    have hnr1 : -r ≤ 1 := (neg_le_abs r).trans hr
    have h1 : r • x = (-r) • (-x) := by simp
    have h2 : -(r • x) = (-r) • x := by simp [neg_smul]
    rw [h2, h1]
    exact ⟨hpos_smul hx.2 hnr0 hnr1, hpos_smul hx.1 hnr0 hnr1⟩

/-- Every symmetrized sublevel set of a nonnegatively homogeneous functional is radial
(`Absorbent ℝ`). -/
theorem absorbent_symmSublevelSet {L : Type*} [AddCommGroup L] [Module ℝ L]
    {φ : L → ℝ} (hφ_hom : ∀ (x : L) ⦃t : ℝ⦄, 0 ≤ t → φ (t • x) = t * φ x) (n : ℕ) :
    Absorbent ℝ (symmSublevelSet φ n) := by
  intro x
  let M : ℝ := max 0 (max (φ x) (φ (-x)))
  have hM0 : 0 ≤ M := le_max_left _ _
  have hMx : φ x ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hMnx : φ (-x) ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hM1_pos : 0 < M + 1 := by positivity
  have hn1_pos : 0 < (n : ℝ) + 1 := by positivity
  let R : ℝ := ((n : ℝ) + 1) * (M + 1)
  have hR_pos : 0 < R := mul_pos hn1_pos hM1_pos
  refine Absorbs.of_norm ⟨R, fun c hc ↦ ?_⟩
  rw [Real.norm_eq_abs] at hc
  have hc_abs_pos : 0 < |c| := hR_pos.trans_le hc
  have hc_ne : c ≠ 0 := abs_pos.mp hc_abs_pos
  rw [singleton_subset_iff, mem_smul_set_iff_inv_smul_mem₀ hc_ne]
  have hnorm_eq : ‖c⁻¹‖ = ‖(|c|⁻¹ : ℝ)‖ := by simp
  rw [(balanced_symmSublevelSet hφ_hom n).smul_mem_iff hnorm_eq]
  have ht_pos : 0 < |c|⁻¹ := inv_pos.mpr hc_abs_pos
  have ht_le : |c|⁻¹ ≤ R⁻¹ := inv_anti₀ hR_pos hc
  have hbound : |c|⁻¹ * (M + 1) ≤ 1 / ((n : ℝ) + 1) := by
    calc
      |c|⁻¹ * (M + 1) ≤ R⁻¹ * (M + 1) := mul_le_mul_of_nonneg_right ht_le hM1_pos.le
      _ = (((n : ℝ) + 1) * (M + 1))⁻¹ * (M + 1) := rfl
      _ = 1 / ((n : ℝ) + 1) := by
          field_simp [hn1_pos.ne', hM1_pos.ne']
  rw [mem_symmSublevelSet_iff, ← smul_neg, hφ_hom x ht_pos.le, hφ_hom (-x) ht_pos.le]
  refine ⟨?_, ?_⟩
  · calc
      |c|⁻¹ * φ x ≤ |c|⁻¹ * M := mul_le_mul_of_nonneg_left hMx ht_pos.le
      _ < |c|⁻¹ * (M + 1) := mul_lt_mul_of_pos_left (lt_add_one M) ht_pos
      _ ≤ 1 / ((n : ℝ) + 1) := hbound
  · calc
      |c|⁻¹ * φ (-x) ≤ |c|⁻¹ * M := mul_le_mul_of_nonneg_left hMnx ht_pos.le
      _ < |c|⁻¹ * (M + 1) := mul_lt_mul_of_pos_left (lt_add_one M) ht_pos
      _ ≤ 1 / ((n : ℝ) + 1) := hbound

/-- The `ModuleFilterBasis ℝ L` formed by the symmetrized sublevel sets
`Set.range (symmSublevelSet φ)` of a nonnegatively homogeneous convex functional `φ : L → ℝ`. -/
noncomputable def symmSublevelFilterBasis {L : Type*} [AddCommGroup L] [Module ℝ L]
    {φ : L → ℝ} (hφ_conv : IsConvexFunctional φ)
    (hφ_hom : ∀ (x : L) ⦃t : ℝ⦄, 0 ≤ t → φ (t • x) = t * φ x) :
    ModuleFilterBasis ℝ L :=
  { addGroupFilterBasisOfComm (Set.range (symmSublevelSet φ))
      ⟨symmSublevelSet φ 0, 0, rfl⟩
      (by
        rintro _ _ ⟨m, rfl⟩ ⟨n, rfl⟩
        exact ⟨symmSublevelSet φ (max m n), ⟨max m n, rfl⟩, subset_inter
          (symmSublevelSet_antitone φ (le_max_left m n))
          (symmSublevelSet_antitone φ (le_max_right m n))⟩)
      (by
        rintro _ ⟨n, rfl⟩
        exact zero_mem_symmSublevelSet hφ_hom n)
      (by
        rintro _ ⟨n, rfl⟩
        exact ⟨symmSublevelSet φ (2 * n + 1), ⟨2 * n + 1, rfl⟩,
          symmSublevelSet_add_subset hφ_conv hφ_hom n⟩)
      (by
        rintro _ ⟨n, rfl⟩
        exact ⟨symmSublevelSet φ n, ⟨n, rfl⟩, fun x hx ↦ neg_mem_symmSublevelSet hx⟩) with
    smul' := by
      rintro _ ⟨n, rfl⟩
      exact ⟨Metric.closedBall (0 : ℝ) 1, Metric.closedBall_mem_nhds 0 zero_lt_one,
        symmSublevelSet φ n, ⟨n, rfl⟩,
        balanced_iff_closedBall_smul.mp (balanced_symmSublevelSet hφ_hom n)⟩
    smul_left' := by
      rintro x₀ _ ⟨n, rfl⟩
      let k : ℕ := ⌊|x₀|⌋₊ + 1
      let m : ℕ := k * (n + 1)
      refine ⟨symmSublevelSet φ m, ⟨m, rfl⟩, fun y hy ↦ ?_⟩
      change x₀ • y ∈ symmSublevelSet φ n
      have hk_pos : 0 < (k : ℝ) := by positivity
      have hx₀_le : |x₀| ≤ (k : ℝ) := by
        simpa [k] using (Nat.lt_floor_add_one |x₀|).le
      have hn1_pos : 0 < (n : ℝ) + 1 := by positivity
      have hm_gt : (k : ℝ) * ((n : ℝ) + 1) < (m : ℝ) + 1 := by
        have hm_eq : (m : ℝ) = (k : ℝ) * ((n : ℝ) + 1) := by
          dsimp [m]
          push_cast
          ring
        linarith
      have hk_scale : (k : ℝ) * (1 / ((m : ℝ) + 1)) < 1 / ((n : ℝ) + 1) := by
        have hdiv : 1 / ((m : ℝ) + 1) < 1 / ((k : ℝ) * ((n : ℝ) + 1)) :=
          one_div_lt_one_div_of_lt (mul_pos hk_pos hn1_pos) hm_gt
        calc
          (k : ℝ) * (1 / ((m : ℝ) + 1))
            < (k : ℝ) * (1 / ((k : ℝ) * ((n : ℝ) + 1))) :=
              mul_lt_mul_of_pos_left hdiv hk_pos
          _ = 1 / ((n : ℝ) + 1) := by field_simp [hk_pos.ne', hn1_pos.ne']
      have hk_mem : (k : ℝ) • y ∈ symmSublevelSet φ n := by
        have hstep : ∀ {z : L}, φ z < 1 / ((m : ℝ) + 1) →
            φ ((k : ℝ) • z) < 1 / ((n : ℝ) + 1) := by
          intro z hz
          rw [hφ_hom z hk_pos.le]
          rcases le_or_gt (φ z) 0 with hz0 | hz_pos
          · exact (mul_nonpos_of_nonneg_of_nonpos hk_pos.le hz0).trans_lt (by positivity)
          · exact (mul_lt_mul_of_pos_left hz hk_pos).trans hk_scale
        rw [mem_symmSublevelSet_iff] at hy ⊢
        refine ⟨hstep hy.1, ?_⟩
        rw [← smul_neg]
        exact hstep hy.2
      have hsmul_eq : (x₀ / (k : ℝ)) • ((k : ℝ) • y) = x₀ • y := by
        rw [smul_smul, div_mul_cancel₀ _ hk_pos.ne']
      have hnorm_le : ‖x₀ / (k : ℝ)‖ ≤ 1 := by
        rw [Real.norm_eq_abs, abs_div, abs_of_pos hk_pos]
        exact div_le_one_of_le₀ hx₀_le hk_pos.le
      rw [← hsmul_eq]
      exact (balanced_symmSublevelSet hφ_hom n).smul_mem hnorm_le hk_mem
    smul_right' := by
      rintro m₀ _ ⟨n, rfl⟩
      exact ((absorbent_symmSublevelSet hφ_hom n m₀).eventually_nhds_zero
        (zero_mem_symmSublevelSet hφ_hom n)).mono fun c hc ↦ hc rfl }

/-- Definitional characterization of the carrier family of `symmSublevelFilterBasis`. -/
@[simp]
theorem symmSublevelFilterBasis_sets {L : Type*} [AddCommGroup L] [Module ℝ L]
    {φ : L → ℝ} (hφ_conv : IsConvexFunctional φ)
    (hφ_hom : ∀ (x : L) ⦃t : ℝ⦄, 0 ≤ t → φ (t • x) = t * φ x) :
    (symmSublevelFilterBasis hφ_conv hφ_hom).sets = Set.range (symmSublevelSet φ) := by
  rfl

/-- Membership in `symmSublevelFilterBasis` holds if and only if the set equals
`symmSublevelSet φ n` for some `n : ℕ`. -/
@[simp, grind =]
theorem mem_symmSublevelFilterBasis_iff {L : Type*} [AddCommGroup L] [Module ℝ L]
    {φ : L → ℝ} {hφ_conv : IsConvexFunctional φ}
    {hφ_hom : ∀ (x : L) ⦃t : ℝ⦄, 0 ≤ t → φ (t • x) = t * φ x} {U : Set L} :
    U ∈ symmSublevelFilterBasis hφ_conv hφ_hom ↔ ∃ n : ℕ, symmSublevelSet φ n = U := by
  rfl

/-- Every nonnegatively homogeneous convex functional `φ` is upper semicontinuous with respect to
the vector space topology induced by `symmSublevelFilterBasis`. -/
theorem upperSemicontinuous_of_symmSublevelFilterBasis {L : Type*} [AddCommGroup L] [Module ℝ L]
    {φ : L → ℝ} (hφ_conv : IsConvexFunctional φ)
    (hφ_hom : ∀ (x : L) ⦃t : ℝ⦄, 0 ≤ t → φ (t • x) = t * φ x) :
    let _ : TopologicalSpace L := (symmSublevelFilterBasis hφ_conv hφ_hom).topology
    UpperSemicontinuous φ := by
  dsimp only
  let B := symmSublevelFilterBasis hφ_conv hφ_hom
  let _ : TopologicalSpace L := B.topology
  have hsubadd := hφ_conv.map_add_le_of_nonneg_homog hφ_hom
  intro w₀ y hy
  have hε : 0 < y - φ w₀ := sub_pos.mpr hy
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  have hmem_basis : symmSublevelSet φ n ∈ B.toAddGroupFilterBasis := ⟨n, rfl⟩
  have h_nhds : (fun u : L ↦ w₀ + u) '' symmSublevelSet φ n ∈ 𝓝 w₀ :=
    (B.toAddGroupFilterBasis.nhds_hasBasis w₀).mem_of_mem hmem_basis
  filter_upwards [h_nhds] with x hx
  rcases hx with ⟨u, hu, rfl⟩
  rw [mem_symmSublevelSet_iff] at hu
  calc
    φ (w₀ + u) ≤ φ w₀ + φ u := hsubadd w₀ u
    _ < φ w₀ + 1 / ((n : ℝ) + 1) := add_lt_add_right hu.1 (φ w₀)
    _ < φ w₀ + (y - φ w₀) := add_lt_add_right hn (φ w₀)
    _ = y := add_sub_cancel (φ w₀) y

/-- Every nonnegatively homogeneous convex functional `φ` is continuous with respect to the vector
space topology induced by `symmSublevelFilterBasis`. -/
theorem continuous_of_symmSublevelFilterBasis {L : Type*} [AddCommGroup L] [Module ℝ L]
    {φ : L → ℝ} (hφ_conv : IsConvexFunctional φ)
    (hφ_hom : ∀ (x : L) ⦃t : ℝ⦄, 0 ≤ t → φ (t • x) = t * φ x) :
    let _ : TopologicalSpace L := (symmSublevelFilterBasis hφ_conv hφ_hom).topology
    Continuous φ := by
  dsimp only
  let B := symmSublevelFilterBasis hφ_conv hφ_hom
  let _ : TopologicalSpace L := B.topology
  let _ : IsTopologicalAddGroup L := B.toAddGroupFilterBasis.isTopologicalAddGroup
  let _ : ContinuousSMul ℝ L := B.continuousSMul
  exact (continuous_iff_upperSemicontinuous_of_isConvexFunctional hφ_conv).mpr
    (upperSemicontinuous_of_symmSublevelFilterBasis hφ_conv hφ_hom)

/-! ### 3. Dominated Extension of Real Linear Functionals under Convex Functionals -/

/-- Dominated linear extension under a nonnegatively homogeneous convex functional on a real vector
space, proved via geometric hyperplane separation in `L × ℝ` under the `symmSublevelFilterBasis`
topology. -/
theorem exists_extension_le_of_isConvexFunctional {L : Type*} [AddCommGroup L] [Module ℝ L]
    (M : Submodule ℝ L) {φ : L → ℝ} (hφ_conv : IsConvexFunctional φ)
    (hφ_hom : ∀ (x : L) ⦃t : ℝ⦄, 0 ≤ t → φ (t • x) = t * φ x)
    (g : Module.Dual ℝ M) (hg : ∀ x : M, g x ≤ φ x) :
    ∃ f : Module.Dual ℝ L, (∀ x : M, f x = g x) ∧ ∀ x : L, f x ≤ φ x := by
  let B : ModuleFilterBasis ℝ L := symmSublevelFilterBasis hφ_conv hφ_hom
  let _ : TopologicalSpace L := B.topology
  let _ : IsTopologicalAddGroup L := B.toAddGroupFilterBasis.isTopologicalAddGroup
  let _ : ContinuousSMul ℝ L := B.continuousSMul
  have hφ_cont : Continuous φ := continuous_of_symmSublevelFilterBasis hφ_conv hφ_hom
  -- Direction submodule `{(x, t) ∈ L × ℝ | x ∈ M ∧ g x = t}` and affine manifold `g x - t = 1`.
  let H₀ : Submodule ℝ (L × ℝ) :=
    { carrier := {p : L × ℝ | ∃ x : M, (x : L) = p.1 ∧ g x = p.2}
      add_mem' := by
        rintro ⟨_, _⟩ ⟨_, _⟩ ⟨x, rfl, rfl⟩ ⟨y, rfl, rfl⟩
        exact ⟨x + y, rfl, map_add g x y⟩
      zero_mem' := ⟨0, rfl, map_zero g⟩
      smul_mem' := by
        rintro c ⟨_, _⟩ ⟨x, rfl, rfl⟩
        exact ⟨c • x, rfl, map_smul g c x⟩ }
  let p₀ : L × ℝ := (0, -1)
  let H : AffineSubspace ℝ (L × ℝ) := AffineSubspace.mk' p₀ H₀
  have hp₀_mem : p₀ ∈ (H : Set (L × ℝ)) := AffineSubspace.self_mem_mk' p₀ H₀
  -- Open nonempty convex set `G = {(x, t) ∈ L × ℝ | φ x - t < 1}`.
  let G : Set (L × ℝ) := {p : L × ℝ | φ p.1 - p.2 < 1}
  have hG_zero : ((0 : L), (0 : ℝ)) ∈ G := by
    change φ 0 - 0 < 1
    rw [apply_zero_of_nonneg_homog hφ_hom, sub_zero]
    exact zero_lt_one
  have hG_open : IsOpen G :=
    isOpen_Iio.preimage ((hφ_cont.comp continuous_fst).sub continuous_snd)
  have hG_conv : Convex ℝ G := by
    intro p hp q hq a b ha hb hab
    change φ (a • p.1 + b • q.1) - (a * p.2 + b * q.2) < 1
    have hp_lt : φ p.1 - p.2 < 1 := hp
    have hq_lt : φ q.1 - q.2 < 1 := hq
    have hconv_le : φ (a • p.1 + b • q.1) ≤ a * φ p.1 + b * φ q.1 := by
      simpa [smul_eq_mul] using hφ_conv.convexOn_univ.2 trivial trivial ha hb hab
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1
      linarith
    · have ha_strict : a * (φ p.1 - p.2) < a * 1 := mul_lt_mul_of_pos_left hp_lt ha_pos
      have hb_le : b * (φ q.1 - q.2) ≤ b * 1 := mul_le_mul_of_nonneg_left hq_lt.le hb
      linarith
  have hdisj : Disjoint (H : Set (L × ℝ)) G := by
    rw [Set.disjoint_left]
    intro p hpH hpG
    change p ∈ H at hpH
    rw [AffineSubspace.mem_mk'] at hpH
    rcases hpH with ⟨x, hx1, hx2⟩
    have hp1 : (x : L) = p.1 := by simpa [p₀, vsub_eq_sub] using hx1
    have hp2 : g x = p.2 + 1 := by simpa [p₀, vsub_eq_sub, sub_neg_eq_add] using hx2
    have hlt : φ p.1 - p.2 < 1 := hpG
    rw [← hp1] at hlt
    have hle : g x ≤ φ x := hg x
    linarith
  -- Separate `H` from `G` by a closed hyperplane `H₁` in `L × ℝ`.
  obtain ⟨H₁, -, hH₁_hyp, hHH₁, hH₁G_disj⟩ :=
    exists_closed_hyperplane_separating_open_convex (Φ := ℝ) H ⟨p₀, hp₀_mem⟩
      ⟨(0, 0), hG_zero⟩ hG_conv hG_open hdisj
  have h0_not_H₁ : ((0 : L), (0 : ℝ)) ∉ (H₁ : Set (L × ℝ)) := fun h0 ↦
    Set.disjoint_left.mp hH₁G_disj h0 hG_zero
  obtain ⟨F, -, hH₁_eq⟩ := hH₁_hyp.exists_linearMap_eq_one h0_not_H₁
  let f : Module.Dual ℝ L := F.comp (LinearMap.inl ℝ L ℝ)
  have hp₀_H₁ : p₀ ∈ (H₁ : Set (L × ℝ)) := hHH₁ hp₀_mem
  have hF_p₀ : F (0, -1) = 1 := by
    rw [hH₁_eq] at hp₀_H₁
    exact hp₀_H₁
  have hF_e₂ : F (0, 1) = -1 := by
    have hneg : ((0 : L), (-1 : ℝ)) = -((0 : L), (1 : ℝ)) := by ext <;> simp
    rw [hneg, map_neg] at hF_p₀
    linarith
  have hF_decomp : ∀ (x : L) (t : ℝ), F (x, t) = f x - t := by
    intro x t
    have hsplit : (x, t) = (x, (0 : ℝ)) + t • ((0 : L), (1 : ℝ)) := by ext <;> simp
    calc
      F (x, t) = F ((x, (0 : ℝ)) + t • ((0 : L), (1 : ℝ))) := congrArg F hsplit
      _ = F (x, 0) + t * F (0, 1) := by rw [map_add, map_smul, smul_eq_mul]
      _ = f x - t := by
          change f x + t * F (0, 1) = f x - t
          rw [hF_e₂]
          ring
  refine ⟨f, fun x ↦ ?_, fun x ↦ ?_⟩
  · have hx_H : ((x : L), g x - 1) ∈ (H : Set (L × ℝ)) := by
      change ((x : L), g x - 1) ∈ H
      rw [AffineSubspace.mem_mk']
      refine ⟨x, ?_, ?_⟩
      · simp [p₀, vsub_eq_sub]
      · simp [p₀, vsub_eq_sub]
    have hx_H₁ : ((x : L), g x - 1) ∈ (H₁ : Set (L × ℝ)) := hHH₁ hx_H
    rw [hH₁_eq, Set.mem_ofPred_eq, hF_decomp] at hx_H₁
    linarith
  · have hx_H₁ : (x, f x - 1) ∈ (H₁ : Set (L × ℝ)) := by
      rw [hH₁_eq, Set.mem_ofPred_eq, hF_decomp]
      ring
    have hx_not_G : (x, f x - 1) ∉ G := Set.disjoint_left.mp hH₁G_disj hx_H₁
    change ¬ (φ x - (f x - 1) < 1) at hx_not_G
    linarith

/-! ### 4. Another Proof of the Complex Analytic Hahn-Banach Theorem -/

/-- Complex analytic Hahn-Banach dominated extension theorem, proved from
`exists_extension_le_of_isConvexFunctional` and `seminorm_isConvexFunctional` via real-part
extension and unit-phase rescaling. -/
theorem exists_complex_extension_dominated_by_seminorm {L : Type*}
    [AddCommGroup L] [Module ℂ L] (M : Submodule ℂ L) (p : Seminorm ℂ L)
    (g : Module.Dual ℂ M) (hg : ∀ x : M, ‖g x‖ ≤ p x) :
    ∃ f : Module.Dual ℂ L, (∀ x : M, f x = g x) ∧ ∀ x : L, ‖f x‖ ≤ p x := by
  let _ : Module ℝ L := Module.restrictScalars ℝ ℂ L
  let _ : IsScalarTower ℝ ℂ L := IsScalarTower.restrictScalars ℝ ℂ L
  let g₀ : Module.Dual ℝ (M.restrictScalars ℝ) := Complex.reLm.comp (g.restrictScalars ℝ)
  have hp_hom : ∀ (x : L) ⦃t : ℝ⦄, 0 ≤ t → p (t • x) = t * p x := by
    intro x t ht
    have hsmul : t • x = (t : ℂ) • x := by
      rw [← smul_one_smul ℂ t x]
      simp
    rw [hsmul, map_smul_eq_mul, Complex.norm_real, Real.norm_of_nonneg ht]
  have hg₀_le : ∀ x : M.restrictScalars ℝ, g₀ x ≤ p x := fun x ↦
    (Complex.re_le_norm (g x)).trans (hg x)
  obtain ⟨f₀, hf₀_ext, hf₀_le⟩ :=
    exists_extension_le_of_isConvexFunctional (M.restrictScalars ℝ)
      (seminorm_isConvexFunctional p) hp_hom g₀ hg₀_le
  let f : Module.Dual ℂ L := f₀.extendRCLike
  refine ⟨f, fun x ↦ ?_, fun x ↦ ?_⟩
  · have hre : f₀ x = (g x).re := hf₀_ext x
    have him : f₀ ((Complex.I • x : M) : L) = (g (Complex.I • x)).re :=
      hf₀_ext (Complex.I • x)
    rw [Submodule.coe_smul] at him
    change f₀.extendRCLike x = g x
    rw [Module.Dual.extendRCLike_apply]
    change (f₀ x : ℂ) - Complex.I * (f₀ (Complex.I • (x : L)) : ℂ) = g x
    rw [hre, him, map_smul, smul_eq_mul, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul,
      one_mul, zero_sub]
    apply Complex.ext <;> simp
  · rcases eq_or_ne (f x) 0 with hfx0 | hfx_ne
    · rw [hfx0, norm_zero]
      exact apply_nonneg p x
    · have hnorm_ne : ‖f x‖ ≠ 0 := norm_ne_zero_iff.mpr hfx_ne
      let u : ℂ := f x / ‖f x‖
      have hu_norm : ‖u‖ = 1 := by
        dsimp [u]
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm, div_self hnorm_ne]
      have hf_phase : f (u⁻¹ • x) = (‖f x‖ : ℂ) := by
        rw [map_smul, smul_eq_mul]
        dsimp [u]
        rw [inv_div, div_mul_cancel₀ _ hfx_ne]
      have hf₀_phase : f₀ (u⁻¹ • x) = ‖f x‖ := by
        have hre : RCLike.re (f (u⁻¹ • x)) = f₀ (u⁻¹ • x) :=
          f₀.re_extendRCLike_apply (u⁻¹ • x)
        rw [hf_phase] at hre
        simpa using hre.symm
      calc
        ‖f x‖ = f₀ (u⁻¹ • x) := hf₀_phase.symm
        _ ≤ p (u⁻¹ • x) := hf₀_le (u⁻¹ • x)
        _ = ‖u⁻¹‖ * p x := map_smul_eq_mul p u⁻¹ x
        _ = p x := by rw [norm_inv, hu_norm, inv_one, one_mul]

/-! ### 5. Infinite-Dimensional Intended-Domain Benchmarks -/

/-- Pointwise supremum functional `h ↦ sSup (Set.range h)` on `C(Set.Icc (0 : ℝ) 1, ℝ)`, an
asymmetric nonnegatively homogeneous convex functional on an infinite-dimensional space. -/
noncomputable def supFunctional (h : C(Set.Icc (0 : ℝ) 1, ℝ)) : ℝ :=
  sSup (Set.range h)

/-- Definitional unfolding of `supFunctional`. -/
theorem supFunctional_def (h : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    supFunctional h = sSup (Set.range h) := by
  rfl

private def leftIcc : Set.Icc (0 : ℝ) 1 :=
  ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩

private def rightIcc : Set.Icc (0 : ℝ) 1 :=
  ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩

private lemma bddAbove_range_icc (h : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    BddAbove (Set.range h) :=
  (isCompact_range h.continuous).bddAbove

private lemma range_nonempty_icc (h : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    (Set.range h).Nonempty :=
  ⟨h leftIcc, leftIcc, rfl⟩

/-- Pointwise evaluation is bounded above by `supFunctional`. -/
theorem apply_le_supFunctional (h : C(Set.Icc (0 : ℝ) 1, ℝ)) (x : Set.Icc (0 : ℝ) 1) :
    h x ≤ supFunctional h :=
  le_csSup (bddAbove_range_icc h) ⟨x, rfl⟩

/-- Upper-bound universal property of `supFunctional`. -/
@[simp, grind =]
theorem supFunctional_le_iff {h : C(Set.Icc (0 : ℝ) 1, ℝ)} {c : ℝ} :
    supFunctional h ≤ c ↔ ∀ x : Set.Icc (0 : ℝ) 1, h x ≤ c := by
  rw [supFunctional_def, csSup_le_iff (bddAbove_range_icc h) (range_nonempty_icc h),
    Set.forall_mem_range]

/-- `supFunctional` is a convex functional on `C(Set.Icc (0 : ℝ) 1, ℝ)`. -/
theorem supFunctional_isConvexFunctional :
    IsConvexFunctional supFunctional := by
  rw [isConvexFunctional_iff]
  intro h₁ h₂ t ht0 ht1
  rw [supFunctional_le_iff]
  intro x
  have h1 : h₁ x ≤ supFunctional h₁ := apply_le_supFunctional h₁ x
  have h2 : h₂ x ≤ supFunctional h₂ := apply_le_supFunctional h₂ x
  have ht1_pos : 0 < 1 - t := sub_pos.mpr ht1
  change t * h₁ x + (1 - t) * h₂ x ≤ t * supFunctional h₁ + (1 - t) * supFunctional h₂
  exact add_le_add (mul_le_mul_of_nonneg_left h1 ht0.le)
    (mul_le_mul_of_nonneg_left h2 ht1_pos.le)

/-- `supFunctional` is positively homogeneous of degree `1` for nonnegative scalars. -/
theorem supFunctional_smul_of_nonneg :
    ∀ (h : C(Set.Icc (0 : ℝ) 1, ℝ)) ⦃t : ℝ⦄, 0 ≤ t →
      supFunctional (t • h) = t * supFunctional h := by
  intro h t ht
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp only [zero_smul, zero_mul]
    exact le_antisymm (supFunctional_le_iff.mpr fun _ ↦ le_rfl)
      (apply_le_supFunctional 0 leftIcc)
  · refine le_antisymm ?_ ?_
    · rw [supFunctional_le_iff]
      intro x
      exact mul_le_mul_of_nonneg_left (apply_le_supFunctional h x) ht_pos.le
    · have hinv : supFunctional h ≤ t⁻¹ * supFunctional (t • h) := by
        rw [supFunctional_le_iff]
        intro x
        have hx : (t • h) x ≤ supFunctional (t • h) := apply_le_supFunctional (t • h) x
        have heq : h x = t⁻¹ * (t • h) x := by
          change h x = t⁻¹ * (t * h x)
          rw [inv_mul_cancel_left₀ ht_pos.ne']
        rw [heq]
        exact mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr ht_pos.le)
      calc
        t * supFunctional h ≤ t * (t⁻¹ * supFunctional (t • h)) :=
          mul_le_mul_of_nonneg_left hinv ht_pos.le
        _ = supFunctional (t • h) := mul_inv_cancel_left₀ ht_pos.ne' _

/-- `supFunctional (-1) = -1`, witnessing that `supFunctional` takes strictly negative values and is
asymmetric (`supFunctional (-1) ≠ supFunctional 1`), hence not a seminorm. -/
@[simp, grind =]
theorem supFunctional_neg_one :
    supFunctional (-1 : C(Set.Icc (0 : ℝ) 1, ℝ)) = -1 := by
  refine le_antisymm ?_ ?_
  · rw [supFunctional_le_iff]
    intro x
    exact le_rfl
  · exact apply_le_supFunctional (-1 : C(Set.Icc (0 : ℝ) 1, ℝ)) leftIcc

/-- The real continuous function space `C(Set.Icc (0 : ℝ) 1, ℝ)` is infinite-dimensional over
`ℝ`. -/
theorem not_finiteDimensional_continuousMap_real :
    ¬ FiniteDimensional ℝ C(Set.Icc (0 : ℝ) 1, ℝ) := by
  intro hfd
  let reIm :
      C(Set.Icc (0 : ℝ) 1, ℂ) →ₗ[ℝ]
        C(Set.Icc (0 : ℝ) 1, ℝ) × C(Set.Icc (0 : ℝ) 1, ℝ) :=
    { toFun := fun h ↦
        (⟨fun x ↦ (h x).re, Complex.continuous_re.comp h.continuous⟩,
         ⟨fun x ↦ (h x).im, Complex.continuous_im.comp h.continuous⟩)
      map_add' := fun _ _ ↦ by ext <;> simp
      map_smul' := fun _ _ ↦ by ext <;> simp }
  have hinj : Function.Injective reIm := by
    intro h₁ h₂ heq
    have hre := congrArg Prod.fst heq
    have him := congrArg Prod.snd heq
    ext x
    exact Complex.ext (DFunLike.congr_fun hre x) (DFunLike.congr_fun him x)
  have : FiniteDimensional ℝ C(Set.Icc (0 : ℝ) 1, ℂ) :=
    FiniteDimensional.of_injective reIm hinj
  have : FiniteDimensional ℂ C(Set.Icc (0 : ℝ) 1, ℂ) :=
    Module.Finite.of_restrictScalars_finite ℝ ℂ C(Set.Icc (0 : ℝ) 1, ℂ)
  exact not_finiteDimensional_evalZero_direction inferInstance

/-- Applying `exists_extension_le_of_isConvexFunctional` to `supFunctional` from the constant
subspace `Submodule.span ℝ {1}` yields a positive normalized linear functional on the
infinite-dimensional space `C(Set.Icc (0 : ℝ) 1, ℝ)`. -/
theorem exists_positive_extension_le_supFunctional :
    ∃ f : Module.Dual ℝ C(Set.Icc (0 : ℝ) 1, ℝ),
      f 1 = 1 ∧
      (∀ h : C(Set.Icc (0 : ℝ) 1, ℝ), f h ≤ supFunctional h) ∧
      (∀ h : C(Set.Icc (0 : ℝ) 1, ℝ), (∀ x : Set.Icc (0 : ℝ) 1, 0 ≤ h x) → 0 ≤ f h) := by
  let M : Submodule ℝ C(Set.Icc (0 : ℝ) 1, ℝ) :=
    Submodule.span ℝ {(1 : C(Set.Icc (0 : ℝ) 1, ℝ))}
  let evalZero : Module.Dual ℝ C(Set.Icc (0 : ℝ) 1, ℝ) :=
    { toFun := fun h ↦ h leftIcc
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let g : Module.Dual ℝ M := evalZero.comp M.subtype
  have hg_le : ∀ k : M, g k ≤ supFunctional k := fun k ↦
    apply_le_supFunctional (k : C(Set.Icc (0 : ℝ) 1, ℝ)) leftIcc
  obtain ⟨f, hf_ext, hf_le⟩ :=
    exists_extension_le_of_isConvexFunctional M supFunctional_isConvexFunctional
      supFunctional_smul_of_nonneg g hg_le
  refine ⟨f, ?_, hf_le, fun h hh ↦ ?_⟩
  · exact hf_ext ⟨1, Submodule.mem_span_singleton_self 1⟩
  · have hsup_neg : supFunctional (-h) ≤ 0 := by
      rw [supFunctional_le_iff]
      intro x
      exact neg_nonpos.mpr (hh x)
    have hneg_le : -f h ≤ 0 := by
      calc
        -f h = f (-h) := (map_neg f h).symm
        _ ≤ supFunctional (-h) := hf_le (-h)
        _ ≤ 0 := hsup_neg
    linarith

/-- The subspace `{h : C(Set.Icc (0 : ℝ) 1, ℂ) | h 0 = h 1}` of continuous complex-valued functions
on `[0, 1]` with equal endpoint values. -/
def periodicIccSubmodule : Submodule ℂ C(Set.Icc (0 : ℝ) 1, ℂ) where
  carrier :=
    {h : C(Set.Icc (0 : ℝ) 1, ℂ) |
      h ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ = h ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩}
  add_mem' {h₁ h₂} hh₁ hh₂ := by
    change h₁ _ + h₂ _ = h₁ _ + h₂ _
    rw [hh₁, hh₂]
  zero_mem' := rfl
  smul_mem' c {h} hh := by
    change c * h _ = c * h _
    rw [hh]

/-- Definitional unfolding of the carrier of `periodicIccSubmodule`. -/
theorem periodicIccSubmodule_def :
    (periodicIccSubmodule : Set C(Set.Icc (0 : ℝ) 1, ℂ)) =
      {h : C(Set.Icc (0 : ℝ) 1, ℂ) |
        h ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ =
          h ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩} := by
  rfl

/-- Membership characterization for `periodicIccSubmodule`. -/
@[simp, grind =]
theorem mem_periodicIccSubmodule_iff {h : C(Set.Icc (0 : ℝ) 1, ℂ)} :
    h ∈ periodicIccSubmodule ↔
      h ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ = h ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ := by
  rfl

/-- The periodic subspace `{h : C([0, 1], ℂ) | h 0 = h 1}` is infinite-dimensional over `ℂ`. -/
theorem not_finiteDimensional_periodicIccSubmodule :
    ¬ FiniteDimensional ℂ periodicIccSubmodule := by
  intro hfin
  let diffEnds : Module.Dual ℂ C(Set.Icc (0 : ℝ) 1, ℂ) :=
    { toFun := fun h ↦ h leftIcc - h rightIcc
      map_add' := fun h₁ h₂ ↦ by
        change (h₁ leftIcc + h₂ leftIcc) - (h₁ rightIcc + h₂ rightIcc) = _
        ring
      map_smul' := fun c h ↦ by
        change c * h leftIcc - c * h rightIcc = c • (h leftIcc - h rightIcc)
        rw [smul_eq_mul, mul_sub] }
  have hker_eq : LinearMap.ker diffEnds = periodicIccSubmodule := by
    ext h
    exact sub_eq_zero
  have : FiniteDimensional ℂ (LinearMap.ker diffEnds) := hker_eq.symm ▸ hfin
  have htop_fd : FiniteDimensional ℂ
      (Submodule.comap diffEnds (⊤ : Submodule ℂ ℂ)) := inferInstance
  have hcomap_eq : Submodule.comap diffEnds (⊤ : Submodule ℂ ℂ) = ⊤ := rfl
  rw [hcomap_eq] at htop_fd
  have : FiniteDimensional ℂ C(Set.Icc (0 : ℝ) 1, ℂ) :=
    Module.Finite.equiv Submodule.topEquiv
  exact not_finiteDimensional_evalZero_direction inferInstance

/-- Applying `exists_complex_extension_dominated_by_seminorm` with `normSeminorm` extends point
evaluation at `0` from the infinite-dimensional periodic subspace `periodicIccSubmodule` to a
norm-dominated complex linear functional on `C(Set.Icc (0 : ℝ) 1, ℂ)` with `f 1 = 1`. -/
theorem exists_complex_extension_from_periodicIccSubmodule :
    ∃ f : Module.Dual ℂ C(Set.Icc (0 : ℝ) 1, ℂ),
      f 1 = 1 ∧
      (∀ h ∈ periodicIccSubmodule, f h = h ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) ∧
      (∀ h : C(Set.Icc (0 : ℝ) 1, ℂ), ‖f h‖ ≤ ‖h‖) := by
  let g : Module.Dual ℂ periodicIccSubmodule :=
    { toFun := fun h ↦ (h : C(Set.Icc (0 : ℝ) 1, ℂ)) leftIcc
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hg_le : ∀ h : periodicIccSubmodule,
      ‖g h‖ ≤ normSeminorm ℂ C(Set.Icc (0 : ℝ) 1, ℂ) h := fun h ↦ by
    change ‖(h : C(Set.Icc (0 : ℝ) 1, ℂ)) leftIcc‖ ≤ _
    rw [coe_normSeminorm]
    exact ContinuousMap.norm_coe_le_norm (h : C(Set.Icc (0 : ℝ) 1, ℂ)) leftIcc
  obtain ⟨f, hf_ext, hf_le⟩ :=
    exists_complex_extension_dominated_by_seminorm periodicIccSubmodule
      (normSeminorm ℂ C(Set.Icc (0 : ℝ) 1, ℂ)) g hg_le
  refine ⟨f, ?_, fun h hh ↦ ?_, fun h ↦ ?_⟩
  · exact hf_ext ⟨1, rfl⟩
  · exact hf_ext ⟨h, hh⟩
  · simpa [coe_normSeminorm] using hf_le h

end Papers.arxiv_2003_08114
