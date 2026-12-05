module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Crespo, Salomón Rebollo-perdomo,
   Jorge L. Zapata, "Addition theorems for Ck real functions and applications in ordinary
   differential equations", arXiv:2012.04168, https://arxiv.org/abs/2012.04168. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Basic
public import Mathlib.Topology.Constructions
public import Papers.arxiv_2012_04168.AdditionDomain

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Order.IntermediateValue

/-!
# Inverse Problem of Addition Theorems

This module formalizes Section 2.2 of Crespo, Rebollo-Perdomo, and Zapata (`arXiv:2012.04168v1`),
establishing necessary and sufficient conditions for a bivariate function `R : ℝ × ℝ → ℝ` to be
an explicit addition formula for a differentiable real function `φ : ℝ → ℝ`:

1. **First partial derivative operators (`partialX`, `partialY`)** and the bivariate chain rule
   for `s ↦ R (φ s, ψ s)` on an open domain `U ⊆ ℝ × ℝ`.
2. **Theorem 2.4 (`necessary_conditions`)**: symmetry of `R` on
   `additionDomain φ I`, neutral element `φ₀ = φ 0`, symmetry of first partial derivatives
   `partialX R φ₀ z = partialY R z φ₀`, and associativity `R (R (x, y), z) = R (x, R (y, z))` on
   admissible triples.
3. **Corollary 2.5 (`additionFormula_pde_and_ivp`, `additionFormula_pde_and_ivp_of_isOpen`)**:
the first-order PDE
   `partialX R (φ t) (φ τ) * deriv φ t = partialY R (φ t) (φ τ) * deriv φ τ` and the autonomous
   initial value problem `deriv φ t = partialX R φ₀ (φ t) * deriv φ 0` with `φ 0 = φ₀` for any
   differentiable `φ` with a $C^1$ explicit addition formula.
4. **Theorem 2.7 (`sufficient_conditions_ivp`, `sufficient_conditions_ivp_of_eq`)**: local
existence of solutions to `x' = partialX R x₀ x`
   (or `x' = f x`) with `x 0 = x₀` and proof via ODE uniqueness that any such solution satisfies
   `x (t + τ) = R (x t, x τ)`.

## Axioms

All results in this module rely only on standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2012_04168

open scoped NNReal Topology

/-! ### First Partial Derivative Operators and Bivariate Chain Rule -/

/-- The first partial derivative $R_x(x, y) = \frac{\partial R}{\partial x}(x, y)$ of a
bivariate real function `R : ℝ × ℝ → ℝ`. -/
noncomputable def partialX (R : ℝ × ℝ → ℝ) (x y : ℝ) : ℝ :=
  deriv (fun u ↦ R (u, y)) x

theorem partialX_def :
    partialX = fun (R : ℝ × ℝ → ℝ) (x y : ℝ) ↦ deriv (fun u ↦ R (u, y)) x := by
  delta partialX
  rfl

@[simp]
theorem partialX_apply (R : ℝ × ℝ → ℝ) (x y : ℝ) :
    partialX R x y = deriv (fun u ↦ R (u, y)) x := by
  rw [partialX_def]

/-- The second partial derivative $R_y(x, y) = \frac{\partial R}{\partial y}(x, y)$ of a
bivariate real function `R : ℝ × ℝ → ℝ`. -/
noncomputable def partialY (R : ℝ × ℝ → ℝ) (x y : ℝ) : ℝ :=
  deriv (fun v ↦ R (x, v)) y

theorem partialY_def :
    partialY = fun (R : ℝ × ℝ → ℝ) (x y : ℝ) ↦ deriv (fun v ↦ R (x, v)) y := by
  delta partialY
  rfl

@[simp]
theorem partialY_apply (R : ℝ × ℝ → ℝ) (x y : ℝ) :
    partialY R x y = deriv (fun v ↦ R (x, v)) y := by
  rw [partialY_def]

private theorem partialX_eq_fderiv {R : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hR : ContDiffOn ℝ 1 R U) {x y : ℝ} (hp : (x, y) ∈ U) :
    partialX R x y = fderiv ℝ R (x, y) (1, 0) := by
  have hdiffR : DifferentiableAt ℝ R (x, y) :=
    (hR.differentiableOn one_ne_zero (x, y) hp).differentiableAt (hU.mem_nhds hp)
  have hu : HasDerivAt (fun u ↦ (u, y)) ((1 : ℝ), (0 : ℝ)) x :=
    (hasDerivAt_id' x).prodMk (hasDerivAt_const x y)
  have hcomp : HasDerivAt (fun u ↦ R (u, y)) (fderiv ℝ R (x, y) (1, 0)) x :=
    hdiffR.hasFDerivAt.comp_hasDerivAt x hu
  rw [partialX_apply, hcomp.deriv]

private theorem partialY_eq_fderiv {R : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hR : ContDiffOn ℝ 1 R U) {x y : ℝ} (hp : (x, y) ∈ U) :
    partialY R x y = fderiv ℝ R (x, y) (0, 1) := by
  have hdiffR : DifferentiableAt ℝ R (x, y) :=
    (hR.differentiableOn one_ne_zero (x, y) hp).differentiableAt (hU.mem_nhds hp)
  have hv : HasDerivAt (fun v ↦ (x, v)) ((0 : ℝ), (1 : ℝ)) y :=
    (hasDerivAt_const y x).prodMk (hasDerivAt_id' y)
  have hcomp : HasDerivAt (fun v ↦ R (x, v)) (fderiv ℝ R (x, y) (0, 1)) y :=
    hdiffR.hasFDerivAt.comp_hasDerivAt y hv
  rw [partialY_apply, hcomp.deriv]

/-- Bivariate chain rule: if `R : ℝ × ℝ → ℝ` is $C^1$ on an open set `U ⊆ ℝ × ℝ`, `(φ t, ψ t) ∈ U`,
`HasDerivAt φ φ' t`, and `HasDerivAt ψ ψ' t`, then `s ↦ R (φ s, ψ s)` has derivative
`partialX R (φ t) (ψ t) * φ' + partialY R (φ t) (ψ t) * ψ'` at `t`. -/
theorem hasDerivAt_comp_prod {R : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hR : ContDiffOn ℝ 1 R U) {φ ψ : ℝ → ℝ} {φ' ψ' t : ℝ}
    (hp : (φ t, ψ t) ∈ U) (hφ : HasDerivAt φ φ' t) (hψ : HasDerivAt ψ ψ' t) :
    HasDerivAt (fun s ↦ R (φ s, ψ s))
      (partialX R (φ t) (ψ t) * φ' + partialY R (φ t) (ψ t) * ψ') t := by
  have hdiffR : DifferentiableAt ℝ R (φ t, ψ t) :=
    (hR.differentiableOn one_ne_zero (φ t, ψ t) hp).differentiableAt (hU.mem_nhds hp)
  have hcomp : HasDerivAt (fun s ↦ R (φ s, ψ s)) (fderiv ℝ R (φ t, ψ t) (φ', ψ')) t :=
    hdiffR.hasFDerivAt.comp_hasDerivAt t (hφ.prodMk hψ)
  have hsplit : (φ', ψ') = φ' • ((1 : ℝ), (0 : ℝ)) + ψ' • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  have hlin : fderiv ℝ R (φ t, ψ t) (φ', ψ') =
      partialX R (φ t) (ψ t) * φ' + partialY R (φ t) (ψ t) * ψ' := by
    rw [hsplit, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      partialX_eq_fderiv hU hR hp, partialY_eq_fderiv hU hR hp]
    ring
  rwa [hlin] at hcomp

/-- When `R` is $C^2$ on an open set `U ⊆ ℝ × ℝ`, the partial derivative `partialX R` is $C^1$ on
`U`. -/
theorem contDiffOn_partialX {R : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hR : ContDiffOn ℝ 2 R U) :
    ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ partialX R p.1 p.2) U := by
  have hR1 : ContDiffOn ℝ 1 R U := hR.of_le one_le_two
  have hfderiv : ContDiffOn ℝ 1 (fderiv ℝ R) U :=
    hR.fderiv_of_isOpen hU (by norm_num)
  have heval : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ fderiv ℝ R p (1, 0)) U :=
    ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff).comp_contDiffOn hfderiv
  refine heval.congr fun p hp ↦ ?_
  exact partialX_eq_fderiv hU hR1 hp

/-- When `R` is $C^2$ on an open set `U ⊆ ℝ × ℝ`, the partial derivative `partialY R` is $C^1$ on
`U`. -/
theorem contDiffOn_partialY {R : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hR : ContDiffOn ℝ 2 R U) :
    ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ partialY R p.1 p.2) U := by
  have hR1 : ContDiffOn ℝ 1 R U := hR.of_le one_le_two
  have hfderiv : ContDiffOn ℝ 1 (fderiv ℝ R) U :=
    hR.fderiv_of_isOpen hU (by norm_num)
  have heval : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ fderiv ℝ R p (0, 1)) U :=
    ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff).comp_contDiffOn hfderiv
  refine heval.congr fun p hp ↦ ?_
  exact partialY_eq_fderiv hU hR1 hp

/-! ### Local Image and Discrete-Zero Helpers -/

private theorem exists_ball_inter_eq_singleton_of_isDiscrete {s : Set ℝ}
    (hs : IsDiscrete s) {x : ℝ} (hx : x ∈ s) :
    ∃ δ > 0, ∀ y ∈ Metric.ball x δ, y ∈ s → y = x := by
  have hdisc : DiscreteTopology ↥s := hs.to_subtype
  have hopen : IsOpen ({⟨x, hx⟩} : Set ↥s) := isOpen_discrete _
  have hnhds : ({⟨x, hx⟩} : Set ↥s) ∈ 𝓝 (⟨x, hx⟩ : ↥s) := hopen.mem_nhds rfl
  rw [nhds_subtype_eq_comap, Filter.mem_comap] at hnhds
  rcases hnhds with ⟨U, hU, hsub⟩
  rcases Metric.nhds_basis_ball.mem_iff.mp hU with ⟨δ, hδ, hball⟩
  refine ⟨δ, hδ, fun y hy hys ↦ ?_⟩
  have hmem : (⟨y, hys⟩ : ↥s) ∈ ({⟨x, hx⟩} : Set ↥s) := hsub (hball hy)
  exact congrArg Subtype.val (Set.mem_singleton_iff.mp hmem)

private theorem nhds_mem_image_ball_of_deriv_ne_zero {φ : ℝ → ℝ} {I : Set ℝ}
    (hI_open : IsOpen I) (hφ_diff : DifferentiableOn ℝ φ I) {t₀ : ℝ} (ht₀ : t₀ ∈ I)
    (hφ' : deriv φ t₀ ≠ 0) {δ : ℝ} (hδ : 0 < δ) (hball : Metric.ball t₀ δ ⊆ I) :
    φ '' Metric.ball t₀ δ ∈ 𝓝 (φ t₀) := by
  have hd : HasDerivAt φ (deriv φ t₀) t₀ :=
    (hφ_diff.differentiableAt (hI_open.mem_nhds ht₀)).hasDerivAt
  have hslope :
      Filter.Tendsto (fun t ↦ (t - t₀)⁻¹ * (φ t - φ t₀)) (𝓝[≠] t₀) (𝓝 (deriv φ t₀)) :=
    (hasDerivAt_iff_tendsto_slope.mp hd).congr
      (fun t ↦ by simp [slope_def_field, div_eq_inv_mul])
  rcases lt_or_gt_of_ne hφ' with hneg | hpos
  · have hev : ∀ᶠ t in 𝓝[≠] t₀, (t - t₀)⁻¹ * (φ t - φ t₀) < 0 :=
      hslope.eventually (gt_mem_nhds hneg)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    rcases hev with ⟨η, hη, hη_prop⟩
    set r := min (δ / 2) (η / 2)
    have hr_pos : 0 < r := lt_min (half_pos hδ) (half_pos hη)
    have hr_lt_δ : r < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
    have hr_lt_η : r < η := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hη)
    have hleft : t₀ - r ≠ t₀ := by linarith
    have hright : t₀ + r ≠ t₀ := by linarith
    have h1 : (t₀ - r - t₀)⁻¹ * (φ (t₀ - r) - φ t₀) < 0 :=
      hη_prop (by simp [abs_of_pos hr_pos, hr_lt_η]) hleft
    have h2 : (t₀ + r - t₀)⁻¹ * (φ (t₀ + r) - φ t₀) < 0 :=
      hη_prop (by simp [abs_of_pos hr_pos, hr_lt_η]) hright
    have hφ_gt : φ t₀ < φ (t₀ - r) := by
      have hinv : (t₀ - r - t₀)⁻¹ < 0 := inv_lt_zero.mpr (by linarith)
      have hsub : φ (t₀ - r) - φ t₀ > 0 := pos_of_mul_neg_right h1 (le_of_lt hinv)
      linarith
    have hφ_lt : φ (t₀ + r) < φ t₀ := by
      have hinv : (t₀ + r - t₀)⁻¹ > 0 := inv_pos.mpr (by linarith)
      have hsub : φ (t₀ + r) - φ t₀ < 0 := neg_of_mul_neg_right h2 (le_of_lt hinv)
      linarith
    have hseg : Set.Icc (t₀ - r) (t₀ + r) ⊆ Metric.ball t₀ δ := by
      intro s hs
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hs.1, hs.2]
    have hivt : Set.Icc (φ (t₀ + r)) (φ (t₀ - r)) ⊆ φ '' Metric.ball t₀ δ :=
      (intermediate_value_Icc' (by linarith)
        (hφ_diff.continuousOn.mono (hseg.trans hball))).trans (Set.image_mono hseg)
    exact Filter.mem_of_superset (Ioo_mem_nhds hφ_lt hφ_gt)
      (Set.Ioo_subset_Icc_self.trans hivt)
  · have hev : ∀ᶠ t in 𝓝[≠] t₀, 0 < (t - t₀)⁻¹ * (φ t - φ t₀) :=
      hslope.eventually (lt_mem_nhds hpos)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    rcases hev with ⟨η, hη, hη_prop⟩
    set r := min (δ / 2) (η / 2)
    have hr_pos : 0 < r := lt_min (half_pos hδ) (half_pos hη)
    have hr_lt_δ : r < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
    have hr_lt_η : r < η := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hη)
    have hleft : t₀ - r ≠ t₀ := by linarith
    have hright : t₀ + r ≠ t₀ := by linarith
    have h1 : 0 < (t₀ - r - t₀)⁻¹ * (φ (t₀ - r) - φ t₀) :=
      hη_prop (by simp [abs_of_pos hr_pos, hr_lt_η]) hleft
    have h2 : 0 < (t₀ + r - t₀)⁻¹ * (φ (t₀ + r) - φ t₀) :=
      hη_prop (by simp [abs_of_pos hr_pos, hr_lt_η]) hright
    have hφ_lt : φ (t₀ - r) < φ t₀ := by
      have hinv : (t₀ - r - t₀)⁻¹ < 0 := inv_lt_zero.mpr (by linarith)
      have hsub : φ (t₀ - r) - φ t₀ < 0 := neg_of_mul_pos_right h1 (le_of_lt hinv)
      linarith
    have hφ_gt : φ t₀ < φ (t₀ + r) := by
      have hinv : (t₀ + r - t₀)⁻¹ > 0 := inv_pos.mpr (by linarith)
      have hsub : φ (t₀ + r) - φ t₀ > 0 := pos_of_mul_pos_right h2 (le_of_lt hinv)
      linarith
    have hseg : Set.Icc (t₀ - r) (t₀ + r) ⊆ Metric.ball t₀ δ := by
      intro s hs
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hs.1, hs.2]
    have hivt : Set.Icc (φ (t₀ - r)) (φ (t₀ + r)) ⊆ φ '' Metric.ball t₀ δ :=
      (intermediate_value_Icc (by linarith)
        (hφ_diff.continuousOn.mono (hseg.trans hball))).trans (Set.image_mono hseg)
    exact Filter.mem_of_superset (Ioo_mem_nhds hφ_lt hφ_gt)
      (Set.Ioo_subset_Icc_self.trans hivt)

private theorem injOn_Icc_of_deriv_ne_zero_Ioo {φ : ℝ → ℝ} {a b : ℝ}
    (hcont : ContinuousOn φ (Set.Icc a b))
    (hderiv : ∀ t ∈ Set.Ioo a b, deriv φ t ≠ 0) :
    Set.InjOn φ (Set.Icc a b) := by
  intro x hx y hy hxy
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hsub : Set.Icc x y ⊆ Set.Icc a b := Set.Icc_subset_Icc hx.1 hy.2
    obtain ⟨c, hc, hc0⟩ := exists_deriv_eq_zero hlt (hcont.mono hsub) hxy
    have hc_oo : c ∈ Set.Ioo a b := ⟨lt_of_le_of_lt hx.1 hc.1, lt_of_lt_of_le hc.2 hy.2⟩
    exact hderiv c hc_oo hc0
  · have hsub : Set.Icc y x ⊆ Set.Icc a b := Set.Icc_subset_Icc hy.1 hx.2
    obtain ⟨c, hc, hc0⟩ := exists_deriv_eq_zero hgt (hcont.mono hsub) hxy.symm
    have hc_oo : c ∈ Set.Ioo a b := ⟨lt_of_le_of_lt hy.1 hc.1, lt_of_lt_of_le hc.2 hx.2⟩
    exact hderiv c hc_oo hc0

private theorem uniqueDiffWithinAt_image_Ico {φ : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn φ (Set.Icc a b)) (hinj : Set.InjOn φ (Set.Icc a b)) :
    UniqueDiffWithinAt ℝ (φ '' Set.Ico a b) (φ a) := by
  have ha : a ∈ Set.Icc a b := ⟨le_rfl, le_of_lt hab⟩
  have hb : b ∈ Set.Icc a b := ⟨le_of_lt hab, le_rfl⟩
  have hne : φ a ≠ φ b := fun h ↦ ne_of_lt hab (hinj ha hb h)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have him : φ '' Set.Ico a b = Set.Ico (φ a) (φ b) := by
      ext u
      constructor
      · rintro ⟨t, ht, rfl⟩
        have ht_cc : t ∈ Set.Icc a b := ⟨ht.1, le_of_lt ht.2⟩
        have hle1 : φ a ≤ φ t := by
          by_contra hnot
          push Not at hnot
          have hsub : Set.Icc t b ⊆ Set.Icc a b := Set.Icc_subset_Icc_left ht.1
          obtain ⟨c, hc, hca⟩ :=
            intermediate_value_Icc (le_of_lt ht.2) (hcont.mono hsub) ⟨le_of_lt hnot, le_of_lt hlt⟩
          have hc_cc : c ∈ Set.Icc a b := hsub hc
          have hca_eq : c = a := hinj hc_cc ha hca
          have hat : a < t :=
            lt_of_le_of_ne ht.1 (fun h ↦ by rw [← h] at hnot; exact lt_irrefl _ hnot)
          linarith [hc.1]
        have hlt2 : φ t < φ b := by
          by_contra hnot
          push Not at hnot
          have hsub : Set.Icc a t ⊆ Set.Icc a b := Set.Icc_subset_Icc_right ht_cc.2
          obtain ⟨c, hc, hcb⟩ :=
            intermediate_value_Icc ht.1 (hcont.mono hsub) ⟨le_of_lt hlt, hnot⟩
          have hc_cc : c ∈ Set.Icc a b := hsub hc
          have hcb_eq : c = b := hinj hc_cc hb hcb
          linarith [hc.2, ht.2]
        exact ⟨hle1, hlt2⟩
      · rintro ⟨hu1, hu2⟩
        obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc (le_of_lt hab) hcont ⟨hu1, le_of_lt hu2⟩
        refine ⟨t, ⟨ht.1, lt_of_le_of_ne ht.2 ?_⟩, rfl⟩
        intro htb
        rw [htb] at hu2
        exact lt_irrefl _ hu2
    rw [him]
    exact (uniqueDiffOn_Ico (φ a) (φ b)).uniqueDiffWithinAt ⟨le_rfl, hlt⟩
  · have him : φ '' Set.Ico a b = Set.Ioc (φ b) (φ a) := by
      ext u
      constructor
      · rintro ⟨t, ht, rfl⟩
        have ht_cc : t ∈ Set.Icc a b := ⟨ht.1, le_of_lt ht.2⟩
        have hgt2 : φ b < φ t := by
          by_contra hnot
          push Not at hnot
          have hsub : Set.Icc a t ⊆ Set.Icc a b := Set.Icc_subset_Icc_right ht_cc.2
          obtain ⟨c, hc, hcb⟩ :=
            intermediate_value_Icc' ht.1 (hcont.mono hsub) ⟨hnot, le_of_lt hgt⟩
          have hc_cc : c ∈ Set.Icc a b := hsub hc
          have hcb_eq : c = b := hinj hc_cc hb hcb
          linarith [hc.2, ht.2]
        have hle1 : φ t ≤ φ a := by
          by_contra hnot
          push Not at hnot
          have hsub : Set.Icc t b ⊆ Set.Icc a b := Set.Icc_subset_Icc_left ht.1
          obtain ⟨c, hc, hca⟩ :=
            intermediate_value_Icc' (le_of_lt ht.2) (hcont.mono hsub) ⟨le_of_lt hgt, le_of_lt hnot⟩
          have hc_cc : c ∈ Set.Icc a b := hsub hc
          have hca_eq : c = a := hinj hc_cc ha hca
          have hat : a < t :=
            lt_of_le_of_ne ht.1 (fun h ↦ by rw [← h] at hnot; exact lt_irrefl _ hnot)
          linarith [hc.1]
        exact ⟨hgt2, hle1⟩
      · rintro ⟨hu1, hu2⟩
        obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc' (le_of_lt hab) hcont ⟨le_of_lt hu1, hu2⟩
        refine ⟨t, ⟨ht.1, lt_of_le_of_ne ht.2 ?_⟩, rfl⟩
        intro htb
        rw [htb] at hu1
        exact lt_irrefl _ hu1
    rw [him]
    exact (uniqueDiffOn_Ioc (φ b) (φ a)).uniqueDiffWithinAt ⟨hgt, le_rfl⟩

/-- If `φ` is differentiable on an open interval `I` containing `0` with discrete critical set
`{t ∈ I | deriv φ t = 0}` and possesses a $C^1$ explicit addition formula `R` on
`additionDomain φ I`, then `deriv φ 0 ≠ 0`. -/
theorem deriv_zero_ne_zero_of_isAdditionFormulaOn {I : Set ℝ}
    (hI_open : IsOpen I) (h0 : 0 ∈ I) {φ : ℝ → ℝ}
    (hφ_diff : DifferentiableOn ℝ φ I) (hφ'_disc : IsDiscrete {t ∈ I | deriv φ t = 0})
    {R : ℝ × ℝ → ℝ} (hR_diff : ContDiffOn ℝ 1 R (additionDomain φ I))
    (hR_add : IsAdditionFormulaOn φ I (additionDomain φ I) R) :
    deriv φ 0 ≠ 0 := by
  intro h0_eq
  rw [isAdditionFormulaOn_iff] at hR_add
  obtain ⟨δ₁, hδ₁, hdisc⟩ :=
    exists_ball_inter_eq_singleton_of_isDiscrete hφ'_disc (x := 0) ⟨h0, h0_eq⟩
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.nhds_basis_ball.mem_iff.mp (hI_open.mem_nhds h0)
  set δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hball : Metric.ball (0 : ℝ) δ ⊆ I :=
    (Metric.ball_subset_ball (min_le_right _ _)).trans hball₂
  have hne0 : ∀ t ∈ Metric.ball (0 : ℝ) δ, t ≠ 0 → deriv φ t ≠ 0 := by
    intro t ht ht0 hdt
    exact ht0 (hdisc t (Metric.ball_subset_ball (min_le_left _ _) ht) ⟨hball ht, hdt⟩)
  set r := δ / 4 with hr_def
  have hr : 0 < r := by positivity
  have hseg : Set.Icc (0 : ℝ) r ⊆ Metric.ball (0 : ℝ) δ := by
    intro t ht
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    calc
      t ≤ r := ht.2
      _ = δ / 4 := hr_def
      _ < δ := by linarith
  have hinj : Set.InjOn φ (Set.Icc (0 : ℝ) r) :=
    injOn_Icc_of_deriv_ne_zero_Ioo (hφ_diff.continuousOn.mono (hseg.trans hball))
      (fun t ht ↦ hne0 t (hseg (Set.Ioo_subset_Icc_self ht)) (ne_of_gt ht.1))
  have _huniq_S : UniqueDiffWithinAt ℝ (φ '' Set.Ico (0 : ℝ) r) (φ 0) :=
    uniqueDiffWithinAt_image_Ico hr (hφ_diff.continuousOn.mono (hseg.trans hball)) hinj
  have hr_ball : r ∈ Metric.ball (0 : ℝ) δ := hseg ⟨le_of_lt hr, le_rfl⟩
  have hr_mem : r ∈ I := hball hr_ball
  have hmaps : Set.MapsTo (fun u ↦ (u, φ r)) (φ '' Set.Ico (0 : ℝ) r) (additionDomain φ I) := by
    rintro u ⟨t, ht, rfl⟩
    have ht_ball : t ∈ Metric.ball (0 : ℝ) δ := hseg ⟨ht.1, le_of_lt ht.2⟩
    have htr_ball : t + r ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (by linarith [ht.1])]
      calc
        t + r ≤ r + r := by linarith [ht.2]
        _ = δ / 4 + δ / 4 := by rw [hr_def]
        _ < δ := by linarith
    exact mem_additionDomain_of_mem (hball ht_ball) hr_mem (hball htr_ball)
  have hg_diff :
      DifferentiableWithinAt ℝ (fun u ↦ R (u, φ r)) (φ '' Set.Ico (0 : ℝ) r) (φ 0) := by
    have h1 : DifferentiableOn ℝ (fun u ↦ R (u, φ r)) (φ '' Set.Ico (0 : ℝ) r) :=
      (hR_diff.differentiableOn one_ne_zero).comp
        (differentiableOn_id.prodMk (differentiableOn_const (φ r))) hmaps
    exact h1 (φ 0) ⟨0, ⟨le_rfl, hr⟩, rfl⟩
  set L := derivWithin (fun u ↦ R (u, φ r)) (φ '' Set.Ico (0 : ℝ) r) (φ 0)
  have hg_deriv : HasDerivWithinAt (fun u ↦ R (u, φ r)) L (φ '' Set.Ico (0 : ℝ) r) (φ 0) :=
    hg_diff.hasDerivWithinAt
  have hφ_deriv0 : HasDerivWithinAt φ (deriv φ 0) (Set.Ico (0 : ℝ) r) 0 :=
    (hφ_diff.differentiableAt (hI_open.mem_nhds h0)).hasDerivAt.hasDerivWithinAt
  have hcomp : HasDerivWithinAt (fun t ↦ R (φ t, φ r)) (L * deriv φ 0) (Set.Ico (0 : ℝ) r) 0 :=
    HasDerivWithinAt.comp (0 : ℝ) hg_deriv hφ_deriv0 (Set.mapsTo_image φ (Set.Ico (0 : ℝ) r))
  have hshift : HasDerivWithinAt (fun t ↦ φ (t + r)) (deriv φ r) (Set.Ico (0 : ℝ) r) 0 := by
    have hφ_at_r : HasDerivAt φ (deriv φ r) ((0 : ℝ) + r) := by
      rw [zero_add]
      exact (hφ_diff.differentiableAt (hI_open.mem_nhds hr_mem)).hasDerivAt
    have hd : HasDerivAt (fun t ↦ φ (t + r)) (deriv φ r) 0 := by
      simpa only [Function.comp_def, mul_one] using
        hφ_at_r.comp (0 : ℝ) ((hasDerivAt_id' (0 : ℝ)).add_const r)
    exact hd.hasDerivWithinAt
  have hcongr : Set.EqOn (fun t ↦ φ (t + r)) (fun t ↦ R (φ t, φ r)) (Set.Ico (0 : ℝ) r) := by
    intro t ht
    have ht_ball : t ∈ Metric.ball (0 : ℝ) δ := hseg ⟨ht.1, le_of_lt ht.2⟩
    have htr_ball : t + r ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (by linarith [ht.1])]
      calc
        t + r ≤ r + r := by linarith [ht.2]
        _ = δ / 4 + δ / 4 := by rw [hr_def]
        _ < δ := by linarith
    exact (hR_add t (hball ht_ball) r hr_mem (hball htr_ball)).2.symm
  have hcomp' : HasDerivWithinAt (fun t ↦ φ (t + r)) (L * deriv φ 0) (Set.Ico (0 : ℝ) r) 0 :=
    hcomp.congr hcongr (hcongr ⟨le_rfl, hr⟩)
  have huniq0 : UniqueDiffWithinAt ℝ (Set.Ico (0 : ℝ) r) 0 :=
    (uniqueDiffOn_Ico (0 : ℝ) r) 0 ⟨le_rfl, hr⟩
  have heq_deriv : L * deriv φ 0 = deriv φ r :=
    (hcomp'.derivWithin huniq0).symm.trans (hshift.derivWithin huniq0)
  have hderiv_r_zero : deriv φ r = 0 := by
    rw [← heq_deriv, h0_eq, mul_zero]
  exact hne0 r hr_ball (ne_of_gt hr) hderiv_r_zero

/-! ### Theorem 2.4: Necessary Conditions -/

private theorem partialX_zero_mul_eq_deriv_of_isAdditionFormulaOn {I : Set ℝ}
    (hI_open : IsOpen I) (h0 : 0 ∈ I) {φ : ℝ → ℝ} {φ₀ : ℝ} (hφ0 : φ 0 = φ₀)
    (hφ_diff : DifferentiableOn ℝ φ I) (hφ'0 : deriv φ 0 ≠ 0)
    {R : ℝ × ℝ → ℝ} (hR_diff : ContDiffOn ℝ 1 R (additionDomain φ I))
    (hR_add : IsAdditionFormulaOn φ I (additionDomain φ I) R)
    {τ : ℝ} (hτ : τ ∈ I) :
    partialX R φ₀ (φ τ) * deriv φ 0 = deriv φ τ := by
  rw [isAdditionFormulaOn_iff] at hR_add
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.nhds_basis_ball.mem_iff.mp (hI_open.mem_nhds h0)
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.nhds_basis_ball.mem_iff.mp (hI_open.mem_nhds hτ)
  set δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hball0 : Metric.ball (0 : ℝ) δ ⊆ I :=
    (Metric.ball_subset_ball (min_le_left _ _)).trans hball₁
  have hballτ : ∀ t ∈ Metric.ball (0 : ℝ) δ, t + τ ∈ I := by
    intro t ht
    apply hball₂
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_right]
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
    exact lt_of_lt_of_le ht (min_le_right _ _)
  have him_nhds : φ '' Metric.ball (0 : ℝ) δ ∈ 𝓝 φ₀ := by
    rw [← hφ0]
    exact nhds_mem_image_ball_of_deriv_ne_zero hI_open hφ_diff h0 hφ'0 hδ hball0
  have hmaps : Set.MapsTo (fun u ↦ (u, φ τ)) (φ '' Metric.ball (0 : ℝ) δ) (additionDomain φ I) := by
    rintro u ⟨t, ht, rfl⟩
    exact mem_additionDomain_of_mem (hball0 ht) hτ (hballτ t ht)
  have hg_diff_on : DifferentiableOn ℝ (fun u ↦ R (u, φ τ)) (φ '' Metric.ball (0 : ℝ) δ) :=
    (hR_diff.differentiableOn one_ne_zero).comp
      (differentiableOn_id.prodMk (differentiableOn_const (φ τ))) hmaps
  have hg_diff_at : DifferentiableAt ℝ (fun u ↦ R (u, φ τ)) φ₀ :=
    hg_diff_on.differentiableAt him_nhds
  have hg_deriv : HasDerivAt (fun u ↦ R (u, φ τ)) (partialX R φ₀ (φ τ)) (φ 0) := by
    rw [hφ0, partialX_apply]
    exact hg_diff_at.hasDerivAt
  have hφ_deriv0 : HasDerivAt φ (deriv φ 0) 0 :=
    (hφ_diff.differentiableAt (hI_open.mem_nhds h0)).hasDerivAt
  have hcomp : HasDerivAt (fun t ↦ R (φ t, φ τ)) (partialX R φ₀ (φ τ) * deriv φ 0) 0 :=
    hg_deriv.comp 0 hφ_deriv0
  have hev : (fun t ↦ φ (t + τ)) =ᶠ[𝓝 (0 : ℝ)] (fun t ↦ R (φ t, φ τ)) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with t ht
    exact (hR_add t (hball0 ht) τ hτ (hballτ t ht)).2.symm
  have hshift : HasDerivAt (fun t ↦ φ (t + τ)) (deriv φ τ) 0 := by
    have hφ_at_τ : HasDerivAt φ (deriv φ τ) ((0 : ℝ) + τ) := by
      rw [zero_add]
      exact (hφ_diff.differentiableAt (hI_open.mem_nhds hτ)).hasDerivAt
    simpa only [Function.comp_def, mul_one] using
      hφ_at_τ.comp (0 : ℝ) ((hasDerivAt_id' (0 : ℝ)).add_const τ)
  exact (hcomp.congr_of_eventuallyEq hev).unique hshift

private theorem partialY_zero_mul_eq_deriv_of_isAdditionFormulaOn {I : Set ℝ}
    (hI_open : IsOpen I) (h0 : 0 ∈ I) {φ : ℝ → ℝ} {φ₀ : ℝ} (hφ0 : φ 0 = φ₀)
    (hφ_diff : DifferentiableOn ℝ φ I) (hφ'0 : deriv φ 0 ≠ 0)
    {R : ℝ × ℝ → ℝ} (hR_diff : ContDiffOn ℝ 1 R (additionDomain φ I))
    (hR_add : IsAdditionFormulaOn φ I (additionDomain φ I) R)
    {t : ℝ} (ht : t ∈ I) :
    partialY R (φ t) φ₀ * deriv φ 0 = deriv φ t := by
  rw [isAdditionFormulaOn_iff] at hR_add
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.nhds_basis_ball.mem_iff.mp (hI_open.mem_nhds h0)
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.nhds_basis_ball.mem_iff.mp (hI_open.mem_nhds ht)
  set δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hball0 : Metric.ball (0 : ℝ) δ ⊆ I :=
    (Metric.ball_subset_ball (min_le_left _ _)).trans hball₁
  have hballt : ∀ τ ∈ Metric.ball (0 : ℝ) δ, t + τ ∈ I := by
    intro τ hτ
    apply hball₂
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left]
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hτ
    exact lt_of_lt_of_le hτ (min_le_right _ _)
  have him_nhds : φ '' Metric.ball (0 : ℝ) δ ∈ 𝓝 φ₀ := by
    rw [← hφ0]
    exact nhds_mem_image_ball_of_deriv_ne_zero hI_open hφ_diff h0 hφ'0 hδ hball0
  have hmaps : Set.MapsTo (fun v ↦ (φ t, v)) (φ '' Metric.ball (0 : ℝ) δ) (additionDomain φ I) := by
    rintro v ⟨τ, hτ, rfl⟩
    exact mem_additionDomain_of_mem ht (hball0 hτ) (hballt τ hτ)
  have hg_diff_on : DifferentiableOn ℝ (fun v ↦ R (φ t, v)) (φ '' Metric.ball (0 : ℝ) δ) :=
    (hR_diff.differentiableOn one_ne_zero).comp
      ((differentiableOn_const (φ t)).prodMk differentiableOn_id) hmaps
  have hg_diff_at : DifferentiableAt ℝ (fun v ↦ R (φ t, v)) φ₀ :=
    hg_diff_on.differentiableAt him_nhds
  have hg_deriv : HasDerivAt (fun v ↦ R (φ t, v)) (partialY R (φ t) φ₀) (φ 0) := by
    rw [hφ0, partialY_apply]
    exact hg_diff_at.hasDerivAt
  have hφ_deriv0 : HasDerivAt φ (deriv φ 0) 0 :=
    (hφ_diff.differentiableAt (hI_open.mem_nhds h0)).hasDerivAt
  have hcomp : HasDerivAt (fun τ ↦ R (φ t, φ τ)) (partialY R (φ t) φ₀ * deriv φ 0) 0 :=
    hg_deriv.comp 0 hφ_deriv0
  have hev : (fun τ ↦ φ (t + τ)) =ᶠ[𝓝 (0 : ℝ)] (fun τ ↦ R (φ t, φ τ)) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with τ hτ
    exact (hR_add t ht τ (hball0 hτ) (hballt τ hτ)).2.symm
  have hshift : HasDerivAt (fun τ ↦ φ (t + τ)) (deriv φ t) 0 := by
    have hφ_at_t : HasDerivAt φ (deriv φ t) (t + (0 : ℝ)) := by
      rw [add_zero]
      exact (hφ_diff.differentiableAt (hI_open.mem_nhds ht)).hasDerivAt
    simpa only [Function.comp_def, mul_one] using
      hφ_at_t.comp (0 : ℝ) ((hasDerivAt_id' (0 : ℝ)).const_add t)
  exact (hcomp.congr_of_eventuallyEq hev).unique hshift

/-- **Theorem 2.4**: Necessary conditions for `R : ℝ × ℝ → ℝ` to be a $C^1$
explicit addition formula for `φ : ℝ → ℝ` on an open interval `I` containing `0` with
`φ 0 = φ₀` and discrete critical set `{t ∈ I | deriv φ t = 0}`:
1. Symmetry on `additionDomain φ I`: `R (x, y) = R (y, x)`.
2. Neutral element `φ₀`: `R (φ₀, x) = x` and `R (x, φ₀) = x` for all `x ∈ φ '' I`.
3. Symmetry of first partials at `φ₀`: `partialX R φ₀ z = partialY R z φ₀` for all `z ∈ φ '' I`.
4. Associativity on admissible triples: `R (R (φ t₁, φ t₂), φ t₃) = R (φ t₁, R (φ t₂, φ t₃))`. -/
theorem necessary_conditions {I : Set ℝ}
    (hI_open : IsOpen I) (_hI_conn : I.OrdConnected) (h0 : 0 ∈ I)
    {φ : ℝ → ℝ} {φ₀ : ℝ} (hφ0 : φ 0 = φ₀)
    (hφ_diff : DifferentiableOn ℝ φ I) (hφ'_disc : IsDiscrete {t ∈ I | deriv φ t = 0})
    {R : ℝ × ℝ → ℝ} (hR_diff : ContDiffOn ℝ 1 R (additionDomain φ I))
    (hR_add : IsAdditionFormulaOn φ I (additionDomain φ I) R) :
    (∀ p ∈ additionDomain φ I, (p.2, p.1) ∈ additionDomain φ I ∧ R (p.1, p.2) = R (p.2, p.1)) ∧
      (∀ x ∈ φ '' I,
        (φ₀, x) ∈ additionDomain φ I ∧ (x, φ₀) ∈ additionDomain φ I ∧
          R (φ₀, x) = x ∧ R (x, φ₀) = x) ∧
      (∀ z ∈ φ '' I, partialX R φ₀ z = partialY R z φ₀) ∧
      (∀ t₁ ∈ I, ∀ t₂ ∈ I, ∀ t₃ ∈ I,
        t₁ + t₂ ∈ I → t₂ + t₃ ∈ I → t₁ + t₂ + t₃ ∈ I →
          R (R (φ t₁, φ t₂), φ t₃) = R (φ t₁, R (φ t₂, φ t₃))) := by
  have hR_add' := (isAdditionFormulaOn_iff φ I (additionDomain φ I) R).mp hR_add
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp
    rcases (mem_additionDomain_iff φ I p).mp hp with ⟨t, ht, τ, hτ, h1, h2, htτ⟩
    have hτt : τ + t ∈ I := by rwa [add_comm]
    refine ⟨?_, ?_⟩
    · exact (mem_additionDomain_iff φ I (p.2, p.1)).mpr ⟨τ, hτ, t, ht, h2, h1, hτt⟩
    · rw [← h1, ← h2, (hR_add' t ht τ hτ htτ).2, (hR_add' τ hτ t ht hτt).2, add_comm]
  · rintro x ⟨t, ht, rfl⟩
    have h0t : 0 + t ∈ I := by simpa using ht
    have ht0 : t + 0 ∈ I := by simpa using ht
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← hφ0]
      exact mem_additionDomain_of_mem h0 ht h0t
    · rw [← hφ0]
      exact mem_additionDomain_of_mem ht h0 ht0
    · rw [← hφ0, (hR_add' 0 h0 t ht h0t).2, zero_add]
    · rw [← hφ0, (hR_add' t ht 0 h0 ht0).2, add_zero]
  · have hφ'0 : deriv φ 0 ≠ 0 :=
      deriv_zero_ne_zero_of_isAdditionFormulaOn hI_open h0 hφ_diff hφ'_disc hR_diff hR_add
    rintro z ⟨τ, hτ, rfl⟩
    have hx := partialX_zero_mul_eq_deriv_of_isAdditionFormulaOn
      hI_open h0 hφ0 hφ_diff hφ'0 hR_diff hR_add hτ
    have hy := partialY_zero_mul_eq_deriv_of_isAdditionFormulaOn
      hI_open h0 hφ0 hφ_diff hφ'0 hR_diff hR_add hτ
    exact mul_right_cancel₀ hφ'0 (hx.trans hy.symm)
  · intro t₁ ht₁ t₂ ht₂ t₃ ht₃ ht₁₂ ht₂₃ ht₁₂₃
    have h12 := (hR_add' t₁ ht₁ t₂ ht₂ ht₁₂).2
    have h12_3 := (hR_add' (t₁ + t₂) ht₁₂ t₃ ht₃ ht₁₂₃).2
    have h23 := (hR_add' t₂ ht₂ t₃ ht₃ ht₂₃).2
    have h1_23 := (hR_add' t₁ ht₁ (t₂ + t₃) ht₂₃ (by rwa [← add_assoc])).2
    rw [h12, h12_3, h23, h1_23, add_assoc]

/-! ### Corollary 2.5: First-Order PDE and Autonomous IVP -/

/-- Autonomous initial value problem component of Corollary 2.5:
under the hypotheses of Theorem 2.4, `φ` satisfies
`deriv φ t = partialX R φ₀ (φ t) * deriv φ 0 = partialY R (φ t) φ₀ * deriv φ 0` on `I`. -/
theorem additionFormula_ivp {I : Set ℝ}
    (hI_open : IsOpen I) (h0 : 0 ∈ I)
    {φ : ℝ → ℝ} {φ₀ : ℝ} (hφ0 : φ 0 = φ₀)
    (hφ_diff : DifferentiableOn ℝ φ I) (hφ'_disc : IsDiscrete {t ∈ I | deriv φ t = 0})
    {R : ℝ × ℝ → ℝ} (hR_diff : ContDiffOn ℝ 1 R (additionDomain φ I))
    (hR_add : IsAdditionFormulaOn φ I (additionDomain φ I) R) :
    ∀ t ∈ I,
      deriv φ t = partialX R φ₀ (φ t) * deriv φ 0 ∧
        deriv φ t = partialY R (φ t) φ₀ * deriv φ 0 := by
  have hφ'0 : deriv φ 0 ≠ 0 :=
    deriv_zero_ne_zero_of_isAdditionFormulaOn hI_open h0 hφ_diff hφ'_disc hR_diff hR_add
  intro t ht
  exact ⟨(partialX_zero_mul_eq_deriv_of_isAdditionFormulaOn
      hI_open h0 hφ0 hφ_diff hφ'0 hR_diff hR_add ht).symm,
    (partialY_zero_mul_eq_deriv_of_isAdditionFormulaOn
      hI_open h0 hφ0 hφ_diff hφ'0 hR_diff hR_add ht).symm⟩

private theorem partialX_mul_deriv_eq_deriv_add {I : Set ℝ}
    (hI_open : IsOpen I) {φ : ℝ → ℝ} (hφ_diff : DifferentiableOn ℝ φ I)
    {U : Set (ℝ × ℝ)} (hU_open : IsOpen U) (hDU : additionDomain φ I ⊆ U)
    {R : ℝ × ℝ → ℝ} (hR_diff : ContDiffOn ℝ 1 R U)
    (hR_add : IsAdditionFormulaOn φ I (additionDomain φ I) R)
    {t τ : ℝ} (ht : t ∈ I) (hτ : τ ∈ I) (htτ : t + τ ∈ I) :
    partialX R (φ t) (φ τ) * deriv φ t = deriv φ (t + τ) := by
  have hR_add' := (isAdditionFormulaOn_iff φ I (additionDomain φ I) R).mp hR_add
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.nhds_basis_ball.mem_iff.mp (hI_open.mem_nhds ht)
  obtain ⟨δ₃, hδ₃, hball₃⟩ := Metric.nhds_basis_ball.mem_iff.mp (hI_open.mem_nhds htτ)
  set δ := min δ₁ δ₃
  have hδ : 0 < δ := lt_min hδ₁ hδ₃
  have hp : (φ t, φ τ) ∈ U := hDU (mem_additionDomain_of_mem ht hτ htτ)
  have hderiv_t : HasDerivAt φ (deriv φ t) t :=
    (hφ_diff.differentiableAt (hI_open.mem_nhds ht)).hasDerivAt
  have hderiv_tτ : HasDerivAt φ (deriv φ (t + τ)) (t + τ) :=
    (hφ_diff.differentiableAt (hI_open.mem_nhds htτ)).hasDerivAt
  have hlhs_comp : HasDerivAt (fun s ↦ R (φ s, φ τ))
      (partialX R (φ t) (φ τ) * deriv φ t + partialY R (φ t) (φ τ) * 0) t :=
    hasDerivAt_comp_prod hU_open hR_diff hp hderiv_t (hasDerivAt_const t (φ τ))
  have hlhs_ev : (fun s ↦ φ (s + τ)) =ᶠ[𝓝 t] (fun s ↦ R (φ s, φ τ)) := by
    filter_upwards [Metric.ball_mem_nhds t hδ] with s hs
    have hs_mem : s ∈ I := hball₁ (Metric.ball_subset_ball (min_le_left _ _) hs)
    have hsτ_mem : s + τ ∈ I := by
      apply hball₃
      rw [Metric.mem_ball, Real.dist_eq, add_sub_add_right_eq_sub]
      rw [Metric.mem_ball, Real.dist_eq] at hs
      exact lt_of_lt_of_le hs (min_le_right _ _)
    exact (hR_add' s hs_mem τ hτ hsτ_mem).2.symm
  have hlhs_shift : HasDerivAt (fun s ↦ φ (s + τ)) (deriv φ (t + τ)) t := by
    simpa only [Function.comp_def, mul_one] using
      hderiv_tτ.comp t ((hasDerivAt_id' t).add_const τ)
  have h := (hlhs_comp.congr_of_eventuallyEq hlhs_ev).unique hlhs_shift
  simpa using h

private theorem partialY_mul_deriv_eq_deriv_add {I : Set ℝ}
    (hI_open : IsOpen I) {φ : ℝ → ℝ} (hφ_diff : DifferentiableOn ℝ φ I)
    {U : Set (ℝ × ℝ)} (hU_open : IsOpen U) (hDU : additionDomain φ I ⊆ U)
    {R : ℝ × ℝ → ℝ} (hR_diff : ContDiffOn ℝ 1 R U)
    (hR_add : IsAdditionFormulaOn φ I (additionDomain φ I) R)
    {t τ : ℝ} (ht : t ∈ I) (hτ : τ ∈ I) (htτ : t + τ ∈ I) :
    partialY R (φ t) (φ τ) * deriv φ τ = deriv φ (t + τ) := by
  have hR_add' := (isAdditionFormulaOn_iff φ I (additionDomain φ I) R).mp hR_add
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.nhds_basis_ball.mem_iff.mp (hI_open.mem_nhds hτ)
  obtain ⟨δ₃, hδ₃, hball₃⟩ := Metric.nhds_basis_ball.mem_iff.mp (hI_open.mem_nhds htτ)
  set δ := min δ₂ δ₃
  have hδ : 0 < δ := lt_min hδ₂ hδ₃
  have hp : (φ t, φ τ) ∈ U := hDU (mem_additionDomain_of_mem ht hτ htτ)
  have hderiv_τ : HasDerivAt φ (deriv φ τ) τ :=
    (hφ_diff.differentiableAt (hI_open.mem_nhds hτ)).hasDerivAt
  have hderiv_tτ : HasDerivAt φ (deriv φ (t + τ)) (t + τ) :=
    (hφ_diff.differentiableAt (hI_open.mem_nhds htτ)).hasDerivAt
  have hrhs_comp : HasDerivAt (fun s ↦ R (φ t, φ s))
      (partialX R (φ t) (φ τ) * 0 + partialY R (φ t) (φ τ) * deriv φ τ) τ :=
    hasDerivAt_comp_prod hU_open hR_diff hp (hasDerivAt_const τ (φ t)) hderiv_τ
  have hrhs_ev : (fun s ↦ φ (t + s)) =ᶠ[𝓝 τ] (fun s ↦ R (φ t, φ s)) := by
    filter_upwards [Metric.ball_mem_nhds τ hδ] with s hs
    have hs_mem : s ∈ I := hball₂ (Metric.ball_subset_ball (min_le_left _ _) hs)
    have hts_mem : t + s ∈ I := by
      apply hball₃
      rw [Metric.mem_ball, Real.dist_eq, add_sub_add_left_eq_sub]
      rw [Metric.mem_ball, Real.dist_eq] at hs
      exact lt_of_lt_of_le hs (min_le_right _ _)
    exact (hR_add' t ht s hs_mem hts_mem).2.symm
  have hrhs_shift : HasDerivAt (fun s ↦ φ (t + s)) (deriv φ (t + τ)) τ := by
    simpa only [Function.comp_def, mul_one] using
      hderiv_tτ.comp τ ((hasDerivAt_id' τ).const_add t)
  have h := (hrhs_comp.congr_of_eventuallyEq hrhs_ev).unique hrhs_shift
  simpa using h

/-- **Corollary 2.5**: If `φ : ℝ → ℝ` is
differentiable on an open set `I` containing `0` with `φ 0 = φ₀` and has an explicit addition
formula `R` on `additionDomain φ I` extending to a $C^1$ function on an open neighborhood `U` of
`additionDomain φ I`, then `R` satisfies the first-order partial differential equation
`partialX R (φ t) (φ τ) * deriv φ t = partialY R (φ t) (φ τ) * deriv φ τ`
and `φ` solves the autonomous initial value problem
`deriv φ t = partialX R φ₀ (φ t) * deriv φ 0 = partialY R (φ t) φ₀ * deriv φ 0` with `φ 0 = φ₀`. -/
theorem additionFormula_pde_and_ivp {I : Set ℝ}
    (hI_open : IsOpen I) (h0 : 0 ∈ I) {φ : ℝ → ℝ} {φ₀ : ℝ} (hφ0 : φ 0 = φ₀)
    (hφ_diff : DifferentiableOn ℝ φ I) {U : Set (ℝ × ℝ)} (hU_open : IsOpen U)
    (hDU : additionDomain φ I ⊆ U) {R : ℝ × ℝ → ℝ} (hR_diff : ContDiffOn ℝ 1 R U)
    (hR_add : IsAdditionFormulaOn φ I (additionDomain φ I) R) :
    (∀ t ∈ I, ∀ τ ∈ I, t + τ ∈ I →
      partialX R (φ t) (φ τ) * deriv φ t = partialY R (φ t) (φ τ) * deriv φ τ) ∧
      (∀ t ∈ I,
        deriv φ t = partialX R φ₀ (φ t) * deriv φ 0 ∧
          deriv φ t = partialY R (φ t) φ₀ * deriv φ 0) := by
  refine ⟨?_, ?_⟩
  · intro t ht τ hτ htτ
    exact (partialX_mul_deriv_eq_deriv_add hI_open hφ_diff hU_open hDU hR_diff hR_add
        ht hτ htτ).trans
      (partialY_mul_deriv_eq_deriv_add hI_open hφ_diff hU_open hDU hR_diff hR_add
        ht hτ htτ).symm
  · intro t ht
    have h0t : 0 + t ∈ I := by simpa using ht
    have ht0 : t + 0 ∈ I := by simpa using ht
    have h1 := partialX_mul_deriv_eq_deriv_add hI_open hφ_diff hU_open hDU hR_diff hR_add
      h0 ht h0t
    have h2 := partialY_mul_deriv_eq_deriv_add hI_open hφ_diff hU_open hDU hR_diff hR_add
      ht h0 ht0
    rw [hφ0, zero_add] at h1
    rw [hφ0, add_zero] at h2
    exact ⟨h1.symm, h2.symm⟩

/-- Specialization of `additionFormula_pde_and_ivp` when `additionDomain φ I` itself is open. -/
theorem additionFormula_pde_and_ivp_of_isOpen {I : Set ℝ}
    (hI_open : IsOpen I) (h0 : 0 ∈ I) {φ : ℝ → ℝ} {φ₀ : ℝ} (hφ0 : φ 0 = φ₀)
    (hφ_diff : DifferentiableOn ℝ φ I) (hD_open : IsOpen (additionDomain φ I))
    {R : ℝ × ℝ → ℝ} (hR_diff : ContDiffOn ℝ 1 R (additionDomain φ I))
    (hR_add : IsAdditionFormulaOn φ I (additionDomain φ I) R) :
    (∀ t ∈ I, ∀ τ ∈ I, t + τ ∈ I →
      partialX R (φ t) (φ τ) * deriv φ t = partialY R (φ t) (φ τ) * deriv φ τ) ∧
      (∀ t ∈ I,
        deriv φ t = partialX R φ₀ (φ t) * deriv φ 0 ∧
          deriv φ t = partialY R (φ t) φ₀ * deriv φ 0) :=
  additionFormula_pde_and_ivp hI_open h0 hφ0 hφ_diff hD_open (Set.Subset.refl _) hR_diff hR_add

/-! ### Theorem 2.7: Sufficient Conditions -/

private theorem locallyLipschitzOn_partialX_slice {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) {R : ℝ × ℝ → ℝ} (hR : ContDiffOn ℝ 2 R U) (x₀ : ℝ) :
    LocallyLipschitzOn {z : ℝ | (x₀, z) ∈ U} (fun z ↦ partialX R x₀ z) := by
  have hV_open : IsOpen {z : ℝ | (x₀, z) ∈ U} :=
    hU.preimage (continuous_const.prodMk continuous_id)
  have hpx_cd : ContDiffOn ℝ 1 (fun z ↦ partialX R x₀ z) {z : ℝ | (x₀, z) ∈ U} :=
    (contDiffOn_partialX hU hR).comp
      ((contDiff_const.prodMk contDiff_id).contDiffOn) (fun _ hz ↦ hz)
  intro z hz
  obtain ⟨K, t, ht, hlip⟩ := (hpx_cd.contDiffAt (hV_open.mem_nhds hz)).exists_lipschitzOnWith
  exact ⟨K, t, nhdsWithin_le_nhds ht, hlip⟩

private theorem mem_ordConnected_zero_mul {I : Set ℝ}
    (hI_conn : I.OrdConnected) (h0 : 0 ∈ I) {u s : ℝ} (hu : u ∈ I) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    s * u ∈ I := by
  rcases le_total 0 u with hu0 | hu0
  · apply hI_conn.out h0 hu
    exact ⟨mul_nonneg hs.1 hu0, by nlinarith [hs.2]⟩
  · apply hI_conn.out hu h0
    exact ⟨by nlinarith [hs.2], mul_nonpos_of_nonneg_of_nonpos hs.1 hu0⟩

/-- **Theorem 2.7 (Addition Law along any IVP Solution)**:
Let `R : ℝ × ℝ → ℝ` be a $C^2$ symmetric function on an open set `U ⊆ ℝ × ℝ` with `(x₀, x₀) ∈ U`
satisfying:
1. `R (x₀, z) = z` and `R (z, x₀) = z`,
2. `partialX R x₀ z = partialY R z x₀`,
3. `partialX R a b * partialX R x₀ a = partialX R x₀ (R (a, b))` and
   `partialY R a b * partialY R b x₀ = partialY R (R (a, b)) x₀`.

Then any solution `x : ℝ → ℝ` of `HasDerivAt x (partialX R x₀ (x t)) t` on an open interval `I`
containing `0` with `x 0 = x₀` and `∀ t ∈ I, (x₀, x t) ∈ U` satisfies `x (t + τ) = R (x t, x τ)`
for all `t, τ ∈ I` with `t + τ ∈ I` and `∀ s ∈ Set.Icc (0 : ℝ) 1, (x (s * t), x (s * τ)) ∈ U`. -/
theorem sufficient_conditions_additionFormula_of_sol {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) {R : ℝ × ℝ → ℝ} (hR : ContDiffOn ℝ 2 R U)
    (hR_symm : ∀ p ∈ U, (p.2, p.1) ∈ U ∧ R (p.1, p.2) = R (p.2, p.1))
    {x₀ : ℝ} (hx₀ : (x₀, x₀) ∈ U)
    (h_id : ∀ z, ((x₀, z) ∈ U → R (x₀, z) = z) ∧ ((z, x₀) ∈ U → R (z, x₀) = z))
    (h_px_py : ∀ z, (x₀, z) ∈ U → (z, x₀) ∈ U → partialX R x₀ z = partialY R z x₀)
    (h_chain : ∀ a b, (a, b) ∈ U → (x₀, a) ∈ U → (x₀, R (a, b)) ∈ U →
      (b, x₀) ∈ U → (R (a, b), x₀) ∈ U →
        partialX R a b * partialX R x₀ a = partialX R x₀ (R (a, b)) ∧
          partialY R a b * partialY R b x₀ = partialY R (R (a, b)) x₀)
    {I : Set ℝ} (_hI_open : IsOpen I) (hI_conn : I.OrdConnected) (h0 : 0 ∈ I)
    {x : ℝ → ℝ} (hx0 : x 0 = x₀)
    (hx_ode : ∀ t ∈ I, HasDerivAt x (partialX R x₀ (x t)) t)
    (hx_mem : ∀ t ∈ I, (x₀, x t) ∈ U)
    {t τ : ℝ} (ht : t ∈ I) (hτ : τ ∈ I) (htτ : t + τ ∈ I)
    (h_seg : ∀ s ∈ Set.Icc (0 : ℝ) 1, (x (s * t), x (s * τ)) ∈ U) :
    x (t + τ) = R (x t, x τ) := by
  let V : Set ℝ := {z : ℝ | (x₀, z) ∈ U}
  have hV_open : IsOpen V := hU.preimage (continuous_const.prodMk continuous_id)
  let φ : ℝ → ℝ := fun s ↦ x (s * (t + τ))
  let ψ : ℝ → ℝ := fun s ↦ R (x (s * t), x (s * τ))
  have hφ0 : φ 0 = x₀ := by simp [φ, hx0]
  have hψ0 : ψ 0 = x₀ := by
    simp only [ψ, zero_mul, hx0]
    exact (h_id x₀).1 hx₀
  have hφ_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt φ (partialX R x₀ (φ s) * (t + τ)) s := by
    intro s hs
    have hmemI : s * (t + τ) ∈ I := mem_ordConnected_zero_mul hI_conn h0 htτ hs
    have hmul : HasDerivAt (fun u ↦ u * (t + τ)) (1 * (t + τ)) s :=
      (hasDerivAt_id' s).mul_const (t + τ)
    simpa only [φ, Function.comp_def, one_mul] using (hx_ode (s * (t + τ)) hmemI).comp s hmul
  have hφ_cont : ContinuousOn φ (Set.Icc (0 : ℝ) 1) :=
    fun s hs ↦ (hφ_deriv s hs).continuousAt.continuousWithinAt
  have hψ_cont : ContinuousOn ψ (Set.Icc (0 : ℝ) 1) := by
    have hxt : ContinuousOn (fun s ↦ x (s * t)) (Set.Icc (0 : ℝ) 1) := by
      intro s hs
      have hmemI : s * t ∈ I := mem_ordConnected_zero_mul hI_conn h0 ht hs
      have hmul : HasDerivAt (fun u ↦ u * t) (1 * t) s := (hasDerivAt_id' s).mul_const t
      exact ((hx_ode (s * t) hmemI).comp s hmul).continuousAt.continuousWithinAt
    have hxτ : ContinuousOn (fun s ↦ x (s * τ)) (Set.Icc (0 : ℝ) 1) := by
      intro s hs
      have hmemI : s * τ ∈ I := mem_ordConnected_zero_mul hI_conn h0 hτ hs
      have hmul : HasDerivAt (fun u ↦ u * τ) (1 * τ) s := (hasDerivAt_id' s).mul_const τ
      exact ((hx_ode (s * τ) hmemI).comp s hmul).continuousAt.continuousWithinAt
    exact (hR.of_le one_le_two).continuousOn.comp (hxt.prodMk hxτ) h_seg
  have hψ_deriv_of_mem : ∀ s ∈ Set.Icc (0 : ℝ) 1, ψ s ∈ V →
      HasDerivAt ψ (partialX R x₀ (ψ s) * (t + τ)) s := by
    intro s hs hψV
    have hst_I : s * t ∈ I := mem_ordConnected_zero_mul hI_conn h0 ht hs
    have hsτ_I : s * τ ∈ I := mem_ordConnected_zero_mul hI_conn h0 hτ hs
    have hd1 : HasDerivAt (fun u ↦ x (u * t)) (partialX R x₀ (x (s * t)) * t) s := by
      simpa only [Function.comp_def, one_mul] using
        (hx_ode (s * t) hst_I).comp s ((hasDerivAt_id' s).mul_const t)
    have hd2 : HasDerivAt (fun u ↦ x (u * τ)) (partialX R x₀ (x (s * τ)) * τ) s := by
      simpa only [Function.comp_def, one_mul] using
        (hx_ode (s * τ) hsτ_I).comp s ((hasDerivAt_id' s).mul_const τ)
    have hcomp := hasDerivAt_comp_prod hU (hR.of_le one_le_two) (h_seg s hs) hd1 hd2
    have h0a : (x₀, x (s * t)) ∈ U := hx_mem (s * t) hst_I
    have h0b : (x₀, x (s * τ)) ∈ U := hx_mem (s * τ) hsτ_I
    have hb0 : (x (s * τ), x₀) ∈ U := (hR_symm _ h0b).1
    have h0ψ : (x₀, ψ s) ∈ U := hψV
    have hψ0_mem : (ψ s, x₀) ∈ U := (hR_symm _ h0ψ).1
    have hpy_b : partialX R x₀ (x (s * τ)) = partialY R (x (s * τ)) x₀ := h_px_py _ h0b hb0
    have hpy_ψ : partialX R x₀ (ψ s) = partialY R (ψ s) x₀ := h_px_py _ h0ψ hψ0_mem
    obtain ⟨hc1, hc2⟩ := h_chain (x (s * t)) (x (s * τ)) (h_seg s hs) h0a h0ψ hb0 hψ0_mem
    have hcalc : partialX R (x (s * t)) (x (s * τ)) * (partialX R x₀ (x (s * t)) * t) +
        partialY R (x (s * t)) (x (s * τ)) * (partialX R x₀ (x (s * τ)) * τ) =
          partialX R x₀ (ψ s) * (t + τ) := by
      rw [hpy_b]
      calc
        partialX R (x (s * t)) (x (s * τ)) * (partialX R x₀ (x (s * t)) * t) +
            partialY R (x (s * t)) (x (s * τ)) * (partialY R (x (s * τ)) x₀ * τ)
          = (partialX R (x (s * t)) (x (s * τ)) * partialX R x₀ (x (s * t))) * t +
              (partialY R (x (s * t)) (x (s * τ)) * partialY R (x (s * τ)) x₀) * τ := by ring
        _ = partialX R x₀ (ψ s) * t + partialY R (ψ s) x₀ * τ := by rw [hc1, hc2]
        _ = partialX R x₀ (ψ s) * t + partialX R x₀ (ψ s) * τ := by rw [← hpy_ψ]
        _ = partialX R x₀ (ψ s) * (t + τ) := by ring
    rwa [hcalc] at hcomp
  let K₀ : Set ℝ := φ '' Set.Icc (0 : ℝ) 1
  have hK₀_comp : IsCompact K₀ := isCompact_Icc.image_of_continuousOn hφ_cont
  have hK₀_sub : K₀ ⊆ V := by
    rintro _ ⟨s, hs, rfl⟩
    exact hx_mem (s * (t + τ)) (mem_ordConnected_zero_mul hI_conn h0 htτ hs)
  obtain ⟨δ, hδ, hthick⟩ := hK₀_comp.exists_thickening_subset_open hV_open hK₀_sub
  let C : Set ℝ := Metric.cthickening (δ / 2) K₀
  have hC_comp : IsCompact C := hK₀_comp.cthickening
  have hC_sub : C ⊆ V :=
    (Metric.cthickening_subset_thickening' hδ (half_lt_self hδ) K₀).trans hthick
  have hloc : LocallyLipschitzOn V (fun z ↦ partialX R x₀ z) :=
    locallyLipschitzOn_partialX_slice hU hR x₀
  obtain ⟨L, hL⟩ := (hloc.mono hC_sub).exists_lipschitzOnWith_of_compact hC_comp
  let K_ode : ℝ≥0 := ‖t + τ‖₊ * L
  have hv_lip : LipschitzOnWith K_ode (fun z ↦ partialX R x₀ z * (t + τ)) C := by
    refine LipschitzOnWith.of_dist_le_mul fun z₁ hz₁ z₂ hz₂ ↦ ?_
    have h1 : dist (partialX R x₀ z₁) (partialX R x₀ z₂) ≤ (L : ℝ) * dist z₁ z₂ :=
      hL.dist_le_mul z₁ hz₁ z₂ hz₂
    calc
      dist (partialX R x₀ z₁ * (t + τ)) (partialX R x₀ z₂ * (t + τ))
        = |partialX R x₀ z₁ - partialX R x₀ z₂| * |t + τ| := by
            rw [Real.dist_eq, ← sub_mul, abs_mul]
      _ = dist (partialX R x₀ z₁) (partialX R x₀ z₂) * |t + τ| := by rw [Real.dist_eq]
      _ ≤ ((L : ℝ) * dist z₁ z₂) * |t + τ| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      _ = (K_ode : ℝ) * dist z₁ z₂ := by
            dsimp [K_ode]
            ring
  have h_eq_on_of_all_lt : ∀ b ∈ Set.Icc (0 : ℝ) 1,
      (∀ s ∈ Set.Ico (0 : ℝ) b, dist (ψ s) (φ s) < δ / 2) →
      Set.EqOn φ ψ (Set.Icc (0 : ℝ) b) := by
    intro b hb hlt
    have hψ_C : ∀ s ∈ Set.Ico (0 : ℝ) b, ψ s ∈ C := by
      intro s hs
      have hs_cc : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.le.trans hb.2⟩
      have hφ_K₀ : φ s ∈ K₀ := ⟨s, hs_cc, rfl⟩
      rw [Metric.mem_cthickening_iff]
      calc
        Metric.infEDist (ψ s) K₀ ≤ edist (ψ s) (φ s) := Metric.infEDist_le_edist_of_mem hφ_K₀
        _ = ENNReal.ofReal (dist (ψ s) (φ s)) := edist_dist (ψ s) (φ s)
        _ ≤ ENNReal.ofReal (δ / 2) := ENNReal.ofReal_le_ofReal (hlt s hs).le
    exact ODE_solution_unique_of_mem_Icc_right (fun _ _ ↦ hv_lip)
      (hφ_cont.mono (Set.Icc_subset_Icc_right hb.2))
      (fun s hs ↦ (hφ_deriv s ⟨hs.1, hs.2.le.trans hb.2⟩).hasDerivWithinAt)
      (fun s hs ↦ Metric.self_subset_cthickening (δ := δ / 2) (E := K₀)
        ⟨s, ⟨hs.1, hs.2.le.trans hb.2⟩, rfl⟩)
      (hψ_cont.mono (Set.Icc_subset_Icc_right hb.2))
      (fun s hs ↦ (hψ_deriv_of_mem s ⟨hs.1, hs.2.le.trans hb.2⟩
        (hC_sub (hψ_C s hs))).hasDerivWithinAt)
      hψ_C
      (hφ0.trans hψ0.symm)
  let S_bad : Set ℝ := {s ∈ Set.Icc (0 : ℝ) 1 | δ / 2 ≤ dist (ψ s) (φ s)}
  have hS_bad_closed : IsClosed S_bad :=
    (continuous_dist.comp_continuousOn (hψ_cont.prodMk hφ_cont)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Ici
  have hS_bad_comp : IsCompact S_bad :=
    isCompact_Icc.of_isClosed_subset hS_bad_closed (fun _ h ↦ h.1)
  have hS_bad_bdd : BddBelow S_bad := ⟨0, fun _ h ↦ h.1.1⟩
  have h_not_ne : ¬ S_bad.Nonempty := by
    intro hne
    set s₀ := sInf S_bad
    have hs₀ : s₀ ∈ S_bad := hS_bad_comp.sInf_mem hne
    have hs₀_ne0 : s₀ ≠ 0 := by
      intro h0_eq
      have hdist0 : dist (ψ 0) (φ 0) = 0 := by rw [hφ0, hψ0, dist_self]
      have hge := hs₀.2
      rw [h0_eq, hdist0] at hge
      linarith
    have hs₀_pos : 0 < s₀ := lt_of_le_of_ne hs₀.1.1 (Ne.symm hs₀_ne0)
    have hlt_s₀ : ∀ s ∈ Set.Ico (0 : ℝ) s₀, dist (ψ s) (φ s) < δ / 2 := by
      intro s hs
      by_contra hnot
      push Not at hnot
      have hs_bad : s ∈ S_bad := ⟨⟨hs.1, hs.2.le.trans hs₀.1.2⟩, hnot⟩
      exact not_lt_of_ge (csInf_le hS_bad_bdd hs_bad) hs.2
    have heq_s₀ : φ s₀ = ψ s₀ :=
      h_eq_on_of_all_lt s₀ hs₀.1 hlt_s₀ ⟨le_of_lt hs₀_pos, le_rfl⟩
    have hge := hs₀.2
    rw [heq_s₀, dist_self] at hge
    linarith
  have hlt_1 : ∀ s ∈ Set.Ico (0 : ℝ) 1, dist (ψ s) (φ s) < δ / 2 := by
    intro s hs
    by_contra hnot
    push Not at hnot
    exact h_not_ne ⟨s, ⟨hs.1, hs.2.le⟩, hnot⟩
  have h1 := h_eq_on_of_all_lt 1 ⟨zero_le_one, le_rfl⟩ hlt_1 ⟨zero_le_one, le_rfl⟩
  simpa only [φ, ψ, one_mul] using h1

/-- **Theorem 2.7 (Local Existence and Explicit Addition Formula)**: Under the hypotheses of
`sufficient_conditions_additionFormula_of_sol`, there
exists `δ > 0` and a local solution `x : ℝ → ℝ` on `Set.Ioo (-δ) δ` to
`HasDerivAt x (partialX R x₀ (x t)) t` with `x 0 = x₀` and `∀ t ∈ Set.Ioo (-δ) δ, (x₀, x t) ∈ U`,
together with a subinterval `Set.Ioo (-δ') δ'` (`0 < δ'` and `δ' ≤ δ`) on which `R` is an
explicit addition formula for `x` (`IsAdditionFormulaOn x (Set.Ioo (-δ') δ') U R`). -/
theorem sufficient_conditions_ivp {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) {R : ℝ × ℝ → ℝ} (hR : ContDiffOn ℝ 2 R U)
    (hR_symm : ∀ p ∈ U, (p.2, p.1) ∈ U ∧ R (p.1, p.2) = R (p.2, p.1))
    {x₀ : ℝ} (hx₀ : (x₀, x₀) ∈ U)
    (h_id : ∀ z, ((x₀, z) ∈ U → R (x₀, z) = z) ∧ ((z, x₀) ∈ U → R (z, x₀) = z))
    (h_px_py : ∀ z, (x₀, z) ∈ U → (z, x₀) ∈ U → partialX R x₀ z = partialY R z x₀)
    (h_chain : ∀ a b, (a, b) ∈ U → (x₀, a) ∈ U → (x₀, R (a, b)) ∈ U →
      (b, x₀) ∈ U → (R (a, b), x₀) ∈ U →
        partialX R a b * partialX R x₀ a = partialX R x₀ (R (a, b)) ∧
          partialY R a b * partialY R b x₀ = partialY R (R (a, b)) x₀) :
    ∃ δ > 0, ∃ x : ℝ → ℝ,
      x 0 = x₀ ∧
      (∀ t ∈ Set.Ioo (-δ) δ, HasDerivAt x (partialX R x₀ (x t)) t) ∧
      (∀ t ∈ Set.Ioo (-δ) δ, (x₀, x t) ∈ U) ∧
      (∀ t ∈ Set.Ioo (-δ) δ, ∀ τ ∈ Set.Ioo (-δ) δ, t + τ ∈ Set.Ioo (-δ) δ →
        (∀ s ∈ Set.Icc (0 : ℝ) 1, (x (s * t), x (s * τ)) ∈ U) →
          x (t + τ) = R (x t, x τ)) ∧
      ∃ δ' > 0, δ' ≤ δ ∧ IsAdditionFormulaOn x (Set.Ioo (-δ') δ') U R := by
  let V : Set ℝ := {z : ℝ | (x₀, z) ∈ U}
  have hV_open : IsOpen V := hU.preimage (continuous_const.prodMk continuous_id)
  have hpx_cd : ContDiffOn ℝ 1 (fun z ↦ partialX R x₀ z) V :=
    (contDiffOn_partialX hU hR).comp
      ((contDiff_const.prodMk contDiff_id).contDiffOn) (fun _ hz ↦ hz)
  have hf_at : ContDiffAt ℝ 1 (fun z ↦ partialX R x₀ z) x₀ :=
    hpx_cd.contDiffAt (hV_open.mem_nhds hx₀)
  obtain ⟨x, hx0, ε, hε, hx_ode_ε⟩ :=
    hf_at.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ (0 : ℝ)
  have hx_cont0 : ContinuousAt x 0 :=
    (hx_ode_ε 0 (by simp [hε])).continuousAt
  have hx_preV : x ⁻¹' V ∈ 𝓝 (0 : ℝ) := by
    apply hx_cont0.preimage_mem_nhds
    rw [hx0]
    exact hV_open.mem_nhds hx₀
  obtain ⟨η, hη, hball_η⟩ := Metric.nhds_basis_ball.mem_iff.mp hx_preV
  set δ := min ε η
  have hδ : 0 < δ := lt_min hε hη
  have hI_open : IsOpen (Set.Ioo (-δ) δ) := isOpen_Ioo
  have hI_conn : (Set.Ioo (-δ) δ).OrdConnected := Set.ordConnected_Ioo
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-δ) δ := ⟨by linarith, hδ⟩
  have hx_ode : ∀ t ∈ Set.Ioo (-δ) δ, HasDerivAt x (partialX R x₀ (x t)) t := by
    intro t ht
    apply hx_ode_ε t
    constructor <;> linarith [ht.1, ht.2, min_le_left ε η]
  have hx_mem : ∀ t ∈ Set.Ioo (-δ) δ, (x₀, x t) ∈ U := by
    intro t ht
    apply hball_η
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    constructor <;> linarith [ht.1, ht.2, min_le_right ε η]
  refine ⟨δ, hδ, x, hx0, hx_ode, hx_mem, ?_, ?_⟩
  · intro t ht τ hτ htτ h_seg
    exact sufficient_conditions_additionFormula_of_sol hU hR hR_symm hx₀ h_id h_px_py h_chain
      hI_open hI_conn h0_mem hx0 hx_ode hx_mem ht hτ htτ h_seg
  · obtain ⟨r, hr, hball_U⟩ := Metric.nhds_basis_ball.mem_iff.mp (hU.mem_nhds hx₀)
    have hrect_U : Metric.ball x₀ (r / 2) ×ˢ Metric.ball x₀ (r / 2) ⊆ U := by
      rintro ⟨a, b⟩ ⟨ha, hb⟩
      apply hball_U
      rw [Metric.mem_ball, Real.dist_eq] at ha hb
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact max_lt (by linarith) (by linarith)
    have hx_pre_ball : x ⁻¹' Metric.ball x₀ (r / 2) ∈ 𝓝 (0 : ℝ) := by
      apply hx_cont0.preimage_mem_nhds
      rw [hx0]
      exact Metric.ball_mem_nhds x₀ (half_pos hr)
    obtain ⟨η', hη', hball_η'⟩ := Metric.nhds_basis_ball.mem_iff.mp hx_pre_ball
    set δ' := min (δ / 2) (η' / 2)
    have hδ' : 0 < δ' := lt_min (half_pos hδ) (half_pos hη')
    have hδ'_le : δ' ≤ δ := le_trans (min_le_left _ _) (half_le_self hδ.le)
    refine ⟨δ', hδ', hδ'_le, ?_⟩
    rw [isAdditionFormulaOn_iff]
    intro t ht τ hτ _htτ
    have ht_I : t ∈ Set.Ioo (-δ) δ := by
      constructor <;> linarith [ht.1, ht.2, min_le_left (δ / 2) (η' / 2)]
    have hτ_I : τ ∈ Set.Ioo (-δ) δ := by
      constructor <;> linarith [hτ.1, hτ.2, min_le_left (δ / 2) (η' / 2)]
    have htτ_I : t + τ ∈ Set.Ioo (-δ) δ := by
      constructor <;> linarith [ht.1, ht.2, hτ.1, hτ.2, min_le_left (δ / 2) (η' / 2)]
    have h_seg : ∀ s ∈ Set.Icc (0 : ℝ) 1, (x (s * t), x (s * τ)) ∈ U := by
      intro s hs
      apply hrect_U
      refine ⟨hball_η' ?_, hball_η' ?_⟩
      · rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg hs.1]
        have hst : s * |t| ≤ 1 * |t| := mul_le_mul_of_nonneg_right hs.2 (abs_nonneg t)
        have ht_abs : |t| < η' := by
          rw [abs_lt]
          constructor <;> linarith [ht.1, ht.2, min_le_right (δ / 2) (η' / 2)]
        linarith
      · rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg hs.1]
        have hsτ : s * |τ| ≤ 1 * |τ| := mul_le_mul_of_nonneg_right hs.2 (abs_nonneg τ)
        have hτ_abs : |τ| < η' := by
          rw [abs_lt]
          constructor <;> linarith [hτ.1, hτ.2, min_le_right (δ / 2) (η' / 2)]
        linarith
    refine ⟨h_seg 1 ⟨zero_le_one, le_rfl⟩ |> fun h ↦ by simpa using h, ?_⟩
    exact (sufficient_conditions_additionFormula_of_sol hU hR hR_symm hx₀ h_id h_px_py h_chain
      hI_open hI_conn h0_mem hx0 hx_ode hx_mem ht_I hτ_I htτ_I h_seg).symm

/-- **Theorem 2.7 (Explicit Right-Hand Side Corollary)**:
When `partialX R x₀ z = f z` and `partialY R z x₀ = f z` on `{z | (x₀, z) ∈ U}`, the local
solution guaranteed by `sufficient_conditions_ivp` solves `HasDerivAt x (f (x t)) t` with
`x 0 = x₀` and satisfies `x (t + τ) = R (x t, x τ)` on `Set.Ioo (-δ') δ'` for some
`0 < δ' ≤ δ`. -/
theorem sufficient_conditions_ivp_of_eq {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) {R : ℝ × ℝ → ℝ} (hR : ContDiffOn ℝ 2 R U)
    (hR_symm : ∀ p ∈ U, (p.2, p.1) ∈ U ∧ R (p.1, p.2) = R (p.2, p.1))
    {x₀ : ℝ} (hx₀ : (x₀, x₀) ∈ U)
    (h_id : ∀ z, ((x₀, z) ∈ U → R (x₀, z) = z) ∧ ((z, x₀) ∈ U → R (z, x₀) = z))
    (f : ℝ → ℝ)
    (hf : ∀ z, (x₀, z) ∈ U → partialX R x₀ z = f z ∧ partialY R z x₀ = f z)
    (h_chain : ∀ a b, (a, b) ∈ U → (x₀, a) ∈ U → (x₀, R (a, b)) ∈ U →
      (b, x₀) ∈ U → (R (a, b), x₀) ∈ U →
        partialX R a b * partialX R x₀ a = partialX R x₀ (R (a, b)) ∧
          partialY R a b * partialY R b x₀ = partialY R (R (a, b)) x₀) :
    ∃ δ > 0, ∃ x : ℝ → ℝ,
      x 0 = x₀ ∧
      (∀ t ∈ Set.Ioo (-δ) δ, HasDerivAt x (f (x t)) t) ∧
      (∀ t ∈ Set.Ioo (-δ) δ, (x₀, x t) ∈ U) ∧
      (∀ t ∈ Set.Ioo (-δ) δ, ∀ τ ∈ Set.Ioo (-δ) δ, t + τ ∈ Set.Ioo (-δ) δ →
        (∀ s ∈ Set.Icc (0 : ℝ) 1, (x (s * t), x (s * τ)) ∈ U) →
          x (t + τ) = R (x t, x τ)) ∧
      ∃ δ' > 0, δ' ≤ δ ∧ IsAdditionFormulaOn x (Set.Ioo (-δ') δ') U R := by
  obtain ⟨δ, hδ, x, hx0, hx_ode, hx_mem, hadd_loc, δ', hδ', hδ'_le, hadd⟩ :=
    sufficient_conditions_ivp hU hR hR_symm hx₀ h_id
      (fun z h0z _ ↦ (hf z h0z).1.trans (hf z h0z).2.symm) h_chain
  refine ⟨δ, hδ, x, hx0, fun t ht ↦ ?_, hx_mem, hadd_loc, δ', hδ', hδ'_le, hadd⟩
  rw [← (hf (x t) (hx_mem t ht)).1]
  exact hx_ode t ht

/-! ### Concrete Non-Vacuity Verifications -/

/-- Partial derivatives of `R(x, y) = x * y`: `partialX (fun p ↦ p.1 * p.2) x y = y` and
`partialY (fun p ↦ p.1 * p.2) x y = x`. -/
theorem mul_partialX_and_partialY (x y : ℝ) :
    partialX (fun p : ℝ × ℝ ↦ p.1 * p.2) x y = y ∧
      partialY (fun p : ℝ × ℝ ↦ p.1 * p.2) x y = x := by
  refine ⟨?_, ?_⟩
  · rw [partialX_apply]
    simp
  · rw [partialY_apply]
    simp

/-- `R(x, y) = x * y` on `Set.univ` with `x₀ = 1` satisfies all hypotheses of
`sufficient_conditions_ivp`, yielding a local solution to `x' = x`, `x(0) = 1` satisfying
`x(t + τ) = x(t) * x(τ)`. -/
theorem mul_satisfies_sufficient_conditions :
    ∃ δ > 0, ∃ x : ℝ → ℝ,
      x 0 = 1 ∧
      (∀ t ∈ Set.Ioo (-δ) δ, HasDerivAt x (x t) t) ∧
      ∃ δ' > 0, IsAdditionFormulaOn x (Set.Ioo (-δ') δ') Set.univ (fun p : ℝ × ℝ ↦ p.1 * p.2) := by
  have hR : ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ p.1 * p.2) Set.univ :=
    (contDiff_fst.mul contDiff_snd).contDiffOn
  obtain ⟨δ, hδ, x, hx0, hx_ode, _, _, δ', hδ', _, hadd⟩ :=
    sufficient_conditions_ivp isOpen_univ hR
      (fun p _ ↦ ⟨Set.mem_univ _, mul_comm p.1 p.2⟩)
      (Set.mem_univ ((1 : ℝ), (1 : ℝ)))
      (fun z ↦ ⟨fun _ ↦ one_mul z, fun _ ↦ mul_one z⟩)
      (fun z _ _ ↦ by
        rw [(mul_partialX_and_partialY 1 z).1, (mul_partialX_and_partialY z 1).2])
      (fun a b _ _ _ _ _ ↦ by
        simp only [(mul_partialX_and_partialY _ _).1, (mul_partialX_and_partialY _ _).2]
        exact ⟨mul_comm b a, trivial⟩)
  refine ⟨δ, hδ, x, hx0, fun t ht ↦ ?_, δ', hδ', hadd⟩
  simpa only [(mul_partialX_and_partialY 1 (x t)).1] using hx_ode t ht

/-- Concrete non-vacuity witness instantiating `necessary_conditions` and
`additionFormula_pde_and_ivp` on `Real.exp` and `fun p : ℝ × ℝ ↦ p.1 * p.2`. -/
theorem exp_satisfies_necessary_conditions_and_pde :
    ((∀ p ∈ additionDomain Real.exp Set.univ,
      (p.2, p.1) ∈ additionDomain Real.exp Set.univ ∧
        (fun p : ℝ × ℝ ↦ p.1 * p.2) (p.1, p.2) = (fun p : ℝ × ℝ ↦ p.1 * p.2) (p.2, p.1)) ∧
    (∀ x ∈ Real.exp '' Set.univ,
      ((1 : ℝ), x) ∈ additionDomain Real.exp Set.univ ∧
        (x, (1 : ℝ)) ∈ additionDomain Real.exp Set.univ ∧
        (fun p : ℝ × ℝ ↦ p.1 * p.2) (1, x) = x ∧
        (fun p : ℝ × ℝ ↦ p.1 * p.2) (x, 1) = x) ∧
    (∀ z ∈ Real.exp '' Set.univ,
      partialX (fun p : ℝ × ℝ ↦ p.1 * p.2) 1 z = partialY (fun p : ℝ × ℝ ↦ p.1 * p.2) z 1) ∧
    (∀ t₁ ∈ (Set.univ : Set ℝ), ∀ t₂ ∈ (Set.univ : Set ℝ), ∀ t₃ ∈ (Set.univ : Set ℝ),
      t₁ + t₂ ∈ (Set.univ : Set ℝ) → t₂ + t₃ ∈ (Set.univ : Set ℝ) →
      t₁ + t₂ + t₃ ∈ (Set.univ : Set ℝ) →
        (fun p : ℝ × ℝ ↦ p.1 * p.2)
          ((fun p : ℝ × ℝ ↦ p.1 * p.2) (Real.exp t₁, Real.exp t₂), Real.exp t₃) =
        (fun p : ℝ × ℝ ↦ p.1 * p.2)
          (Real.exp t₁, (fun p : ℝ × ℝ ↦ p.1 * p.2) (Real.exp t₂, Real.exp t₃)))) ∧
    ((∀ t ∈ (Set.univ : Set ℝ), ∀ τ ∈ (Set.univ : Set ℝ), t + τ ∈ (Set.univ : Set ℝ) →
      partialX (fun p : ℝ × ℝ ↦ p.1 * p.2) (Real.exp t) (Real.exp τ) * deriv Real.exp t =
        partialY (fun p : ℝ × ℝ ↦ p.1 * p.2) (Real.exp t) (Real.exp τ) * deriv Real.exp τ) ∧
    (∀ t ∈ (Set.univ : Set ℝ),
      deriv Real.exp t =
        partialX (fun p : ℝ × ℝ ↦ p.1 * p.2) 1 (Real.exp t) * deriv Real.exp 0 ∧
      deriv Real.exp t =
        partialY (fun p : ℝ × ℝ ↦ p.1 * p.2) (Real.exp t) 1 * deriv Real.exp 0)) := by
  have hR_diff : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ p.1 * p.2) Set.univ :=
    (contDiff_fst.mul contDiff_snd).contDiffOn
  have hR_add : IsAdditionFormulaOn Real.exp Set.univ (additionDomain Real.exp Set.univ)
      (fun p : ℝ × ℝ ↦ p.1 * p.2) := by
    rw [isAdditionFormulaOn_iff]
    intro t _ τ _ _
    exact ⟨mem_additionDomain_of_mem (Set.mem_univ t) (Set.mem_univ τ) (Set.mem_univ (t + τ)),
      (Real.exp_add t τ).symm⟩
  have hdisc : IsDiscrete {t ∈ (Set.univ : Set ℝ) | deriv Real.exp t = 0} := by
    have hemp : {t ∈ (Set.univ : Set ℝ) | deriv Real.exp t = 0} = ∅ := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, Real.deriv_exp]
      exact fun _ ↦ Real.exp_ne_zero t
    rw [hemp]
    exact DiscreteTopology.isDiscrete
  exact ⟨necessary_conditions isOpen_univ Set.ordConnected_univ (Set.mem_univ 0) Real.exp_zero
      Real.differentiable_exp.differentiableOn hdisc (hR_diff.mono (Set.subset_univ _)) hR_add,
    additionFormula_pde_and_ivp isOpen_univ (Set.mem_univ 0) Real.exp_zero
      Real.differentiable_exp.differentiableOn isOpen_univ (Set.subset_univ _) hR_diff hR_add⟩

end Papers.arxiv_2012_04168

end
