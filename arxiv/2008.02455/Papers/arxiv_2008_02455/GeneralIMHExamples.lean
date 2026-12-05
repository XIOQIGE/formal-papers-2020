module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Guanyang Wang, "Exact Convergence Analysis of the Independent Metropolis-Hastings Algorithms",
arXiv:2008.02455 (v6), https://arxiv.org/abs/2008.02455. Original paper copyright (c) 2020–2021
Guanyang Wang, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2008_02455.GeneralIMHConvergence

import Mathlib.Probability.Distributions.Exponential

/-!
# Concrete Example: Exponential Target with Exponential Proposal

This module formalizes Example 1 (`\label{eg: exponential}`, Eq. 3.12) from Section 3.1 of
Guanyang Wang, *Exact Convergence Analysis of the Independent Metropolis-Hastings Algorithms*
(`arXiv:2008.02455v6`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2008_02455.expRefMeasure`, `Papers.arxiv_2008_02455.expTargetDens`,
  `Papers.arxiv_2008_02455.expPropDens`: reference Lebesgue measure on `[0, ∞)`, `Exp(1)` target
  density, and `Exp(θ)` proposal density.
- `Papers.arxiv_2008_02455.imhWeight_expTargetDens_expPropDens`: exact weight formula
  `w(x) = θ⁻¹ exp(-(1 - θ) x)`.
- `Papers.arxiv_2008_02455.bddAbove_range_imhWeight_exp_iff`,
  `Papers.arxiv_2008_02455.isUniformlyErgodic_expIMH_iff`,
  `Papers.arxiv_2008_02455.isGeometricallyErgodic_expIMH_iff`: uniform and geometric ergodicity
  hold if and only if `0 < θ ≤ 1`.
- `Papers.arxiv_2008_02455.imhWeightSup_exp_eq`, `Papers.arxiv_2008_02455.maxVarDist_expIMH_eq`:
  supremum weight `w⋆(θ) = 1 / θ` attained at `x = 0` and exact convergence speed
  `d_IMH(θ, n) = (1 - θ) ^ n`.
- `Papers.arxiv_2008_02455.maxVarDist_expIMH_le_iff`: necessary and sufficient step-count
  characterization `d_IMH(θ, n) ≤ ε ↔ log ε / log (1 - θ) ≤ n`.

## Source correspondence

In `imh.tex` (`arXiv:2008.02455v6`):
- Example 1 (`\label{eg: exponential}`) and Eq. 3.12
  (`\label{eqn:number of steps, exponential IMH}`):
  `expRefMeasure`, `expTargetDens`, `expPropDens`, `imhWeight_expTargetDens_expPropDens`,
  `bddAbove_range_imhWeight_exp_iff`, `isUniformlyErgodic_expIMH_iff`,
  `isGeometricallyErgodic_expIMH_iff`, `imhWeightSup_exp_eq`, `maxVarDist_expIMH_eq`,
  `maxVarDist_expIMH_le_iff`.
-/

@[expose] public section

open MeasureTheory Filter Set Finset
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2008_02455

open ProbabilityTheory

/-! ### 1. Exponential target with exponential proposal (Example 1) -/

section ExponentialExample

/-- Reference Lebesgue measure restricted to the half-line `[0, ∞)`. -/
noncomputable def expRefMeasure : Measure (Set.Ici (0 : ℝ)) :=
  (volume : Measure ℝ).comap Subtype.val

/-- Definitional unfolding of `Papers.arxiv_2008_02455.expRefMeasure`. -/
theorem expRefMeasure_def :
    expRefMeasure = (volume : Measure ℝ).comap Subtype.val :=
  rfl

private theorem measurableEmbedding_Ici_zero :
    MeasurableEmbedding (Subtype.val : Set.Ici (0 : ℝ) → ℝ) :=
  MeasurableEmbedding.subtype_coe measurableSet_Ici

instance sigmaFinite_expRefMeasure : SigmaFinite expRefMeasure :=
  SigmaFinite.of_map expRefMeasure measurable_subtype_coe.aemeasurable (by
    rw [expRefMeasure_def, map_comap_subtype_coe measurableSet_Ici]
    infer_instance)

instance nullSingletonClass_expRefMeasure : NullSingletonClass expRefMeasure where
  measure_singleton x := by
    rw [expRefMeasure_def, measurableEmbedding_Ici_zero.comap_apply, Set.image_singleton,
      Real.volume_singleton]

instance isOpenPosMeasure_expRefMeasure : expRefMeasure.IsOpenPosMeasure where
  open_pos U hU hne := by
    obtain ⟨x₀, hx₀⟩ := hne
    rw [isOpen_induced_iff] at hU
    obtain ⟨V, hV, rfl⟩ := hU
    rw [expRefMeasure_def, measurableEmbedding_Ici_zero.comap_apply, Subtype.image_preimage_coe]
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hV x₀.1 hx₀
    have hsub : Set.Ioo x₀.1 (x₀.1 + δ) ⊆ V ∩ Set.Ici 0 := by
      intro y hy
      refine ⟨hball ?_, le_trans x₀.2 hy.1.le⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hy.1)]
      linarith [hy.2]
    have hpos : 0 < (volume : Measure ℝ) (Set.Ioo x₀.1 (x₀.1 + δ)) := by
      rw [Real.volume_Ioo, add_sub_cancel_left]
      exact ENNReal.ofReal_pos.mpr hδ
    rw [Set.inter_comm]
    exact (lt_of_lt_of_le hpos (measure_mono hsub)).ne'

/-- Standard exponential target density `π(x) = exp (-x)` on `[0, ∞)`. -/
noncomputable def expTargetDens (x : Set.Ici (0 : ℝ)) : ℝ :=
  Real.exp (-x.1)

/-- Definitional unfolding of `Papers.arxiv_2008_02455.expTargetDens`. -/
theorem expTargetDens_def (x : Set.Ici (0 : ℝ)) :
    expTargetDens x = Real.exp (-x.1) :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2008_02455.expTargetDens`. -/
@[simp, grind =]
theorem expTargetDens_apply (x : Set.Ici (0 : ℝ)) :
    expTargetDens x = Real.exp (-x.1) :=
  rfl

/-- Rate-`θ` exponential proposal density `p(x) = θ * exp (-(θ * x))` on `[0, ∞)`. -/
noncomputable def expPropDens (θ : ℝ) (x : Set.Ici (0 : ℝ)) : ℝ :=
  θ * Real.exp (-(θ * x.1))

/-- Definitional unfolding of `Papers.arxiv_2008_02455.expPropDens`. -/
theorem expPropDens_def (θ : ℝ) (x : Set.Ici (0 : ℝ)) :
    expPropDens θ x = θ * Real.exp (-(θ * x.1)) :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2008_02455.expPropDens`. -/
@[simp, grind =]
theorem expPropDens_apply (θ : ℝ) (x : Set.Ici (0 : ℝ)) :
    expPropDens θ x = θ * Real.exp (-(θ * x.1)) :=
  rfl

/-- `expTargetDens` is the rate-`1` case of `expPropDens`. -/
theorem expTargetDens_eq_expPropDens_one (x : Set.Ici (0 : ℝ)) :
    expTargetDens x = expPropDens 1 x := by
  simp

/-- Positivity of `expPropDens θ` for `0 < θ`. -/
theorem expPropDens_pos {θ : ℝ} (hθ : 0 < θ) (x : Set.Ici (0 : ℝ)) :
    0 < expPropDens θ x :=
  mul_pos hθ (Real.exp_pos _)

/-- Nonnegativity of `expPropDens θ` for `0 ≤ θ`. -/
theorem expPropDens_nonneg {θ : ℝ} (hθ : 0 ≤ θ) (x : Set.Ici (0 : ℝ)) :
    0 ≤ expPropDens θ x :=
  mul_nonneg hθ (Real.exp_pos _).le

/-- Positivity of `expTargetDens`. -/
theorem expTargetDens_pos (x : Set.Ici (0 : ℝ)) : 0 < expTargetDens x :=
  expTargetDens_eq_expPropDens_one x ▸ expPropDens_pos zero_lt_one x

/-- Nonnegativity of `expTargetDens`. -/
theorem expTargetDens_nonneg (x : Set.Ici (0 : ℝ)) : 0 ≤ expTargetDens x :=
  expTargetDens_eq_expPropDens_one x ▸ expPropDens_nonneg zero_le_one x

/-- Continuity of `expPropDens θ`. -/
theorem continuous_expPropDens (θ : ℝ) : Continuous (expPropDens θ) := by
  unfold expPropDens; fun_prop

/-- Measurability of `expPropDens θ`. -/
theorem measurable_expPropDens (θ : ℝ) : Measurable (expPropDens θ) :=
  (continuous_expPropDens θ).measurable

/-- Continuity of `expTargetDens`. -/
theorem continuous_expTargetDens : Continuous expTargetDens := by
  unfold expTargetDens; fun_prop

/-- Measurability of `expTargetDens`. -/
theorem measurable_expTargetDens : Measurable expTargetDens :=
  continuous_expTargetDens.measurable

/-- The rate-`θ` exponential proposal density has unit `expRefMeasure`-integral for `0 < θ`. -/
theorem lintegral_expPropDens_eq_one {θ : ℝ} (hθ : 0 < θ) :
    ∫⁻ x, ENNReal.ofReal (expPropDens θ x) ∂expRefMeasure = 1 := by
  have hof : ∀ x : Set.Ici (0 : ℝ), ENNReal.ofReal (expPropDens θ x) = exponentialPDF θ x.1 :=
    fun x ↦ by rw [expPropDens_apply, exponentialPDF_of_nonneg x.2]
  have h3 := lintegral_add_compl (μ := volume) (exponentialPDF θ)
    (measurableSet_Ici : MeasurableSet (Set.Ici (0 : ℝ)))
  rw [compl_Ici, lintegral_exponentialPDF_of_nonpos le_rfl, add_zero,
    lintegral_exponentialPDF_eq_one hθ] at h3
  simp_rw [hof]
  rw [expRefMeasure_def,
    lintegral_subtype_comap (measurableSet_Ici : MeasurableSet (Set.Ici (0 : ℝ)))
      (exponentialPDF θ), h3]

/-- The standard exponential target density has unit `expRefMeasure`-integral. -/
theorem lintegral_expTargetDens_eq_one :
    ∫⁻ x, ENNReal.ofReal (expTargetDens x) ∂expRefMeasure = 1 := by
  simpa only [expTargetDens_eq_expPropDens_one] using lintegral_expPropDens_eq_one zero_lt_one

/-- Importance weight formula (Example 1):
`w(x) = π(x) / p(x) = (1 / θ) * exp (-(1 - θ) * x)`. -/
theorem imhWeight_expTargetDens_expPropDens {θ : ℝ} (hθ : θ ≠ 0) (x : Set.Ici (0 : ℝ)) :
    imhWeight expTargetDens (expPropDens θ) x = (1 / θ) * Real.exp (-(1 - θ) * x.1) := by
  rw [imhWeight_apply, expTargetDens_apply, expPropDens_apply,
    div_eq_iff (mul_ne_zero hθ (Real.exp_ne_zero _))]
  calc Real.exp (-x.1)
    _ = Real.exp (-(1 - θ) * x.1 + -(θ * x.1)) := by congr 1; ring
    _ = Real.exp (-(1 - θ) * x.1) * Real.exp (-(θ * x.1)) := Real.exp_add _ _
    _ = (1 / θ) * Real.exp (-(1 - θ) * x.1) * (θ * Real.exp (-(θ * x.1))) := by
      field_simp [hθ]

private lemma imhWeight_exp_le_inv {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (x : Set.Ici (0 : ℝ)) :
    imhWeight expTargetDens (expPropDens θ) x ≤ 1 / θ := by
  rw [imhWeight_expTargetDens_expPropDens hθ.ne']
  have hexp : Real.exp (-(1 - θ) * x.1) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sub_nonneg.mpr hθ1)) x.2)
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hexp (div_nonneg zero_le_one hθ.le)

/-- The importance weight `w(x) = (1 / θ) * exp (-(1 - θ) * x)` is bounded above on `[0, ∞)`
if and only if `θ ≤ 1` (given `0 < θ`). -/
theorem bddAbove_range_imhWeight_exp_iff {θ : ℝ} (hθ : 0 < θ) :
    BddAbove (Set.range (imhWeight expTargetDens (expPropDens θ))) ↔ θ ≤ 1 := by
  refine ⟨fun hbdd ↦ ?_,
    fun hθ1 ↦ ⟨1 / θ, by rintro _ ⟨x, rfl⟩; exact imhWeight_exp_le_inv hθ hθ1 x⟩⟩
  obtain ⟨M, hM⟩ := hbdd
  by_contra hnot
  push Not at hnot
  have htend : Tendsto (fun n : ℕ ↦ (1 / θ) * Real.exp ((θ - 1) * (n : ℝ))) atTop atTop :=
    Filter.Tendsto.const_mul_atTop (div_pos zero_lt_one hθ)
      (Real.tendsto_exp_atTop.comp
        (Filter.Tendsto.const_mul_atTop (sub_pos.mpr hnot) tendsto_natCast_atTop_atTop))
  obtain ⟨n, hn⟩ := tendsto_atTop_atTop.mp htend (M + 1)
  have hx : imhWeight expTargetDens (expPropDens θ) ⟨(n : ℝ), Nat.cast_nonneg n⟩ ≤ M :=
    hM (Set.mem_range_self _)
  rw [imhWeight_expTargetDens_expPropDens hθ.ne'] at hx
  have hle : (1 / θ) * Real.exp ((θ - 1) * (n : ℝ)) ≤ M := by convert hx using 3; ring
  linarith [hn n le_rfl]

/-- Uniform ergodicity characterization for exponential IMH (Example 1):
the IMH chain with target `Exp(1)` and proposal `Exp(θ)` (`0 < θ`) is uniformly ergodic if and
only if `θ ≤ 1`. -/
theorem isUniformlyErgodic_expIMH_iff {θ : ℝ} (hθ : 0 < θ) :
    IsUniformlyErgodic (imhKernel expRefMeasure expTargetDens (expPropDens θ))
      (imhTarget expRefMeasure expTargetDens) ↔ θ ≤ 1 :=
  (isUniformlyErgodic_imhKernel_iff_bddAbove_imhWeight expRefMeasure
    continuous_expTargetDens (continuous_expPropDens θ) (expPropDens_pos hθ)
    expTargetDens_nonneg lintegral_expTargetDens_eq_one
    (lintegral_expPropDens_eq_one hθ)).trans (bddAbove_range_imhWeight_exp_iff hθ)

/-- Geometric ergodicity characterization for exponential IMH (Example 1):
the IMH chain with target `Exp(1)` and proposal `Exp(θ)` (`0 < θ`) is geometrically ergodic if and
only if `θ ≤ 1`. -/
theorem isGeometricallyErgodic_expIMH_iff {θ : ℝ} (hθ : 0 < θ) :
    IsGeometricallyErgodic (imhKernel expRefMeasure expTargetDens (expPropDens θ))
      (imhTarget expRefMeasure expTargetDens) ↔ θ ≤ 1 :=
  (isGeometricallyErgodic_imhKernel_iff_bddAbove_imhWeight expRefMeasure
    continuous_expTargetDens (continuous_expPropDens θ) (expPropDens_pos hθ)
    expTargetDens_nonneg lintegral_expTargetDens_eq_one
    (lintegral_expPropDens_eq_one hθ)).trans (bddAbove_range_imhWeight_exp_iff hθ)

/-- At `x = 0`, the exponential IMH importance weight evaluates to `1 / θ`. -/
theorem imhWeight_exp_at_zero {θ : ℝ} (hθ : θ ≠ 0) :
    imhWeight expTargetDens (expPropDens θ) ⟨0, le_rfl⟩ = 1 / θ := by
  rw [imhWeight_expTargetDens_expPropDens hθ]; simp

/-- Supremum importance weight `w⋆(θ) = 1 / θ` for `0 < θ ≤ 1`, attained at `x = 0`
(Example 1). -/
theorem imhWeightSup_exp_eq {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    imhWeightSup expTargetDens (expPropDens θ) = 1 / θ := by
  have hbdd := (bddAbove_range_imhWeight_exp_iff hθ).mpr hθ1
  rw [imhWeightSup_def]
  exact le_antisymm (ciSup_le fun x ↦ imhWeight_exp_le_inv hθ hθ1 x)
    ((imhWeight_exp_at_zero hθ.ne') ▸ le_ciSup hbdd ⟨0, le_rfl⟩)

/-- Exact convergence speed (Example 1): for `0 < θ ≤ 1`, `d_IMH(θ, n) = (1 - θ) ^ n`. -/
theorem maxVarDist_expIMH_eq {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (n : ℕ) :
    maxVarDist (imhKernel expRefMeasure expTargetDens (expPropDens θ))
      (imhTarget expRefMeasure expTargetDens) n = (1 - θ) ^ n := by
  have hw := imhWeightSup_exp_eq hθ hθ1
  rw [maxVarDist_imhKernel_eq expRefMeasure continuous_expTargetDens (measurable_expPropDens θ)
    lintegral_expTargetDens_eq_one (lintegral_expPropDens_eq_one hθ) expTargetDens_nonneg
    (expPropDens_nonneg hθ.le) (fun y hy ↦ ((expPropDens_pos hθ y).ne' hy).elim)
    ((bddAbove_range_imhWeight_exp_iff hθ).mpr hθ1) n, hw]
  simp

/-- Necessary and sufficient step count for `ε`-accuracy (Example 1, Eq. 3.12):
for `0 < θ < 1`, `0 < ε`, and `n : ℕ`,
`d_IMH(θ, n) ≤ ε ↔ Real.log ε / Real.log (1 - θ) ≤ n`. -/
theorem maxVarDist_expIMH_le_iff {θ ε : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1)
    (hε : 0 < ε) (n : ℕ) :
    maxVarDist (imhKernel expRefMeasure expTargetDens (expPropDens θ))
      (imhTarget expRefMeasure expTargetDens) n ≤ ε ↔
      Real.log ε / Real.log (1 - θ) ≤ (n : ℝ) := by
  rw [maxVarDist_expIMH_eq hθ hθ1.le n,
    ← Real.log_le_log_iff (pow_pos (sub_pos.mpr hθ1) n) hε, Real.log_pow,
    div_le_iff_of_neg (Real.log_neg (sub_pos.mpr hθ1) (sub_lt_self 1 hθ))]

end ExponentialExample

end Papers.arxiv_2008_02455
