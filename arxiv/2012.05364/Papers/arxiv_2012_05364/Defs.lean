module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesca Scarabel, Odo Diekmann, Rossana
   Vermiglio, "Numerical bifurcation analysis of renewal equations via pseudospectral
   approximation", arXiv:2012.05364, https://arxiv.org/abs/2012.05364. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import TauCeti.Topology.EMetricSpace.BoundedVariation

import Mathlib.Analysis.BoundedVariation
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.Interval.Set.ProjIcc
import TauCeti.MeasureTheory.Function.MetricDerivative.Variation
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Core Spaces `NBV`, `AC₀`, and Dirac Step `q`

This module defines the core functional-analytic carriers for the pseudospectral renewal-equation
framework of `arXiv:2012.05364`: the continuous exponential integral kernel `expInt`, the space
`NBVFun τ 𝕜` of normalized bounded-variation functions on `[-τ, 0]`, the absolutely continuous
subspace `IsAC0`, and the Heaviside step element `heavisideQ`.

## Main declarations

* `Papers.«arxiv-2012.05364».expInt`: `∫ s in (0 : ℝ)..τ, Real.exp (-s * x)`, extending
  `(1 - Real.exp (-τ * x)) / x` continuously across `x = 0`.
* `Papers.«arxiv-2012.05364».NBVFun`: normalized bounded-variation functions on `[-τ, 0]` with
  `ψ 0 = 0`, right-continuity on `(-τ, 0)`, and constant extension outside `[-τ, 0]`, equipped
  with the total-variation norm `‖ψ‖ = (eVariationOn ψ (Set.Icc (-τ) 0)).toReal`.
* `Papers.«arxiv-2012.05364».IsAC0`: absolutely continuous elements of `NBVFun τ 𝕜`.
* `Papers.«arxiv-2012.05364».heavisideQ`: the Heaviside step `q ∈ NBVFun τ 𝕜 \ AC₀`.

## Source correspondence

Formalizes the spaces `NBV`, `AC₀`, and step `q` from `arXiv:2012.05364` (Section 3,
lines 397–455).
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_2012_05364

/-! ### Smooth exponential integral helper -/

/-- Continuous integral kernel `∫ s in (0 : ℝ)..τ, Real.exp (-s * x)`, agreeing with
`(1 - Real.exp (-τ * x)) / x` for `x ≠ 0` and with `τ` at `x = 0`. -/
def expInt (τ x : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..τ, Real.exp (-s * x)

/-- Definitional formula for `expInt`. -/
theorem expInt_def (τ x : ℝ) : expInt τ x = ∫ s in (0 : ℝ)..τ, Real.exp (-s * x) := by
  rfl

/-- At `x = 0`, `expInt τ 0 = τ`. -/
@[simp]
theorem expInt_zero (τ : ℝ) : expInt τ 0 = τ := by
  simp [expInt_def]

/-- For `0 ≤ τ`, `0 ≤ expInt τ x`. -/
theorem expInt_nonneg {τ : ℝ} (hτ : 0 ≤ τ) (x : ℝ) : 0 ≤ expInt τ x :=
  intervalIntegral.integral_nonneg hτ fun _ _ ↦ (Real.exp_pos _).le

/-- For `0 < τ`, `0 < expInt τ x`. -/
theorem expInt_pos {τ : ℝ} (hτ : 0 < τ) (x : ℝ) : 0 < expInt τ x := by
  rw [expInt_def, intervalIntegral.integral_of_le hτ.le]
  refine setIntegral_pos_iff_support_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦
    (Real.exp_pos _).le) ?_ |>.mpr ?_
  · exact (Real.continuous_exp.comp (continuous_id.neg.mul continuous_const)).integrableOn_Ioc
  · have hsupp : Function.support (fun s : ℝ ↦ Real.exp (-s * x)) ∩ Set.Ioc 0 τ = Set.Ioc 0 τ := by
      ext s
      simp [(Real.exp_pos _).ne']
    rw [hsupp, Real.volume_Ioc]
    simpa [sub_zero, ENNReal.ofReal_pos] using hτ

/-- For `x ≠ 0`, `expInt τ x = (1 - Real.exp (-τ * x)) / x`. -/
theorem expInt_eq_div (τ : ℝ) {x : ℝ} (hx : x ≠ 0) :
    expInt τ x = (1 - Real.exp (-τ * x)) / x := by
  rw [expInt_def]
  have hderiv : ∀ s ∈ Set.uIcc 0 τ,
      HasDerivAt (fun t ↦ -(Real.exp (-t * x) / x)) (Real.exp (-s * x)) s := by
    intro s _
    have h1 : HasDerivAt (fun t ↦ -t * x) (-x) s := by
      simpa using ((hasDerivAt_id s).neg).mul_const x
    have h2 : HasDerivAt (fun t ↦ Real.exp (-t * x)) (Real.exp (-s * x) * (-x)) s :=
      h1.exp
    convert (h2.div_const x).neg using 1
    field_simp [hx]
  have hint : IntervalIntegrable (fun s ↦ Real.exp (-s * x)) volume 0 τ :=
    (Real.continuous_exp.comp (continuous_id.neg.mul continuous_const)).intervalIntegrable 0 τ
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [neg_zero, zero_mul, Real.exp_zero]
  field_simp [hx]
  ring

/-- Continuity of `x ↦ expInt τ x` on `ℝ`. -/
theorem continuous_expInt (τ : ℝ) : Continuous (expInt τ) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  refine intervalIntegral.continuousAt_of_dominated_interval
    (F := fun x s ↦ Real.exp (-s * x)) (bound := fun _ ↦ Real.exp (|τ| * (|x₀| + 1)))
    (a := 0) (b := τ) ?_ ?_ (by simp) ?_
  · refine Filter.Eventually.of_forall fun x ↦ ?_
    exact (Real.continuous_exp.comp (continuous_id.neg.mul continuous_const)).aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds x₀ one_pos] with x hx
    refine Filter.Eventually.of_forall fun s hs ↦ ?_
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    have hs_abs : |s| ≤ |τ| := by
      rcases Set.mem_uIoc.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact abs_le.mpr ⟨by linarith [abs_nonneg τ], h2.trans (le_abs_self τ)⟩
      · exact abs_le.mpr ⟨by linarith [neg_abs_le τ], h2.trans (abs_nonneg τ)⟩
    have hx_abs : |x| ≤ |x₀| + 1 := by
      have hdist : |x - x₀| < 1 := by simpa [Real.dist_eq] using Metric.mem_ball.mp hx
      linarith [abs_sub_abs_le_abs_sub x x₀]
    calc
      -s * x ≤ |s| * |x| := by
        simpa [abs_mul, abs_neg] using le_abs_self (-s * x)
      _ ≤ |τ| * (|x₀| + 1) := mul_le_mul hs_abs hx_abs (abs_nonneg x) (abs_nonneg τ)
  · refine Filter.Eventually.of_forall fun s _ ↦ ?_
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt

/-! ### Normalized Bounded Variation Space `NBV([-τ, 0], 𝕜)` -/

/-- Normalized bounded-variation functions on `[-τ, 0]` taking values in `𝕜`, normalized by
`ψ 0 = 0`, right-continuous on `(-τ, 0)`, and extended constantly outside `[-τ, 0]` for
extensionality on `Set.Icc (-τ) 0`. -/
structure NBVFun (τ : ℝ) (𝕜 : Type*) [NormedAddCommGroup 𝕜] where
  /-- Underlying function `ℝ → 𝕜`, constantly extended outside `[-τ, 0]`. -/
  toFun : ℝ → 𝕜
  /-- Finite total variation on `[-τ, 0]`. -/
  bv_on' : BoundedVariationOn toFun (Set.Icc (-τ) 0)
  /-- Right-continuity on the open interval `(-τ, 0)`. -/
  rightCont' : ∀ θ ∈ Set.Ioo (-τ) 0, ContinuousWithinAt toFun (Set.Ici θ) θ
  /-- Normalization condition `ψ(0) = 0`. -/
  map_zero' : toFun 0 = 0
  /-- Constant extension to the left of `-τ`. -/
  eq_of_le_neg' : ∀ θ ≤ -τ, toFun θ = toFun (-τ)
  /-- Constant zero extension to the right of `0`. -/
  eq_of_nonneg' : ∀ θ ≥ 0, toFun θ = 0

namespace NBVFun

section Basic

variable {τ : ℝ} {𝕜 : Type*} [NormedAddCommGroup 𝕜]

instance instFunLike : FunLike (NBVFun τ 𝕜) ℝ 𝕜 where
  coe := NBVFun.toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Two elements of `NBVFun τ 𝕜` are equal iff they agree on `ℝ`. -/
@[ext]
theorem ext {f g : NBVFun τ 𝕜} (h : ∀ θ, f θ = g θ) : f = g :=
  DFunLike.ext f g h

/-- Evaluation of `NBVFun.mk`. -/
@[simp]
theorem mk_apply (toFun : ℝ → 𝕜) (hbv hr hc hln hnn) (θ : ℝ) :
    (⟨toFun, hbv, hr, hc, hln, hnn⟩ : NBVFun τ 𝕜) θ = toFun θ := by
  rfl

/-- Bounded variation on `Set.Icc (-τ) 0`. -/
theorem boundedVariationOn_Icc (f : NBVFun τ 𝕜) : BoundedVariationOn f (Set.Icc (-τ) 0) :=
  f.bv_on'

/-- Right-continuity on `(-τ, 0)`. -/
theorem rightContinuousOn (f : NBVFun τ 𝕜) {θ : ℝ} (hθ : θ ∈ Set.Ioo (-τ) 0) :
    ContinuousWithinAt f (Set.Ici θ) θ :=
  f.rightCont' θ hθ

/-- Normalization at `0`. -/
theorem apply_zero (f : NBVFun τ 𝕜) : f 0 = 0 :=
  f.map_zero'

/-- Constant value for `θ ≤ -τ`. -/
theorem apply_of_le_neg (f : NBVFun τ 𝕜) {θ : ℝ} (hθ : θ ≤ -τ) : f θ = f (-τ) :=
  f.eq_of_le_neg' θ hθ

/-- Zero value for `0 ≤ θ`. -/
@[simp]
theorem apply_of_nonneg (f : NBVFun τ 𝕜) {θ : ℝ} (hθ : 0 ≤ θ) : f θ = 0 :=
  f.eq_of_nonneg' θ hθ

/-- Two elements of `NBVFun τ 𝕜` are equal iff they agree on `Set.Icc (-τ) 0`. -/
theorem ext_Icc (hτ : 0 ≤ τ) {f g : NBVFun τ 𝕜} (h : ∀ θ ∈ Set.Icc (-τ) 0, f θ = g θ) :
    f = g := by
  ext θ
  by_cases h1 : θ ≤ -τ
  · rw [f.apply_of_le_neg h1, g.apply_of_le_neg h1]
    exact h (-τ) (Set.left_mem_Icc.mpr (by linarith))
  · by_cases h2 : 0 ≤ θ
    · rw [f.apply_of_nonneg h2, g.apply_of_nonneg h2]
    · exact h θ ⟨le_of_not_ge h1, le_of_not_ge h2⟩

/-- On `0 ≤ τ`, `f` agrees with `Set.IccExtend` of its restriction to `[-τ, 0]`. -/
theorem eq_IccExtend (hτ : 0 ≤ τ) (f : NBVFun τ 𝕜) :
    (f : ℝ → 𝕜) = Set.IccExtend (by linarith : -τ ≤ 0) (fun x : Set.Icc (-τ) 0 ↦ f x.1) := by
  ext θ
  by_cases h1 : θ ≤ -τ
  · simp [Set.IccExtend_of_le_left _ _ h1, f.apply_of_le_neg h1]
  · by_cases h2 : 0 ≤ θ
    · simp [Set.IccExtend_of_right_le _ _ h2, f.apply_of_nonneg h2]
    · have hmem : θ ∈ Set.Icc (-τ) 0 := ⟨le_of_not_ge h1, le_of_not_ge h2⟩
      simp [Set.IccExtend_of_mem _ _ hmem]

/-- Global variation equals variation on `Set.Icc (-τ) 0`. -/
theorem eVariationOn_univ_eq (hτ : 0 ≤ τ) (f : NBVFun τ 𝕜) :
    eVariationOn f Set.univ = eVariationOn f (Set.Icc (-τ) 0) := by
  have hL : eVariationOn f (Set.Iic (-τ)) = 0 :=
    eVariationOn.constant_on (Set.subsingleton_of_forall_eq (f (-τ))
      (by rintro _ ⟨x, hx, rfl⟩; exact f.apply_of_le_neg hx))
  have hR : eVariationOn f (Set.Ici 0) = 0 :=
    eVariationOn.constant_on (Set.subsingleton_of_forall_eq (0 : 𝕜)
      (by rintro _ ⟨x, hx, rfl⟩; exact f.apply_of_nonneg hx))
  have h1 : Set.Iic (-τ) ∪ Set.Icc (-τ) 0 = Set.Iic 0 := by
    ext x
    simp only [Set.mem_union, Set.mem_Iic, Set.mem_Icc]
    constructor
    · rintro (hx | ⟨_, hx⟩) <;> linarith
    · intro hx; by_cases h : x ≤ -τ <;> [exact Or.inl h; exact Or.inr ⟨le_of_not_ge h, hx⟩]
  have hu1 : eVariationOn f (Set.Iic 0) =
      eVariationOn f (Set.Iic (-τ)) + eVariationOn f (Set.Icc (-τ) 0) := by
    rw [← h1]
    exact eVariationOn.union f isGreatest_Iic
      ⟨Set.left_mem_Icc.mpr (by linarith), fun _ hx ↦ hx.1⟩
  have hu2 : eVariationOn f (Set.Iic 0 ∪ Set.Ici 0) =
      eVariationOn f (Set.Iic 0) + eVariationOn f (Set.Ici 0) :=
    eVariationOn.union f isGreatest_Iic isLeast_Ici
  rw [Set.Iic_union_Ici] at hu2
  rw [hu2, hu1, hL, hR, zero_add, add_zero]

/-- Global bounded variation on `Set.univ`. -/
theorem boundedVariationOn_univ (hτ : 0 ≤ τ) (f : NBVFun τ 𝕜) :
    BoundedVariationOn f Set.univ := by
  unfold BoundedVariationOn
  rw [f.eVariationOn_univ_eq hτ]
  exact f.bv_on'

/-- Bounded-variation `NBVFun` elements are interval-integrable on `[-τ, 0]`. -/
theorem intervalIntegrable [hτ : Fact (0 < τ)] (f : NBVFun τ 𝕜) :
    IntervalIntegrable f volume (-τ) 0 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [hτ.out])]
  have hfi : IsFiniteMeasure (volume.restrict (Set.Ioc (-τ) 0)) :=
    ⟨by simp [Real.volume_Ioc]⟩
  exact (f.boundedVariationOn_univ hτ.out.le).integrable

end Basic

section AlgebraNorm

variable {τ : ℝ} {𝕜 : Type*} [NormedField 𝕜]

instance instZero : Zero (NBVFun τ 𝕜) where
  zero :=
    ⟨0, by
        rw [BoundedVariationOn, eVariationOn.constant_on (Set.subsingleton_of_forall_eq (0 : 𝕜)
          (by rintro _ ⟨_, _, rfl⟩; rfl))]
        exact ENNReal.zero_ne_top,
      fun _ _ ↦ continuousWithinAt_const, rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Pointwise evaluation of `0 : NBVFun τ 𝕜`. -/
@[simp]
theorem zero_apply (θ : ℝ) : (0 : NBVFun τ 𝕜) θ = 0 := by
  rfl

instance instNeg : Neg (NBVFun τ 𝕜) where
  neg f :=
    ⟨-f, by
      rw [BoundedVariationOn, eVariationOn.neg]
      exact f.bv_on',
      fun θ hθ ↦ (f.rightCont' θ hθ).neg,
      by simp,
      fun θ hθ ↦ by simp [f.apply_of_le_neg hθ],
      fun θ hθ ↦ by simp [f.apply_of_nonneg hθ]⟩

/-- Pointwise evaluation of `-f`. -/
@[simp]
theorem neg_apply (f : NBVFun τ 𝕜) (θ : ℝ) : (-f) θ = -f θ := by
  rfl

instance instAdd : Add (NBVFun τ 𝕜) where
  add f g :=
    ⟨f + g, BoundedVariationOn.add f.bv_on' g.bv_on',
      fun θ hθ ↦ (f.rightCont' θ hθ).add (g.rightCont' θ hθ),
      by simp,
      fun θ hθ ↦ by simp [f.apply_of_le_neg hθ, g.apply_of_le_neg hθ],
      fun θ hθ ↦ by simp [f.apply_of_nonneg hθ, g.apply_of_nonneg hθ]⟩

/-- Pointwise evaluation of `f + g`. -/
@[simp]
theorem add_apply (f g : NBVFun τ 𝕜) (θ : ℝ) : (f + g) θ = f θ + g θ := by
  rfl

instance instSub : Sub (NBVFun τ 𝕜) where
  sub f g :=
    ⟨f - g, BoundedVariationOn.sub f.bv_on' g.bv_on',
      fun θ hθ ↦ (f.rightCont' θ hθ).sub (g.rightCont' θ hθ),
      by simp,
      fun θ hθ ↦ by simp [f.apply_of_le_neg hθ, g.apply_of_le_neg hθ],
      fun θ hθ ↦ by simp [f.apply_of_nonneg hθ, g.apply_of_nonneg hθ]⟩

/-- Pointwise evaluation of `f - g`. -/
@[simp]
theorem sub_apply (f g : NBVFun τ 𝕜) (θ : ℝ) : (f - g) θ = f θ - g θ := by
  rfl

instance instSMulField : SMul 𝕜 (NBVFun τ 𝕜) where
  smul c f :=
    ⟨c • f, by
      have hlip : LipschitzWith ‖c‖₊ (fun x : 𝕜 ↦ c • x) :=
        LipschitzWith.of_dist_le_mul fun x y ↦ by
          rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, coe_nnNorm]
      exact hlip.comp_boundedVariationOn f.bv_on',
      fun θ hθ ↦ (f.rightCont' θ hθ).const_smul c,
      by simp,
      fun θ hθ ↦ by simp [Pi.smul_apply, smul_eq_mul, f.apply_of_le_neg hθ],
      fun θ hθ ↦ by simp [Pi.smul_apply, smul_eq_mul, f.apply_of_nonneg hθ]⟩

/-- Pointwise evaluation of `c • f`. -/
@[simp]
theorem smul_apply (c : 𝕜) (f : NBVFun τ 𝕜) (θ : ℝ) : (c • f) θ = c * f θ := by
  rfl

instance instSMulReal [NormedSpace ℝ 𝕜] : SMul ℝ (NBVFun τ 𝕜) where
  smul r f :=
    ⟨r • f, by
      have hlip : LipschitzWith ‖r‖₊ (fun x : 𝕜 ↦ r • x) :=
        LipschitzWith.of_dist_le_mul fun x y ↦ by
          rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, coe_nnNorm]
      exact hlip.comp_boundedVariationOn f.bv_on',
      fun θ hθ ↦ (f.rightCont' θ hθ).const_smul r,
      by simp,
      fun θ hθ ↦ by simp [Pi.smul_apply, f.apply_of_le_neg hθ],
      fun θ hθ ↦ by simp [Pi.smul_apply, f.apply_of_nonneg hθ]⟩

/-- Pointwise evaluation of real scalar multiplication `r • f`. -/
@[simp]
theorem real_smul_apply [NormedSpace ℝ 𝕜] (r : ℝ) (f : NBVFun τ 𝕜) (θ : ℝ) :
    (r • f) θ = r • f θ := by
  rfl

instance instAddCommGroup : AddCommGroup (NBVFun τ 𝕜) where
  add_assoc a b c := by ext θ; simp [add_assoc]
  zero_add a := by ext θ; simp
  add_zero a := by ext θ; simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext θ; simp
  add_comm a b := by ext θ; simp [add_comm]
  sub_eq_add_neg a b := by ext θ; simp [sub_eq_add_neg]

instance instModule : Module 𝕜 (NBVFun τ 𝕜) where
  one_smul a := by ext θ; simp
  mul_smul r s a := by ext θ; simp [mul_assoc]
  smul_zero r := by ext θ; simp
  smul_add r a b := by ext θ; simp [mul_add]
  add_smul r s a := by ext θ; simp [add_mul]
  zero_smul a := by ext θ; simp

instance instModuleReal [NormedSpace ℝ 𝕜] : Module ℝ (NBVFun τ 𝕜) where
  one_smul a := by ext θ; simp
  mul_smul r s a := by ext θ; simp [mul_smul]
  smul_zero r := by ext θ; simp
  smul_add r a b := by ext θ; simp [smul_add]
  add_smul r s a := by ext θ; simp [add_smul]
  zero_smul a := by ext θ; simp

instance instIsScalarTowerReal [NormedSpace ℝ 𝕜] [IsScalarTower ℝ 𝕜 𝕜] :
    IsScalarTower ℝ 𝕜 (NBVFun τ 𝕜) where
  smul_assoc r c f := by
    ext θ
    simp only [real_smul_apply, smul_apply]
    rw [smul_mul_assoc]

private theorem eVariationOn_smul_eq (c : 𝕜) (f : ℝ → 𝕜) (s : Set ℝ) :
    eVariationOn (c • f) s = ‖c‖ₑ * eVariationOn f s := by
  by_cases hc : c = 0
  · subst hc
    simp only [zero_smul, eNorm_zero, zero_mul]
    exact eVariationOn.constant_on
      (Set.subsingleton_of_forall_eq (0 : 𝕜) (by rintro _ ⟨_, _, rfl⟩; rfl))
  · refine le_antisymm ?_ ?_
    · refine iSup_le fun ⟨n, u, hu, hus⟩ ↦ ?_
      calc
        ∑ i ∈ Finset.range n, edist ((c • f) (u (i + 1))) ((c • f) (u i))
          = ∑ i ∈ Finset.range n, ‖c‖ₑ * edist (f (u (i + 1))) (f (u i)) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp only [eDist_eq_eNorm_sub, Pi.smul_apply, smul_eq_mul, ← mul_sub, eNorm_mul]
        _ = ‖c‖ₑ * ∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i)) := by
            rw [← Finset.mul_sum]
        _ ≤ ‖c‖ₑ * eVariationOn f s := by
            gcongr; exact eVariationOn.sum_le hu hus
    · have hle : eVariationOn (c⁻¹ • (c • f)) s ≤ ‖c⁻¹‖ₑ * eVariationOn (c • f) s := by
        refine iSup_le fun ⟨n, u, hu, hus⟩ ↦ ?_
        calc
          ∑ i ∈ Finset.range n, edist ((c⁻¹ • (c • f)) (u (i + 1))) ((c⁻¹ • (c • f)) (u i))
            = ∑ i ∈ Finset.range n, ‖c⁻¹‖ₑ * edist ((c • f) (u (i + 1))) ((c • f) (u i)) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              simp only [eDist_eq_eNorm_sub, Pi.smul_apply, smul_eq_mul, ← mul_sub, eNorm_mul]
          _ = ‖c⁻¹‖ₑ * ∑ i ∈ Finset.range n, edist ((c • f) (u (i + 1))) ((c • f) (u i)) := by
              rw [← Finset.mul_sum]
          _ ≤ ‖c⁻¹‖ₑ * eVariationOn (c • f) s := by
              gcongr; exact eVariationOn.sum_le hu hus
      have hid : c⁻¹ • (c • f) = f := by
        ext x; simp [Pi.smul_apply, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hc]
      rw [hid] at hle
      have hmul := mul_le_mul_right hle ‖c‖ₑ
      rwa [← mul_assoc, ← eNorm_mul, mul_inv_cancel₀ hc, eNorm_one, one_mul] at hmul

/-- `NBV` total-variation norm `(eVariationOn f (Set.Icc (-τ) 0)).toReal`. -/
instance instNorm : Norm (NBVFun τ 𝕜) where
  norm f := (eVariationOn f (Set.Icc (-τ) 0)).toReal

/-- Definitional formula for the `NBVFun` norm. -/
theorem norm_def (f : NBVFun τ 𝕜) : ‖f‖ = (eVariationOn f (Set.Icc (-τ) 0)).toReal := by
  rfl

/-- Converting the real `NBVFun` norm back to `eVariationOn` on `Set.Icc (-τ) 0`. -/
@[simp]
theorem ofReal_norm (f : NBVFun τ 𝕜) :
    ENNReal.ofReal ‖f‖ = eVariationOn f (Set.Icc (-τ) 0) := by
  rw [norm_def]
  exact ENNReal.ofReal_toReal f.bv_on'

instance instNormedAddCommGroup [hτ : Fact (0 < τ)] : NormedAddCommGroup (NBVFun τ 𝕜) :=
  { instAddCommGroup, instNorm with
    dist x y := ‖-x + y‖
    dist_eq x y := rfl
    dist_self x := by
      rw [neg_add_cancel, norm_def]
      have h0 : eVariationOn (0 : NBVFun τ 𝕜) (Set.Icc (-τ) 0) = 0 :=
        eVariationOn.constant_on
          (Set.subsingleton_of_forall_eq (0 : 𝕜) (by rintro _ ⟨_, _, rfl⟩; simp))
      simp [h0]
    dist_comm x y := by
      have hxy : ((-y + x : NBVFun τ 𝕜) : ℝ → 𝕜) = -(-x + y : NBVFun τ 𝕜) := by
        ext θ; simp [neg_add_rev, add_comm]
      rw [norm_def, norm_def, hxy, eVariationOn.neg]
    dist_triangle x y z := by
      have hsplit : ((-x + z : NBVFun τ 𝕜) : ℝ → 𝕜) =
          (-x + y : NBVFun τ 𝕜) + (-y + z : NBVFun τ 𝕜) := by
        ext θ; simp
      rw [norm_def, norm_def, norm_def, hsplit]
      calc
        (eVariationOn ((-x + y : NBVFun τ 𝕜) + (-y + z : NBVFun τ 𝕜)) (Set.Icc (-τ) 0)).toReal
          ≤ (eVariationOn (-x + y) (Set.Icc (-τ) 0) +
              eVariationOn (-y + z) (Set.Icc (-τ) 0)).toReal :=
            ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨(-x + y).bv_on', (-y + z).bv_on'⟩)
              eVariationOn.add_le
        _ = (eVariationOn (-x + y) (Set.Icc (-τ) 0)).toReal +
              (eVariationOn (-y + z) (Set.Icc (-τ) 0)).toReal :=
            ENNReal.toReal_add (-x + y).bv_on' (-y + z).bv_on'
    eq_of_dist_eq_zero {x y} hxy := by
      rw [norm_def, ENNReal.toReal_eq_zero_iff] at hxy
      have hv : eVariationOn (-x + y) (Set.Icc (-τ) 0) = 0 :=
        hxy.resolve_right (-x + y).bv_on'
      rw [eVariationOn.eq_zero_iff] at hv
      apply ext_Icc hτ.out.le
      intro θ hθ
      have h0 := hv θ hθ 0 (Set.right_mem_Icc.mpr (by linarith [hτ.out]))
      simp only [eDist_eq_eNorm_sub, add_apply, neg_apply, apply_zero, sub_zero,
        eNorm_eq_zero] at h0
      exact neg_add_eq_zero.mp h0 }

instance instNormedSpace [hτ : Fact (0 < τ)] : NormedSpace 𝕜 (NBVFun τ 𝕜) :=
  { instModule with
    norm_smul_le := fun c f ↦ by
      rw [norm_def, norm_def]
      have hfn : ((c • f : NBVFun τ 𝕜) : ℝ → 𝕜) = c • (f : ℝ → 𝕜) := by
        ext θ; simp [smul_apply]
      rw [hfn, eVariationOn_smul_eq, ENNReal.toReal_mul, toReal_eNorm] }

instance instNormedSpaceReal [NormedSpace ℝ 𝕜] [IsScalarTower ℝ 𝕜 𝕜] [hτ : Fact (0 < τ)] :
    NormedSpace ℝ (NBVFun τ 𝕜) :=
  { instModuleReal with
    norm_smul_le := fun r f ↦ by
      have h1 : (r • f : NBVFun τ 𝕜) = (r • (1 : 𝕜)) • f := by
        ext θ
        simp only [real_smul_apply, smul_apply]
        rw [smul_mul_assoc, one_mul]
      rw [h1]
      exact (norm_smul_le (r • (1 : 𝕜)) f).trans (mul_le_mul_of_nonneg_right
        ((norm_smul_le r (1 : 𝕜)).trans_eq (by simp)) (norm_nonneg f)) }

/-- For any `θ : ℝ`, pointwise norm `‖f θ‖` is bounded by `‖f‖`. -/
theorem norm_apply_le_norm [hτ : Fact (0 < τ)] (f : NBVFun τ 𝕜) (θ : ℝ) :
    ‖f θ‖ ≤ ‖f‖ := by
  by_cases h1 : θ ≤ -τ
  · rw [f.apply_of_le_neg h1]
    have hdist := f.bv_on'.dist_le (Set.left_mem_Icc.mpr (by linarith [hτ.out]))
      (Set.right_mem_Icc.mpr (by linarith [hτ.out]))
    simpa only [dist_eq_norm, DFunLike.coe, f.map_zero', sub_zero] using
      hdist.trans_eq (norm_def f).symm
  · by_cases h2 : 0 ≤ θ
    · rw [f.apply_of_nonneg h2, norm_zero]
      change 0 ≤ (eVariationOn f (Set.Icc (-τ) 0)).toReal
      exact ENNReal.toReal_nonneg
    · have hmem : θ ∈ Set.Icc (-τ) 0 := ⟨le_of_not_ge h1, le_of_not_ge h2⟩
      have hdist := f.bv_on'.dist_le hmem (Set.right_mem_Icc.mpr (by linarith [hτ.out]))
      simpa only [dist_eq_norm, DFunLike.coe, f.map_zero', sub_zero] using
        hdist.trans_eq (norm_def f).symm

end AlgebraNorm

end NBVFun

/-! ### Absolutely Continuous Subspace `AC₀` and Heaviside Step `q` -/

section AC0AndHeaviside

variable {τ : ℝ} {𝕜 : Type*} [RCLike 𝕜]

/-- Predicate characterizing `AC₀ = { ψ ∈ AC([-τ, 0]) | ψ(0) = 0 }`. Since `ψ ∈ NBVFun τ 𝕜`
already satisfies `ψ 0 = 0`, membership in `AC₀` reduces to absolute continuity on `[-τ, 0]`. -/
def IsAC0 (ψ : NBVFun τ 𝕜) : Prop :=
  AbsolutelyContinuousOnInterval ψ (-τ) 0

/-- Characterization of `IsAC0`. -/
@[simp]
theorem isAC0_iff (ψ : NBVFun τ 𝕜) :
    IsAC0 ψ ↔ AbsolutelyContinuousOnInterval ψ (-τ) 0 := by
  rfl

/-- Unwrap `IsAC0` into `AbsolutelyContinuousOnInterval`. -/
theorem IsAC0.absolutelyContinuousOnInterval {ψ : NBVFun τ 𝕜} (hψ : IsAC0 ψ) :
    AbsolutelyContinuousOnInterval ψ (-τ) 0 :=
  hψ

/-- Every `ψ` with `IsAC0 ψ` is continuous on `ℝ`. -/
theorem IsAC0.continuous {ψ : NBVFun τ 𝕜} (hτ : 0 ≤ τ) (hψ : IsAC0 ψ) :
    Continuous ψ := by
  rw [ψ.eq_IccExtend hτ]
  have hc : Continuous (fun x : Set.Icc (-τ) 0 ↦ ψ x.1) := by
    have hcon := hψ.continuousOn
    rw [Set.uIcc_of_le (by linarith)] at hcon
    exact continuousOn_iff_continuous_domRestrict.mp hcon
  exact hc.comp continuous_projIcc

/-- Zero belongs to `AC₀`. -/
theorem isAC0_zero (τ : ℝ) : IsAC0 (0 : NBVFun τ 𝕜) := by
  rw [isAC0_iff]
  have h0 : ((0 : NBVFun τ 𝕜) : ℝ → 𝕜) = fun _ ↦ (0 : 𝕜) := rfl
  rw [h0]
  exact (LipschitzWith.const (0 : 𝕜)).lipschitzOnWith.absolutelyContinuousOnInterval

/-- `AC₀` is closed under addition. -/
theorem IsAC0.add {ψ₁ ψ₂ : NBVFun τ 𝕜} (h₁ : IsAC0 ψ₁) (h₂ : IsAC0 ψ₂) :
    IsAC0 (ψ₁ + ψ₂) := by
  rw [isAC0_iff] at h₁ h₂ ⊢
  exact h₁.add h₂

/-- `AC₀` is closed under negation. -/
theorem IsAC0.neg {ψ : NBVFun τ 𝕜} (h : IsAC0 ψ) : IsAC0 (-ψ) := by
  rw [isAC0_iff] at h ⊢
  exact h.neg

/-- `AC₀` is closed under subtraction. -/
theorem IsAC0.sub {ψ₁ ψ₂ : NBVFun τ 𝕜} (h₁ : IsAC0 ψ₁) (h₂ : IsAC0 ψ₂) :
    IsAC0 (ψ₁ - ψ₂) := by
  rw [isAC0_iff] at h₁ h₂ ⊢
  exact h₁.sub h₂

/-- `AC₀` is closed under scalar multiplication. -/
theorem IsAC0.smul (c : 𝕜) {ψ : NBVFun τ 𝕜} (h : IsAC0 ψ) : IsAC0 (c • ψ) := by
  rw [isAC0_iff] at h ⊢
  have hlip : LipschitzWith ‖c‖₊ (fun x : 𝕜 ↦ c • x) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, coe_nnNorm]
  exact hlip.comp_absolutelyContinuousOnInterval h

/-- Derivative of `ψ ∈ AC₀` is interval-integrable on `[-τ, 0]`. -/
theorem IsAC0.intervalIntegrable_deriv {ψ : NBVFun τ 𝕜} (hψ : IsAC0 ψ) :
    IntervalIntegrable (deriv ψ) volume (-τ) 0 :=
  hψ.absolutelyContinuousOnInterval.intervalIntegrable_deriv_of_finiteDimensional

/-- For `ψ ∈ AC₀` and `0 < τ`, the `NBV` norm equals `∫_{-τ}^0 ‖deriv ψ θ‖ dθ`. -/
theorem IsAC0.norm_eq_integral_deriv [hτ : Fact (0 < τ)] {ψ : NBVFun τ 𝕜} (hψ : IsAC0 ψ) :
    ‖ψ‖ = ∫ θ in (-τ)..0, ‖deriv ψ θ‖ := by
  rw [NBVFun.norm_def]
  have heq := hψ.absolutelyContinuousOnInterval.integral_norm_deriv_eq_eVariationOn_toReal
    (by linarith [hτ.out])
  rw [Set.uIcc_of_le (by linarith [hτ.out])] at heq
  exact heq.symm

end AC0AndHeaviside

section Heaviside

/-- The Heaviside step function `q ∈ NBV([-τ, 0], 𝕜)` representing the Dirac mass at `0`:
`q(θ) = 0` for `θ ≥ 0`, and `q(θ) = -1` for `θ < 0`. -/
def heavisideQ (τ : ℝ) (𝕜 : Type*) [RCLike 𝕜] [hτ : Fact (0 < τ)] : NBVFun τ 𝕜 where
  toFun θ := if θ < 0 then (-1 : 𝕜) else 0
  bv_on' := by
    have hmono : MonotoneOn (fun θ : ℝ ↦ if θ < 0 then (-1 : ℝ) else 0) (Set.Icc (-τ) 0) := by
      intro x _ y _ hxy
      dsimp only
      split_ifs with hx hy hy <;> linarith
    have hbv_real : BoundedVariationOn (fun θ : ℝ ↦ if θ < 0 then (-1 : ℝ) else 0)
        (Set.Icc (-τ) 0) :=
      hmono.boundedVariationOn (C := 1) fun x _ ↦ by split_ifs <;> norm_num
    have hlip : LipschitzWith 1 (algebraMap ℝ 𝕜) :=
      LipschitzWith.of_dist_le_mul fun x y ↦ by
        rw [dist_eq_norm, dist_eq_norm, ← map_sub, norm_algebraMap', Real.norm_eq_abs,
          NNReal.coe_one, one_mul]
    have heq : (fun θ : ℝ ↦ if θ < 0 then (-1 : 𝕜) else 0) =
        (algebraMap ℝ 𝕜) ∘ (fun θ : ℝ ↦ if θ < 0 then (-1 : ℝ) else 0) := by
      ext θ; dsimp only [Function.comp_apply]; split_ifs <;> simp
    rw [heq]
    exact hlip.comp_boundedVariationOn hbv_real
  rightCont' θ hθ := by
    have hev : (fun x : ℝ ↦ if x < 0 then (-1 : 𝕜) else 0) =ᶠ[𝓝 θ] (fun _ ↦ (-1 : 𝕜)) := by
      filter_upwards [Iio_mem_nhds hθ.2] with x hx
      simp [mem_Iio.mp hx]
    exact (continuousAt_const.congr hev.symm).continuousWithinAt
  map_zero' := by simp
  eq_of_le_neg' θ hθ := by
    have hneg : -τ < 0 := neg_lt_zero.mpr hτ.out
    have ht : θ < 0 := hθ.trans_lt hneg
    simp [ht, hneg]
  eq_of_nonneg' θ hθ := by
    have hn : ¬ θ < 0 := not_lt.mpr hθ
    simp [hn]

@[simp]
theorem heavisideQ_apply {τ : ℝ} {𝕜 : Type*} [RCLike 𝕜] [hτ : Fact (0 < τ)] (θ : ℝ) :
    heavisideQ τ 𝕜 θ = if θ < 0 then (-1 : 𝕜) else 0 := by
  rfl

/-- `heavisideQ` is not in `AC₀` because it has a jump discontinuity at `0`. -/
theorem not_isAC0_heavisideQ {τ : ℝ} {𝕜 : Type*} [RCLike 𝕜] [hτ : Fact (0 < τ)] :
    ¬ IsAC0 (heavisideQ τ 𝕜) := by
  intro hAC
  have hcont := hAC.continuous hτ.out.le
  have ht : Tendsto (fun n : ℕ ↦ (heavisideQ τ 𝕜) (-1 / ((n : ℝ) + 1))) atTop
      (𝓝 ((heavisideQ τ 𝕜) 0)) := by
    refine hcont.continuousAt.tendsto.comp ?_
    have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [neg_div] using hinv.neg
  have heq : (fun n : ℕ ↦ (heavisideQ τ 𝕜) (-1 / ((n : ℝ) + 1))) = fun _ ↦ (-1 : 𝕜) := by
    ext n
    have hlt : -1 / ((n : ℝ) + 1) < 0 := div_neg_of_neg_of_pos (by norm_num) (by positivity)
    simp [heavisideQ_apply, hlt]
  rw [heq, NBVFun.apply_zero] at ht
  have h0 : (-1 : 𝕜) = 0 := tendsto_nhds_unique (tendsto_const_nhds (x := (-1 : 𝕜))) ht
  exact neg_ne_zero.mpr one_ne_zero h0

end Heaviside

end Papers.arxiv_2012_05364
