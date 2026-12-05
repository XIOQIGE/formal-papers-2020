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

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Papers.arxiv_2012_05364.Defs
public import Papers.arxiv_2012_05364.Stieltjes

import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.Order.Interval.Set.ProjIcc
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Volterra Integral Embedding `V`, Restrictions, and Generator `C₀`

This module constructs the Volterra integral operator `(V φ)(θ) = -∫ s in θ..0, φ s` on
interval-integrable functions, continuous functions (`volterraContOp`, `volterraCont`), bounded
variation functions (`volterraNBV`), and `L¹([-τ, 0], 𝕜)` (`volterraLp`), together with the
multivalued inverse `C0Set`, its domain `C0Domain`, and the constant `L¹` embedding `constL1`.

## Main declarations

* `Papers.«arxiv-2012.05364».volterraFun`, `Papers.«arxiv-2012.05364».volterraOfIntegrable`:
  pointwise Volterra operator and its `NBVFun` realization for interval-integrable functions.
* `Papers.«arxiv-2012.05364».volterraContOp`, `Papers.«arxiv-2012.05364».volterraCont`:
  restrictions of `V` from `C([-τ, 0], 𝕜)` into `NBVFun τ 𝕜` and `C([-τ, 0], 𝕜)`.
* `Papers.«arxiv-2012.05364».volterraNBV`: bounded linear restriction `V|_{NBV}`.
* `Papers.«arxiv-2012.05364».volterraLp`: linear isometric embedding `L¹([-τ, 0], 𝕜) →ₗᵢ[𝕜] NBVFun`.
* `Papers.«arxiv-2012.05364».C0Set`, `Papers.«arxiv-2012.05364».C0Domain`: multivalued operator
  `C₀ = (V|_{NBV})⁻¹` and its domain `D(C₀)`.
* `Papers.«arxiv-2012.05364».constL1`: constant function embedded in `L¹([-τ, 0], 𝕜)`.

## Source correspondence

Formalizes the Volterra operator `V`, isometric embedding `L¹ ↪ AC₀`, and multivalued operator
`C₀ = (V|_{NBV})⁻¹` from `arXiv:2012.05364` (Section 3, lines 404–435).
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_2012_05364

section Volterra

/-- Constant function `fun _ ↦ c` embedded into `L¹([-τ, 0], 𝕜)`. -/
def constL1 (τ : ℝ) {𝕜 : Type*} [NormedAddCommGroup 𝕜] (c : 𝕜) :
    MeasureTheory.Lp 𝕜 1 (volume.restrict (Set.Icc (-τ) 0)) :=
  have : IsFiniteMeasure (volume.restrict (Set.Icc (-τ) 0)) :=
    ⟨by simp [Real.volume_Icc]⟩
  (MeasureTheory.memLp_const c).toLp (fun _ ↦ c)

/-- Almost-everywhere evaluation of `constL1 τ c` on `Set.Icc (-τ) 0`. -/
theorem coeFn_constL1 (τ : ℝ) {𝕜 : Type*} [NormedAddCommGroup 𝕜] (c : 𝕜) :
    (constL1 τ c : ℝ → 𝕜) =ᵐ[volume.restrict (Set.Icc (-τ) 0)] (fun _ ↦ c) := by
  have : IsFiniteMeasure (volume.restrict (Set.Icc (-τ) 0)) :=
    ⟨by simp [Real.volume_Icc]⟩
  exact (MeasureTheory.memLp_const c).coeFn_toLp

/-- Pointwise Volterra integral `(V φ)(θ) = -∫ s in clamp θ (-τ) 0 .. 0, φ s`. -/
def volterraFun (τ : ℝ) {𝕜 : Type*} [RCLike 𝕜] (φ : ℝ → 𝕜) (θ : ℝ) : 𝕜 :=
  -∫ s in max (-τ) (min θ 0)..0, φ s

/-- Definitional formula for `volterraFun`. -/
theorem volterraFun_def (τ : ℝ) {𝕜 : Type*} [RCLike 𝕜] (φ : ℝ → 𝕜) (θ : ℝ) :
    volterraFun τ φ θ = -∫ s in max (-τ) (min θ 0)..0, φ s := by
  rfl

@[simp]
theorem volterraFun_of_mem {τ : ℝ} {𝕜 : Type*} [RCLike 𝕜] {φ : ℝ → 𝕜} {θ : ℝ}
    (hθ : θ ∈ Set.Icc (-τ) 0) :
    volterraFun τ φ θ = -∫ s in θ..0, φ s := by
  simp [volterraFun_def, min_eq_left hθ.2, max_eq_right hθ.1]

@[simp]
theorem volterraFun_of_nonneg {τ : ℝ} {𝕜 : Type*} [RCLike 𝕜] (hτ : 0 ≤ τ) (φ : ℝ → 𝕜)
    {θ : ℝ} (hθ : 0 ≤ θ) :
    volterraFun τ φ θ = 0 := by
  simp [volterraFun_def, min_eq_right hθ, max_eq_right (by linarith : -τ ≤ 0)]

theorem volterraFun_zero_at {τ : ℝ} {𝕜 : Type*} [RCLike 𝕜] (hτ : 0 ≤ τ) (φ : ℝ → 𝕜) :
    volterraFun τ φ 0 = 0 :=
  volterraFun_of_nonneg hτ φ le_rfl

theorem volterraFun_of_le_neg {τ : ℝ} {𝕜 : Type*} [RCLike 𝕜] (hτ : 0 ≤ τ) (φ : ℝ → 𝕜)
    {θ : ℝ} (hθ : θ ≤ -τ) :
    volterraFun τ φ θ = volterraFun τ φ (-τ) := by
  have h1 : min θ 0 = θ := min_eq_left (hθ.trans (by linarith))
  have h2 : min (-τ) 0 = -τ := min_eq_left (by linarith)
  simp [volterraFun_def, h1, h2, max_eq_left hθ]

/-- `volterraFun` of an interval-integrable function on `[-τ, 0]` is absolutely continuous. -/
theorem volterraFun_absolutelyContinuousOnInterval {τ : ℝ} {𝕜 : Type*} [RCLike 𝕜]
    (hτ : 0 ≤ τ) {φ : ℝ → 𝕜} (hφ : IntervalIntegrable φ volume (-τ) 0) :
    AbsolutelyContinuousOnInterval (volterraFun τ φ) (-τ) 0 := by
  have hac := hφ.absolutelyContinuousOnInterval_intervalIntegral'
    (c := 0) Set.right_mem_uIcc
  have heq : Set.EqOn (fun θ ↦ ∫ s in (0 : ℝ)..θ, φ s) (volterraFun τ φ) (Set.uIcc (-τ) 0) := by
    intro θ hθ
    rw [Set.uIcc_of_le (by linarith)] at hθ
    rw [volterraFun_of_mem hθ, intervalIntegral.integral_symm, neg_neg]
  exact hac.congr heq

/-- Construct an `NBVFun τ 𝕜` from an interval-integrable function `φ` on `[-τ, 0]`. -/
def volterraOfIntegrable {τ : ℝ} {𝕜 : Type*} [RCLike 𝕜] (hτ : 0 ≤ τ) {φ : ℝ → 𝕜}
    (hφ : IntervalIntegrable φ volume (-τ) 0) : NBVFun τ 𝕜 where
  toFun := volterraFun τ φ
  bv_on' := by
    have hac := volterraFun_absolutelyContinuousOnInterval hτ hφ
    have hbv := hac.boundedVariationOn
    rwa [Set.uIcc_of_le (by linarith)] at hbv
  rightCont' θ hθ := by
    have hac := volterraFun_absolutelyContinuousOnInterval hτ hφ
    have hcont := hac.continuousOn
    rw [Set.uIcc_of_le (by linarith)] at hcont
    have hnhds : Set.Icc (-τ) 0 ∈ 𝓝 θ := Icc_mem_nhds hθ.1 hθ.2
    exact (hcont.continuousAt hnhds).continuousWithinAt
  map_zero' := volterraFun_zero_at hτ φ
  eq_of_le_neg' θ hθ := volterraFun_of_le_neg hτ φ hθ
  eq_of_nonneg' θ hθ := volterraFun_of_nonneg hτ φ hθ

@[simp]
theorem volterraOfIntegrable_apply {τ : ℝ} {𝕜 : Type*} [RCLike 𝕜] (hτ : 0 ≤ τ) {φ : ℝ → 𝕜}
    (hφ : IntervalIntegrable φ volume (-τ) 0) (θ : ℝ) :
    volterraOfIntegrable hτ hφ θ = volterraFun τ φ θ := by
  rfl

/-- Every `volterraOfIntegrable` belongs to `AC₀`. -/
theorem isAC0_volterraOfIntegrable {τ : ℝ} {𝕜 : Type*} [RCLike 𝕜] (hτ : 0 ≤ τ) {φ : ℝ → 𝕜}
    (hφ : IntervalIntegrable φ volume (-τ) 0) :
    IsAC0 (volterraOfIntegrable hτ hφ) :=
  (isAC0_iff _).mpr (volterraFun_absolutelyContinuousOnInterval hτ hφ)

/-- Almost everywhere on `[-τ, 0]`, `deriv (volterraOfIntegrable hτ hφ) θ = φ θ`. -/
theorem ae_deriv_volterraOfIntegrable {τ : ℝ} {𝕜 : Type*} [RCLike 𝕜] [hτ : Fact (0 < τ)]
    {φ : ℝ → 𝕜} (hφ : IntervalIntegrable φ volume (-τ) 0) :
    ∀ᵐ θ ∂volume.restrict (Set.Icc (-τ) 0),
      deriv (volterraOfIntegrable hτ.out.le hφ) θ = φ θ := by
  have hae := hφ.ae_hasDerivAt_integral
  rw [ae_restrict_iff' measurableSet_Icc]
  have hae2 : ∀ᵐ θ, θ ∉ ({-τ, 0} : Set ℝ) := by
    rw [ae_iff]
    have hset : {a : ℝ | ¬a ∉ ({-τ, 0} : Set ℝ)} = ({-τ, 0} : Set ℝ) := by
      ext a; simp only [Set.mem_ofPred_eq, not_not]
    rw [hset]
    exact ((Set.finite_singleton 0).insert (-τ)).measure_zero volume
  filter_upwards [hae, hae2] with θ hθ_der hθ_not hθ_mem
  have hmem_u : θ ∈ Set.uIcc (-τ) 0 := by rwa [Set.uIcc_of_le (by linarith [hτ.out])]
  have hd0 := hθ_der hmem_u 0 Set.right_mem_uIcc
  have hθ_Ioo : θ ∈ Set.Ioo (-τ) 0 := by
    refine ⟨lt_of_le_of_ne hθ_mem.1 ?_, lt_of_le_of_ne hθ_mem.2 ?_⟩
    · intro heq; exact hθ_not (by simp [heq])
    · intro heq; exact hθ_not (by simp [heq])
  have heq_nhds : (fun x ↦ ∫ s in (0 : ℝ)..x, φ s) =ᶠ[𝓝 θ]
      (volterraOfIntegrable hτ.out.le hφ : ℝ → 𝕜) := by
    filter_upwards [Ioo_mem_nhds hθ_Ioo.1 hθ_Ioo.2] with x hx
    rw [volterraOfIntegrable_apply, volterraFun_of_mem (Set.Ioo_subset_Icc_self hx),
      intervalIntegral.integral_symm]
  exact (hd0.congr_of_eventuallyEq heq_nhds.symm).deriv

/-- For `0 < τ` and interval-integrable `φ`, `‖volterraOfIntegrable hτ hφ‖ = ∫_{-τ}^0 ‖φ θ‖ dθ`. -/
theorem norm_volterraOfIntegrable {τ : ℝ} {𝕜 : Type*} [RCLike 𝕜] [hτ : Fact (0 < τ)]
    {φ : ℝ → 𝕜} (hφ : IntervalIntegrable φ volume (-τ) 0) :
    ‖volterraOfIntegrable hτ.out.le hφ‖ = ∫ θ in (-τ)..0, ‖φ θ‖ := by
  rw [(isAC0_volterraOfIntegrable hτ.out.le hφ).norm_eq_integral_deriv,
    intervalIntegral.integral_of_le (by linarith [hτ.out]),
    intervalIntegral.integral_of_le (by linarith [hτ.out]),
    MeasureTheory.restrict_Ioc_eq_restrict_Icc]
  refine integral_congr_ae ?_
  filter_upwards [ae_deriv_volterraOfIntegrable hφ] with θ hθ
  simp only [hθ]

/-- When `φ` is continuous on `[-τ, 0]`, `volterraOfIntegrable` has within-interval derivative
`φ θ` at every `θ ∈ [-τ, 0]`. -/
theorem hasDerivWithinAt_volterraOfIntegrable {τ : ℝ} {𝕜 : Type*} [RCLike 𝕜] (hτ : 0 < τ)
    {φ : ℝ → 𝕜} (hφ : ContinuousOn φ (Set.Icc (-τ) 0)) {θ : ℝ} (hθ : θ ∈ Set.Icc (-τ) 0) :
    HasDerivWithinAt (volterraOfIntegrable hτ.le (hφ.intervalIntegrable_of_Icc (by linarith)))
      (φ θ) (Set.Icc (-τ) 0) θ := by
  let ψext : ℝ → 𝕜 := Set.IccExtend (by linarith : -τ ≤ 0) (fun x : Set.Icc (-τ) 0 ↦ φ x.1)
  have hcont_ext : Continuous ψext :=
    (continuousOn_iff_continuous_domRestrict.mp hφ).comp continuous_projIcc
  have hderiv_ext : HasDerivAt (fun x ↦ ∫ s in (0 : ℝ)..x, ψext s) (ψext θ) θ :=
    intervalIntegral.integral_hasDerivAt_right
      (hcont_ext.intervalIntegrable 0 θ) (hcont_ext.stronglyMeasurableAtFilter _ _)
      hcont_ext.continuousAt
  have heq : Set.EqOn (volterraOfIntegrable hτ.le (hφ.intervalIntegrable_of_Icc (by linarith)))
      (fun x ↦ ∫ s in (0 : ℝ)..x, ψext s) (Set.Icc (-τ) 0) := by
    intro x hx
    rw [volterraOfIntegrable_apply, volterraFun_of_mem hx, intervalIntegral.integral_symm, neg_neg]
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun s hs ↦ ?_)
    have hs_Icc : s ∈ Set.Icc (-τ) 0 :=
      Set.uIcc_subset_Icc (Set.right_mem_Icc.mpr (by linarith)) hx (Set.uIoc_subset_uIcc hs)
    simp [ψext, Set.IccExtend_of_mem _ _ hs_Icc]
  have hsub : ψext θ = φ θ := Set.IccExtend_of_mem _ _ hθ
  rw [← hsub]
  exact hderiv_ext.hasDerivWithinAt.congr heq (heq hθ)

/-- Fundamental theorem of calculus for `ψ ∈ AC₀`: `volterraOfIntegrable (deriv ψ) = ψ`. -/
theorem volterraOfIntegrable_deriv_eq {τ : ℝ} {𝕜 : Type*} [RCLike 𝕜] [hτ : Fact (0 < τ)]
    {ψ : NBVFun τ 𝕜} (hψ : IsAC0 ψ) :
    volterraOfIntegrable hτ.out.le hψ.intervalIntegrable_deriv = ψ := by
  apply NBVFun.ext_Icc hτ.out.le
  intro θ hθ
  rw [volterraOfIntegrable_apply, volterraFun_of_mem hθ]
  have hsub : ∫ s in θ..0, deriv ψ s = ψ 0 - ψ θ :=
    (hψ.absolutelyContinuousOnInterval.mono (by
      rw [Set.uIcc_of_le hθ.2, Set.uIcc_of_le (by linarith [hτ.out])]
      exact Set.Icc_subset_Icc_left hθ.1)).integral_deriv_eq_sub_of_finiteDimensional
  rw [hsub, ψ.apply_zero, zero_sub, neg_neg]

/-- Stieltjes pairing against `volterraOfIntegrable`: `⟨k, V φ⟩ = ∫_{-τ}^0 k(-a) φ(a) da`. -/
theorem nbvPairing_volterraOfIntegrable {τ : ℝ} {𝕜 : Type*} [RCLike 𝕜] [hτ : Fact (0 < τ)]
    (k : ℝ → 𝕜) {φ : ℝ → 𝕜} (hφ : IntervalIntegrable φ volume (-τ) 0) :
    nbvPairing τ k (volterraOfIntegrable hτ.out.le hφ) =
      ∫ a in (-τ)..0, k (-a) * φ a := by
  rw [nbvPairing_eq_integral_deriv k (isAC0_volterraOfIntegrable hτ.out.le hφ),
    intervalIntegral.integral_of_le (by linarith [hτ.out]),
    intervalIntegral.integral_of_le (by linarith [hτ.out]),
    MeasureTheory.restrict_Ioc_eq_restrict_Icc]
  refine integral_congr_ae ?_
  filter_upwards [ae_deriv_volterraOfIntegrable hφ] with a ha
  rw [ha]

private def volterraContLinearMap (τ : ℝ) (𝕜 : Type*) [RCLike 𝕜] [hτ : Fact (0 < τ)] :
    C(Set.Icc (-τ) 0, 𝕜) →ₗ[𝕜] NBVFun τ 𝕜 where
  toFun φ := volterraOfIntegrable hτ.out.le
    ((φ.continuous.comp continuous_projIcc).intervalIntegrable (-τ) 0)
  map_add' φ₁ φ₂ := by
    refine NBVFun.ext_Icc hτ.out.le fun θ hθ ↦ ?_
    simp only [volterraOfIntegrable_apply, volterraFun_of_mem hθ, NBVFun.add_apply]
    have hi₁ : IntervalIntegrable (fun s ↦ φ₁ (Set.projIcc (-τ) 0 (by linarith [hτ.out]) s))
        volume θ 0 :=
      (φ₁.continuous.comp continuous_projIcc).intervalIntegrable θ 0
    have hi₂ : IntervalIntegrable (fun s ↦ φ₂ (Set.projIcc (-τ) 0 (by linarith [hτ.out]) s))
        volume θ 0 :=
      (φ₂.continuous.comp continuous_projIcc).intervalIntegrable θ 0
    have hfun : (fun s ↦ (φ₁ + φ₂) (Set.projIcc (-τ) 0 (by linarith [hτ.out]) s)) =
        (fun s ↦ φ₁ (Set.projIcc (-τ) 0 (by linarith [hτ.out]) s) +
          φ₂ (Set.projIcc (-τ) 0 (by linarith [hτ.out]) s)) := rfl
    change -∫ s in θ..0, (φ₁ + φ₂) (Set.projIcc (-τ) 0 (by linarith [hτ.out]) s) = _
    rw [hfun, intervalIntegral.integral_add hi₁ hi₂, neg_add]
    rfl
  map_smul' c φ := by
    refine NBVFun.ext_Icc hτ.out.le fun θ hθ ↦ ?_
    simp only [volterraOfIntegrable_apply, volterraFun_of_mem hθ, RingHom.id_apply,
      NBVFun.smul_apply]
    have hfun : (fun s ↦ (c • φ) (Set.projIcc (-τ) 0 (by linarith [hτ.out]) s)) =
        (fun s ↦ c * φ (Set.projIcc (-τ) 0 (by linarith [hτ.out]) s)) := rfl
    change -∫ s in θ..0, (c • φ) (Set.projIcc (-τ) 0 (by linarith [hτ.out]) s) = _
    rw [hfun, intervalIntegral.integral_const_mul, mul_neg]
    rfl

/-- Continuous linear Volterra operator `V : C([-τ, 0], 𝕜) →L[𝕜] NBVFun τ 𝕜`. -/
def volterraContOp (τ : ℝ) (𝕜 : Type*) [RCLike 𝕜] [hτ : Fact (0 < τ)] :
    C(Set.Icc (-τ) 0, 𝕜) →L[𝕜] NBVFun τ 𝕜 :=
  (volterraContLinearMap τ 𝕜).mkContinuous τ fun φ ↦ by
    change ‖volterraOfIntegrable hτ.out.le
      ((φ.continuous.comp continuous_projIcc).intervalIntegrable (-τ) 0)‖ ≤ _
    rw [norm_volterraOfIntegrable]
    have hle : ∫ θ in (-τ)..0, ‖φ (Set.projIcc (-τ) 0 (by linarith [hτ.out]) θ)‖ ≤
        ∫ _ in (-τ)..0, ‖φ‖ := by
      refine intervalIntegral.integral_mono_on (by linarith [hτ.out]) ?_ ?_ (fun θ _ ↦ ?_)
      · exact ((φ.continuous.comp continuous_projIcc).norm).intervalIntegrable (-τ) 0
      · exact intervalIntegrable_const
      · exact φ.norm_coe_le_norm _
    exact hle.trans_eq (by simp)

@[simp]
theorem volterraContOp_apply {τ : ℝ} {𝕜 : Type*} [RCLike 𝕜] [hτ : Fact (0 < τ)]
    (φ : C(Set.Icc (-τ) 0, 𝕜)) (θ : ℝ) :
    volterraContOp τ 𝕜 φ θ =
      volterraFun τ (fun s ↦ φ (Set.projIcc (-τ) 0 (by linarith [hτ.out]) s)) θ := by
  rfl

/-- Evaluation of `volterraContOp φ` at `θ ∈ [-τ, 0]` as `-∫ s in θ..0, φ s`. -/
theorem volterraContOp_apply_mem {τ : ℝ} {𝕜 : Type*} [RCLike 𝕜] [hτ : Fact (0 < τ)]
    (φ : C(Set.Icc (-τ) 0, 𝕜)) {θ : ℝ} (hθ : θ ∈ Set.Icc (-τ) 0) :
    volterraContOp τ 𝕜 φ θ =
      -∫ s in θ..0, φ (Set.projIcc (-τ) 0 (by linarith [hτ.out]) s) := by
  rw [volterraContOp_apply, volterraFun_of_mem hθ]

/-- Every `volterraContOp φ` belongs to `AC₀`. -/
theorem isAC0_volterraContOp {τ : ℝ} {𝕜 : Type*} [RCLike 𝕜] [hτ : Fact (0 < τ)]
    (φ : C(Set.Icc (-τ) 0, 𝕜)) :
    IsAC0 (volterraContOp τ 𝕜 φ) :=
  isAC0_volterraOfIntegrable hτ.out.le
    ((φ.continuous.comp continuous_projIcc).intervalIntegrable (-τ) 0)

/-- Operator norm bound `‖volterraContOp τ 𝕜‖ ≤ τ`. -/
theorem norm_volterraContOp_le {τ : ℝ} {𝕜 : Type*} [RCLike 𝕜] [hτ : Fact (0 < τ)] :
    ‖volterraContOp τ 𝕜‖ ≤ τ :=
  LinearMap.mkContinuous_norm_le _ hτ.out.le _

private def volterraContLinearMapC (τ : ℝ) (𝕜 : Type*) [RCLike 𝕜] [hτ : Fact (0 < τ)] :
    C(Set.Icc (-τ) 0, 𝕜) →ₗ[𝕜] C(Set.Icc (-τ) 0, 𝕜) where
  toFun φ :=
    ⟨fun x ↦ volterraContOp τ 𝕜 φ x.1,
      (isAC0_volterraContOp φ).continuous hτ.out.le |>.comp continuous_subtype_val⟩
  map_add' φ₁ φ₂ := by ext x; simp
  map_smul' c φ := by ext x; simp

/-- Continuous linear Volterra operator `V : C([-τ, 0], 𝕜) →L[𝕜] C([-τ, 0], 𝕜)`. -/
def volterraCont (τ : ℝ) (𝕜 : Type*) [RCLike 𝕜] [hτ : Fact (0 < τ)] :
    C(Set.Icc (-τ) 0, 𝕜) →L[𝕜] C(Set.Icc (-τ) 0, 𝕜) :=
  (volterraContLinearMapC τ 𝕜).mkContinuous τ fun φ ↦ by
    rw [ContinuousMap.norm_le _ (mul_nonneg hτ.out.le (norm_nonneg φ))]
    intro x
    calc
      ‖volterraContOp τ 𝕜 φ x.1‖ ≤ ‖volterraContOp τ 𝕜 φ‖ :=
        (volterraContOp τ 𝕜 φ).norm_apply_le_norm x.1
      _ ≤ τ * ‖φ‖ := (volterraContOp τ 𝕜).le_opNorm φ |>.trans
          (mul_le_mul_of_nonneg_right norm_volterraContOp_le (norm_nonneg φ))

@[simp]
theorem volterraCont_apply {τ : ℝ} {𝕜 : Type*} [RCLike 𝕜] [hτ : Fact (0 < τ)]
    (φ : C(Set.Icc (-τ) 0, 𝕜)) (x : Set.Icc (-τ) 0) :
    volterraCont τ 𝕜 φ x = volterraContOp τ 𝕜 φ x.1 := by
  rfl

/-- Operator norm bound `‖volterraCont τ 𝕜‖ ≤ τ`. -/
theorem norm_volterraCont_le {τ : ℝ} {𝕜 : Type*} [RCLike 𝕜] [hτ : Fact (0 < τ)] :
    ‖volterraCont τ 𝕜‖ ≤ τ :=
  LinearMap.mkContinuous_norm_le _ hτ.out.le _

/-- `volterraCont φ` is Lipschitz with constant `‖φ‖₊`. -/
theorem lipschitzWith_volterraCont {τ : ℝ} {𝕜 : Type*} [RCLike 𝕜] [hτ : Fact (0 < τ)]
    (φ : C(Set.Icc (-τ) 0, 𝕜)) :
    LipschitzWith ‖φ‖₊ (volterraCont τ 𝕜 φ) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, volterraCont_apply, volterraCont_apply,
    volterraContOp_apply_mem _ x.2, volterraContOp_apply_mem _ y.2]
  have hi : ∀ a b : ℝ, IntervalIntegrable
      (fun s ↦ φ (Set.projIcc (-τ) 0 (by linarith [hτ.out]) s)) volume a b := fun a b ↦
    (φ.continuous.comp continuous_projIcc).intervalIntegrable a b
  have heq : (-∫ s in x.1..0, φ (Set.projIcc (-τ) 0 (by linarith [hτ.out]) s)) -
      (-∫ s in y.1..0, φ (Set.projIcc (-τ) 0 (by linarith [hτ.out]) s)) =
      ∫ s in y.1..x.1, φ (Set.projIcc (-τ) 0 (by linarith [hτ.out]) s) := by
    rw [intervalIntegral.integral_symm 0 x.1, intervalIntegral.integral_symm 0 y.1,
      neg_neg, neg_neg]
    exact intervalIntegral.integral_interval_sub_left (hi 0 x.1) (hi 0 y.1)
  rw [heq]
  calc
    ‖∫ s in y.1..x.1, φ (Set.projIcc (-τ) 0 (by linarith [hτ.out]) s)‖
      ≤ ‖φ‖ * |x.1 - y.1| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun s _ ↦ φ.norm_coe_le_norm _
    _ = (‖φ‖₊ : ℝ) * dist x y := by rw [coe_nnNorm, Subtype.dist_eq, Real.dist_eq]

private def volterraNBVLinearMap (τ : ℝ) (𝕜 : Type*) [RCLike 𝕜] [hτ : Fact (0 < τ)] :
    NBVFun τ 𝕜 →ₗ[𝕜] NBVFun τ 𝕜 where
  toFun φ := volterraOfIntegrable hτ.out.le φ.intervalIntegrable
  map_add' φ₁ φ₂ := by
    apply NBVFun.ext_Icc hτ.out.le
    intro θ hθ
    simp only [volterraOfIntegrable_apply, volterraFun_of_mem hθ, NBVFun.add_apply]
    have hi₁ : IntervalIntegrable φ₁ volume θ 0 :=
      φ₁.intervalIntegrable.mono_set (by
        rw [Set.uIcc_of_le hθ.2, Set.uIcc_of_le (by linarith [hτ.out])]
        exact Set.Icc_subset_Icc_left hθ.1)
    have hi₂ : IntervalIntegrable φ₂ volume θ 0 :=
      φ₂.intervalIntegrable.mono_set (by
        rw [Set.uIcc_of_le hθ.2, Set.uIcc_of_le (by linarith [hτ.out])]
        exact Set.Icc_subset_Icc_left hθ.1)
    have hfun : (⇑(φ₁ + φ₂) : ℝ → 𝕜) = fun s ↦ φ₁ s + φ₂ s := rfl
    change -∫ s in θ..0, (⇑(φ₁ + φ₂)) s = _
    rw [hfun, intervalIntegral.integral_add hi₁ hi₂, neg_add]
  map_smul' c φ := by
    apply NBVFun.ext_Icc hτ.out.le
    intro θ hθ
    simp only [volterraOfIntegrable_apply, volterraFun_of_mem hθ, RingHom.id_apply,
      NBVFun.smul_apply]
    have hfun : (⇑(c • φ) : ℝ → 𝕜) = fun s ↦ c * φ s := by ext s; simp
    change -∫ s in θ..0, (⇑(c • φ)) s = _
    rw [hfun, intervalIntegral.integral_const_mul, mul_neg]

/-- Restriction `V|_{NBV} : NBVFun τ 𝕜 →L[𝕜] NBVFun τ 𝕜`. -/
def volterraNBV (τ : ℝ) (𝕜 : Type*) [RCLike 𝕜] [hτ : Fact (0 < τ)] :
    NBVFun τ 𝕜 →L[𝕜] NBVFun τ 𝕜 :=
  (volterraNBVLinearMap τ 𝕜).mkContinuous τ fun φ ↦ by
    change ‖volterraOfIntegrable hτ.out.le φ.intervalIntegrable‖ ≤ _
    rw [norm_volterraOfIntegrable]
    have hle : ∫ θ in (-τ)..0, ‖φ θ‖ ≤ ∫ _ in (-τ)..0, ‖φ‖ := by
      refine intervalIntegral.integral_mono_on (by linarith [hτ.out])
        φ.intervalIntegrable.norm intervalIntegrable_const fun θ _ ↦ φ.norm_apply_le_norm θ
    exact hle.trans_eq (by simp)

@[simp]
theorem volterraNBV_apply {τ : ℝ} {𝕜 : Type*} [RCLike 𝕜] [hτ : Fact (0 < τ)]
    (φ : NBVFun τ 𝕜) (θ : ℝ) :
    volterraNBV τ 𝕜 φ θ = volterraFun τ φ θ := by
  rfl

/-- `volterraNBV` takes values in `AC₀`. -/
theorem isAC0_volterraNBV {τ : ℝ} {𝕜 : Type*} [RCLike 𝕜] [hτ : Fact (0 < τ)]
    (φ : NBVFun τ 𝕜) :
    IsAC0 (volterraNBV τ 𝕜 φ) :=
  isAC0_volterraOfIntegrable hτ.out.le φ.intervalIntegrable

private theorem lp_intervalIntegrable {τ : ℝ} {𝕜 : Type*} [RCLike 𝕜] [hτ : Fact (0 < τ)]
    (f : MeasureTheory.Lp 𝕜 1 (volume.restrict (Set.Icc (-τ) 0))) :
    IntervalIntegrable f volume (-τ) 0 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [hτ.out])]
  exact (MeasureTheory.L1.integrable_coeFn f).mono_measure
    (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl)

/-- Linear isometric embedding `V : L¹([-τ, 0], 𝕜) →ₗᵢ[𝕜] NBVFun τ 𝕜`. -/
def volterraLp (τ : ℝ) (𝕜 : Type*) [RCLike 𝕜] [hτ : Fact (0 < τ)] :
    MeasureTheory.Lp 𝕜 1 (volume.restrict (Set.Icc (-τ) 0)) →ₗᵢ[𝕜] NBVFun τ 𝕜 where
  toFun f := volterraOfIntegrable hτ.out.le (lp_intervalIntegrable f)
  map_add' f₁ f₂ := by
    apply NBVFun.ext_Icc hτ.out.le
    intro θ hθ
    simp only [volterraOfIntegrable_apply, volterraFun_of_mem hθ, NBVFun.add_apply]
    have hsub : Set.Ioc θ 0 ⊆ Set.Icc (-τ) 0 :=
      (Set.Ioc_subset_Ioc_left hθ.1).trans Set.Ioc_subset_Icc_self
    have hae : (⇑(f₁ + f₂) : ℝ → 𝕜) =ᵐ[volume.restrict (Set.Ioc θ 0)]
        (fun s ↦ f₁ s + f₂ s) :=
      ae_restrict_of_ae_restrict_of_subset hsub (MeasureTheory.Lp.coeFn_add f₁ f₂)
    have hcongr : ∫ s in θ..0, (f₁ + f₂) s = ∫ s in θ..0, (f₁ s + f₂ s) := by
      rw [intervalIntegral.integral_of_le hθ.2, intervalIntegral.integral_of_le hθ.2]
      exact integral_congr_ae hae
    have hi₁ : IntervalIntegrable f₁ volume θ 0 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hθ.2]
      exact (MeasureTheory.L1.integrable_coeFn f₁).mono_measure
        (Measure.restrict_mono hsub le_rfl)
    have hi₂ : IntervalIntegrable f₂ volume θ 0 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hθ.2]
      exact (MeasureTheory.L1.integrable_coeFn f₂).mono_measure
        (Measure.restrict_mono hsub le_rfl)
    change -∫ s in θ..0, (f₁ + f₂) s = (-∫ s in θ..0, f₁ s) + (-∫ s in θ..0, f₂ s)
    rw [hcongr, intervalIntegral.integral_add hi₁ hi₂, neg_add]
  map_smul' c f := by
    apply NBVFun.ext_Icc hτ.out.le
    intro θ hθ
    simp only [volterraOfIntegrable_apply, volterraFun_of_mem hθ, RingHom.id_apply,
      NBVFun.smul_apply]
    have hsub : Set.Ioc θ 0 ⊆ Set.Icc (-τ) 0 :=
      (Set.Ioc_subset_Ioc_left hθ.1).trans Set.Ioc_subset_Icc_self
    have hae : (⇑(c • f) : ℝ → 𝕜) =ᵐ[volume.restrict (Set.Ioc θ 0)] (fun s ↦ c * f s) :=
      ae_restrict_of_ae_restrict_of_subset hsub (MeasureTheory.Lp.coeFn_smul c f)
    have hcongr : ∫ s in θ..0, (c • f) s = ∫ s in θ..0, c * f s := by
      rw [intervalIntegral.integral_of_le hθ.2, intervalIntegral.integral_of_le hθ.2]
      exact integral_congr_ae hae
    change -∫ s in θ..0, (c • f) s = c * (-∫ s in θ..0, f s)
    rw [hcongr, intervalIntegral.integral_const_mul, mul_neg]
  norm_map' f := by
    change ‖volterraOfIntegrable hτ.out.le (lp_intervalIntegrable f)‖ = ‖f‖
    rw [norm_volterraOfIntegrable, intervalIntegral.integral_of_le (by linarith [hτ.out]),
      MeasureTheory.restrict_Ioc_eq_restrict_Icc, MeasureTheory.L1.norm_eq_integral_norm]

@[simp]
theorem volterraLp_apply {τ : ℝ} {𝕜 : Type*} [RCLike 𝕜] [hτ : Fact (0 < τ)]
    (f : MeasureTheory.Lp 𝕜 1 (volume.restrict (Set.Icc (-τ) 0))) (θ : ℝ) :
    volterraLp τ 𝕜 f θ = volterraFun τ f θ := by
  rfl

/-- Every `volterraLp f` belongs to `AC₀`. -/
theorem isAC0_volterraLp {τ : ℝ} {𝕜 : Type*} [RCLike 𝕜] [hτ : Fact (0 < τ)]
    (f : MeasureTheory.Lp 𝕜 1 (volume.restrict (Set.Icc (-τ) 0))) :
    IsAC0 (volterraLp τ 𝕜 f) :=
  isAC0_volterraOfIntegrable hτ.out.le (lp_intervalIntegrable f)

/-- `volterraLp` applied to a constant `L¹` function gives `θ ↦ θ * c` on `[-τ, 0]`. -/
theorem volterraLp_constL1 {τ : ℝ} {𝕜 : Type*} [RCLike 𝕜] [hτ : Fact (0 < τ)] (c : 𝕜)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (-τ) 0) :
    volterraLp τ 𝕜 (constL1 τ c) θ = (θ : 𝕜) * c := by
  rw [volterraLp_apply, volterraFun_of_mem hθ, intervalIntegral.integral_of_le hθ.2]
  have hsub : Set.Ioc θ 0 ⊆ Set.Icc (-τ) 0 :=
    (Set.Ioc_subset_Ioc_left hθ.1).trans Set.Ioc_subset_Icc_self
  have hae : (⇑(constL1 τ c) : ℝ → 𝕜) =ᵐ[volume.restrict (Set.Ioc θ 0)] (fun _ ↦ c) :=
    ae_restrict_of_ae_restrict_of_subset hsub (coeFn_constL1 τ c)
  rw [integral_congr_ae hae, setIntegral_const, Real.volume_real_Ioc_of_le hθ.2,
    zero_sub, RCLike.real_smul_eq_coe_mul]
  push_cast
  ring

/-! ### Multivalued Generator `C₀` and Domain `D(C₀)` -/

/-- Multivalued operator `C₀ = (V|_{NBV})⁻¹`: `φ ∈ C0Set ψ` iff `volterraNBV φ = ψ`. -/
def C0Set {τ : ℝ} {𝕜 : Type*} [RCLike 𝕜] [Fact (0 < τ)] (ψ : NBVFun τ 𝕜) :
    Set (NBVFun τ 𝕜) :=
  { φ | volterraNBV τ 𝕜 φ = ψ }

/-- Membership characterization for `C0Set`. -/
@[simp]
theorem mem_C0Set_iff {τ : ℝ} {𝕜 : Type*} [RCLike 𝕜] [hτ : Fact (0 < τ)] (ψ φ : NBVFun τ 𝕜) :
    φ ∈ C0Set ψ ↔ volterraNBV τ 𝕜 φ = ψ := by
  rfl

/-- Domain `D(C₀) = { ψ ∈ AC₀ | ∃ φ ∈ NBV, V φ = ψ }`. -/
def C0Domain (τ : ℝ) (𝕜 : Type*) [RCLike 𝕜] [Fact (0 < τ)] : Set (NBVFun τ 𝕜) :=
  { ψ | (C0Set ψ).Nonempty }

/-- Membership characterization for `C0Domain`. -/
@[simp]
theorem mem_C0Domain_iff {τ : ℝ} {𝕜 : Type*} [RCLike 𝕜] [hτ : Fact (0 < τ)] (ψ : NBVFun τ 𝕜) :
    ψ ∈ C0Domain τ 𝕜 ↔ ∃ φ : NBVFun τ 𝕜, volterraNBV τ 𝕜 φ = ψ := by
  rfl

/-- Every `ψ ∈ D(C₀)` belongs to `AC₀`. -/
theorem isAC0_of_mem_C0Domain {τ : ℝ} {𝕜 : Type*} [RCLike 𝕜] [hτ : Fact (0 < τ)]
    {ψ : NBVFun τ 𝕜} (hψ : ψ ∈ C0Domain τ 𝕜) : IsAC0 ψ := by
  obtain ⟨φ, rfl⟩ := hψ
  exact isAC0_volterraNBV φ

end Volterra

end Papers.arxiv_2012_05364
