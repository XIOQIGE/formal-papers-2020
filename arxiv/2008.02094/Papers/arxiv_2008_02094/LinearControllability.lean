module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hugo Leiva, Walid Zouhair, Mozhgan
   entekhabi Entekhabi, Euro Lucena Delgado, "Approximate controllability of semi-linear heat
   equation with Non-instantaneous impulses, memory and delay", arXiv:2008.02094,
   https://arxiv.org/abs/2008.02094. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.TikhonovConvergence
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.Semigroups.Defs
public import TauCeti.Analysis.Semigroups.Identity

import PaperLib.Analysis.Semigroups.CommutingPerturbation
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
# Abstract Linear Controllability, Gramians, and Tikhonov Regularization

Hilbert-space controllability operators, controllability Gramians, Tikhonov steering controls,
and abstract approximate-controllability characterizations for linear evolution equations
`ω'(t) = A ω(t) + B u(t)` driven by a `C₀`-semigroup `S` on a real Hilbert space `X` with control
space `U`.

## Main declarations

- General Hilbert-space operator controllability and Tikhonov regularization:
  `gramian`, `tikhonovControlOp`, `controlApprox`, `tikhonovErrorOp`, `errorApprox`,
  `apply_tikhonovControlOp`, `apply_controlApprox`, `gramian_tfae`,
  `tendsto_apply_tikhonovControlOp_of_denseRange`, `tendsto_apply_controlApprox_of_denseRange`.
- Bochner $L^2((t_0, T]; U)$ controllability map, adjoint, and Gramian:
  `ControlL2`, `restrictControlL2`, `extendControlL2`, `spliceControlL2`, `abstractControlMap`,
  `abstractControlMap_adjoint_ae`, `abstractControlMap_adjoint_eq_zero_iff_forall_Icc`,
  `abstractControlMap_adjoint_eq_zero_iff_forall_Ioc`, `abstractGramian`,
  `abstractGramian_apply_eq_integral`, `inner_abstractGramian_self_eq_integral`.
- Linear mild solutions, approximate controllability, and Tikhonov steering:
  `linearMildSolution`, `IsApproxControllableLinearOn`,
  `isApproxControllableLinearOn_iff_denseRange`, `linearSystem_approxControllable_tfae`,
  `linearSystem_approxControllable_tfae_of_le`, `linearSteeringControl`,
  `linearSteeringControlExt`, `linearMildSolution_linearSteeringControl`,
  `linearMildSolution_linearSteeringControlExt`,
  `tendsto_linearMildSolution_linearSteeringControl`,
  `tendsto_linearMildSolution_linearSteeringControlExt`.
- Non-vacuity and sharpness witnesses on `ℝ`:
  `exists_approxControllable_real_id`, `not_approxControllable_at_endpoint_real_id`.

## Source correspondence

From `Semilinear_heat_equation_with_NII.tex` (`arXiv:2008.02094v3`):

- Section 3, equation `(3.1)`: `linearMildSolution`, `IsApproxControllableLinearOn`.
- Section 3, Definition 3.1: `ControlL2`, `abstractControlMap`, `abstractControlMap_adjoint_ae`,
  `abstractGramian`, `abstractGramian_apply_eq_integral`.
- Section 3, Lemma 3.1: `gramian_tfae`, `linearSystem_approxControllable_tfae`,
  `linearSystem_approxControllable_tfae_of_le`.
- Section 3, Remark 3.1: `tikhonovControlOp`, `controlApprox`, `tikhonovErrorOp`, `errorApprox`,
  `apply_tikhonovControlOp`, `apply_controlApprox`,
  `tendsto_apply_tikhonovControlOp_of_denseRange`, `tendsto_apply_controlApprox_of_denseRange`.
- Section 3, Lemma 3.2 (abstract Tikhonov steering part): `linearSteeringControl`,
  `linearSteeringControlExt`, `linearMildSolution_linearSteeringControl`,
  `tendsto_linearMildSolution_linearSteeringControl`,
  `tendsto_linearMildSolution_linearSteeringControlExt`.

## Formalization notes

In `arXiv:2008.02094v3`, Section 3 introductory prose (line 463) specifies `l > 0` for the linear
heat equation (Lemma 3.2), whereas Definition 3.1 still specifies `l ∈ [0, T)` and Lemma 3.1 still
states the closed-interval adjoint observability condition (b) on `[T - l, T]`. At the endpoint
`l = 0` (`t₀ = T`), the interval `[T, T] = {T}` is a singleton while the control interval `(T, T]`
is empty, so `G_{T,0} = 0`; condition (b) on `[T, T]` reduces to injectivity of `B^*` (which
holds, for instance, for `B = id` on any nontrivial Hilbert space `X`), whereas approximate
controllability and conditions (a), (c), and (d) fail
(`not_approxControllable_at_endpoint_real_id`). Restricting to `0 < l` (`t₀ < T`) restores the
closed-interval equivalence (`linearSystem_approxControllable_tfae`), while formulating (b) on
`(t₀, T]` gives an equivalence valid for all `0 ≤ t₀ ≤ T`
(`linearSystem_approxControllable_tfae_of_le`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace

namespace Papers.arxiv_2008_02094

/-! ### 1. General Hilbert-space operator controllability and Tikhonov regularization -/

section GeneralOperator

variable {W X : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- The controllability Gramian `G ∘ G^* : X →L[ℝ] X` of a bounded linear operator `G : W →L[ℝ] X`
between real Hilbert spaces. -/
def gramian (G : W →L[ℝ] X) : X →L[ℝ] X :=
  G.comp G.adjoint

/-- Definitional equation for `gramian`. -/
theorem gramian_def (G : W →L[ℝ] X) :
    gramian G = G.comp G.adjoint := rfl

/-- Pointwise evaluation of `gramian`. -/
@[simp, grind =]
theorem gramian_apply (G : W →L[ℝ] X) (x : X) :
    gramian G x = G (G.adjoint x) := rfl

/-- The Gramian `G ∘ G^*` is self-adjoint. -/
theorem gramian_isSelfAdjoint (G : W →L[ℝ] X) :
    IsSelfAdjoint (gramian G) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', gramian_def, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint]

/-- Quadratic form identity `⟪gramian G x, x⟫_ℝ = ‖G.adjoint x‖ ^ 2`. -/
theorem inner_gramian_self (G : W →L[ℝ] X) (x : X) :
    ⟪gramian G x, x⟫_ℝ = ‖G.adjoint x‖ ^ 2 := by
  rw [gramian_apply, ← ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]

/-- Nonnegativity of the Gramian quadratic form `0 ≤ ⟪gramian G x, x⟫_ℝ`. -/
theorem inner_gramian_self_nonneg (G : W →L[ℝ] X) (x : X) :
    0 ≤ ⟪gramian G x, x⟫_ℝ := by
  rw [inner_gramian_self]
  exact sq_nonneg _

/-- Positivity of `gramian G` in the Hilbert-space operator sense. -/
theorem gramian_isPositive (G : W →L[ℝ] X) :
    ContinuousLinearMap.IsPositive (gramian G) :=
  ContinuousLinearMap.isPositive_def'.mpr ⟨gramian_isSelfAdjoint G, fun x ↦ by
    rw [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_real]
    exact inner_gramian_self_nonneg G x⟩

/-- Identification of `(G^*).tikhonovNormalOp α` with `gramian G + α • id_X`. -/
theorem adjoint_tikhonovNormalOp_eq_gramian_add (G : W →L[ℝ] X) (α : ℝ) :
    G.adjoint.tikhonovNormalOp α = gramian G + α • ContinuousLinearMap.id ℝ X := by
  rw [ContinuousLinearMap.tikhonovNormalOp_def, ContinuousLinearMap.adjoint_adjoint,
    gramian_def, RCLike.ofReal_real_eq_id, id_eq]

/-- The Tikhonov control operator `G^* (α I + G G^*)⁻¹ : X →L[ℝ] W` for `0 < α`. -/
def tikhonovControlOp (G : W →L[ℝ] X) {α : ℝ} (hα : 0 < α) : X →L[ℝ] W :=
  G.adjoint.comp (G.adjoint.tikhonovNormalEquiv hα).symm.toContinuousLinearMap

/-- Definitional equation for `tikhonovControlOp`. -/
theorem tikhonovControlOp_def (G : W →L[ℝ] X) {α : ℝ} (hα : 0 < α) :
    tikhonovControlOp G hα =
      G.adjoint.comp (G.adjoint.tikhonovNormalEquiv hα).symm.toContinuousLinearMap := rfl

/-- Pointwise evaluation of `tikhonovControlOp`. -/
@[simp, grind =]
theorem tikhonovControlOp_apply (G : W →L[ℝ] X) {α : ℝ} (hα : 0 < α) (x : X) :
    tikhonovControlOp G hα x = G.adjoint ((G.adjoint.tikhonovNormalEquiv hα).symm x) := rfl

/-- The Tikhonov regularized control vector `G^* (α I + G G^*)⁻¹ x : W` for `0 < α`. -/
def controlApprox (G : W →L[ℝ] X) {α : ℝ} (hα : 0 < α) (x : X) : W :=
  G.adjoint ((G.adjoint.tikhonovNormalEquiv hα).symm x)

/-- Definitional equation for `controlApprox`. -/
theorem controlApprox_def (G : W →L[ℝ] X) {α : ℝ} (hα : 0 < α) (x : X) :
    controlApprox G hα x = G.adjoint ((G.adjoint.tikhonovNormalEquiv hα).symm x) := rfl

/-- Identification of `controlApprox G hα x` with `tikhonovControlOp G hα x`. -/
theorem controlApprox_eq_tikhonovControlOp (G : W →L[ℝ] X) {α : ℝ} (hα : 0 < α) (x : X) :
    controlApprox G hα x = tikhonovControlOp G hα x := rfl

/-- The Tikhonov approximation error operator `α (α I + G G^*)⁻¹ : X →L[ℝ] X` for `0 < α`. -/
def tikhonovErrorOp (G : W →L[ℝ] X) {α : ℝ} (hα : 0 < α) : X →L[ℝ] X :=
  α • (G.adjoint.tikhonovNormalEquiv hα).symm.toContinuousLinearMap

/-- Definitional equation for `tikhonovErrorOp`. -/
theorem tikhonovErrorOp_def (G : W →L[ℝ] X) {α : ℝ} (hα : 0 < α) :
    tikhonovErrorOp G hα =
      α • (G.adjoint.tikhonovNormalEquiv hα).symm.toContinuousLinearMap := rfl

/-- Pointwise evaluation of `tikhonovErrorOp`. -/
@[simp, grind =]
theorem tikhonovErrorOp_apply (G : W →L[ℝ] X) {α : ℝ} (hα : 0 < α) (x : X) :
    tikhonovErrorOp G hα x = α • (G.adjoint.tikhonovNormalEquiv hα).symm x := rfl

/-- The Tikhonov approximation error vector `α (α I + G G^*)⁻¹ x : X` for `0 < α`. -/
def errorApprox (G : W →L[ℝ] X) {α : ℝ} (hα : 0 < α) (x : X) : X :=
  α • (G.adjoint.tikhonovNormalEquiv hα).symm x

/-- Definitional equation for `errorApprox`. -/
theorem errorApprox_def (G : W →L[ℝ] X) {α : ℝ} (hα : 0 < α) (x : X) :
    errorApprox G hα x = α • (G.adjoint.tikhonovNormalEquiv hα).symm x := rfl

/-- Identification of `errorApprox G hα x` with `tikhonovErrorOp G hα x`. -/
theorem errorApprox_eq_tikhonovErrorOp (G : W →L[ℝ] X) {α : ℝ} (hα : 0 < α) (x : X) :
    errorApprox G hα x = tikhonovErrorOp G hα x := rfl

/-- Exact error identity `G (tikhonovControlOp G hα x) = x - errorApprox G hα x`. -/
theorem apply_tikhonovControlOp (G : W →L[ℝ] X) {α : ℝ} (hα : 0 < α) (x : X) :
    G (tikhonovControlOp G hα x) = x - errorApprox G hα x := by
  let z := (G.adjoint.tikhonovNormalEquiv hα).symm x
  have hnorm : G.adjoint.tikhonovNormalOp α z = x :=
    G.adjoint.tikhonovNormalOp_tikhonovNormalEquiv_symm hα x
  rw [adjoint_tikhonovNormalOp_eq_gramian_add, add_apply, smul_apply,
    ContinuousLinearMap.id_apply, gramian_apply] at hnorm
  change G (G.adjoint z) = x - α • z
  exact eq_sub_of_add_eq hnorm

/-- Exact error identity `G (controlApprox G hα x) = x - errorApprox G hα x`. -/
theorem apply_controlApprox (G : W →L[ℝ] X) {α : ℝ} (hα : 0 < α) (x : X) :
    G (controlApprox G hα x) = x - errorApprox G hα x :=
  apply_tikhonovControlOp G hα x

/-- Bridge between `tikhonovControlOp` and `ContinuousLinearMap.tikhonovOp`:
`G (tikhonovControlOp G hα x) = G.adjoint.tikhonovOp hα (G.adjoint x)`. -/
theorem apply_tikhonovControlOp_eq_tikhonovOp (G : W →L[ℝ] X) {α : ℝ} (hα : 0 < α) (x : X) :
    G (tikhonovControlOp G hα x) = G.adjoint.tikhonovOp hα (G.adjoint x) := by
  have hbias := G.adjoint.sub_tikhonovOp_apply_eq hα x
  rw [RCLike.ofReal_real_eq_id, id_eq] at hbias
  have hctl := apply_tikhonovControlOp G hα x
  rw [errorApprox_def, ← hbias] at hctl
  rw [hctl, sub_sub_cancel]

omit [CompleteSpace W] [CompleteSpace X] in
private theorem denseRange_iff_range_topologicalClosure_eq_top (G : W →L[ℝ] X) :
    DenseRange G ↔ (LinearMap.range (G : W →ₗ[ℝ] X)).topologicalClosure = ⊤ := by
  rw [← Submodule.dense_iff_topologicalClosure_eq_top]
  rfl

private theorem range_topologicalClosure_eq_top_iff_ker_adjoint_eq_bot (G : W →L[ℝ] X) :
    (LinearMap.range (G : W →ₗ[ℝ] X)).topologicalClosure = ⊤ ↔
      LinearMap.ker (G.adjoint : X →ₗ[ℝ] W) = ⊥ := by
  rw [Submodule.topologicalClosure_eq_top_iff, G.orthogonal_range]

/-- Triviality of `ker G^*` is equivalent to strict positivity of `⟪gramian G x, x⟫_ℝ` for
all nonzero `x`. -/
theorem ker_adjoint_eq_bot_iff_forall_gramian_pos (G : W →L[ℝ] X) :
    LinearMap.ker (G.adjoint : X →ₗ[ℝ] W) = ⊥ ↔
      ∀ x : X, x ≠ 0 → 0 < ⟪gramian G x, x⟫_ℝ := by
  rw [LinearMap.ker_eq_bot']
  refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
  · rw [inner_gramian_self]
    refine sq_pos_iff.mpr (norm_ne_zero_iff.mpr fun h0 ↦ hx (h x h0))
  · by_contra hx0
    have hpos := h x hx0
    rw [inner_gramian_self, show G.adjoint x = 0 from hx, norm_zero, zero_pow two_ne_zero] at hpos
    exact lt_irrefl 0 hpos

/-- Triviality of `ker G^*` is equivalent to strong convergence of `errorApprox G hα x` to `0`
as `α → 0⁺` for every `x : X`. -/
theorem ker_adjoint_eq_bot_iff_tendsto_errorApprox (G : W →L[ℝ] X) :
    LinearMap.ker (G.adjoint : X →ₗ[ℝ] W) = ⊥ ↔
      ∀ x : X, Tendsto
        (fun α : ℝ ↦ if hα : 0 < α then errorApprox G hα x else 0)
        (𝓝[>] 0) (𝓝 0) := by
  refine ⟨fun hker x ↦ ?_, fun hlim ↦ ?_⟩
  · have hx_mem : x ∈ (LinearMap.ker (G.adjoint : X →ₗ[ℝ] W))ᗮ := by
      rw [hker, Submodule.bot_orthogonal_eq_top]
      trivial
    have hconv := G.adjoint.tendsto_tikhonovOp_apply_of_mem_ker_orthogonal hx_mem
    have hsub : Tendsto
        (fun α : ℝ ↦ x - if hα : 0 < α then G.adjoint.tikhonovOp hα (G.adjoint x) else x)
        (𝓝[>] 0) (𝓝 0) := by
      simpa only [sub_self] using (tendsto_const_nhds (x := x)).sub hconv
    refine hsub.congr fun α ↦ ?_
    by_cases hα : 0 < α
    · rw [dite_eq_left hα, dite_eq_left hα, ← apply_tikhonovControlOp_eq_tikhonovOp G hα x,
        apply_tikhonovControlOp G hα x, sub_sub_cancel]
    · rw [dite_eq_right hα, dite_eq_right hα, sub_self]
  · rw [LinearMap.ker_eq_bot']
    intro x hx
    have hconst : ∀ (α : ℝ) (hα : 0 < α), errorApprox G hα x = x := fun α hα ↦ by
      have hnorm : G.adjoint.tikhonovNormalOp α x = α • x := by
        rw [ContinuousLinearMap.tikhonovNormalOp_apply,
          show (G.adjoint : X →L[ℝ] W) x = 0 from hx, map_zero, zero_add,
          RCLike.ofReal_real_eq_id, id_eq]
      have hsymm := congrArg (G.adjoint.tikhonovNormalEquiv hα).symm hnorm
      rw [G.adjoint.tikhonovNormalEquiv_symm_tikhonovNormalOp hα x, map_smul] at hsymm
      exact hsymm.symm
    have htend_x : Tendsto
        (fun α : ℝ ↦ if hα : 0 < α then errorApprox G hα x else 0)
        (𝓝[>] 0) (𝓝 x) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with α hα
      have hpos : 0 < α := hα
      rw [dite_eq_left hpos, hconst α hpos]
    exact tendsto_nhds_unique htend_x (hlim x)

/-- Abstract characterization of dense range for any bounded linear operator `G : W →L[ℝ] X`
between real Hilbert spaces. -/
theorem gramian_tfae (G : W →L[ℝ] X) :
    List.TFAE
      [ (LinearMap.range (G : W →ₗ[ℝ] X)).topologicalClosure = ⊤,
        LinearMap.ker (G.adjoint : X →ₗ[ℝ] W) = ⊥,
        ∀ x : X, x ≠ 0 → 0 < ⟪gramian G x, x⟫_ℝ,
        ∀ x : X, Tendsto
          (fun α : ℝ ↦ if hα : 0 < α then α • (G.adjoint.tikhonovNormalEquiv hα).symm x else 0)
          (𝓝[>] 0) (𝓝 0) ] := by
  tfae_have 1 ↔ 2 := range_topologicalClosure_eq_top_iff_ker_adjoint_eq_bot G
  tfae_have 2 ↔ 3 := ker_adjoint_eq_bot_iff_forall_gramian_pos G
  tfae_have 2 ↔ 4 := ker_adjoint_eq_bot_iff_tendsto_errorApprox G
  tfae_finish

/-- Strong convergence of `G (tikhonovControlOp G hα x)` to the orthogonal projection of `x` onto
`(ker G^*)ᗮ` as `α → 0⁺`. -/
theorem tendsto_apply_tikhonovControlOp (G : W →L[ℝ] X) (x : X) :
    Tendsto
      (fun α : ℝ ↦ if hα : 0 < α then G (tikhonovControlOp G hα x)
        else (LinearMap.ker (G.adjoint : X →ₗ[ℝ] W))ᗮ.starProjection x)
      (𝓝[>] 0) (𝓝 ((LinearMap.ker (G.adjoint : X →ₗ[ℝ] W))ᗮ.starProjection x)) := by
  refine (G.adjoint.tendsto_tikhonovOp_apply x).congr fun α ↦ ?_
  by_cases hα : 0 < α
  · rw [dite_eq_left hα, dite_eq_left hα, apply_tikhonovControlOp_eq_tikhonovOp]
  · rw [dite_eq_right hα, dite_eq_right hα]

/-- Strong convergence `G (tikhonovControlOp G hα x) → x` as `α → 0⁺` for every
`x ∈ (ker G^*)ᗮ`. -/
theorem tendsto_apply_tikhonovControlOp_of_mem_ker_adjoint_orthogonal (G : W →L[ℝ] X) {x : X}
    (hx : x ∈ (LinearMap.ker (G.adjoint : X →ₗ[ℝ] W))ᗮ) :
    Tendsto (fun α : ℝ ↦ if hα : 0 < α then G (tikhonovControlOp G hα x) else x)
      (𝓝[>] 0) (𝓝 x) := by
  refine (G.adjoint.tendsto_tikhonovOp_apply_of_mem_ker_orthogonal hx).congr fun α ↦ ?_
  by_cases hα : 0 < α
  · rw [dite_eq_left hα, dite_eq_left hα, apply_tikhonovControlOp_eq_tikhonovOp]
  · rw [dite_eq_right hα, dite_eq_right hα]

/-- Strong operator convergence `lim_{α → 0⁺} G (tikhonovControlOp G hα x) = x` when `G` has
dense range. -/
theorem tendsto_apply_tikhonovControlOp_of_denseRange (G : W →L[ℝ] X) (hG : DenseRange G)
    (x : X) :
    Tendsto (fun α : ℝ ↦ if hα : 0 < α then G (tikhonovControlOp G hα x) else x)
      (𝓝[>] 0) (𝓝 x) := by
  have hker : LinearMap.ker (G.adjoint : X →ₗ[ℝ] W) = ⊥ :=
    (range_topologicalClosure_eq_top_iff_ker_adjoint_eq_bot G).mp
      ((denseRange_iff_range_topologicalClosure_eq_top G).mp hG)
  have hx : x ∈ (LinearMap.ker (G.adjoint : X →ₗ[ℝ] W))ᗮ := by
    rw [hker, Submodule.bot_orthogonal_eq_top]
    trivial
  exact tendsto_apply_tikhonovControlOp_of_mem_ker_adjoint_orthogonal G hx

/-- Strong convergence `lim_{α → 0⁺} G (controlApprox G hα x) = x` when `G` has dense range. -/
theorem tendsto_apply_controlApprox_of_denseRange (G : W →L[ℝ] X) (hG : DenseRange G) (x : X) :
    Tendsto (fun α : ℝ ↦ if hα : 0 < α then G (controlApprox G hα x) else x)
      (𝓝[>] 0) (𝓝 x) :=
  tendsto_apply_tikhonovControlOp_of_denseRange G hG x

end GeneralOperator

/-! ### 2. Bochner $L^2((t_0, T]; U)$ controllability map, adjoint, and Gramian -/

section ControlL2Space

/-- Control space `L²((t₀, T]; U)` realized as `MeasureTheory.Lp U 2` with respect to Lebesgue
measure restricted to `Set.Ioc t₀ T`. -/
abbrev ControlL2 (U : Type*) [NormedAddCommGroup U] (t₀ T : ℝ) : Type _ :=
  MeasureTheory.Lp U 2 (MeasureTheory.volume.restrict (Set.Ioc t₀ T))

section ExtensionRestriction

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- Restriction of an `L²((0, T]; U)` control to `(t₀, T]` when `0 ≤ t₀`. -/
def restrictControlL2 {t₀ T : ℝ} (ht₀ : 0 ≤ t₀) :
    ControlL2 U 0 T →L[ℝ] ControlL2 U t₀ T :=
  let hle : volume.restrict (Set.Ioc t₀ T) ≤ volume.restrict (Set.Ioc 0 T) :=
    Measure.restrict_mono (Set.Ioc_subset_Ioc_left ht₀) le_rfl
  LinearMap.mkContinuous
    { toFun := fun u ↦ ((Lp.memLp u).mono_measure hle).toLp u
      map_add' := fun u v ↦ by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        exact (Lp.coeFn_add u v).filter_mono (MeasureTheory.ae_mono hle)
      map_smul' := fun c u ↦ by
        change (((Lp.memLp (c • u)).mono_measure hle).toLp ⇑(c • u)) =
          c • ((Lp.memLp u).mono_measure hle).toLp ⇑u
        rw [← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ ((Lp.coeFn_smul c u).filter_mono (MeasureTheory.ae_mono hle)) }
    1 fun u ↦ by
      rw [one_mul, LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp, Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top u) (eLpNorm_mono_measure _ hle)

/-- Almost-everywhere agreement of `restrictControlL2 ht₀ u` with `u` on `(t₀, T]`. -/
theorem restrictControlL2_ae {t₀ T : ℝ} (ht₀ : 0 ≤ t₀) (u : ControlL2 U 0 T) :
    restrictControlL2 ht₀ u =ᵐ[volume.restrict (Set.Ioc t₀ T)] u := by
  simp only [restrictControlL2, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact MemLp.coeFn_toLp _

/-- Extension of an `L²((t₀, T]; U)` control by zero on `(0, t₀]` into `L²((0, T]; U)` when
`0 ≤ t₀`. -/
def extendControlL2 {t₀ T : ℝ} (ht₀ : 0 ≤ t₀) :
    ControlL2 U t₀ T →L[ℝ] ControlL2 U 0 T :=
  let hinter : Set.Ioc t₀ T ∩ Set.Ioc 0 T = Set.Ioc t₀ T :=
    Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc_left ht₀)
  have hmem : ∀ v : ControlL2 U t₀ T,
      MemLp ((Set.Ioc t₀ T).indicator v) 2 (volume.restrict (Set.Ioc 0 T)) := fun v ↦ by
    rw [memLp_indicator_iff_restrict measurableSet_Ioc.nullMeasurableSet,
      Measure.restrict_restrict measurableSet_Ioc, hinter]
    exact Lp.memLp v
  LinearMap.mkContinuous
    { toFun := fun v ↦ (hmem v).toLp ((Set.Ioc t₀ T).indicator v)
      map_add' := fun v w ↦ by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        have hcoe : (v + w : ControlL2 U t₀ T) =ᵐ[volume.restrict (Set.Ioc t₀ T)] v + w :=
          Lp.coeFn_add v w
        have hind : (Set.Ioc t₀ T).indicator (⇑(v + w)) =ᵐ[volume.restrict (Set.Ioc 0 T)]
            (Set.Ioc t₀ T).indicator (⇑v + ⇑w) := by
          have hsub : ∀ᵐ s ∂(volume.restrict (Set.Ioc t₀ T)), (v + w) s = v s + w s := hcoe
          rw [ae_restrict_iff' measurableSet_Ioc] at hsub
          change ∀ᵐ s ∂(volume.restrict (Set.Ioc 0 T)),
            (Set.Ioc t₀ T).indicator (⇑(v + w)) s = (Set.Ioc t₀ T).indicator (⇑v + ⇑w) s
          rw [ae_restrict_iff' measurableSet_Ioc]
          filter_upwards [hsub] with s hs _
          by_cases hmem_s : s ∈ Set.Ioc t₀ T
          · simp only [Set.indicator_of_mem hmem_s, Pi.add_apply]
            exact hs hmem_s
          · simp [Set.indicator_of_notMem hmem_s]
        refine hind.trans ?_
        filter_upwards with s
        by_cases hmem_s : s ∈ Set.Ioc t₀ T
        · simp [Set.indicator_of_mem hmem_s]
        · simp [Set.indicator_of_notMem hmem_s]
      map_smul' := fun c v ↦ by
        change ((hmem (c • v)).toLp ((Set.Ioc t₀ T).indicator ⇑(c • v))) =
          c • (hmem v).toLp ((Set.Ioc t₀ T).indicator ⇑v)
        rw [← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        have hcoe : (c • v : ControlL2 U t₀ T) =ᵐ[volume.restrict (Set.Ioc t₀ T)] c • ⇑v :=
          Lp.coeFn_smul c v
        rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioc] at hcoe ⊢
        filter_upwards [hcoe] with s hs _
        by_cases hmem_s : s ∈ Set.Ioc t₀ T
        · simp [Set.indicator_of_mem hmem_s, hs hmem_s]
        · simp [Set.indicator_of_notMem hmem_s] }
    1 fun v ↦ by
      rw [one_mul, LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp, Lp.norm_def,
        eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioc.nullMeasurableSet,
        Measure.restrict_restrict measurableSet_Ioc, hinter]

/-- Almost-everywhere agreement of `extendControlL2 ht₀ v` with `v` on `(t₀, T]`. -/
theorem extendControlL2_ae_Ioc {t₀ T : ℝ} (ht₀ : 0 ≤ t₀) (v : ControlL2 U t₀ T) :
    extendControlL2 ht₀ v =ᵐ[volume.restrict (Set.Ioc t₀ T)] v := by
  have hle : volume.restrict (Set.Ioc t₀ T) ≤ volume.restrict (Set.Ioc 0 T) :=
    Measure.restrict_mono (Set.Ioc_subset_Ioc_left ht₀) le_rfl
  have h1 : extendControlL2 ht₀ v =ᵐ[volume.restrict (Set.Ioc t₀ T)]
      (Set.Ioc t₀ T).indicator v := by
    simp only [extendControlL2, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
    exact (MemLp.coeFn_toLp _).filter_mono (MeasureTheory.ae_mono hle)
  refine h1.trans ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  exact Set.indicator_of_mem hs _

/-- Almost-everywhere vanishing of `extendControlL2 ht₀ v` outside `(t₀, T]` on `(0, T]`. -/
theorem extendControlL2_ae_notMem {t₀ T : ℝ} (ht₀ : 0 ≤ t₀) (v : ControlL2 U t₀ T) :
    ∀ᵐ s ∂(volume.restrict (Set.Ioc 0 T)), s ∉ Set.Ioc t₀ T → extendControlL2 ht₀ v s = 0 := by
  have h1 : extendControlL2 ht₀ v =ᵐ[volume.restrict (Set.Ioc 0 T)]
      (Set.Ioc t₀ T).indicator v := by
    simp only [extendControlL2, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
    exact MemLp.coeFn_toLp _
  filter_upwards [h1] with s hs hnot
  rw [hs, Set.indicator_of_notMem hnot]

/-- Splice of `u : ControlL2 U 0 T` on `(0, t₀]` and `v : ControlL2 U t₀ T` on `(t₀, T]`
into a control in `L²((0, T]; U)`. -/
def spliceControlL2 {t₀ T : ℝ} (ht₀ : 0 ≤ t₀) (u : ControlL2 U 0 T) (v : ControlL2 U t₀ T) :
    ControlL2 U 0 T :=
  u - extendControlL2 ht₀ (restrictControlL2 ht₀ u) + extendControlL2 ht₀ v

/-- Almost-everywhere agreement of `spliceControlL2 ht₀ u v` with `v` on `(t₀, T]`. -/
theorem spliceControlL2_ae_Ioc {t₀ T : ℝ} (ht₀ : 0 ≤ t₀) (u : ControlL2 U 0 T)
    (v : ControlL2 U t₀ T) :
    spliceControlL2 ht₀ u v =ᵐ[volume.restrict (Set.Ioc t₀ T)] v := by
  have hle : volume.restrict (Set.Ioc t₀ T) ≤ volume.restrict (Set.Ioc 0 T) :=
    Measure.restrict_mono (Set.Ioc_subset_Ioc_left ht₀) le_rfl
  have hadd := (Lp.coeFn_add (u - extendControlL2 ht₀ (restrictControlL2 ht₀ u))
    (extendControlL2 ht₀ v)).filter_mono (MeasureTheory.ae_mono hle)
  have hsub := (Lp.coeFn_sub u (extendControlL2 ht₀ (restrictControlL2 ht₀ u))).filter_mono
    (MeasureTheory.ae_mono hle)
  filter_upwards [hadd, hsub, extendControlL2_ae_Ioc ht₀ (restrictControlL2 ht₀ u),
    restrictControlL2_ae ht₀ u, extendControlL2_ae_Ioc ht₀ v] with s hsadd hssub hextu hru hextv
  rw [spliceControlL2, hsadd, Pi.add_apply, hssub, Pi.sub_apply, hextu, hru, hextv,
    sub_self, zero_add]

/-- Almost-everywhere agreement of `spliceControlL2 ht₀ u v` with `u` on `(0, T] \ (t₀, T]`. -/
theorem spliceControlL2_ae_notMem {t₀ T : ℝ} (ht₀ : 0 ≤ t₀) (u : ControlL2 U 0 T)
    (v : ControlL2 U t₀ T) :
    ∀ᵐ s ∂(volume.restrict (Set.Ioc 0 T)), s ∉ Set.Ioc t₀ T → spliceControlL2 ht₀ u v s = u s := by
  filter_upwards [Lp.coeFn_add (u - extendControlL2 ht₀ (restrictControlL2 ht₀ u))
      (extendControlL2 ht₀ v),
    Lp.coeFn_sub u (extendControlL2 ht₀ (restrictControlL2 ht₀ u)),
    extendControlL2_ae_notMem ht₀ (restrictControlL2 ht₀ u),
    extendControlL2_ae_notMem ht₀ v] with s hsadd hssub hextu hextv hnot
  rw [spliceControlL2, hsadd, Pi.add_apply, hssub, Pi.sub_apply, hextu hnot, hextv hnot,
    sub_zero, add_zero]

/-- Almost-everywhere agreement of `spliceControlL2 ht₀ u v` with `u` on `(0, t₀]` when `t₀ ≤ T`.
-/
theorem spliceControlL2_ae_Ioc_left {t₀ T : ℝ} (ht₀ : 0 ≤ t₀) (ht : t₀ ≤ T)
    (u : ControlL2 U 0 T) (v : ControlL2 U t₀ T) :
    spliceControlL2 ht₀ u v =ᵐ[volume.restrict (Set.Ioc 0 t₀)] u := by
  have hle : volume.restrict (Set.Ioc 0 t₀) ≤ volume.restrict (Set.Ioc 0 T) :=
    Measure.restrict_mono (Set.Ioc_subset_Ioc_right ht) le_rfl
  filter_upwards [(spliceControlL2_ae_notMem ht₀ u v).filter_mono (MeasureTheory.ae_mono hle),
    ae_restrict_mem measurableSet_Ioc] with s hs hmem
  exact hs (fun hbad ↦ not_lt_of_ge hmem.2 hbad.1)

end ExtensionRestriction

section ControlMapConstruction

variable {U X : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

private theorem stronglyMeasurable_realOperator_comp_of_stronglyMeasurable
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) (B : U →L[ℝ] X) (T : ℝ)
    {u : ℝ → U} (hu : StronglyMeasurable u) :
    StronglyMeasurable (fun s : ℝ ↦ S.realOperator (T - s) (B (u s))) := by
  let fs : ℕ → SimpleFunc ℝ U := hu.approx
  let F : ℕ → ℝ → X := fun n s ↦
    ∑ c ∈ (fs n).range,
      ((fs n) ⁻¹' {c}).indicator (fun r ↦ S.realOperator (T - r) (B c)) s
  have hF_meas : ∀ n : ℕ, StronglyMeasurable (F n) := fun n ↦ by
    refine Finset.stronglyMeasurable_fun_sum _ fun c _ ↦ ?_
    have hcont : Continuous (fun r : ℝ ↦ S.realOperator (T - r) (B c)) :=
      (S.continuous_realOperator_apply (B c)).comp (continuous_const.sub continuous_id)
    exact hcont.stronglyMeasurable.indicator ((fs n).measurableSet_fiber c)
  have hF_eq : ∀ (n : ℕ) (s : ℝ), F n s = S.realOperator (T - s) (B (fs n s)) := fun n s ↦ by
    simp only [F]
    rw [Finset.sum_eq_single (fs n s)]
    · simp
    · intro c _ hne
      simp [Set.mem_preimage, Set.mem_singleton_iff, Ne.symm hne]
    · intro hnot
      exact False.elim (hnot ((fs n).mem_range_self s))
  have hlim : Tendsto F atTop (𝓝 fun s : ℝ ↦ S.realOperator (T - s) (B (u s))) := by
    rw [tendsto_pi_nhds]
    intro s
    simp_rw [hF_eq]
    exact ((S.realOperator (T - s)).continuous.comp B.continuous).continuousAt.tendsto.comp
      (hu.tendsto_approx s)
  exact stronglyMeasurable_of_tendsto atTop hF_meas hlim

/-- Almost-everywhere strong measurability of `s ↦ S.realOperator (T - s) (B (u s))` whenever
`u : ℝ → U` is a.e. strongly measurable with respect to `μ`. -/
theorem aestronglyMeasurable_realOperator_comp
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) (B : U →L[ℝ] X) (T : ℝ)
    {μ : Measure ℝ} {u : ℝ → U} (hu : AEStronglyMeasurable u μ) :
    AEStronglyMeasurable (fun s : ℝ ↦ S.realOperator (T - s) (B (u s))) μ := by
  refine ⟨fun s ↦ S.realOperator (T - s) (B (hu.mk u s)),
    stronglyMeasurable_realOperator_comp_of_stronglyMeasurable S B T hu.stronglyMeasurable_mk, ?_⟩
  filter_upwards [hu.ae_eq_mk] with s hs
  rw [hs]

omit [NormedSpace ℝ U] in
/-- Cauchy-Schwarz `L¹`–`L²` bound on `(t₀, T]`: `∫ s in Ioc t₀ T, ‖v s‖ ≤ √(vol (Ioc t₀ T)) * ‖v‖`.
-/
theorem integral_norm_le_sqrt_volume_mul_norm {t₀ T : ℝ} (v : ControlL2 U t₀ T) :
    ∫ s in Set.Ioc t₀ T, ‖v s‖ ≤ Real.sqrt (volume.real (Set.Ioc t₀ T)) * ‖v‖ := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc t₀ T)
  let oneL2 : Lp ℝ 2 μ := Lp.const 2 μ (1 : ℝ)
  let normL2 : Lp ℝ 2 μ := (Lp.memLp v).norm.toLp (fun s ↦ ‖v s‖)
  have hinner_eq : ⟪oneL2, normL2⟫_ℝ = ∫ s in Set.Ioc t₀ T, ‖v s‖ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_const 2 μ (1 : ℝ), (Lp.memLp v).norm.coeFn_toLp] with s h1 h2
    change normL2 s * oneL2 s = ‖v s‖
    rw [h1, h2, Function.const_apply, mul_one]
  have hnorm_normL2 : ‖normL2‖ = ‖v‖ := by
    rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_norm (v : ℝ → U) (Lp.aestronglyMeasurable v)]
  have hnorm_oneL2 : ‖oneL2‖ = Real.sqrt (volume.real (Set.Ioc t₀ T)) := by
    have hsq : ‖oneL2‖ ^ 2 = volume.real (Set.Ioc t₀ T) := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      have h1 : (fun s ↦ ⟪oneL2 s, oneL2 s⟫_ℝ) =ᵐ[μ] fun _ ↦ (1 : ℝ) := by
        filter_upwards [Lp.coeFn_const 2 μ (1 : ℝ)] with s hs
        change oneL2 s * oneL2 s = 1
        rw [hs, Function.const_apply, mul_one]
      rw [integral_congr_ae h1, integral_const, smul_eq_mul, mul_one,
        measureReal_def, Measure.restrict_apply_univ, measureReal_def]
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  calc ∫ s in Set.Ioc t₀ T, ‖v s‖
      = ⟪oneL2, normL2⟫_ℝ := hinner_eq.symm
    _ ≤ ‖oneL2‖ * ‖normL2‖ := real_inner_le_norm _ _
    _ = Real.sqrt (volume.real (Set.Ioc t₀ T)) * ‖v‖ := by rw [hnorm_oneL2, hnorm_normL2]

/-- Integrability of `s ↦ S.realOperator (T - s) (B (v s))` on `Set.Ioc t₀ T` for
`v : ControlL2 U t₀ T`. -/
theorem integrableOn_realOperator_comp
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) (B : U →L[ℝ] X) (t₀ T : ℝ)
    (v : ControlL2 U t₀ T) :
    IntegrableOn (fun s : ℝ ↦ S.realOperator (T - s) (B (v s))) (Set.Ioc t₀ T) volume := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc t₀ T)
  obtain ⟨ω, M, hb⟩ := S.existsGrowthBound
  let C : ℝ := M * Real.exp (max ω 0 * max (T - t₀) 0)
  have hC : 0 ≤ C := mul_nonneg (zero_le_one.trans hb.one_le) (Real.exp_nonneg _)
  have hv1 : Integrable (v : ℝ → U) μ :=
    memLp_one_iff_integrable.mp ((Lp.memLp v).mono_exponent one_le_two)
  have hmeas := aestronglyMeasurable_realOperator_comp S B T (Lp.aestronglyMeasurable v)
  have hbound : ∀ᵐ s ∂μ, ‖S.realOperator (T - s) (B (v s))‖ ≤ (C * ‖B‖) * ‖v s‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hTs_nonneg : 0 ≤ T - s := sub_nonneg.mpr hs.2
    have hTs_le : T - s ≤ max (T - t₀) 0 := by
      have : T - s ≤ T - t₀ := sub_le_sub_left hs.1.le T
      exact this.trans (le_max_left _ _)
    have hS : ‖S.realOperator (T - s)‖ ≤ C :=
      hb.norm_le_mul_exp_max_zero_mul_of_le hTs_nonneg hTs_le
    calc ‖S.realOperator (T - s) (B (v s))‖
        ≤ ‖S.realOperator (T - s)‖ * ‖B (v s)‖ := (S.realOperator (T - s)).le_opNorm _
      _ ≤ C * (‖B‖ * ‖v s‖) := mul_le_mul hS (B.le_opNorm _) (norm_nonneg _) hC
      _ = (C * ‖B‖) * ‖v s‖ := (mul_assoc _ _ _).symm
  exact (hv1.norm.const_mul (C * ‖B‖)).mono' hmeas hbound

/-- Uniform `L²` operator norm bound on the Bochner integral `∫ s in Ioc t₀ T, S(T - s) B (v s)`.
-/
theorem norm_integral_realOperator_comp_le_exists
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) (B : U →L[ℝ] X) (t₀ T : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ v : ControlL2 U t₀ T,
      ‖∫ s in Set.Ioc t₀ T, S.realOperator (T - s) (B (v s))‖ ≤ K * ‖v‖ := by
  obtain ⟨ω, M, hb⟩ := S.existsGrowthBound
  let C : ℝ := M * Real.exp (max ω 0 * max (T - t₀) 0)
  have hC : 0 ≤ C := mul_nonneg (zero_le_one.trans hb.one_le) (Real.exp_nonneg _)
  have hK : 0 ≤ C * ‖B‖ * Real.sqrt (volume.real (Set.Ioc t₀ T)) :=
    mul_nonneg (mul_nonneg hC (norm_nonneg B)) (Real.sqrt_nonneg _)
  refine ⟨C * ‖B‖ * Real.sqrt (volume.real (Set.Ioc t₀ T)), hK, fun v ↦ ?_⟩
  let μ : Measure ℝ := volume.restrict (Set.Ioc t₀ T)
  have hv1 : Integrable (v : ℝ → U) μ :=
    memLp_one_iff_integrable.mp ((Lp.memLp v).mono_exponent one_le_two)
  have hbound : ∀ᵐ s ∂μ, ‖S.realOperator (T - s) (B (v s))‖ ≤ (C * ‖B‖) * ‖v s‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hS : ‖S.realOperator (T - s)‖ ≤ C :=
      hb.norm_le_mul_exp_max_zero_mul_of_le (sub_nonneg.mpr hs.2)
        ((sub_le_sub_left hs.1.le T).trans (le_max_left _ _))
    calc ‖S.realOperator (T - s) (B (v s))‖
        ≤ ‖S.realOperator (T - s)‖ * ‖B (v s)‖ := (S.realOperator (T - s)).le_opNorm _
      _ ≤ C * (‖B‖ * ‖v s‖) := mul_le_mul hS (B.le_opNorm _) (norm_nonneg _) hC
      _ = (C * ‖B‖) * ‖v s‖ := (mul_assoc _ _ _).symm
  have hint_norm : Integrable (fun s : ℝ ↦ ‖S.realOperator (T - s) (B (v s))‖) μ :=
    (integrableOn_realOperator_comp S B t₀ T v).norm
  calc ‖∫ s in Set.Ioc t₀ T, S.realOperator (T - s) (B (v s))‖
      ≤ ∫ s in Set.Ioc t₀ T, ‖S.realOperator (T - s) (B (v s))‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ s in Set.Ioc t₀ T, (C * ‖B‖) * ‖v s‖ :=
        integral_mono_ae hint_norm (hv1.norm.const_mul (C * ‖B‖)) hbound
    _ = (C * ‖B‖) * ∫ s in Set.Ioc t₀ T, ‖v s‖ := integral_const_mul _ _
    _ ≤ (C * ‖B‖) * (Real.sqrt (volume.real (Set.Ioc t₀ T)) * ‖v‖) := by
        gcongr
        exact integral_norm_le_sqrt_volume_mul_norm v
    _ = (C * ‖B‖ * Real.sqrt (volume.real (Set.Ioc t₀ T))) * ‖v‖ := by ring

/-- The bounded linear controllability map `G_{t₀, T} : L²((t₀, T]; U) →L[ℝ] X` sending `v` to
`∫ s in (t₀, T], S(T - s) B (v s)`. -/
def abstractControlMap (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) (B : U →L[ℝ] X)
    (t₀ T : ℝ) : ControlL2 U t₀ T →L[ℝ] X :=
  let hbound := norm_integral_realOperator_comp_le_exists S B t₀ T
  LinearMap.mkContinuous
    { toFun := fun v ↦ ∫ s in Set.Ioc t₀ T, S.realOperator (T - s) (B (v s))
      map_add' := fun v w ↦ by
        have hcoe := Lp.coeFn_add v w
        have hint_v := integrableOn_realOperator_comp S B t₀ T v
        have hint_w := integrableOn_realOperator_comp S B t₀ T w
        have hcongr : (fun s : ℝ ↦ S.realOperator (T - s) (B ((v + w) s))) =ᵐ[
            volume.restrict (Set.Ioc t₀ T)]
            fun s : ℝ ↦ S.realOperator (T - s) (B (v s)) + S.realOperator (T - s) (B (w s)) := by
          filter_upwards [hcoe] with s hs
          rw [hs, Pi.add_apply, B.map_add, map_add]
        rw [integral_congr_ae hcongr, integral_add hint_v hint_w]
      map_smul' := fun c v ↦ by
        have hcoe := Lp.coeFn_smul c v
        have hcongr : (fun s : ℝ ↦ S.realOperator (T - s) (B ((c • v) s))) =ᵐ[
            volume.restrict (Set.Ioc t₀ T)]
            fun s : ℝ ↦ c • S.realOperator (T - s) (B (v s)) := by
          filter_upwards [hcoe] with s hs
          rw [hs, Pi.smul_apply, B.map_smul, map_smul]
        rw [RingHom.id_apply, integral_congr_ae hcongr, integral_smul] }
    hbound.choose hbound.choose_spec.2

/-- Definitional equation for `abstractControlMap`. -/
theorem abstractControlMap_def (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (B : U →L[ℝ] X) (t₀ T : ℝ) :
    (abstractControlMap S B t₀ T : ControlL2 U t₀ T → X) =
      fun v ↦ ∫ s in Set.Ioc t₀ T, S.realOperator (T - s) (B (v s)) := rfl

/-- Pointwise evaluation of `abstractControlMap`. -/
@[simp, grind =]
theorem abstractControlMap_apply (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (B : U →L[ℝ] X) (t₀ T : ℝ) (v : ControlL2 U t₀ T) :
    abstractControlMap S B t₀ T v =
      ∫ s in Set.Ioc t₀ T, S.realOperator (T - s) (B (v s)) := rfl

/-- Evaluating the integral on `(t₀, T]` at `extendControlL2 ht₀ v` agrees with
`abstractControlMap S B t₀ T v`. -/
theorem integral_extendControlL2 (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (B : U →L[ℝ] X) {t₀ T : ℝ} (ht₀ : 0 ≤ t₀) (v : ControlL2 U t₀ T) :
    (∫ s in Set.Ioc t₀ T, S.realOperator (T - s) (B (extendControlL2 ht₀ v s))) =
      abstractControlMap S B t₀ T v := by
  refine integral_congr_ae ?_
  filter_upwards [extendControlL2_ae_Ioc ht₀ v] with s hs
  rw [hs]

/-- Evaluating the integral on `(t₀, T]` at `u : ControlL2 U 0 T` agrees with
`abstractControlMap S B t₀ T (restrictControlL2 ht₀ u)`. -/
theorem integral_eq_abstractControlMap_restrictControlL2
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) (B : U →L[ℝ] X)
    {t₀ T : ℝ} (ht₀ : 0 ≤ t₀) (u : ControlL2 U 0 T) :
    (∫ s in Set.Ioc t₀ T, S.realOperator (T - s) (B (u s))) =
      abstractControlMap S B t₀ T (restrictControlL2 ht₀ u) := by
  symm
  refine integral_congr_ae ?_
  filter_upwards [restrictControlL2_ae ht₀ u] with s hs
  rw [hs]

end ControlMapConstruction

section AdjointAndGramian

variable {U X : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- Continuity on `ℝ` of the adjoint control trajectory
`s ↦ B^* (S(T - s))^* x`. -/
theorem continuous_adjoint_realOperator_adjoint_apply
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) (B : U →L[ℝ] X) (T : ℝ) (x : X) :
    Continuous (fun s : ℝ ↦ B.adjoint ((S.realOperator (T - s)).adjoint x)) := by
  have heq : (fun s : ℝ ↦ B.adjoint ((S.realOperator (T - s)).adjoint x)) =
      fun s : ℝ ↦ B.adjoint (S.hilbertAdjoint.realOperator (T - s) x) := by
    ext s
    rw [S.hilbertAdjoint_realOperator (T - s)]
  rw [heq]
  exact B.adjoint.continuous.comp
    ((S.hilbertAdjoint.continuous_realOperator_apply x).comp (continuous_const.sub continuous_id))

/-- Square-integrability of `s ↦ B^* (S(T - s))^* x` on `(t₀, T]`. -/
theorem memLp_adjoint_realOperator_adjoint
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) (B : U →L[ℝ] X) (t₀ T : ℝ) (x : X) :
    MemLp (fun s : ℝ ↦ B.adjoint ((S.realOperator (T - s)).adjoint x)) 2
      (volume.restrict (Set.Ioc t₀ T)) := by
  let g : ℝ → U := fun s ↦ B.adjoint ((S.realOperator (T - s)).adjoint x)
  have hg_cont : Continuous g := continuous_adjoint_realOperator_adjoint_apply S B T x
  obtain ⟨C, hC⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn (hg_cont.continuousOn (s := Set.Icc t₀ T))
  have hbound : ∀ᵐ s ∂(volume.restrict (Set.Ioc t₀ T)), ‖g s‖ ≤ C := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact hC s (Set.Ioc_subset_Icc_self hs)
  exact (memLp_top_of_bound hg_cont.aestronglyMeasurable C hbound).mono_exponent le_top

/-- Exact `Lp` identification of `(abstractControlMap S B t₀ T).adjoint x`. -/
theorem abstractControlMap_adjoint_eq_toLp
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) (B : U →L[ℝ] X)
    (t₀ T : ℝ) (x : X) :
    (abstractControlMap S B t₀ T).adjoint x =
      (memLp_adjoint_realOperator_adjoint S B t₀ T x).toLp
        (fun s : ℝ ↦ B.adjoint ((S.realOperator (T - s)).adjoint x)) := by
  symm
  refine ext_inner_right ℝ fun v : ControlL2 U t₀ T ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, abstractControlMap_apply, L2.inner_def]
  have hint := integrableOn_realOperator_comp S B t₀ T v
  rw [← integral_inner hint x]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_adjoint_realOperator_adjoint S B t₀ T x).coeFn_toLp] with s hs
  rw [hs, B.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]

/-- Almost-everywhere formula `(abstractControlMap S B t₀ T).adjoint x s = B^* S(T - s)^* x` on
`(t₀, T]`. -/
theorem abstractControlMap_adjoint_ae
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) (B : U →L[ℝ] X)
    (t₀ T : ℝ) (x : X) :
    ∀ᵐ s ∂(volume.restrict (Set.Ioc t₀ T)),
      ((abstractControlMap S B t₀ T).adjoint x) s =
        B.adjoint ((S.realOperator (T - s)).adjoint x) := by
  rw [abstractControlMap_adjoint_eq_toLp]
  exact (memLp_adjoint_realOperator_adjoint S B t₀ T x).coeFn_toLp

/-- Vanishing of `(abstractControlMap S B t₀ T).adjoint x` is equivalent to a.e. vanishing of
`s ↦ B^* (S(T - s))^* x` on `(t₀, T]`. -/
theorem abstractControlMap_adjoint_eq_zero_iff_ae
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) (B : U →L[ℝ] X)
    (t₀ T : ℝ) (x : X) :
    (abstractControlMap S B t₀ T).adjoint x = 0 ↔
      ∀ᵐ s ∂(volume.restrict (Set.Ioc t₀ T)),
        B.adjoint ((S.realOperator (T - s)).adjoint x) = 0 := by
  rw [Lp.eq_zero_iff_ae_eq_zero]
  exact EventuallyEq.congr_left (abstractControlMap_adjoint_ae S B t₀ T x)

/-- When `t₀ < T`, vanishing of `(abstractControlMap S B t₀ T).adjoint x` is equivalent to
pointwise vanishing of `s ↦ B^* (S(T - s))^* x` on the closed interval `[t₀, T]`. -/
theorem abstractControlMap_adjoint_eq_zero_iff_forall_Icc
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) (B : U →L[ℝ] X)
    {t₀ T : ℝ} (ht : t₀ < T) (x : X) :
    (abstractControlMap S B t₀ T).adjoint x = 0 ↔
      ∀ s ∈ Set.Icc t₀ T, B.adjoint ((S.realOperator (T - s)).adjoint x) = 0 := by
  rw [abstractControlMap_adjoint_eq_zero_iff_ae]
  let g : ℝ → U := fun s ↦ B.adjoint ((S.realOperator (T - s)).adjoint x)
  have hg_cont : Continuous g := continuous_adjoint_realOperator_adjoint_apply S B T x
  refine ⟨fun hae s hs ↦ ?_, fun hpt ↦ ?_⟩
  · by_contra hne
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hg_cont.continuousAt (x := s)) ‖g s‖
      (norm_pos_iff.mpr hne)
    let a : ℝ := max t₀ (s - δ)
    let b : ℝ := min T (s + δ)
    have ha_lt_T : a < T := max_lt ht (lt_of_lt_of_le (sub_lt_self s hδ_pos) hs.2)
    have ha_lt_sd : a < s + δ := max_lt (lt_of_le_of_lt hs.1 (lt_add_of_pos_right s hδ_pos))
      (lt_trans (sub_lt_self s hδ_pos) (lt_add_of_pos_right s hδ_pos))
    have hab : a < b := lt_min ha_lt_T ha_lt_sd
    have hsub_Ioc : Set.Ioo a b ⊆ Set.Ioc t₀ T := fun r hr ↦
      ⟨lt_of_le_of_lt (le_max_left _ _) hr.1, le_of_lt (lt_of_lt_of_le hr.2 (min_le_left _ _))⟩
    have hsub_ne : Set.Ioo a b ⊆ {r : ℝ | g r ≠ 0} := fun r hr ↦ by
      have hdist : dist r s < δ := by
        rw [Real.dist_eq, abs_sub_lt_iff]
        exact ⟨by linarith [hr.2, min_le_right T (s + δ)],
          by linarith [hr.1, le_max_right t₀ (s - δ)]⟩
      have hnorm := hδ hdist
      intro hg0
      rw [hg0, dist_zero_left] at hnorm
      exact lt_irrefl _ hnorm
    have hmeas_zero : volume (Set.Ioo a b) = 0 := by
      have hae' : volume (Set.Ioc t₀ T ∩ {r : ℝ | g r ≠ 0}) = 0 := by
        rwa [ae_iff, Measure.restrict_apply' measurableSet_Ioc, Set.inter_comm] at hae
      have hsub_inter : Set.Ioo a b ⊆ Set.Ioc t₀ T ∩ {r : ℝ | g r ≠ 0} :=
        Set.subset_inter hsub_Ioc hsub_ne
      exact measure_mono_null hsub_inter hae'
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hmeas_zero
    linarith
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact hpt s (Set.Ioc_subset_Icc_self hs)

/-- For any `t₀ ≤ T`, vanishing of `(abstractControlMap S B t₀ T).adjoint x` is equivalent to
pointwise vanishing of `s ↦ B^* (S(T - s))^* x` on `(t₀, T]`. -/
theorem abstractControlMap_adjoint_eq_zero_iff_forall_Ioc
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) (B : U →L[ℝ] X)
    {t₀ T : ℝ} (ht : t₀ ≤ T) (x : X) :
    (abstractControlMap S B t₀ T).adjoint x = 0 ↔
      ∀ s ∈ Set.Ioc t₀ T, B.adjoint ((S.realOperator (T - s)).adjoint x) = 0 := by
  rcases ht.eq_or_lt with rfl | hlt
  · rw [abstractControlMap_adjoint_eq_zero_iff_ae, Set.Ioc_self, Measure.restrict_empty]
    simp
  · rw [abstractControlMap_adjoint_eq_zero_iff_forall_Icc S B hlt x]
    let g : ℝ → U := fun s ↦ B.adjoint ((S.realOperator (T - s)).adjoint x)
    have hg_cont : Continuous g := continuous_adjoint_realOperator_adjoint_apply S B T x
    refine ⟨fun h s hs ↦ h s (Set.Ioc_subset_Icc_self hs), fun h s hs ↦ ?_⟩
    have hmem_cl : s ∈ closure (Set.Ioc t₀ T) := by
      rw [closure_Ioc hlt.ne]
      exact hs
    exact (isClosed_singleton.preimage hg_cont).closure_subset_iff.mpr h hmem_cl

/-- The controllability Gramian `Q_{t₀, T} = G_{t₀, T} ∘ G_{t₀, T}^* : X →L[ℝ] X` of the linear
system on `(t₀, T]`. -/
def abstractGramian (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) (B : U →L[ℝ] X)
    (t₀ T : ℝ) : X →L[ℝ] X :=
  gramian (abstractControlMap S B t₀ T)

/-- Definitional equation for `abstractGramian`. -/
theorem abstractGramian_def (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) (B : U →L[ℝ] X)
    (t₀ T : ℝ) :
    abstractGramian S B t₀ T = gramian (abstractControlMap S B t₀ T) := rfl

/-- Self-adjointness of `abstractGramian`. -/
theorem abstractGramian_isSelfAdjoint
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) (B : U →L[ℝ] X) (t₀ T : ℝ) :
    IsSelfAdjoint (abstractGramian S B t₀ T) :=
  gramian_isSelfAdjoint (abstractControlMap S B t₀ T)

/-- Positivity of `abstractGramian`. -/
theorem abstractGramian_isPositive
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) (B : U →L[ℝ] X) (t₀ T : ℝ) :
    ContinuousLinearMap.IsPositive (abstractGramian S B t₀ T) :=
  gramian_isPositive (abstractControlMap S B t₀ T)

/-- Bochner integral representation `Q_{t₀, T} x = ∫ s in (t₀, T], S(T - s) B B^* S(T - s)^* x`.
-/
theorem abstractGramian_apply_eq_integral
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) (B : U →L[ℝ] X)
    (t₀ T : ℝ) (x : X) :
    abstractGramian S B t₀ T x =
      ∫ s in Set.Ioc t₀ T,
        S.realOperator (T - s) (B (B.adjoint ((S.realOperator (T - s)).adjoint x))) := by
  rw [abstractGramian_def, gramian_apply, abstractControlMap_apply]
  refine integral_congr_ae ?_
  filter_upwards [abstractControlMap_adjoint_ae S B t₀ T x] with s hs
  rw [hs]

/-- Inner-product representation of `abstractGramian`:
`⟪Q_{t₀, T} x, y⟫_ℝ = ∫ s in (t₀, T], ⟪B^* S(T - s)^* x, B^* S(T - s)^* y⟫_ℝ`. -/
theorem inner_abstractGramian_eq_integral
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) (B : U →L[ℝ] X)
    (t₀ T : ℝ) (x y : X) :
    ⟪abstractGramian S B t₀ T x, y⟫_ℝ =
      ∫ s in Set.Ioc t₀ T,
        ⟪B.adjoint ((S.realOperator (T - s)).adjoint x),
          B.adjoint ((S.realOperator (T - s)).adjoint y)⟫_ℝ := by
  rw [abstractGramian_def, gramian_apply, ← ContinuousLinearMap.adjoint_inner_right, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [abstractControlMap_adjoint_ae S B t₀ T x,
    abstractControlMap_adjoint_ae S B t₀ T y] with s hx hy
  rw [hx, hy]

/-- Quadratic-form integral representation
`⟪Q_{t₀, T} x, x⟫_ℝ = ∫ s in (t₀, T], ‖B^* S(T - s)^* x‖ ^ 2`. -/
theorem inner_abstractGramian_self_eq_integral
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) (B : U →L[ℝ] X)
    (t₀ T : ℝ) (x : X) :
    ⟪abstractGramian S B t₀ T x, x⟫_ℝ =
      ∫ s in Set.Ioc t₀ T, ‖B.adjoint ((S.realOperator (T - s)).adjoint x)‖ ^ 2 := by
  rw [inner_abstractGramian_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards with s
  rw [real_inner_self_eq_norm_sq]

end AdjointAndGramian

end ControlL2Space

/-! ### 3. Linear mild solutions, approximate controllability, and Tikhonov steering -/

section LinearMildDefs

variable {U X : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Mild solution at time `t` of the inhomogeneous linear Cauchy problem
`ω'(s) = A ω(s) + B u(s)` on `[t₀, ∞)` with `ω(t₀) = ω₀`:
`ω(t) = S(t - t₀) ω₀ + ∫ s in (t₀, t], S(t - s) B (u s)`. -/
def linearMildSolution (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) (B : U →L[ℝ] X)
    (t₀ : ℝ) (ω₀ : X) (u : ℝ → U) (t : ℝ) : X :=
  S.realOperator (t - t₀) ω₀ + ∫ s in Set.Ioc t₀ t, S.realOperator (t - s) (B (u s))

/-- Definitional equation for `linearMildSolution`. -/
theorem linearMildSolution_def (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (B : U →L[ℝ] X) (t₀ : ℝ) (ω₀ : X) (u : ℝ → U) :
    linearMildSolution S B t₀ ω₀ u =
      fun t ↦ S.realOperator (t - t₀) ω₀ +
        ∫ s in Set.Ioc t₀ t, S.realOperator (t - s) (B (u s)) := rfl

/-- Pointwise evaluation of `linearMildSolution`. -/
@[simp, grind =]
theorem linearMildSolution_apply (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (B : U →L[ℝ] X) (t₀ : ℝ) (ω₀ : X) (u : ℝ → U) (t : ℝ) :
    linearMildSolution S B t₀ ω₀ u t =
      S.realOperator (t - t₀) ω₀ +
        ∫ s in Set.Ioc t₀ t, S.realOperator (t - s) (B (u s)) := rfl

/-- Approximate controllability of the linear system `ω' = A ω + B u` on `[t₀, T]`: every pair of
initial and target states `ω₀, ω₁ : X` can be steered within any `ε > 0` at time `T` by a control
`u : ControlL2 U 0 T`. -/
def IsApproxControllableLinearOn (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (B : U →L[ℝ] X) (t₀ T : ℝ) : Prop :=
  ∀ ω₀ ω₁ : X, ∀ ε : ℝ, 0 < ε →
    ∃ u : ControlL2 U 0 T, ‖linearMildSolution S B t₀ ω₀ u T - ω₁‖ < ε

/-- Definitional equation for `IsApproxControllableLinearOn`. -/
theorem isApproxControllableLinearOn_def
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) (B : U →L[ℝ] X) (t₀ T : ℝ) :
    IsApproxControllableLinearOn S B t₀ T =
      (∀ ω₀ ω₁ : X, ∀ ε : ℝ, 0 < ε →
        ∃ u : ControlL2 U 0 T, ‖linearMildSolution S B t₀ ω₀ u T - ω₁‖ < ε) := rfl

/-- Logical unfolding of `IsApproxControllableLinearOn`. -/
@[simp, grind =]
theorem isApproxControllableLinearOn_iff
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) (B : U →L[ℝ] X) (t₀ T : ℝ) :
    IsApproxControllableLinearOn S B t₀ T ↔
      ∀ ω₀ ω₁ : X, ∀ ε : ℝ, 0 < ε →
        ∃ u : ControlL2 U 0 T, ‖linearMildSolution S B t₀ ω₀ u T - ω₁‖ < ε := Iff.rfl

end LinearMildDefs

section LinearSystem

variable {U X : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

omit [CompleteSpace U] in
/-- Evaluation of `linearMildSolution` at time `T` for a control `u : ControlL2 U 0 T` when
`0 ≤ t₀`. -/
theorem linearMildSolution_eq_add_abstractControlMap
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) (B : U →L[ℝ] X)
    {t₀ T : ℝ} (ht₀ : 0 ≤ t₀) (ω₀ : X) (u : ControlL2 U 0 T) :
    linearMildSolution S B t₀ ω₀ u T =
      S.realOperator (T - t₀) ω₀ + abstractControlMap S B t₀ T (restrictControlL2 ht₀ u) := by
  rw [linearMildSolution_apply, integral_eq_abstractControlMap_restrictControlL2 S B ht₀ u]

omit [CompleteSpace U] in
/-- Approximate controllability of the linear system on `[t₀, T]` (`0 ≤ t₀`) is equivalent to
dense range of `abstractControlMap S B t₀ T`. -/
theorem isApproxControllableLinearOn_iff_denseRange
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) (B : U →L[ℝ] X)
    {t₀ T : ℝ} (ht₀ : 0 ≤ t₀) :
    IsApproxControllableLinearOn S B t₀ T ↔ DenseRange (abstractControlMap S B t₀ T) := by
  rw [isApproxControllableLinearOn_iff, Metric.denseRange_iff]
  refine ⟨fun h y ε hε ↦ ?_, fun h ω₀ ω₁ ε hε ↦ ?_⟩
  · obtain ⟨u, hu⟩ := h 0 y ε hε
    refine ⟨restrictControlL2 ht₀ u, ?_⟩
    rw [dist_comm, dist_eq_norm, ← zero_add (abstractControlMap S B t₀ T _),
      ← map_zero (S.realOperator (T - t₀)),
      ← linearMildSolution_eq_add_abstractControlMap S B ht₀ 0 u]
    exact hu
  · obtain ⟨v, hv⟩ := h (ω₁ - S.realOperator (T - t₀) ω₀) ε hε
    refine ⟨extendControlL2 ht₀ v, ?_⟩
    rw [linearMildSolution_apply, integral_extendControlL2 S B ht₀ v]
    rw [dist_comm, dist_eq_norm] at hv
    have heq : S.realOperator (T - t₀) ω₀ + abstractControlMap S B t₀ T v - ω₁ =
        abstractControlMap S B t₀ T v - (ω₁ - S.realOperator (T - t₀) ω₀) := by abel
    rw [heq]
    exact hv

/-- Characterization of approximate controllability of the linear system on `[t₀, T]` for
`0 ≤ t₀ < T`: equivalence with dense range of `abstractControlMap`, closed-interval adjoint
observability, strict positivity of the Gramian, and convergence of the Tikhonov bias error. -/
theorem linearSystem_approxControllable_tfae
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) (B : U →L[ℝ] X)
    {t₀ T : ℝ} (ht₀ : 0 ≤ t₀) (ht : t₀ < T) :
    List.TFAE
      [ IsApproxControllableLinearOn S B t₀ T,
        DenseRange (abstractControlMap S B t₀ T),
        ∀ x : X, (∀ s ∈ Set.Icc t₀ T, B.adjoint ((S.realOperator (T - s)).adjoint x) = 0) → x = 0,
        ∀ x : X, x ≠ 0 → 0 < ⟪abstractGramian S B t₀ T x, x⟫_ℝ,
        ∀ x : X, Tendsto
          (fun α : ℝ ↦ if hα : 0 < α
            then errorApprox (abstractControlMap S B t₀ T) hα x else 0)
          (𝓝[>] 0) (𝓝 0) ] := by
  let G := abstractControlMap S B t₀ T
  have hG_tfae := gramian_tfae G
  tfae_have 1 ↔ 2 := isApproxControllableLinearOn_iff_denseRange S B ht₀
  tfae_have 2 ↔ 3 := by
    rw [denseRange_iff_range_topologicalClosure_eq_top,
      range_topologicalClosure_eq_top_iff_ker_adjoint_eq_bot, LinearMap.ker_eq_bot']
    refine forall_congr' fun x ↦ ?_
    change ((abstractControlMap S B t₀ T).adjoint x = 0 → x = 0) ↔ _
    rw [abstractControlMap_adjoint_eq_zero_iff_forall_Icc S B ht x]
  tfae_have 2 ↔ 4 := by
    rw [denseRange_iff_range_topologicalClosure_eq_top]
    exact hG_tfae.out 1 3
  tfae_have 2 ↔ 5 := by
    rw [denseRange_iff_range_topologicalClosure_eq_top]
    exact hG_tfae.out 1 4
  tfae_finish

/-- Characterization of approximate controllability of the linear system on `[t₀, T]` for all
`0 ≤ t₀ ≤ T` (including the degenerate endpoint `t₀ = T`), using half-open `(t₀, T]` in the
adjoint observability condition. -/
theorem linearSystem_approxControllable_tfae_of_le
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) (B : U →L[ℝ] X)
    {t₀ T : ℝ} (ht₀ : 0 ≤ t₀) (ht : t₀ ≤ T) :
    List.TFAE
      [ IsApproxControllableLinearOn S B t₀ T,
        DenseRange (abstractControlMap S B t₀ T),
        ∀ x : X, (∀ s ∈ Set.Ioc t₀ T, B.adjoint ((S.realOperator (T - s)).adjoint x) = 0) → x = 0,
        ∀ x : X, x ≠ 0 → 0 < ⟪abstractGramian S B t₀ T x, x⟫_ℝ,
        ∀ x : X, Tendsto
          (fun α : ℝ ↦ if hα : 0 < α
            then errorApprox (abstractControlMap S B t₀ T) hα x else 0)
          (𝓝[>] 0) (𝓝 0) ] := by
  let G := abstractControlMap S B t₀ T
  have hG_tfae := gramian_tfae G
  tfae_have 1 ↔ 2 := isApproxControllableLinearOn_iff_denseRange S B ht₀
  tfae_have 2 ↔ 3 := by
    rw [denseRange_iff_range_topologicalClosure_eq_top,
      range_topologicalClosure_eq_top_iff_ker_adjoint_eq_bot, LinearMap.ker_eq_bot']
    refine forall_congr' fun x ↦ ?_
    change ((abstractControlMap S B t₀ T).adjoint x = 0 → x = 0) ↔ _
    rw [abstractControlMap_adjoint_eq_zero_iff_forall_Ioc S B ht x]
  tfae_have 2 ↔ 4 := by
    rw [denseRange_iff_range_topologicalClosure_eq_top]
    exact hG_tfae.out 1 3
  tfae_have 2 ↔ 5 := by
    rw [denseRange_iff_range_topologicalClosure_eq_top]
    exact hG_tfae.out 1 4
  tfae_finish

/-- Explicit Tikhonov steering control `u_α ∈ L²((t₀, T]; U)` steering `y₀` toward `ω₁` at time
`T`: `u_α = G_{t₀, T}^* (α I + Q_{t₀, T})⁻¹ (ω₁ - S(T - t₀) y₀)`. -/
def linearSteeringControl (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) (B : U →L[ℝ] X)
    (t₀ T : ℝ) {α : ℝ} (hα : 0 < α) (y₀ ω₁ : X) : ControlL2 U t₀ T :=
  tikhonovControlOp (abstractControlMap S B t₀ T) hα (ω₁ - S.realOperator (T - t₀) y₀)

/-- Definitional equation for `linearSteeringControl`. -/
theorem linearSteeringControl_def (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (B : U →L[ℝ] X) (t₀ T : ℝ) {α : ℝ} (hα : 0 < α) (y₀ ω₁ : X) :
    linearSteeringControl S B t₀ T hα y₀ ω₁ =
      tikhonovControlOp (abstractControlMap S B t₀ T) hα (ω₁ - S.realOperator (T - t₀) y₀) := rfl

/-- Almost-everywhere evaluation of `linearSteeringControl` on `(t₀, T]`:
`u_α(s) = B^* S(T - s)^* (α I + Q_{t₀, T})⁻¹ (ω₁ - S(T - t₀) y₀)`. -/
theorem linearSteeringControl_ae (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (B : U →L[ℝ] X) (t₀ T : ℝ) {α : ℝ} (hα : 0 < α) (y₀ ω₁ : X) :
    ∀ᵐ s ∂(volume.restrict (Set.Ioc t₀ T)),
      linearSteeringControl S B t₀ T hα y₀ ω₁ s =
        B.adjoint ((S.realOperator (T - s)).adjoint
          (((abstractControlMap S B t₀ T).adjoint.tikhonovNormalEquiv hα).symm
            (ω₁ - S.realOperator (T - t₀) y₀))) := by
  rw [linearSteeringControl_def, tikhonovControlOp_apply]
  exact abstractControlMap_adjoint_ae S B t₀ T _

/-- Extended Tikhonov steering control in `L²((0, T]; U)` obtained by extending
`linearSteeringControl` by zero on `(0, t₀]` when `0 ≤ t₀`. -/
def linearSteeringControlExt (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) (B : U →L[ℝ] X)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (T : ℝ) {α : ℝ} (hα : 0 < α) (y₀ ω₁ : X) : ControlL2 U 0 T :=
  extendControlL2 ht₀ (linearSteeringControl S B t₀ T hα y₀ ω₁)

/-- Exact terminal state identity for `linearSteeringControl`:
`linearMildSolution S B t₀ y₀ (linearSteeringControl ...) T = ω₁ - errorApprox ...`. -/
theorem linearMildSolution_linearSteeringControl
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) (B : U →L[ℝ] X)
    (t₀ T : ℝ) {α : ℝ} (hα : 0 < α) (y₀ ω₁ : X) :
    linearMildSolution S B t₀ y₀ (linearSteeringControl S B t₀ T hα y₀ ω₁) T =
      ω₁ - errorApprox (abstractControlMap S B t₀ T) hα (ω₁ - S.realOperator (T - t₀) y₀) := by
  rw [linearMildSolution_apply, ← abstractControlMap_apply, linearSteeringControl_def,
    apply_tikhonovControlOp]
  abel

/-- Exact terminal state identity for the zero-extended control `linearSteeringControlExt` when
`0 ≤ t₀`. -/
theorem linearMildSolution_linearSteeringControlExt
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) (B : U →L[ℝ] X)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (T : ℝ) {α : ℝ} (hα : 0 < α) (y₀ ω₁ : X) :
    linearMildSolution S B t₀ y₀ (linearSteeringControlExt S B ht₀ T hα y₀ ω₁) T =
      ω₁ - errorApprox (abstractControlMap S B t₀ T) hα (ω₁ - S.realOperator (T - t₀) y₀) := by
  rw [linearMildSolution_apply, linearSteeringControlExt, integral_extendControlL2,
    linearSteeringControl_def, apply_tikhonovControlOp]
  abel

/-- Convergence of the Tikhonov steering trajectory at time `T` to any target state `ω₁` as
`α → 0⁺` whenever `abstractControlMap S B t₀ T` has dense range. -/
theorem tendsto_linearMildSolution_linearSteeringControl
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) (B : U →L[ℝ] X)
    (t₀ T : ℝ) (hdense : DenseRange (abstractControlMap S B t₀ T)) (y₀ ω₁ : X) :
    Tendsto
      (fun α : ℝ ↦ if hα : 0 < α
        then linearMildSolution S B t₀ y₀ (linearSteeringControl S B t₀ T hα y₀ ω₁) T
        else ω₁)
      (𝓝[>] 0) (𝓝 ω₁) := by
  have herr : Tendsto
      (fun α : ℝ ↦ if hα : 0 < α
        then errorApprox (abstractControlMap S B t₀ T) hα (ω₁ - S.realOperator (T - t₀) y₀)
        else 0)
      (𝓝[>] 0) (𝓝 0) := by
    have hker := (range_topologicalClosure_eq_top_iff_ker_adjoint_eq_bot
      (abstractControlMap S B t₀ T)).mp
        ((denseRange_iff_range_topologicalClosure_eq_top _).mp hdense)
    exact ((ker_adjoint_eq_bot_iff_tendsto_errorApprox
      (abstractControlMap S B t₀ T)).mp hker) (ω₁ - S.realOperator (T - t₀) y₀)
  have hsub : Tendsto
      (fun α : ℝ ↦ ω₁ - if hα : 0 < α
        then errorApprox (abstractControlMap S B t₀ T) hα (ω₁ - S.realOperator (T - t₀) y₀)
        else 0)
      (𝓝[>] 0) (𝓝 ω₁) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := ω₁)).sub herr
  refine hsub.congr fun α ↦ ?_
  by_cases hα : 0 < α
  · rw [dite_eq_left hα, dite_eq_left hα, linearMildSolution_linearSteeringControl]
  · rw [dite_eq_right hα, dite_eq_right hα, sub_zero]

/-- Convergence of the zero-extended Tikhonov steering trajectory `linearSteeringControlExt` at
time `T` to `ω₁` as `α → 0⁺` under `IsApproxControllableLinearOn S B t₀ T` (`0 ≤ t₀`). -/
theorem tendsto_linearMildSolution_linearSteeringControlExt
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) (B : U →L[ℝ] X)
    {t₀ T : ℝ} (ht₀ : 0 ≤ t₀) (hctrl : IsApproxControllableLinearOn S B t₀ T) (y₀ ω₁ : X) :
    Tendsto
      (fun α : ℝ ↦ if hα : 0 < α
        then linearMildSolution S B t₀ y₀ (linearSteeringControlExt S B ht₀ T hα y₀ ω₁) T
        else ω₁)
      (𝓝[>] 0) (𝓝 ω₁) := by
  have hdense := (isApproxControllableLinearOn_iff_denseRange S B ht₀).mp hctrl
  refine (tendsto_linearMildSolution_linearSteeringControl S B t₀ T hdense y₀ ω₁).congr
    fun α ↦ ?_
  by_cases hα : 0 < α
  · rw [dite_eq_left hα, dite_eq_left hα, linearMildSolution_linearSteeringControl,
      linearMildSolution_linearSteeringControlExt]
  · rw [dite_eq_right hα, dite_eq_right hα]

end LinearSystem

/-! ### 4. Non-vacuity and sharpness witnesses on `ℝ` -/

section Witnesses

/-- Non-vacuity witness on `ℝ`: for `S = id` and `B = id` on `ℝ`, the linear system is
approximately controllable on `[t₀, T]` whenever `0 ≤ t₀ < T`. -/
theorem exists_approxControllable_real_id {t₀ T : ℝ} (ht₀ : 0 ≤ t₀) (ht : t₀ < T) :
    IsApproxControllableLinearOn (TauCeti.Semigroups.StronglyContinuousSemigroup.id ℝ)
      (ContinuousLinearMap.id ℝ ℝ) t₀ T := by
  have hiff :
      (∀ x : ℝ, (∀ s ∈ Set.Icc t₀ T, (ContinuousLinearMap.id ℝ ℝ).adjoint
        (((TauCeti.Semigroups.StronglyContinuousSemigroup.id ℝ).realOperator (T - s)).adjoint x) =
          0) → x = 0) ↔
      IsApproxControllableLinearOn (TauCeti.Semigroups.StronglyContinuousSemigroup.id ℝ)
        (ContinuousLinearMap.id ℝ ℝ) t₀ T :=
    (linearSystem_approxControllable_tfae
      (TauCeti.Semigroups.StronglyContinuousSemigroup.id ℝ)
      (ContinuousLinearMap.id ℝ ℝ) ht₀ ht).out 3 1
  refine hiff.mp fun x hx ↦ ?_
  have hT := hx T ⟨ht.le, le_rfl⟩
  simpa [TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def,
    ContinuousLinearMap.adjoint_id] using hT

/-- Sharpness witness for the `t₀ < T` hypothesis in the closed-interval adjoint condition: at
`t₀ = T` for `S = id` and `B = id` on `ℝ`, the closed-interval condition on `[T, T] = {T}` holds,
while approximate controllability on `[T, T]` fails. -/
theorem not_approxControllable_at_endpoint_real_id {T : ℝ} (hT : 0 ≤ T) :
    (∀ x : ℝ, (∀ s ∈ Set.Icc T T,
      (ContinuousLinearMap.id ℝ ℝ).adjoint
        (((TauCeti.Semigroups.StronglyContinuousSemigroup.id ℝ).realOperator (T - s)).adjoint x) =
          0) → x = 0) ∧
      ¬ IsApproxControllableLinearOn (TauCeti.Semigroups.StronglyContinuousSemigroup.id ℝ)
        (ContinuousLinearMap.id ℝ ℝ) T T := by
  refine ⟨fun x hx ↦ ?_, fun hctrl ↦ ?_⟩
  · have hmem := hx T ⟨le_rfl, le_rfl⟩
    simpa [TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def,
      ContinuousLinearMap.adjoint_id] using hmem
  · have hiff :
        IsApproxControllableLinearOn (TauCeti.Semigroups.StronglyContinuousSemigroup.id ℝ)
          (ContinuousLinearMap.id ℝ ℝ) T T ↔
        ∀ x : ℝ, x ≠ 0 → 0 < ⟪abstractGramian
          (TauCeti.Semigroups.StronglyContinuousSemigroup.id ℝ)
          (ContinuousLinearMap.id ℝ ℝ) T T x, x⟫_ℝ :=
      (linearSystem_approxControllable_tfae_of_le
        (TauCeti.Semigroups.StronglyContinuousSemigroup.id ℝ)
        (ContinuousLinearMap.id ℝ ℝ) hT le_rfl).out 1 4
    have hpos := hiff.mp hctrl 1 one_ne_zero
    rw [inner_abstractGramian_self_eq_integral, Set.Ioc_self, setIntegral_empty] at hpos
    exact lt_irrefl 0 hpos

end Witnesses

end Papers.arxiv_2008_02094

end
