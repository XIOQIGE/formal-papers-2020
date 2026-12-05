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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2012_05364.Defs
public import Papers.arxiv_2012_05364.Stieltjes
public import Papers.arxiv_2012_05364.Volterra

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Translation Semigroup `S₀`, `D(C₀)` Density, Integrated State, and Illustrative Models

Formalizes `arXiv:2012.05364` §2.1–2.3, §3, and Appendix A: translation semigroup
`{S₀(t)}_{t ≥ 0}` on `NBVFun τ 𝕜`, strong continuity on `AC₀`, discontinuity at `heavisideQ`,
density `closure (C0Domain τ 𝕜) = {ψ | IsAC0 ψ}`, integrated state `v(t)`, ACP bridge, and the
SIRS, Nicholson's blowflies, and cannibalism renewal models.

## Formalization notes

In Proposition 8 (`blowfliesEquiv_prop` and `blowfliesEquiv_converse`, corresponding to eqs.
(2.3) and (A.1)–(A.2)), the formalization makes explicit four standard analytic hypotheses
omitted from the preprint: global-on-`ℝ` validity of the DDE/RE, the vanishing-past boundary
condition `lim_{s → -∞} e^{μ s} A(s) = 0` (`hA_lim`), improper integrability on `(1, ∞)`
(`hb_int`), and continuity of `b` (`hb_cont`) in the converse.
-/

public section
noncomputable section
open MeasureTheory Set Filter
open scoped BoundedContinuousFunction Topology ENNReal NNReal
namespace Papers.arxiv_2012_05364

private theorem uIcc_sub {a b c d : ℝ} (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) :
    Set.uIcc c d ⊆ Set.uIcc a b := by
  rw [Set.uIcc_of_le hcd, Set.uIcc_of_le (by linarith)]; exact Set.Icc_subset_Icc hac hdb
private theorem integral_split_add {a c b : ℝ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} (hf : IntervalIntegrable f volume a b) (hac : a ≤ c)
    (hcb : c ≤ b) : ∫ s in a..b, f s = (∫ s in a..c, f s) + ∫ s in c..b, f s :=
  (intervalIntegral.integral_add_adjacent_intervals
    (hf.mono_set (uIcc_sub le_rfl hac hcb)) (hf.mono_set (uIcc_sub hac hcb le_rfl))).symm
private theorem ae_ne_point (c : ℝ) : ∀ᵐ s : ℝ, s ≠ c := by simp [ae_iff]
private theorem integrableOn_Icc_of_interval {τ : ℝ} {𝕜 : Type*} [NormedAddCommGroup 𝕜]
    (hτ : 0 ≤ τ) {φ : ℝ → 𝕜} (hφ : IntervalIntegrable φ volume (-τ) 0) :
    IntegrableOn φ (Set.Icc (-τ) 0) volume := by
  rwa [integrableOn_Icc_iff_integrableOn_Ioc,
    ← intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]

/-! ### Translation Semigroup `S₀(t)` on `NBVFun` -/

section TransSemigroup
/-- Pointwise translation semigroup formula `(S₀(t) ψ)(θ)`, clamped to `[-τ, 0]`. -/
def transSemigroupFun (τ t : ℝ) {𝕜 : Type*} [NormedAddCommGroup 𝕜] (ψ : NBVFun τ 𝕜)
    (θ : ℝ) : 𝕜 :=
  let u := max (-τ) (min θ 0); if t + u ≤ 0 then ψ (t + u) else 0
/-- Definitional formula for `transSemigroupFun`. -/
theorem transSemigroupFun_def (τ t : ℝ) {𝕜 : Type*} [NormedAddCommGroup 𝕜] (ψ : NBVFun τ 𝕜)
    (θ : ℝ) : transSemigroupFun τ t ψ θ =
      let u := max (-τ) (min θ 0); if t + u ≤ 0 then ψ (t + u) else 0 := by rfl
/-- Since `ψ` vanishes on `[0, ∞)`, `transSemigroupFun τ t ψ θ = ψ (t + max (-τ) (min θ 0))`. -/
theorem transSemigroupFun_eq_apply (τ t : ℝ) {𝕜 : Type*} [NormedAddCommGroup 𝕜]
    (ψ : NBVFun τ 𝕜) (θ : ℝ) : transSemigroupFun τ t ψ θ = ψ (t + max (-τ) (min θ 0)) := by
  rw [transSemigroupFun_def]; dsimp only
  split_ifs with h <;> [rfl; exact (ψ.apply_of_nonneg (not_le.mp h).le).symm]
/-- On `θ ∈ [-τ, 0]`, `transSemigroupFun τ t ψ θ = if t + θ ≤ 0 then ψ (t + θ) else 0`. -/
theorem transSemigroupFun_of_mem {τ : ℝ} (t : ℝ) {𝕜 : Type*} [NormedAddCommGroup 𝕜]
    (ψ : NBVFun τ 𝕜) {θ : ℝ} (hθ : θ ∈ Set.Icc (-τ) 0) :
    transSemigroupFun τ t ψ θ = if t + θ ≤ 0 then ψ (t + θ) else 0 := by
  rw [transSemigroupFun_def]; dsimp only; rw [min_eq_left hθ.2, max_eq_right hθ.1]
private theorem transSemigroupFun_mem_apply {τ : ℝ} (t : ℝ) {𝕜 : Type*} [NormedAddCommGroup 𝕜]
    (ψ : NBVFun τ 𝕜) {θ : ℝ} (hθ : θ ∈ Set.Icc (-τ) 0) :
    transSemigroupFun τ t ψ θ = ψ (t + θ) := by
  rw [transSemigroupFun_eq_apply, min_eq_left hθ.2, max_eq_right hθ.1]
private theorem eVariationOn_transSemigroupFun_le {τ : ℝ} (hτ : 0 < τ) (t : ℝ) {𝕜 : Type*}
    [NormedAddCommGroup 𝕜] (ψ : NBVFun τ 𝕜) :
    eVariationOn (transSemigroupFun τ t ψ) (Set.Icc (-τ) 0) ≤
      eVariationOn ψ (Set.Icc (-τ) 0) := by
  rw [eVariationOn.eq_of_eqOn (fun _ h ↦ transSemigroupFun_mem_apply t ψ h),
    ← ψ.eVariationOn_univ_eq hτ.le]
  exact iSup_le fun ⟨_, _, hu, _⟩ ↦
    eVariationOn.sum_le (fun _ _ hij ↦ add_le_add_right (hu hij) t) fun _ ↦ Set.mem_univ _
private def transSemigroupNBV (τ t : ℝ) (ht : 0 ≤ t) {𝕜 : Type*} [RCLike 𝕜] [hτ : Fact (0 < τ)]
    (ψ : NBVFun τ 𝕜) : NBVFun τ 𝕜 where
  toFun := transSemigroupFun τ t ψ
  bv_on' := (lt_of_le_of_lt (eVariationOn_transSemigroupFun_le hτ.out t ψ) ψ.bv_on'.lt_top).ne
  rightCont' θ hθ := by
    rcases lt_or_ge (t + θ) 0 with hlt | hge
    · rw [ContinuousWithinAt, transSemigroupFun_mem_apply t ψ ⟨hθ.1.le, hθ.2.le⟩]
      refine ((ψ.rightCont' (t + θ) ⟨by linarith [hθ.1], hlt⟩).tendsto.comp <|
        tendsto_nhdsWithin_iff.mpr ⟨(continuous_const.add continuous_id).continuousWithinAt,
          eventually_nhdsWithin_of_forall fun _ hx ↦ add_le_add_right hx t⟩).congr' ?_
      filter_upwards [inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hθ.2))]
        with x hx
      exact (transSemigroupFun_mem_apply t ψ ⟨hθ.1.le.trans hx.1, hx.2.le⟩).symm
    · have h0 : ∀ x, θ ≤ x → transSemigroupFun τ t ψ x = 0 := fun x hx ↦ by
        have hm : θ ≤ max (-τ) (min x 0) := le_max_iff.mpr (Or.inr (le_min hx hθ.2.le))
        rw [transSemigroupFun_eq_apply, ψ.apply_of_nonneg (by linarith)]
      exact continuousWithinAt_const.congr_of_eventuallyEq
        (eventually_nhdsWithin_of_forall h0) (h0 θ le_rfl)
  map_zero' := by rw [transSemigroupFun_mem_apply t ψ ⟨by linarith [hτ.out], le_rfl⟩, add_zero,
    ψ.apply_of_nonneg ht]
  eq_of_le_neg' θ hθ := by rw [transSemigroupFun_eq_apply, transSemigroupFun_eq_apply,
    min_eq_left (hθ.trans (by linarith [hτ.out])), min_eq_left (by linarith [hτ.out]),
    max_eq_left hθ, max_self]
  eq_of_nonneg' θ hθ := by
    simp [transSemigroupFun_eq_apply, min_eq_right hθ, hτ.out.le, ψ.apply_of_nonneg ht]

/-- Translation semigroup `{S₀(t)}_{t ≥ 0}` acting on `NBVFun τ 𝕜` as bounded linear maps. -/
def transSemigroup (τ : ℝ) (𝕜 : Type*) [RCLike 𝕜] [hτ : Fact (0 < τ)] (t : ℝ) (ht : 0 ≤ t) :
    NBVFun τ 𝕜 →L[𝕜] NBVFun τ 𝕜 :=
  LinearMap.mkContinuous
    { toFun := transSemigroupNBV τ t ht
      map_add' ψ₁ ψ₂ := NBVFun.ext fun θ ↦ by
        change transSemigroupFun τ t (ψ₁ + ψ₂) θ =
          transSemigroupFun τ t ψ₁ θ + transSemigroupFun τ t ψ₂ θ
        simp only [transSemigroupFun_eq_apply, NBVFun.add_apply]
      map_smul' c ψ := NBVFun.ext fun θ ↦ by
        change transSemigroupFun τ t (c • ψ) θ = c * transSemigroupFun τ t ψ θ
        simp only [transSemigroupFun_eq_apply, NBVFun.smul_apply] }
    1 fun ψ ↦ by rw [one_mul, NBVFun.norm_def, NBVFun.norm_def]; exact
      ENNReal.toReal_mono ψ.bv_on' (eVariationOn_transSemigroupFun_le hτ.out t ψ)

/-- Identity law `S₀(0) = id`. -/
theorem transSemigroup_zero (τ : ℝ) (𝕜 : Type*) [RCLike 𝕜] [hτ : Fact (0 < τ)] :
    transSemigroup τ 𝕜 0 le_rfl = ContinuousLinearMap.id 𝕜 (NBVFun τ 𝕜) :=
  ContinuousLinearMap.ext fun ψ ↦ NBVFun.ext_Icc hτ.out.le fun θ hθ ↦ by
    change transSemigroupFun τ 0 ψ θ = ψ θ; rw [transSemigroupFun_mem_apply 0 ψ hθ, zero_add]
section TransSemigroupOps
variable {τ : ℝ} {𝕜 : Type*} [RCLike 𝕜] [hτ : Fact (0 < τ)]
/-- Pointwise evaluation of `transSemigroup τ 𝕜 t ht ψ`. -/
@[simp] theorem transSemigroup_apply {t : ℝ} (ht : 0 ≤ t) (ψ : NBVFun τ 𝕜) (θ : ℝ) :
    transSemigroup τ 𝕜 t ht ψ θ = transSemigroupFun τ t ψ θ := by rfl
/-- On `θ ∈ [-τ, 0]`, `(S₀(t) ψ)(θ) = if t + θ ≤ 0 then ψ (t + θ) else 0`. -/
theorem transSemigroup_apply_mem {t : ℝ} (ht : 0 ≤ t) (ψ : NBVFun τ 𝕜) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (-τ) 0) :
    transSemigroup τ 𝕜 t ht ψ θ = if t + θ ≤ 0 then ψ (t + θ) else 0 := by
  rw [transSemigroup_apply, transSemigroupFun_of_mem t ψ hθ]
/-- Semigroup composition law `S₀(t₁ + t₂) = S₀(t₁) ∘ S₀(t₂)` for `0 ≤ t₁, t₂`. -/
theorem transSemigroup_add {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) :
    transSemigroup τ 𝕜 (t₁ + t₂) (add_nonneg ht₁ ht₂) =
      (transSemigroup τ 𝕜 t₁ ht₁).comp (transSemigroup τ 𝕜 t₂ ht₂) := by
  ext1 ψ; refine NBVFun.ext_Icc hτ.out.le fun θ hθ ↦ ?_
  rw [ContinuousLinearMap.comp_apply, transSemigroup_apply_mem _ ψ hθ,
    transSemigroup_apply_mem ht₁ _ hθ]
  by_cases h1 : t₁ + θ ≤ 0
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h), transSemigroup_apply_mem ht₂ ψ
      ⟨by linarith [hθ.1], h1⟩, show t₁ + t₂ + θ = t₂ + (t₁ + θ) by ring]
  · simp [show ¬ t₁ + t₂ + θ ≤ 0 by linarith, h1]
/-- Operator norm bound `‖S₀(t)‖ ≤ 1`. -/
theorem norm_transSemigroup_le {t : ℝ} (ht : 0 ≤ t) : ‖transSemigroup τ 𝕜 t ht‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _
/-- Contraction bound `‖S₀(t) ψ‖ ≤ ‖ψ‖`. -/
theorem norm_transSemigroup_apply_le {t : ℝ} (ht : 0 ≤ t) (ψ : NBVFun τ 𝕜) :
    ‖transSemigroup τ 𝕜 t ht ψ‖ ≤ ‖ψ‖ := ((transSemigroup τ 𝕜 t ht).le_opNorm ψ).trans
  (mul_le_of_le_one_left (norm_nonneg ψ) (norm_transSemigroup_le ht))
end TransSemigroupOps
/-- Shifted truncation `(transShift t φ)(s) = φ(t + s)` if `t + s < 0`, else `0`. -/
def transShift (t : ℝ) {𝕜 : Type*} [Zero 𝕜] (φ : ℝ → 𝕜) (s : ℝ) : 𝕜 :=
  if t + s < 0 then φ (t + s) else 0
private theorem transShift_ae_eq_add {a t : ℝ} {𝕜 : Type*} [Zero 𝕜] (φ : ℝ → 𝕜) :
    transShift t φ =ᵐ[volume.restrict (Set.Ioc a (-t))] (fun s ↦ φ (s + t)) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_mono Measure.restrict_le_self (ae_ne_point (-t))] with s hsm hs
  have hlt : t + s < 0 := by linarith [lt_of_le_of_ne hsm.2 hs]
  simp [transShift, hlt, add_comm]
private theorem integral_transShift_zero {a t : ℝ} {𝕜 : Type*} [RCLike 𝕜] (ha : a ≤ 0)
    (hat : ¬ t + a < 0) (φ : ℝ → 𝕜) : ∫ s in a..0, transShift t φ s = 0 :=
  (intervalIntegral.integral_of_le ha).trans <|
    setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by
      simp [transShift, show ¬ t + s < 0 by linarith [hs.1]]
/-- `transShift t φ` preserves interval integrability on `[-τ, 0]` for `0 ≤ t`. -/
theorem intervalIntegrable_transShift {τ t : ℝ} {𝕜 : Type*} [NormedAddCommGroup 𝕜] (ht : 0 ≤ t)
    {φ : ℝ → 𝕜} (hφ : IntervalIntegrable φ volume (-τ) 0) :
    IntervalIntegrable (transShift t φ) volume (-τ) 0 := by
  by_cases hτ : -τ ≤ -t
  · have h1 : IntervalIntegrable (fun s ↦ φ (s + t)) volume (-τ) (-t) := by
      simpa only [add_sub_cancel_right] using (hφ.mono_set (uIcc_sub (a := -τ) (b := 0)
        (c := -τ + t) (d := -t + t) (by linarith) (by linarith) (by linarith))).comp_add_right t
    exact (h1.congr_ae (by rw [Set.uIoc_of_le hτ]; exact (transShift_ae_eq_add φ).symm)).trans
      ((intervalIntegrable_const (c := (0 : 𝕜))).congr fun s hs ↦ by simp [transShift,
        show ¬ t + s < 0 by linarith [(Set.uIoc_of_le (neg_nonpos.mpr ht) ▸ hs).1]])
  · refine (intervalIntegrable_const (c := (0 : 𝕜))).congr fun s hs ↦ ?_
    rcases Set.mem_uIoc.mp hs with ⟨_, _⟩ | ⟨_, _⟩ <;>
      simp [transShift, show ¬ t + s < 0 by linarith]

section AC0Ops
variable {τ : ℝ} {𝕜 : Type*} [RCLike 𝕜] [hτ : Fact (0 < τ)]
/-- Action of `S₀(t)` on a Volterra integral `V φ`: `S₀(t)(V φ) = V(transShift t φ)`. -/
theorem transSemigroup_volterraOfIntegrable {t : ℝ} (ht : 0 ≤ t) {φ : ℝ → 𝕜}
    (hφ : IntervalIntegrable φ volume (-τ) 0) :
    transSemigroup τ 𝕜 t ht (volterraOfIntegrable hτ.out.le hφ) =
      volterraOfIntegrable hτ.out.le (intervalIntegrable_transShift ht hφ) := by
  refine NBVFun.ext_Icc hτ.out.le fun θ hθ ↦ ?_
  simp only [transSemigroup_apply_mem ht _ hθ, volterraOfIntegrable_apply, volterraFun_of_mem hθ]
  by_cases hneg : t + θ < 0
  · have hθ_le : θ ≤ -t := by linarith
    rw [integral_split_add ((intervalIntegrable_transShift ht hφ).mono_set
        (uIcc_sub hθ.1 hθ.2 le_rfl)) hθ_le (neg_nonpos.mpr ht),
      integral_transShift_zero (neg_nonpos.mpr ht) (by linarith) φ, add_zero,
      (intervalIntegral.integral_of_le hθ_le).trans ((integral_congr_ae
        (transShift_ae_eq_add φ)).trans (intervalIntegral.integral_of_le hθ_le).symm),
      intervalIntegral.integral_comp_add_right φ t, neg_add_cancel, add_comm θ t,
      ite_eq_left_iff.mpr (fun h ↦ absurd hneg.le h),
      volterraFun_of_mem ⟨by linarith [hθ.1], hneg.le⟩]
  · rw [integral_transShift_zero hθ.2 hneg φ, neg_zero]
    split_ifs with hle <;> [rw [show t + θ = 0 by linarith, volterraFun_zero_at hτ.out.le]; rfl]
/-- `AC₀` is invariant under the translation semigroup `S₀(t)`. -/
theorem IsAC0.transSemigroup {t : ℝ} (ht : 0 ≤ t) {ψ : NBVFun τ 𝕜} (hψ : IsAC0 ψ) :
    IsAC0 (transSemigroup τ 𝕜 t ht ψ) := by
  rw [← volterraOfIntegrable_deriv_eq hψ, transSemigroup_volterraOfIntegrable ht]
  exact isAC0_volterraOfIntegrable hτ.out.le _
private theorem norm_volterraOfIntegrable_sub {φ₁ φ₂ : ℝ → 𝕜}
    (h₁ : IntervalIntegrable φ₁ volume (-τ) 0) (h₂ : IntervalIntegrable φ₂ volume (-τ) 0) :
    ‖volterraOfIntegrable hτ.out.le h₁ - volterraOfIntegrable hτ.out.le h₂‖ =
      ∫ s in (-τ)..0, ‖φ₁ s - φ₂ s‖ := by
  have heq : volterraOfIntegrable hτ.out.le h₁ - volterraOfIntegrable hτ.out.le h₂ =
      volterraOfIntegrable hτ.out.le (h₁.sub h₂) := NBVFun.ext_Icc hτ.out.le fun θ hθ ↦ by
    simp [volterraFun_of_mem hθ, intervalIntegral.integral_sub
      (h₁.mono_set (uIcc_sub hθ.1 hθ.2 le_rfl)) (h₂.mono_set (uIcc_sub hθ.1 hθ.2 le_rfl))]; ring
  rw [heq, norm_volterraOfIntegrable]
private theorem approx_isAC0_continuous {ψ : NBVFun τ 𝕜} (hψ : IsAC0 ψ) {ε η : ℝ} (hε : 0 < ε)
    (hη : 0 < η) : ∃ (g : ℝ →ᵇ 𝕜) (δ₁ : ℝ), 0 < δ₁ ∧
      ‖ψ - volterraOfIntegrable hτ.out.le (g.continuous.intervalIntegrable (-τ) 0)‖ ≤ ε ∧
      ∀ x ∈ Set.Icc (-τ) 0, ∀ y ∈ Set.Icc (-τ) 0, dist x y < δ₁ → dist (g x) (g y) < η := by
  obtain ⟨g, hg_int, _⟩ := (integrableOn_Icc_of_interval hτ.out.le
    hψ.intervalIntegrable_deriv).exists_boundedContinuous_integral_sub_le (ε := ε) hε
  obtain ⟨δ₁, hδ₁, huc₁⟩ := Metric.uniformContinuousOn_iff.mp ((isCompact_Icc (a := -τ)
    (b := 0)).uniformContinuousOn_of_continuous g.continuous.continuousOn) η hη
  refine ⟨g, δ₁, hδ₁, ?_, huc₁⟩
  rw [← volterraOfIntegrable_deriv_eq hψ, norm_volterraOfIntegrable_sub
    hψ.intervalIntegrable_deriv _, intervalIntegral.integral_of_le (by linarith [hτ.out]),
    restrict_Ioc_eq_restrict_Icc]; exact hg_int
private theorem norm_volterra_sub_split_le {t : ℝ} (C₁ C₂ : ℝ) (ht0 : 0 ≤ t) (htτ : t ≤ τ)
    (hC₁ : 0 ≤ C₁) {φ₁ φ₂ : ℝ → 𝕜} (h₁ : IntervalIntegrable φ₁ volume (-τ) 0)
    (h₂ : IntervalIntegrable φ₂ volume (-τ) 0)
    (hb₁ : ∀ᵐ s ∂volume.restrict (Set.Icc (-τ) (-t)), ‖φ₁ s - φ₂ s‖ ≤ C₁)
    (hb₂ : ∀ s ∈ Set.Icc (-t) 0, ‖φ₁ s - φ₂ s‖ ≤ C₂) :
    ‖volterraOfIntegrable hτ.out.le h₁ - volterraOfIntegrable hτ.out.le h₂‖ ≤
      τ * C₁ + t * C₂ := by
  rw [norm_volterraOfIntegrable_sub h₁ h₂,
    integral_split_add (h₁.sub h₂).norm (by linarith) (neg_nonpos.mpr ht0)]
  refine add_le_add ((intervalIntegral.integral_mono_ae_restrict (by linarith)
    ((h₁.sub h₂).norm.mono_set (uIcc_sub le_rfl (by linarith) (neg_nonpos.mpr ht0)))
    intervalIntegrable_const hb₁).trans ?_) ((intervalIntegral.integral_mono_on
    (neg_nonpos.mpr ht0) ((h₁.sub h₂).norm.mono_set (uIcc_sub (by linarith)
    (neg_nonpos.mpr ht0) le_rfl)) intervalIntegrable_const hb₂).trans_eq ?_) <;>
    rw [intervalIntegral.integral_const, smul_eq_mul]
  · exact mul_le_mul_of_nonneg_right (by linarith) hC₁
  · ring

/-- `{S₀(t)}_{t ≥ 0}` is strongly continuous on `AC₀` as `t → 0+`. -/
theorem transSemigroup_tendsto_of_isAC0 {ψ : NBVFun τ 𝕜} (hψ : IsAC0 ψ) :
    Tendsto (fun t : Set.Ici (0 : ℝ) ↦ transSemigroup τ 𝕜 t.1 t.2 ψ) (𝓝 ⟨0, le_rfl⟩) (𝓝 ψ) := by
  have hτ_pos := hτ.out; rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨g, δ₁, hδ₁, hdist_ψ, huc₁⟩ :=
    approx_isAC0_continuous hψ (ε := ε / 4) (η := ε / (8 * τ)) (by positivity) (by positivity)
  let hg_int : IntervalIntegrable g volume (-τ) 0 := g.continuous.intervalIntegrable (-τ) 0
  let ψg := volterraOfIntegrable hτ_pos.le hg_int
  let δ : ℝ := min δ₁ (min τ (ε / (8 * (‖g‖ + 1))))
  have hδ : 0 < δ := lt_min hδ₁ (lt_min hτ_pos (by positivity))
  filter_upwards [Metric.ball_mem_nhds (⟨0, le_rfl⟩ : Set.Ici (0 : ℝ)) hδ] with t ht_ball
  have ht0 : 0 ≤ t.1 := t.2
  have ht_lt : t.1 < δ := by
    simpa [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg ht0] using Metric.mem_ball.mp ht_ball
  have hcont_bd : ‖transSemigroup τ 𝕜 t.1 ht0 ψg - ψg‖ ≤ ε / 4 := by
    rw [show ψg = volterraOfIntegrable hτ_pos.le hg_int from rfl,
      transSemigroup_volterraOfIntegrable ht0 hg_int]
    have ht_bd : t.1 * (8 * (‖g‖ + 1)) < ε := (lt_div_iff₀ (by positivity)).mp
      (ht_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    refine (norm_volterra_sub_split_le (ε / (8 * τ)) ‖g‖ ht0 (ht_lt.trans_le ((min_le_right _
      _).trans (min_le_left _ _))).le (by positivity)
      (intervalIntegrable_transShift ht0 hg_int) hg_int ?_ fun s hs ↦ ?_).trans (by
      have hτe : τ * (ε / (8 * τ)) = ε / 8 := by field_simp [hτ_pos.ne']
      nlinarith [ht0, norm_nonneg g])
    · filter_upwards [ae_restrict_mem measurableSet_Icc,
        ae_mono Measure.restrict_le_self (ae_ne_point (-t.1))] with s hsm hs
      have hlt : t.1 + s < 0 := lt_of_le_of_ne (by linarith [hsm.2]) fun h ↦ hs (by linarith)
      have hd : dist (t.1 + s) s < δ₁ := by
        simpa [Real.dist_eq, abs_of_nonneg ht0] using ht_lt.trans_le (min_le_left _ _)
      simpa [transShift, hlt, dist_eq_norm] using (huc₁ (t.1 + s)
        ⟨by linarith [hsm.1, ht0], hlt.le⟩ s ⟨hsm.1, by linarith [hsm.2]⟩ hd).le
    · simp [transShift, show ¬ t.1 + s < 0 by linarith [hs.1], g.norm_coe_le_norm s]
  have h1 := (norm_transSemigroup_apply_le ht0 (ψ - ψg)).trans hdist_ψ
  have hsum := norm_add_le (transSemigroup τ 𝕜 t.1 ht0 (ψ - ψg))
    (transSemigroup τ 𝕜 t.1 ht0 ψg - ψg)
  rw [dist_eq_norm, show transSemigroup τ 𝕜 t.1 ht0 ψ - ψ = transSemigroup τ 𝕜 t.1 ht0
    (ψ - ψg) + (transSemigroup τ 𝕜 t.1 ht0 ψg - ψg) - (ψ - ψg) from by rw [map_sub]; abel]
  exact (norm_sub_le _ (ψ - ψg)).trans_lt (by linarith)

/-- Discontinuity of `S₀(t)` on `NBVFun`: for `t ∈ (0, τ]`, `‖S₀(t) q - q‖ ≥ 1`. -/
theorem norm_transSemigroup_heavisideQ_sub_ge {t : ℝ} (ht : t ∈ Set.Ioc 0 τ) :
    1 ≤ ‖transSemigroup τ 𝕜 t ht.1.le (heavisideQ τ 𝕜) - heavisideQ τ 𝕜‖ := by
  have hval : (transSemigroup τ 𝕜 t ht.1.le (heavisideQ τ 𝕜) - heavisideQ τ 𝕜) (-t) = 1 := by
    rw [NBVFun.sub_apply, transSemigroup_apply_mem ht.1.le _ ⟨by linarith [ht.2],
      by linarith [ht.1]⟩, ite_eq_left_iff.mpr (fun h ↦ absurd (by linarith : t + -t ≤ 0) h),
      add_neg_cancel, NBVFun.apply_zero, heavisideQ_apply,
      ite_eq_left_iff.mpr (fun h ↦ absurd (by linarith [ht.1] : -t < 0) h), zero_sub, neg_neg]
  exact (show (1 : ℝ) = ‖(1 : 𝕜)‖ by simp).trans_le (hval ▸ NBVFun.norm_apply_le_norm _ (-t))
end AC0Ops
end TransSemigroup

/-! ### Density `AC₀ = closure (D(C₀))` -/

section Density
variable {τ : ℝ} {𝕜 : Type*} [RCLike 𝕜] [hτ : Fact (0 < τ)]
/-- Range of `volterraLp` coincides with `{ ψ : NBVFun τ 𝕜 | IsAC0 ψ }`. -/
theorem isAC0_iff_mem_range_volterraLp (ψ : NBVFun τ 𝕜) :
    IsAC0 ψ ↔ ψ ∈ Set.range (volterraLp τ 𝕜) := by
  refine ⟨fun hψ ↦ ?_, fun ⟨f, h⟩ ↦ h ▸ isAC0_volterraLp f⟩
  have hmem := memLp_one_iff_integrable.mpr
    (integrableOn_Icc_of_interval hτ.out.le hψ.intervalIntegrable_deriv)
  refine ⟨hmem.toLp (deriv ψ), NBVFun.ext_Icc hτ.out.le fun θ hθ ↦ ?_⟩
  rw [volterraLp_apply, volterraFun_of_mem hθ, intervalIntegral.integral_of_le hθ.2,
    integral_congr_ae (ae_restrict_of_ae_restrict_of_subset ((Set.Ioc_subset_Ioc_left hθ.1).trans
      Set.Ioc_subset_Icc_self) hmem.coeFn_toLp), ← intervalIntegral.integral_of_le hθ.2]
  simpa only [volterraOfIntegrable_apply, volterraFun_of_mem hθ] using
    DFunLike.congr_fun (volterraOfIntegrable_deriv_eq hψ) θ
/-- `AC₀` is a closed subspace of `NBVFun τ 𝕜`. -/
theorem isClosed_isAC0 : IsClosed { ψ : NBVFun τ 𝕜 | IsAC0 ψ } :=
  (Set.ext isAC0_iff_mem_range_volterraLp : { ψ : NBVFun τ 𝕜 | IsAC0 ψ } = _) ▸
    (volterraLp τ 𝕜).isometry.isClosedEmbedding.isClosed_range

/-- Density of `D(C₀)` in `AC₀`: `closure (C0Domain τ 𝕜) = { ψ : NBVFun τ 𝕜 | IsAC0 ψ }`. -/
theorem closure_C0Domain_eq_AC0 : closure (C0Domain τ 𝕜) = { ψ : NBVFun τ 𝕜 | IsAC0 ψ } := by
  have hτ_pos := hτ.out
  refine subset_antisymm (closure_minimal (fun _ hψ ↦ isAC0_of_mem_C0Domain hψ) isClosed_isAC0) ?_
  intro ψ hψ; rw [Metric.mem_closure_iff]; intro ε hε
  obtain ⟨g, δ₁, hδ₁, h_vg, huc₁⟩ :=
    approx_isAC0_continuous hψ (ε := ε / 4) (η := ε / (4 * τ)) (by positivity) (by positivity)
  let hg_int : IntervalIntegrable g volume (-τ) 0 := g.continuous.intervalIntegrable (-τ) 0
  let Vg := volterraOfIntegrable hτ_pos.le hg_int
  let t : ℝ := min (δ₁ / 2) (min (τ / 2) (ε / (8 * (‖g‖ + 1))))
  have ht_pos : 0 < t := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have ht_δ₁ : t < δ₁ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have ht_τ : t < τ := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by linarith)
  let h_t : NBVFun τ 𝕜 := (t⁻¹ : ℝ) • (transSemigroup τ 𝕜 t ht_pos.le Vg - Vg)
  refine ⟨volterraNBV τ 𝕜 h_t, (mem_C0Domain_iff _).mpr ⟨h_t, rfl⟩, ?_⟩
  have h_ht : ‖Vg - volterraNBV τ 𝕜 h_t‖ ≤ ε / 2 := by
    rw [show volterraNBV τ 𝕜 h_t = volterraOfIntegrable hτ_pos.le h_t.intervalIntegrable from
      NBVFun.ext fun _ ↦ by simp]
    refine (norm_volterra_sub_split_le (ε / (4 * τ)) (2 * ‖g‖) ht_pos.le ht_τ.le (by positivity)
      hg_int h_t.intervalIntegrable ?_ ?_).trans (by
      have hB : t * (8 * (‖g‖ + 1)) ≤ ε := (le_div_iff₀ (by positivity)).mp
        ((min_le_right _ _).trans (min_le_right _ _))
      have hτe : τ * (ε / (4 * τ)) = ε / 4 := by field_simp [hτ_pos.ne']
      nlinarith [ht_pos, norm_nonneg g])
    · refine ae_restrict_of_forall_mem measurableSet_Icc fun s hs ↦ ?_
      have hsI : s ∈ Set.Icc (-τ) 0 := ⟨hs.1, hs.2.trans (neg_nonpos.mpr ht_pos.le)⟩
      have htsI : t + s ∈ Set.Icc (-τ) 0 := ⟨by linarith [hs.1, ht_pos.le], by linarith [hs.2]⟩
      have h_diff : g s - h_t s = t⁻¹ • ∫ u in s..(t + s), (g s - g u) := by
        rw [intervalIntegral.integral_sub intervalIntegrable_const
          (g.continuous.intervalIntegrable _ _), intervalIntegral.integral_const,
          add_sub_cancel_right, smul_sub, smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul]
        congr 1; simp only [h_t, NBVFun.real_smul_apply, NBVFun.sub_apply, Vg,
          volterraOfIntegrable_apply, transSemigroup_apply_mem ht_pos.le Vg hsI,
          ite_eq_left_iff.mpr (fun h ↦ absurd htsI.2 h), volterraFun_of_mem htsI,
          volterraFun_of_mem hsI, neg_sub_neg]
        rw [integral_split_add (g.continuous.intervalIntegrable s 0) (by linarith [ht_pos.le])
          htsI.2, add_sub_cancel_right]
      rw [h_diff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le),
        inv_mul_le_iff₀ ht_pos]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / (4 * τ))
        fun u hu ↦ ?_).trans_eq (by rw [add_sub_cancel_right, abs_of_pos ht_pos, mul_comm])
      rw [Set.uIoc_of_le (by linarith [ht_pos.le])] at hu
      simpa [dist_eq_norm] using (huc₁ s hsI u ⟨hs.1.trans hu.1.le, hu.2.trans htsI.2⟩
        (Real.dist_eq s u ▸ abs_lt.mpr ⟨by linarith [hu.2, ht_δ₁], by linarith [hu.1]⟩)).le
    · intro s hs; have hsI : s ∈ Set.Icc (-τ) 0 := ⟨by linarith [hs.1, ht_τ], hs.2⟩
      have hS : transSemigroup τ 𝕜 t ht_pos.le Vg s = 0 := by
        rw [transSemigroup_apply_mem ht_pos.le Vg hsI]
        split_ifs with hle <;> [simp [Vg, show t + s = 0 by linarith [hs.1]]; rfl]
      have hnorm_ht : ‖h_t s‖ ≤ ‖g‖ := by
        rw [show h_t s = t⁻¹ • ∫ u in s..0, g u by simp [h_t, hS, Vg, volterraFun_of_mem hsI],
          norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le), inv_mul_le_iff₀ ht_pos]
        exact (intervalIntegral.norm_integral_le_of_norm_le_const fun u _ ↦
          g.norm_coe_le_norm u).trans (by
          rw [zero_sub, abs_neg, abs_of_nonpos hs.2]; nlinarith [hs.1, norm_nonneg g])
      exact (norm_sub_le _ _).trans (by linarith [g.norm_coe_le_norm s])
  exact (dist_triangle ψ Vg _).trans_lt (by rw [dist_eq_norm, dist_eq_norm]; linarith)
end Density

/-! ### Integrated State `B(t)`, `v(t)`, and Abstract Cauchy Problem Bridge -/

section IntegratedState
/-- Cumulative birth rate `B(t) = ∫_0^t b(s) ds`. -/
def cumulBirth {𝕜 : Type*} [RCLike 𝕜] (b : ℝ → 𝕜) (t : ℝ) : 𝕜 := ∫ s in (0 : ℝ)..t, b s
/-- Definitional formula for `cumulBirth`. -/
theorem cumulBirth_def {𝕜 : Type*} [RCLike 𝕜] (b : ℝ → 𝕜) (t : ℝ) :
    cumulBirth b t = ∫ s in (0 : ℝ)..t, b s := by rfl
/-- At `t = 0`, `cumulBirth b 0 = 0`. -/
@[simp] theorem cumulBirth_zero {𝕜 : Type*} [RCLike 𝕜] (b : ℝ → 𝕜) :
    cumulBirth b 0 = 0 := by simp [cumulBirth_def]
/-- History slice `b_t(θ) = b(t + θ)`. -/
def histSlice {𝕜 : Type*} (b : ℝ → 𝕜) (t θ : ℝ) : 𝕜 := b (t + θ)
/-- Definitional formula for `histSlice`. -/
theorem histSlice_def {𝕜 : Type*} (b : ℝ → 𝕜) (t θ : ℝ) : histSlice b t θ = b (t + θ) := by rfl
/-- Evaluation of `histSlice`. -/
@[simp] theorem histSlice_apply {𝕜 : Type*} (b : ℝ → 𝕜) (t θ : ℝ) :
    histSlice b t θ = b (t + θ) := by rfl
/-- A locally integrable function is interval integrable on any compact interval. -/
theorem locallyIntegrable_intervalIntegrable {𝕜 : Type*} [NormedAddCommGroup 𝕜]
    {b : ℝ → 𝕜} (hb : LocallyIntegrable b volume) (a c : ℝ) : IntervalIntegrable b volume a c :=
  intervalIntegrable_iff.mpr
    ((hb.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)
/-- History slice of a locally integrable function is interval integrable on `[-τ, 0]`. -/
theorem intervalIntegrable_histSlice {τ : ℝ} {𝕜 : Type*} [NormedAddCommGroup 𝕜]
    {b : ℝ → 𝕜} (hb : LocallyIntegrable b volume) (t : ℝ) :
    IntervalIntegrable (histSlice b t) volume (-τ) 0 := by
  simpa only [add_sub_cancel_right, show (fun θ ↦ b (θ + t)) = histSlice b t from
    funext fun θ ↦ by simp [add_comm]] using
    (locallyIntegrable_intervalIntegrable hb (-τ + t) (0 + t)).comp_add_right t
private theorem integratedState_fun_eq {τ : ℝ} {𝕜 : Type*} [RCLike 𝕜] (hτ : 0 ≤ τ)
    {b : ℝ → 𝕜} (hb : LocallyIntegrable b volume) (t : ℝ) :
    (fun θ ↦ cumulBirth b (t + max (-τ) (min θ 0)) - cumulBirth b t) =
      volterraOfIntegrable hτ (intervalIntegrable_histSlice hb t) := funext fun θ ↦ by
  rw [cumulBirth_def, cumulBirth_def, volterraOfIntegrable_apply, volterraFun_def,
    intervalIntegral.integral_interval_sub_left (locallyIntegrable_intervalIntegrable hb 0 _)
      (locallyIntegrable_intervalIntegrable hb 0 t), intervalIntegral.integral_symm _ t,
    show histSlice b t = fun s ↦ b (s + t) from funext fun s ↦ by simp [add_comm],
    intervalIntegral.integral_comp_add_right b t, add_comm (max (-τ) (min θ 0)) t, zero_add]
/-- Integrated state `v(t) ∈ NBVFun τ 𝕜` defined by `v(t)(θ) = B(t + θ) - B(t)` on `[-τ, 0]`. -/
def integratedState (τ : ℝ) {𝕜 : Type*} [RCLike 𝕜] [hτ : Fact (0 < τ)] (b : ℝ → 𝕜)
    (hb : LocallyIntegrable b volume) (t : ℝ) : NBVFun τ 𝕜 where
  toFun θ := cumulBirth b (t + max (-τ) (min θ 0)) - cumulBirth b t
  bv_on' := (integratedState_fun_eq hτ.out.le hb t).symm ▸
    (volterraOfIntegrable hτ.out.le (intervalIntegrable_histSlice hb t)).bv_on'
  rightCont' θ hθ := (integratedState_fun_eq hτ.out.le hb t).symm ▸
    (volterraOfIntegrable hτ.out.le (intervalIntegrable_histSlice hb t)).rightCont' θ hθ
  map_zero' := by rw [min_self, max_eq_right (by linarith [hτ.out]), add_zero, sub_self]
  eq_of_le_neg' θ hθ := by rw [min_eq_left (hθ.trans (by linarith [hτ.out])),
    min_eq_left (by linarith [hτ.out]), max_eq_left hθ, max_self]
  eq_of_nonneg' θ hθ := by simp [min_eq_right hθ, hτ.out.le]
section IntegratedStateProps
variable {τ : ℝ} {𝕜 : Type*} [RCLike 𝕜] [hτ : Fact (0 < τ)]
/-- Pointwise evaluation of `integratedState`. -/
@[simp] theorem integratedState_apply (b : ℝ → 𝕜) (hb : LocallyIntegrable b volume) (t θ : ℝ) :
    integratedState τ b hb t θ = cumulBirth b (t + max (-τ) (min θ 0)) - cumulBirth b t := by rfl
/-- On `θ ∈ [-τ, 0]`, `v(t)(θ) = B(t + θ) - B(t)`. -/
theorem integratedState_apply_mem (b : ℝ → 𝕜) (hb : LocallyIntegrable b volume) (t : ℝ) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (-τ) 0) :
    integratedState τ b hb t θ = cumulBirth b (t + θ) - cumulBirth b t := by
  rw [integratedState_apply, min_eq_left hθ.2, max_eq_right hθ.1]
/-- Volterra representation `v(t) = V b_t`. -/
theorem integratedState_eq_volterra (b : ℝ → 𝕜) (hb : LocallyIntegrable b volume) (t : ℝ) :
    integratedState τ b hb t =
      volterraOfIntegrable hτ.out.le (intervalIntegrable_histSlice hb t) :=
  NBVFun.ext (congrFun (integratedState_fun_eq hτ.out.le hb t))
/-- Every integrated state belongs to `AC₀`. -/
theorem isAC0_integratedState (b : ℝ → 𝕜) (hb : LocallyIntegrable b volume) (t : ℝ) :
    IsAC0 (integratedState τ b hb t) := by
  rw [integratedState_eq_volterra]; exact isAC0_volterraOfIntegrable hτ.out.le _
/-- Pointwise time derivative `d/dt v(t)(θ) = b_t(θ) - b_t(0)` for continuous `b`. -/
theorem hasDerivAt_integratedState_pointwise {b : ℝ → 𝕜} (hb : Continuous b) (t : ℝ) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (-τ) 0) :
    HasDerivAt (fun s ↦ integratedState τ b hb.locallyIntegrable s θ)
      (histSlice b t θ - histSlice b t 0) t := by
  rw [show (fun s ↦ integratedState τ b hb.locallyIntegrable s θ) = fun s ↦ cumulBirth b (s + θ) -
    cumulBirth b s from funext fun s ↦ integratedState_apply_mem b hb.locallyIntegrable s hθ]
  have hder : ∀ x : ℝ, HasDerivAt (cumulBirth b) (b x) x := fun x ↦
    intervalIntegral.integral_hasDerivAt_right (hb.intervalIntegrable 0 x)
      (hb.stronglyMeasurableAtFilter _ _) hb.continuousAt
  have h1 : HasDerivAt (fun s ↦ cumulBirth b (s + θ)) (b (t + θ)) t := by
    simpa [Function.comp_def] using (hder (t + θ)).scomp t ((hasDerivAt_id t).add_const θ)
  convert h1.sub (hder t) using 1; simp [histSlice_apply]
/-- Integrated state for a constant function `b(t) = c`: `v(t)(θ) = θ * c` on `[-τ, 0]`. -/
theorem integratedState_const (c : 𝕜) (t : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Icc (-τ) 0) :
    integratedState τ (fun _ ↦ c) continuous_const.locallyIntegrable t θ = (θ : 𝕜) * c := by
  rw [integratedState_apply_mem _ _ t hθ, cumulBirth_def, cumulBirth_def,
    intervalIntegral.integral_const, intervalIntegral.integral_const, sub_zero, sub_zero,
    RCLike.real_smul_eq_coe_mul, RCLike.real_smul_eq_coe_mul]; push_cast; ring
/-- Initial condition `v(0) = V φ` when `b` agrees with `φ` on `[-τ, 0]`. -/
theorem integratedState_zero_eq_volterra {b φ : ℝ → 𝕜} (hb : LocallyIntegrable b volume)
    (hφ : IntervalIntegrable φ volume (-τ) 0) (heq : Set.EqOn b φ (Set.Icc (-τ) 0)) :
    integratedState τ b hb 0 = volterraOfIntegrable hτ.out.le hφ :=
  NBVFun.ext_Icc hτ.out.le fun θ hθ ↦ by
    rw [integratedState_eq_volterra, volterraOfIntegrable_apply, volterraOfIntegrable_apply,
      volterraFun_of_mem hθ, volterraFun_of_mem hθ]
    congr 1; exact intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun s hs ↦ by
      simpa only [histSlice_apply, zero_add] using heq (Set.uIcc_subset_Icc hθ
        (Set.right_mem_Icc.mpr (by linarith [hτ.out])) (Set.uIoc_subset_uIcc hs)))
/-- Abstract Cauchy problem bridge: if `b` is continuous, `b t = F (histSlice b t)`, and
`φ ∈ C0Set (v(t))`, then `(φ + F(b_t) • q)(θ) = b_t(θ) - b_t(0)` on `(-τ, 0)` and at `θ = 0`. -/
theorem eq_add_heavisideQ_of_mem_C0Set {b : ℝ → 𝕜} (hb : Continuous b) {F : (ℝ → 𝕜) → 𝕜} (t : ℝ)
    (hRE : b t = F (histSlice b t))
    {φ : NBVFun τ 𝕜} (hφ : φ ∈ C0Set (integratedState τ b hb.locallyIntegrable t)) :
    (∀ θ ∈ Set.Ioo (-τ) 0,
      (φ + F (histSlice b t) • heavisideQ τ 𝕜) θ = histSlice b t θ - histSlice b t 0) ∧
    (φ + F (histSlice b t) • heavisideQ τ 𝕜) 0 = histSlice b t 0 - histSlice b t 0 := by
  have hb_int := intervalIntegrable_histSlice (τ := τ) hb.locallyIntegrable t
  have hv : volterraOfIntegrable hτ.out.le φ.intervalIntegrable =
      volterraOfIntegrable hτ.out.le hb_int := by
    rw [← integratedState_eq_volterra]
    exact (show volterraOfIntegrable hτ.out.le φ.intervalIntegrable = volterraNBV τ 𝕜 φ from
      NBVFun.ext fun _ ↦ by simp).trans (by simpa [mem_C0Set_iff] using hφ)
  have hae : ∀ᵐ s ∂volume.restrict (Set.Icc (-τ) 0), φ s = histSlice b t s := by
    filter_upwards [ae_deriv_volterraOfIntegrable φ.intervalIntegrable,
      ae_deriv_volterraOfIntegrable hb_int] with s h1 h2; rw [← h1, ← h2, hv]
  have hagree : ∀ θ ∈ Set.Ioo (-τ) 0, φ θ = histSlice b t θ := fun θ hθ ↦ by
    by_contra hne
    obtain ⟨η, hη, hball⟩ := Metric.mem_nhdsWithin_iff.mp
      (((φ.rightContinuousOn hθ).sub (hb.comp (continuous_const.add
        continuous_id)).continuousWithinAt).eventually_ne (sub_ne_zero.mpr hne))
    have h0 := measure_mono_null (fun s (hs : s ∈ Set.Ioo θ (min (θ + η) 0)) ↦
      sub_ne_zero.mp (hball ⟨Metric.mem_ball.mpr (Real.dist_eq s θ ▸ abs_lt.mpr
        ⟨by linarith [hs.1], by linarith [hs.2.trans_le (min_le_left _ _)]⟩), hs.1.le⟩))
      (ae_iff.mp hae)
    rw [Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.mpr
      (show Set.Ioo θ (min (θ + η) 0) ⊆ Set.Icc (-τ) 0 from fun _ hs ↦
        ⟨hθ.1.le.trans hs.1.le, hs.2.le.trans (min_le_right _ _)⟩), Real.volume_Ioo] at h0
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr (lt_min (by linarith) hθ.2))).ne' h0
  refine ⟨fun θ hθ ↦ ?_, by simp [histSlice_apply]⟩
  simp only [NBVFun.add_apply, NBVFun.smul_apply, heavisideQ_apply,
    ite_eq_left_iff.mpr (fun h ↦ absurd hθ.2 h), hagree θ hθ, ← hRE, histSlice_apply, add_zero,
    mul_neg, mul_one, sub_eq_add_neg]
end IntegratedStateProps
end IntegratedState

/-! ### Illustrative Models -/

section Models
/-- Right-hand side of the SIRS renewal equation. -/
def sirsRHS (γ : ℝ) (k : ℝ → ℝ) (φ : ℝ → ℝ) : ℝ :=
  γ * (1 - ∫ s in (0 : ℝ)..1, φ (-s)) * ∫ s in (0 : ℝ)..1, k s * φ (-s)
/-- Definitional formula for `sirsRHS`. -/
theorem sirsRHS_def (γ : ℝ) (k : ℝ → ℝ) (φ : ℝ → ℝ) : sirsRHS γ k φ =
    γ * (1 - ∫ s in (0 : ℝ)..1, φ (-s)) * ∫ s in (0 : ℝ)..1, k s * φ (-s) := by rfl
/-- Trivial equilibrium `b̄ = 0` of `sirsRHS`. -/
theorem sirsRHS_zero (γ : ℝ) (k : ℝ → ℝ) : sirsRHS γ k 0 = 0 := by simp [sirsRHS_def]
/-- Truncated Gamma-type kernel on `[0, 1]`. -/
def gammaKernel (α m θ s : ℝ) : ℝ :=
  if s ∈ Set.Icc (0 : ℝ) 1 then α * s ^ (m - 1) * Real.exp (-s / θ) else 0
/-- Definitional formula for `gammaKernel`. -/
theorem gammaKernel_def (α m θ s : ℝ) : gammaKernel α m θ s =
    if s ∈ Set.Icc (0 : ℝ) 1 then α * s ^ (m - 1) * Real.exp (-s / θ) else 0 := by rfl
/-- Nonnegativity of `gammaKernel` for `0 ≤ α`. -/
theorem gammaKernel_nonneg {α : ℝ} (hα : 0 ≤ α) (m θ s : ℝ) : 0 ≤ gammaKernel α m θ s := by
  rw [gammaKernel_def]; split_ifs with hs
  · exact mul_nonneg (mul_nonneg hα (Real.rpow_nonneg hs.1 _)) (Real.exp_pos _).le
  · exact le_rfl
/-- Support of `gammaKernel` is contained in `[0, 1]`. -/
theorem gammaKernel_support_subset (α m θ : ℝ) :
    Function.support (gammaKernel α m θ) ⊆ Set.Icc 0 1 := fun _ hs ↦ by
  by_contra hnot; exact hs (by simp [gammaKernel_def, hnot])
/-- Measurability of `gammaKernel`. -/
theorem measurable_gammaKernel (α m θ : ℝ) : Measurable (gammaKernel α m θ) :=
  Measurable.ite measurableSet_Icc ((measurable_const.mul (measurable_id.pow_const (m - 1))).mul
    (measurable_id.neg.div_const θ).exp) measurable_const
/-- Unnormalized integral `∫_0^1 s^(m - 1) exp(-s / θ) ds`. -/
def gammaKernelNorm (m θ : ℝ) : ℝ := ∫ s in (0 : ℝ)..1, s ^ (m - 1) * Real.exp (-s / θ)
/-- Positivity of `gammaKernelNorm m θ` for `0 < m`. -/
theorem gammaKernelNorm_pos {m : ℝ} (hm : 0 < m) (θ : ℝ) : 0 < gammaKernelNorm m θ := by
  rw [gammaKernelNorm, intervalIntegral.integral_of_le zero_le_one,
    setIntegral_pos_iff_support_of_nonneg_ae (ae_restrict_of_forall_mem measurableSet_Ioc
      fun s hs ↦ mul_nonneg (Real.rpow_nonneg hs.1.le _) (Real.exp_pos _).le)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp <|
        (intervalIntegral.intervalIntegrable_rpow' (by linarith)).mul_continuousOn
        (Real.continuous_exp.comp (continuous_neg.div_const θ)).continuousOn),
    Set.inter_eq_right.mpr fun s (hs : s ∈ Set.Ioc 0 1) ↦ mul_ne_zero
      (Real.rpow_pos_of_pos hs.1 _).ne' (Real.exp_pos _).ne', Real.volume_Ioc]; simp
/-- Normalized truncated Gamma kernel integrates to `1` on `[0, 1]`. -/
theorem integral_gammaKernel_eq_one {m : ℝ} (hm : 0 < m) (θ : ℝ) :
    ∫ s in (0 : ℝ)..1, gammaKernel (gammaKernelNorm m θ)⁻¹ m θ s = 1 := by
  conv_rhs => rw [← inv_mul_cancel₀ (gammaKernelNorm_pos hm θ).ne']
  rw [gammaKernelNorm, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
    rw [gammaKernel_def, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hs.1.le, hs.2⟩ h), mul_assoc]
/-- Evaluation of `sirsRHS` on a constant history `fun _ ↦ c`. -/
theorem sirsRHS_const (γ : ℝ) {k : ℝ → ℝ} (hk_norm : ∫ s in (0 : ℝ)..1, k s = 1) (c : ℝ) :
    sirsRHS γ k (fun _ ↦ c) = γ * (1 - c) * c := by
  rw [sirsRHS_def, intervalIntegral.integral_const, sub_zero, one_smul,
    intervalIntegral.integral_mul_const c k, hk_norm, one_mul]
/-- Constant equilibria of the SIRS equation for `γ ≠ 0`: `c = 0` or `c = 1 - 1 / γ`. -/
theorem sirsRHS_const_eq_iff {γ : ℝ} (hγ : γ ≠ 0) {k : ℝ → ℝ}
    (hk_norm : ∫ s in (0 : ℝ)..1, k s = 1) (c : ℝ) :
    c = sirsRHS γ k (fun _ ↦ c) ↔ c = 0 ∨ c = 1 - 1 / γ := by
  rw [sirsRHS_const γ hk_norm c]
  refine ⟨fun hc ↦ if hc0 : c = 0 then Or.inl hc0 else Or.inr <| by
    have h1 : 1 = γ * (1 - c) := mul_right_cancel₀ hc0 (by linarith)
    field_simp [hγ] at h1 ⊢; linarith, ?_⟩
  rintro (rfl | rfl) <;> [ring; (field_simp [hγ]; ring)]
/-- Nontrivial positive equilibrium `b̄ = 1 - 1 / γ` of the SIRS model for `γ > 1`. -/
theorem sirsRHS_eq_self_of_one_lt {γ : ℝ} (hγ : 1 < γ) {k : ℝ → ℝ}
    (hk_norm : ∫ s in (0 : ℝ)..1, k s = 1) :
    0 < 1 - 1 / γ ∧ sirsRHS γ k (fun _ ↦ 1 - 1 / γ) = 1 - 1 / γ :=
  ⟨sub_pos.mpr ((div_lt_one (by linarith)).mpr hγ),
   ((sirsRHS_const_eq_iff (by linarith) hk_norm _).mpr (Or.inr rfl)).symm⟩

/-- Survival kernel `F(s) = exp(-μ s)` for Nicholson's blowflies equation. -/
def blowfliesKernel (μ s : ℝ) : ℝ := Real.exp (-μ * s)
/-- Definitional formula for `blowfliesKernel`. -/
theorem blowfliesKernel_def (μ s : ℝ) : blowfliesKernel μ s = Real.exp (-μ * s) := by rfl
/-- Right-hand side of Nicholson's blowflies renewal equation. -/
def blowfliesRHS (β₀ c μ : ℝ) (φ : ℝ → ℝ) : ℝ :=
  β₀ * (∫ s in Set.Ioi (1 : ℝ), φ (-s) * blowfliesKernel μ s) *
    Real.exp (-c * ∫ s in Set.Ioi (1 : ℝ), φ (-s) * blowfliesKernel μ s)
/-- Definitional formula for `blowfliesRHS`. -/
theorem blowfliesRHS_def (β₀ c μ : ℝ) (φ : ℝ → ℝ) : blowfliesRHS β₀ c μ φ =
    β₀ * (∫ s in Set.Ioi (1 : ℝ), φ (-s) * blowfliesKernel μ s) *
      Real.exp (-c * ∫ s in Set.Ioi (1 : ℝ), φ (-s) * blowfliesKernel μ s) := by rfl

private theorem integral_blowflies_changeVar (μ s a b : ℝ) (f : ℝ → ℝ) :
    Real.exp (μ * s) * ∫ η in a..b, f (s - η) * blowfliesKernel μ η =
      ∫ σ in (s - b)..(s - a), Real.exp (μ * σ) * f σ := by
  rw [← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_comp_sub_left (fun σ ↦ Real.exp (μ * σ) * f σ) s]
  exact intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun η _ ↦ by
    rw [blowfliesKernel_def, mul_comm (f (s - η)), ← mul_assoc, ← Real.exp_add]; congr 2; ring)
private theorem integral_exp_shift_blowflies (μ a t : ℝ) (f : ℝ → ℝ) :
    Real.exp (-μ) * ∫ s in a..t, Real.exp (μ * s) * f (s - 1) =
      Real.exp (μ * t) * ∫ η in (1 : ℝ)..(t - a + 1), f (t - η) * blowfliesKernel μ η := by
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun σ ↦ Real.exp (μ * σ) * f (σ - 1)) (t + 1) (a := 1) (b := t - a + 1)
  rw [show t + 1 - (t - a + 1) = a by ring, show t + 1 - 1 = t by ring] at hsub
  rw [← hsub, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun η _ ↦ by
    rw [blowfliesKernel_def, show t + 1 - η - 1 = t - η by ring, ← mul_assoc, ← Real.exp_add,
      mul_comm (f (t - η)) (Real.exp (-μ * η)), ← mul_assoc, ← Real.exp_add]; congr 2; ring)

/-- Forward DDE-to-RE equivalence for Nicholson's blowflies: if `A` solves the DDE with
`e^{μ s} A(s) → 0` as `s → -∞` and `b(t) := (β₀ / c) A(t) e^{-A(t)}` is weighted-integrable
on `(1, ∞)`, then `A(t) = c ∫_1^∞ b(t - η) e^{-μ η} dη` and `b(t) = blowfliesRHS β₀ c μ b_t`. -/
theorem blowfliesEquiv_prop {β₀ c μ : ℝ} (hc : 0 < c) {A : ℝ → ℝ}
    (hA_deriv : ∀ t : ℝ,
      HasDerivAt A (-μ * A t + β₀ * Real.exp (-μ) * A (t - 1) * Real.exp (-A (t - 1))) t)
    (hA_lim : Tendsto (fun s ↦ Real.exp (μ * s) * A s) atBot (𝓝 0)) (t : ℝ)
    (hb_int : IntegrableOn (fun η ↦
      ((β₀ / c) * A (t - η) * Real.exp (-A (t - η))) * blowfliesKernel μ η) (Set.Ioi 1)) :
    let b : ℝ → ℝ := fun s ↦ (β₀ / c) * A s * Real.exp (-A s)
    A t = c * ∫ η in Set.Ioi (1 : ℝ), b (t - η) * blowfliesKernel μ η ∧
      b t = blowfliesRHS β₀ c μ (histSlice b t) := by
  intro b
  have hA_cont := continuous_iff_continuousAt.mpr fun s ↦ (hA_deriv s).continuousAt
  have hg_deriv : ∀ s : ℝ, HasDerivAt (fun x ↦ Real.exp (μ * x) * A x)
      (c * (Real.exp (-μ) * (Real.exp (μ * s) * b (s - 1)))) s := fun s ↦ by
    convert (((hasDerivAt_id' s).const_mul μ).exp).mul (hA_deriv s) using 1
    simp only [b]; field_simp [hc.ne']; ring
  have hstep : ∀ a : ℝ, Real.exp (μ * t) * A t - Real.exp (μ * a) * A a = c * Real.exp (μ * t) *
      ∫ η in (1 : ℝ)..(t - a + 1), b (t - η) * blowfliesKernel μ η := fun a ↦ by
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hg_deriv s)
      (Continuous.intervalIntegrable (by fun_prop) a t), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_exp_shift_blowflies, ← mul_assoc]
  have hAt : A t = c * ∫ η in Set.Ioi (1 : ℝ), b (t - η) * blowfliesKernel μ η :=
    mul_left_cancel₀ (Real.exp_pos (μ * t)).ne' (by
      linarith [tendsto_nhds_unique ((by simpa using tendsto_const_nhds.sub hA_lim : Tendsto
        (fun a ↦ Real.exp (μ * t) * A t - Real.exp (μ * a) * A a) atBot _).congr hstep)
        (Tendsto.const_mul _ (intervalIntegral_tendsto_integral_Ioi 1 hb_int (tendsto_atTop.mpr
          fun M ↦ eventually_atBot.mpr ⟨t + 1 - M, fun _ ha ↦ by linarith⟩)))])
  refine ⟨hAt, ?_⟩
  rw [blowfliesRHS_def, show ∫ s in Set.Ioi (1 : ℝ), histSlice b t (-s) * blowfliesKernel μ s =
    A t / c from by simp only [histSlice_apply, ← sub_eq_add_neg, hAt, mul_div_cancel_left₀ _
      hc.ne']]
  simp only [b]; field_simp [hc.ne']

/-- Converse RE-to-DDE equivalence for Nicholson's blowflies: if `b` is continuous,
weighted-integrable, and solves `b(t) = blowfliesRHS β₀ c μ (histSlice b t)` for all `t`, then
`A(t) := c ∫_1^∞ b(t - η) e^{-μ η} dη` satisfies `b(t) = (β₀ / c) A(t) e^{-A(t)}` and
Nicholson's blowflies DDE `A'(t) = -μ A(t) + β₀ e^{-μ} A(t-1) e^{-A(t-1)}`. -/
theorem blowfliesEquiv_converse {β₀ c μ : ℝ} (hc : 0 < c) {b : ℝ → ℝ} (hb_cont : Continuous b)
    (hb_int : ∀ t : ℝ, IntegrableOn (fun η ↦ b (t - η) * blowfliesKernel μ η) (Set.Ioi 1))
    (hb_sol : ∀ t : ℝ, b t = blowfliesRHS β₀ c μ (histSlice b t)) :
    let A : ℝ → ℝ := fun t ↦ c * ∫ η in Set.Ioi (1 : ℝ), b (t - η) * blowfliesKernel μ η
    (∀ t : ℝ, b t = (β₀ / c) * A t * Real.exp (-A t)) ∧
      (∀ t : ℝ, HasDerivAt A
        (-μ * A t + β₀ * Real.exp (-μ) * A (t - 1) * Real.exp (-A (t - 1))) t) := by
  intro A
  have hbA : ∀ t : ℝ, b t = (β₀ / c) * A t * Real.exp (-A t) := fun t ↦ by
    rw [hb_sol t, blowfliesRHS_def, show ∫ s in Set.Ioi (1 : ℝ), histSlice b t (-s) *
      blowfliesKernel μ s = A t / c by simp only [A, histSlice_apply, ← sub_eq_add_neg,
      mul_div_cancel_left₀ _ hc.ne']]; field_simp [hc.ne']
  refine ⟨hbA, fun t ↦ ?_⟩
  let I : ℝ → ℝ := fun s ↦ ∫ η in Set.Ioi (1 : ℝ), b (s - η) * blowfliesKernel μ η
  have hcont : Continuous (fun σ ↦ Real.exp (μ * σ) * b σ) := by fun_prop
  have h_id : ∀ s : ℝ, Real.exp (μ * s) * I s =
      I 0 + ∫ σ in (-1 : ℝ)..(s - 1), Real.exp (μ * σ) * b σ := fun s ↦ by
    have hR : ∀ R : ℝ, Real.exp (μ * s) * (∫ η in (1 : ℝ)..(R + s), b (s - η) *
        blowfliesKernel μ η) - (∫ η in (1 : ℝ)..R, b (0 - η) * blowfliesKernel μ η) =
        ∫ σ in (-1 : ℝ)..(s - 1), Real.exp (μ * σ) * b σ := fun R ↦ by
      have h2 := integral_blowflies_changeVar μ 0 1 R b
      rw [mul_zero, Real.exp_zero, one_mul, zero_sub, zero_sub] at h2
      rw [integral_blowflies_changeVar, show s - (R + s) = -R by ring, h2]
      exact intervalIntegral.integral_interval_sub_left
        (hcont.intervalIntegrable (-R) (s - 1)) (hcont.intervalIntegrable (-R) (-1))
    linarith [tendsto_nhds_unique (((Tendsto.const_mul _ (intervalIntegral_tendsto_integral_Ioi 1
      (hb_int s) (tendsto_id.atTop_add tendsto_const_nhds))).sub
      (intervalIntegral_tendsto_integral_Ioi 1 (hb_int 0) tendsto_id)).congr hR)
      tendsto_const_nhds]
  have hd_prod : HasDerivAt (fun s ↦ Real.exp (μ * s) * I s)
      (Real.exp (μ * (t - 1)) * b (t - 1)) t := by
    rw [show (fun s ↦ Real.exp (μ * s) * I s) = fun s ↦ I 0 + ∫ σ in (-1 : ℝ)..(s - 1),
      Real.exp (μ * σ) * b σ from funext h_id]
    convert ((intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable (-1) (t - 1))
      (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt).comp t
      ((hasDerivAt_id t).sub_const 1)).const_add (I 0) using 1 <;> simp
  have hdA : HasDerivAt A (-μ * (c * I t) + c * Real.exp (-μ) * b (t - 1)) t := by
    rw [show A = fun s ↦ (c * Real.exp (-μ * s)) * (Real.exp (μ * s) * I s) from funext fun s ↦
      by rw [mul_assoc, ← mul_assoc (Real.exp (-μ * s)), ← Real.exp_add]; simp [I, A]]
    convert (((((hasDerivAt_id' t).const_mul (-μ)).exp).const_mul c).mul hd_prod) using 1
    have h1 : Real.exp (-μ * t) * Real.exp (μ * t) = 1 := by rw [← Real.exp_add]; simp
    have h2 : Real.exp (-μ * t) * Real.exp (μ * (t - 1)) = Real.exp (-μ) := by
      rw [← Real.exp_add]; congr 1; ring
    linear_combination (I t * -μ * c) * h1.symm + (c * b (t - 1)) * h2.symm
  convert hdA using 1; rw [hbA (t - 1), show A t = c * I t from rfl]; field_simp [hc.ne']

/-- Nontrivial equilibrium `Ā = log(β₀ / μ) - μ` of Nicholson's blowflies DDE. -/
def blowfliesEquilA (β₀ μ : ℝ) : ℝ := Real.log (β₀ / μ) - μ
/-- Nontrivial equilibrium `b̄ = (log(β₀ / μ) - μ) * μ * exp μ` of the `c = 1` RE. -/
def blowfliesEquilB (β₀ μ : ℝ) : ℝ := (Real.log (β₀ / μ) - μ) * μ * Real.exp μ
/-- Positivity of `blowfliesEquilA` and `blowfliesEquilB` when `0 < μ` and `μ exp μ < β₀`. -/
theorem blowfliesEquil_pos {β₀ μ : ℝ} (hμ : 0 < μ) (hβ : μ * Real.exp μ < β₀) :
    0 < blowfliesEquilA β₀ μ ∧ 0 < blowfliesEquilB β₀ μ := by
  have hA : 0 < blowfliesEquilA β₀ μ := sub_pos.mpr <| by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos μ)
      ((lt_div_iff₀ hμ).mpr (by linarith))
  exact ⟨hA, mul_pos (mul_pos hA hμ) (Real.exp_pos μ)⟩
private theorem exp_neg_blowfliesEquilA {β₀ μ : ℝ} (hμ : 0 < μ) (hβ : μ * Real.exp μ < β₀) :
    Real.exp (-blowfliesEquilA β₀ μ) = μ * Real.exp μ / β₀ := by
  rw [blowfliesEquilA, neg_sub, Real.exp_sub, Real.exp_log (div_pos (lt_trans
    (mul_pos hμ (Real.exp_pos μ)) hβ) hμ)]; field_simp [hμ.ne']
/-- `Ā = blowfliesEquilA β₀ μ` annihilates the DDE equilibrium equation. -/
theorem blowfliesEquilA_dde_eq_zero {β₀ μ : ℝ} (hμ : 0 < μ) (hβ : μ * Real.exp μ < β₀) :
    -μ * blowfliesEquilA β₀ μ +
      β₀ * Real.exp (-μ) * blowfliesEquilA β₀ μ * Real.exp (-blowfliesEquilA β₀ μ) = 0 := by
  rw [exp_neg_blowfliesEquilA hμ hβ]; field_simp [(lt_trans (mul_pos hμ (Real.exp_pos μ)) hβ).ne']
  rw [show Real.exp (-μ) * Real.exp μ = 1 by rw [← Real.exp_add]; simp]; ring
/-- `b̄ = blowfliesEquilB β₀ μ` is an equilibrium of `blowfliesRHS β₀ 1 μ`. -/
theorem blowfliesEquilB_eq_self {β₀ μ : ℝ} (hμ : 0 < μ) (hβ : μ * Real.exp μ < β₀) :
    blowfliesRHS β₀ 1 μ (fun _ ↦ blowfliesEquilB β₀ μ) = blowfliesEquilB β₀ μ := by
  have hI : ∫ s in Set.Ioi (1 : ℝ), blowfliesEquilB β₀ μ * blowfliesKernel μ s =
      blowfliesEquilA β₀ μ := by
    simp_rw [blowfliesKernel_def, integral_const_mul]
    have hI0 : ∫ s in Set.Ioi (1 : ℝ), Real.exp (-μ * s) = Real.exp (-μ) / μ := by
      simpa [mul_one, div_eq_mul_inv, mul_comm] using
        integral_exp_mul_Ioi (a := -μ) (neg_lt_zero.mpr hμ) 1
    rw [hI0, blowfliesEquilB, blowfliesEquilA, mul_div_assoc', mul_assoc, mul_assoc,
      ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one, mul_div_cancel_right₀ _ hμ.ne']
  rw [blowfliesRHS_def, hI, neg_one_mul, exp_neg_blowfliesEquilA hμ hβ, blowfliesEquilB,
    blowfliesEquilA]; field_simp [(lt_trans (mul_pos hμ (Real.exp_pos μ)) hβ).ne']
/-- Right-hand side of the cannibalism renewal equation. -/
def cannibalismRHS (γ τ : ℝ) (φ : ℝ → ℝ) : ℝ :=
  (γ / 2) * ∫ s in (1 : ℝ)..τ, φ (-s) * Real.exp (-φ (-s))
/-- Definitional formula for `cannibalismRHS`. -/
theorem cannibalismRHS_def (γ τ : ℝ) (φ : ℝ → ℝ) :
    cannibalismRHS γ τ φ = (γ / 2) * ∫ s in (1 : ℝ)..τ, φ (-s) * Real.exp (-φ (-s)) := by rfl
/-- Trivial equilibrium `b̄ = 0` of the cannibalism equation. -/
theorem cannibalismRHS_zero (γ τ : ℝ) : cannibalismRHS γ τ 0 = 0 := by simp [cannibalismRHS_def]
/-- Evaluation of `cannibalismRHS` on a constant history `fun _ ↦ c`. -/
theorem cannibalismRHS_const (γ τ c : ℝ) :
    cannibalismRHS γ τ (fun _ ↦ c) = (γ / 2) * (τ - 1) * c * Real.exp (-c) := by
  rw [cannibalismRHS_def, intervalIntegral.integral_const, smul_eq_mul]; ring
/-- Nontrivial positive equilibrium `b̄ = log (γ (τ - 1) / 2)` of the cannibalism equation. -/
def cannibalismEquil (γ τ : ℝ) : ℝ := Real.log (γ * (τ - 1) / 2)
/-- Positivity of `cannibalismEquil` when `2 < γ * (τ - 1)`. -/
theorem cannibalismEquil_pos {γ τ : ℝ} (hγτ : 2 < γ * (τ - 1)) : 0 < cannibalismEquil γ τ :=
  Real.log_pos (by linarith)
private theorem cannibalismEquil_eq_self_aux {γ τ : ℝ} (hpos : 0 < γ * (τ - 1) / 2) :
    cannibalismRHS γ τ (fun _ ↦ cannibalismEquil γ τ) = cannibalismEquil γ τ := by
  have hne : γ * (τ - 1) ≠ 0 := fun h0 ↦ hpos.ne' (by simp [h0])
  rw [cannibalismRHS_const, cannibalismEquil, Real.exp_neg, Real.exp_log hpos, inv_div]
  field_simp [hne]; rw [mul_div_cancel_left₀ _ hne]
/-- `b̄ = cannibalismEquil γ τ` solves the cannibalism equilibrium equation. -/
theorem cannibalismEquil_eq_self {γ τ : ℝ} (hγτ : 2 < γ * (τ - 1)) :
    cannibalismRHS γ τ (fun _ ↦ cannibalismEquil γ τ) = cannibalismEquil γ τ :=
  cannibalismEquil_eq_self_aux (by linarith)
/-- Classification of constant equilibria of the cannibalism equation for `0 < γ` and `1 < τ`. -/
theorem cannibalismRHS_const_eq_iff {γ τ : ℝ} (hγ : 0 < γ) (hτ : 1 < τ) (c : ℝ) :
    c = cannibalismRHS γ τ (fun _ ↦ c) ↔ c = 0 ∨ c = cannibalismEquil γ τ := by
  have hpos : 0 < γ * (τ - 1) / 2 := div_pos (mul_pos hγ (sub_pos.mpr hτ)) zero_lt_two
  rw [cannibalismRHS_const]; refine ⟨fun hc ↦ if hc0 : c = 0 then Or.inl hc0 else Or.inr <| by
    have h1 : (γ / 2) * (τ - 1) * Real.exp (-c) = 1 := mul_left_cancel₀ hc0 (by linarith)
    rw [Real.exp_neg] at h1; rw [cannibalismEquil, show γ * (τ - 1) / 2 = Real.exp c by
      field_simp [(Real.exp_pos c).ne'] at h1 ⊢; linarith, Real.log_exp], ?_⟩
  rintro (rfl | rfl) <;>
    [simp; (rw [← cannibalismRHS_const]; exact (cannibalismEquil_eq_self_aux hpos).symm)]
end Models
end Papers.arxiv_2012_05364
