module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziliang Lyu, Xiangru Xu, Yiguang Hong,
   "Small-Gain Theorem for Safety Verification of Interconnected Systems", arXiv:2011.09173
   (v1), https://arxiv.org/abs/2011.09173v1, DOI:
   https://doi.org/10.1016/j.automatica.2022.110178. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

import PaperLib.Analysis.ODE.SmallGainComparison
public import Papers.arxiv_2011_09173.ISSfBarrier

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Interconnected Systems, Separation Lemmas, and the ISSf Small-Gain Theorem

Formalization of Section IV and the Appendix of *Small-Gain Theorem for Safety Verification of
Interconnected Systems* (`arXiv:2011.09173v1`):

1. **Interconnected systems and subsystem ISSf-barrier conditions**:
   `interconnectedField`, `isControlledODESolOn_interconnectedField_iff`, and
   `IsInterconnectedISSfSubsystems` (using the repaired unsafety gains `max 0 (-hⱼ xⱼ)`).
2. **Separation lemmas (Lemmas 3–4)**:
   `lemma3_rho_construct`, `lemma4_smallGain_sep`, and `lemma4_odd_smallGain_sep`.
3. **Small-gain theorem for safety verification (Theorem 2 & Remark 1)**:
   - `thm2_dini_barrier_ineq`: pointwise branch and Dini lower bound on
     `h(x) = min (φ(h₁ x₁)) (h₂ x₂)`.
   - `thm2_repaired_smallGain_invariant`: forward invariance of `safetySet h (γ M)` on `[t₀, T)`
     and `[t₀, ∞)` under the repaired unsafety-gain formulation, plus global
     `ForwardRobustInvariant`.
   - `thm2_smoothed_comparison_rate`: explicit $C^1$ rescaling $\beta$ (Lin–Sontag–Wang
     technique) producing a genuine `IsExtendedClassK` comparison rate `alphaTilde` for
     $D_+(\beta \circ h \circ x)$.
   - `remark1_subsystem_safety_invariance`: individual subsystem safety-set invariance
     (Remark 1) plus direct reduction to `IsISSfBarrier` / Theorem 1 under a
     class-$\mathcal{K}$ violation bound.

## Source correspondence (`arXiv:2011.09173v1`,
`main-source-arxiv.tex`)

- Eqs. `(9a)–(9b)`: `interconnectedField`.
- Lemma 3: `lemma3_rho_construct`.
- Lemma 4: `lemma4_smallGain_sep`,
  `lemma4_odd_smallGain_sep`.
- Theorem 2 (, Eqs. `(10)–(13)`, `(15)–(24)`):
  `IsInterconnectedISSfSubsystems`, `thm2_dini_barrier_ineq`,
  `thm2_repaired_smallGain_invariant`, `thm2_smoothed_comparison_rate`.
- Remark 1: `remark1_subsystem_safety_invariance`,
  `remark1_subsystem_isISSfBarrier`.

## Formalization notes

See `Papers/arxiv_2011_09173/README.md#formalization-notes` and `SmallGainExamples.lean` for
discrepancies in Eqs. `(10)–(11)` (`|hⱼ|` vs `max 0 (-hⱼ)`), the regularity of `φ` and
monotonicity of `r ↦ φ'(r) α₁(r)` at `r = 0`, and `γ ∈ \mathcal{K}` vs `\mathcal{K}_∞`.
-/

public section

open Filter intervalIntegral MeasureTheory Metric Set Topology

namespace Papers.arxiv_2011_09173

/-! ## 1. Interconnected Systems and Subsystem Barrier Conditions -/

section InterconnectedSystem

/-- Product vector field `(x₁, x₂), (u₁, u₂) ↦ (f₁ x₁ x₂ u₁, f₂ x₁ x₂ u₂)` of an
interconnected two-subsystem control system. -/
@[expose] def interconnectedField {E₁ E₂ U₁ U₂ : Type*}
    (f₁ : E₁ → E₂ → U₁ → E₁) (f₂ : E₁ → E₂ → U₂ → E₂)
    (x : E₁ × E₂) (u : U₁ × U₂) : E₁ × E₂ :=
  (f₁ x.1 x.2 u.1, f₂ x.1 x.2 u.2)

/-- Definitional equality for `interconnectedField`. -/
theorem interconnectedField_def {E₁ E₂ U₁ U₂ : Type*}
    (f₁ : E₁ → E₂ → U₁ → E₁) (f₂ : E₁ → E₂ → U₂ → E₂)
    (x : E₁ × E₂) (u : U₁ × U₂) :
    interconnectedField f₁ f₂ x u = (f₁ x.1 x.2 u.1, f₂ x.1 x.2 u.2) := rfl

/-- Evaluation lemma for `interconnectedField`. -/
@[grind =]
theorem interconnectedField_apply {E₁ E₂ U₁ U₂ : Type*}
    (f₁ : E₁ → E₂ → U₁ → E₁) (f₂ : E₁ → E₂ → U₂ → E₂)
    (x₁ : E₁) (x₂ : E₂) (u₁ : U₁) (u₂ : U₂) :
    interconnectedField f₁ f₂ (x₁, x₂) (u₁, u₂) = (f₁ x₁ x₂ u₁, f₂ x₁ x₂ u₂) := rfl

/-- Componentwise characterization of controlled solutions of `interconnectedField`. -/
theorem isControlledODESolOn_interconnectedField_iff
    {E₁ E₂ U₁ U₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {f₁ : E₁ → E₂ → U₁ → E₁} {f₂ : E₁ → E₂ → U₂ → E₂} {u : ℝ → U₁ × U₂}
    {t₀ : ℝ} {I : Set ℝ} {x₀ : E₁ × E₂} {x : ℝ → E₁ × E₂} :
    IsControlledODESolOn (interconnectedField f₁ f₂) u t₀ I x₀ x ↔
      ContinuousOn x I ∧ x t₀ = x₀ ∧
        ∀ t ∈ I,
          HasDerivWithinAt (fun s ↦ (x s).1) (f₁ (x t).1 (x t).2 (u t).1) I t ∧
          HasDerivWithinAt (fun s ↦ (x s).2) (f₂ (x t).1 (x t).2 (u t).2) I t := by
  simp only [isControlledODESolOn_iff, interconnectedField_def]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun t _ ↦
    ⟨fun h ↦ ⟨h.fst, h.snd⟩, fun h ↦ h.1.prodMk h.2⟩

/-- **Repaired Subsystem ISSf-Barrier Conditions**: subsystem barriers `h₁ : E₁ → ℝ` and
`h₂ : E₂ → ℝ` are $C^1$, `α₁, α₂` are extended class $\mathcal{K}$, `ϕ₁, ϕ₂` are class
$\mathcal{K}_\infty$, `γ₁, γ₂` are class $\mathcal{K}$, and the subsystem barrier inequalities
hold using the nonnegative unsafety violations `max 0 (-h₂ x₂)` and `max 0 (-h₁ x₁)` as
interconnection gains. -/
@[expose] def IsInterconnectedISSfSubsystems
    {E₁ E₂ U₁ U₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup U₁] [NormedAddCommGroup U₂]
    (f₁ : E₁ → E₂ → U₁ → E₁) (f₂ : E₁ → E₂ → U₂ → E₂)
    (h₁ : E₁ → ℝ) (h₂ : E₂ → ℝ) (α₁ α₂ ϕ₁ ϕ₂ γ₁ γ₂ : ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 h₁ ∧ ContDiff ℝ 1 h₂ ∧
  IsExtendedClassK α₁ ∧ IsExtendedClassK α₂ ∧
  ODE.IsClassKInf ϕ₁ ∧ ODE.IsClassKInf ϕ₂ ∧
  ODE.IsClassK γ₁ ∧ ODE.IsClassK γ₂ ∧
  (∀ x₁ : E₁, ∀ x₂ : E₂, ∀ u₁ : U₁,
    h₁ x₁ ≤ -max (ϕ₁ (max 0 (-h₂ x₂))) (γ₁ ‖u₁‖) →
      -α₁ (h₁ x₁) ≤ fderiv ℝ h₁ x₁ (f₁ x₁ x₂ u₁)) ∧
  (∀ x₁ : E₁, ∀ x₂ : E₂, ∀ u₂ : U₂,
    h₂ x₂ ≤ -max (ϕ₂ (max 0 (-h₁ x₁))) (γ₂ ‖u₂‖) →
      -α₂ (h₂ x₂) ≤ fderiv ℝ h₂ x₂ (f₂ x₁ x₂ u₂))

/-- Definitional equality for `IsInterconnectedISSfSubsystems`. -/
theorem isInterconnectedISSfSubsystems_def
    {E₁ E₂ U₁ U₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup U₁] [NormedAddCommGroup U₂]
    (f₁ : E₁ → E₂ → U₁ → E₁) (f₂ : E₁ → E₂ → U₂ → E₂)
    (h₁ : E₁ → ℝ) (h₂ : E₂ → ℝ) (α₁ α₂ ϕ₁ ϕ₂ γ₁ γ₂ : ℝ → ℝ) :
    IsInterconnectedISSfSubsystems f₁ f₂ h₁ h₂ α₁ α₂ ϕ₁ ϕ₂ γ₁ γ₂ =
      (ContDiff ℝ 1 h₁ ∧ ContDiff ℝ 1 h₂ ∧
        IsExtendedClassK α₁ ∧ IsExtendedClassK α₂ ∧
        ODE.IsClassKInf ϕ₁ ∧ ODE.IsClassKInf ϕ₂ ∧
        ODE.IsClassK γ₁ ∧ ODE.IsClassK γ₂ ∧
        (∀ x₁ : E₁, ∀ x₂ : E₂, ∀ u₁ : U₁,
          h₁ x₁ ≤ -max (ϕ₁ (max 0 (-h₂ x₂))) (γ₁ ‖u₁‖) →
            -α₁ (h₁ x₁) ≤ fderiv ℝ h₁ x₁ (f₁ x₁ x₂ u₁)) ∧
        (∀ x₁ : E₁, ∀ x₂ : E₂, ∀ u₂ : U₂,
          h₂ x₂ ≤ -max (ϕ₂ (max 0 (-h₁ x₁))) (γ₂ ‖u₂‖) →
            -α₂ (h₂ x₂) ≤ fderiv ℝ h₂ x₂ (f₂ x₁ x₂ u₂))) := rfl

/-- Unfolding equivalence for `IsInterconnectedISSfSubsystems`. -/
@[grind =]
theorem isInterconnectedISSfSubsystems_iff
    {E₁ E₂ U₁ U₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup U₁] [NormedAddCommGroup U₂]
    {f₁ : E₁ → E₂ → U₁ → E₁} {f₂ : E₁ → E₂ → U₂ → E₂}
    {h₁ : E₁ → ℝ} {h₂ : E₂ → ℝ} {α₁ α₂ ϕ₁ ϕ₂ γ₁ γ₂ : ℝ → ℝ} :
    IsInterconnectedISSfSubsystems f₁ f₂ h₁ h₂ α₁ α₂ ϕ₁ ϕ₂ γ₁ γ₂ ↔
      ContDiff ℝ 1 h₁ ∧ ContDiff ℝ 1 h₂ ∧
      IsExtendedClassK α₁ ∧ IsExtendedClassK α₂ ∧
      ODE.IsClassKInf ϕ₁ ∧ ODE.IsClassKInf ϕ₂ ∧
      ODE.IsClassK γ₁ ∧ ODE.IsClassK γ₂ ∧
      (∀ x₁ : E₁, ∀ x₂ : E₂, ∀ u₁ : U₁,
        h₁ x₁ ≤ -max (ϕ₁ (max 0 (-h₂ x₂))) (γ₁ ‖u₁‖) →
          -α₁ (h₁ x₁) ≤ fderiv ℝ h₁ x₁ (f₁ x₁ x₂ u₁)) ∧
      (∀ x₁ : E₁, ∀ x₂ : E₂, ∀ u₂ : U₂,
        h₂ x₂ ≤ -max (ϕ₂ (max 0 (-h₁ x₁))) (γ₂ ‖u₂‖) →
          -α₂ (h₂ x₂) ≤ fderiv ℝ h₂ x₂ (f₂ x₁ x₂ u₂)) := Iff.rfl

/-- Symmetry of `IsInterconnectedISSfSubsystems` under swapping subsystems 1 and 2. -/
theorem IsInterconnectedISSfSubsystems.symm
    {E₁ E₂ U₁ U₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup U₁] [NormedAddCommGroup U₂]
    {f₁ : E₁ → E₂ → U₁ → E₁} {f₂ : E₁ → E₂ → U₂ → E₂}
    {h₁ : E₁ → ℝ} {h₂ : E₂ → ℝ} {α₁ α₂ ϕ₁ ϕ₂ γ₁ γ₂ : ℝ → ℝ}
    (hsub : IsInterconnectedISSfSubsystems f₁ f₂ h₁ h₂ α₁ α₂ ϕ₁ ϕ₂ γ₁ γ₂) :
    IsInterconnectedISSfSubsystems (fun x₂ x₁ u₂ ↦ f₂ x₁ x₂ u₂)
      (fun x₂ x₁ u₁ ↦ f₁ x₁ x₂ u₁) h₂ h₁ α₂ α₁ ϕ₂ ϕ₁ γ₂ γ₁ :=
  ⟨hsub.2.1, hsub.1, hsub.2.2.2.1, hsub.2.2.1, hsub.2.2.2.2.2.1, hsub.2.2.2.2.1,
    hsub.2.2.2.2.2.2.2.1, hsub.2.2.2.2.2.2.1,
    fun x₂ x₁ u₂ hle ↦ hsub.2.2.2.2.2.2.2.2.2 x₁ x₂ u₂ hle,
    fun x₂ x₁ u₁ hle ↦ hsub.2.2.2.2.2.2.2.2.1 x₁ x₂ u₁ hle⟩

end InterconnectedSystem

/-! ## 2. Small-Gain Separation Lemmas (Lemmas 3–4) -/

section Lemmas34

/-- **Lemma 3**: for any continuous `ρ₀ : ℝ → ℝ` strictly negative on `(-∞, 0)` and strictly
positive on `(0, ∞)`, there exists `ρ : ℝ → ℝ` with `ContDiff ℝ 1 ρ` and `deriv ρ r < 1 / 2`
everywhere such that `ρ₀ r < ρ r < 0` for `r < 0` and `0 < ρ r < ρ₀ r` for `r > 0`. -/
theorem lemma3_rho_construct {ρ₀ : ℝ → ℝ} (hcont : Continuous ρ₀)
    (hneg : ∀ r < 0, ρ₀ r < 0) (hpos : ∀ r > 0, 0 < ρ₀ r) :
    ∃ ρ : ℝ → ℝ, ContDiff ℝ 1 ρ ∧ (∀ r, deriv ρ r < 1 / 2) ∧
      (∀ r < 0, ρ₀ r < ρ r ∧ ρ r < 0) ∧ (∀ r > 0, 0 < ρ r ∧ ρ r < ρ₀ r) := by
  obtain ⟨ρ, hcd, hder, hneg_bnd, hpos_bnd⟩ :=
    PaperLib.ODE.exists_c1_between_zero_and_pos_neg hcont hneg hpos (by norm_num : (0 : ℝ) < 1 / 2)
  exact ⟨ρ, hcd, fun r ↦ (le_abs_self _).trans_lt (hder r), hneg_bnd, hpos_bnd⟩

/-- **Lemma 4**: given extended class $\mathcal{K}_\infty$ functions `φ₁, φ₂ : ℝ → ℝ` satisfying
`r < φ₁ (φ₂ r)` for `r < 0` and `φ₁ (φ₂ r) < r` for `r > 0`, there exists an extended class
$\mathcal{K}_\infty$ function `φ : ℝ → ℝ` that is $C^1$ with positive derivative on `ℝ \ {0}` and
strictly separates `hφ₁.orderIso.symm` and `φ₂` away from `0`. -/
theorem lemma4_smallGain_sep {φ₁ φ₂ : ℝ → ℝ}
    (hφ₁ : IsExtendedClassKInf φ₁) (hφ₂ : IsExtendedClassKInf φ₂)
    (hneg : ∀ r < 0, r < φ₁ (φ₂ r)) (hpos : ∀ r > 0, φ₁ (φ₂ r) < r) :
    ∃ φ : ℝ → ℝ, IsExtendedClassKInf φ ∧ ContDiffOn ℝ 1 φ {0}ᶜ ∧
      (∀ r ≠ 0, 0 < deriv φ r) ∧
      (∀ r < 0, hφ₁.orderIso.symm r < φ r ∧ φ r < φ₂ r) ∧
      (∀ r > 0, φ₂ r < φ r ∧ φ r < hφ₁.orderIso.symm r) := by
  obtain ⟨φ, hcont, h0, hmono, htop, hbot, hcd, hder, hneg_bnd, hpos_bnd⟩ :=
    PaperLib.ODE.exists_c1_compl_zero_between_of_smallGain
      hφ₁.isExtendedClassK.continuous hφ₁.isExtendedClassK.map_zero
      hφ₁.isExtendedClassK.strictMono hφ₁.tendsto_atTop hφ₁.tendsto_atBot
      hφ₂.isExtendedClassK.continuous hφ₂.isExtendedClassK.map_zero
      hφ₂.isExtendedClassK.strictMono hφ₂.tendsto_atTop hφ₂.tendsto_atBot
      hneg hpos
  refine ⟨φ, ⟨⟨hcont, h0, hmono⟩, htop, hbot⟩, hcd, hder, fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · obtain ⟨h1, h2⟩ := hneg_bnd r hr
    refine ⟨?_, h2⟩
    simpa only [hφ₁.symm_apply_apply] using hφ₁.orderIso.symm.strictMono h1
  · obtain ⟨h1, h2⟩ := hpos_bnd r hr
    refine ⟨h1, ?_⟩
    simpa only [hφ₁.symm_apply_apply] using hφ₁.orderIso.symm.strictMono h2

/-- **Odd Separation Variant of Lemma 4**: given class $\mathcal{K}_\infty$ gains `φ₁, φ₂`
satisfying `φ₁ (φ₂ r) < r` for `r > 0`, there exists an odd extended class $\mathcal{K}_\infty$
function `φ` (`∀ r, φ (-r) = -φ r`) that is $C^1$ with positive derivative on `{0}ᶜ` and strictly
separates `φ₂` and `(isExtendedClassKInf_oddExtension hφ₁).orderIso.symm` on `(0, ∞)` (and their
odd reflections on `(-∞, 0)`). -/
theorem lemma4_odd_smallGain_sep {φ₁ φ₂ : ℝ → ℝ}
    (hφ₁ : ODE.IsClassKInf φ₁) (hφ₂ : ODE.IsClassKInf φ₂)
    (hsg : ∀ r > 0, φ₁ (φ₂ r) < r) :
    ∃ φ : ℝ → ℝ, (∀ r, φ (-r) = -φ r) ∧ IsExtendedClassKInf φ ∧
      ContDiffOn ℝ 1 φ {0}ᶜ ∧ (∀ r ≠ 0, 0 < deriv φ r) ∧
      (∀ r > 0, φ₂ r < φ r ∧ φ r < (isExtendedClassKInf_oddExtension hφ₁).orderIso.symm r) ∧
      (∀ r < 0,
        -(isExtendedClassKInf_oddExtension hφ₁).orderIso.symm (-r) < φ r ∧ φ r < -φ₂ (-r)) := by
  obtain ⟨φ, hodd, hcont, h0, hmono, htop, hbot, hcd, hder, hpos⟩ :=
    PaperLib.ODE.exists_odd_c1_compl_zero_between_of_smallGain hφ₁ hφ₂ hsg
  let hφ₁_odd := isExtendedClassKInf_oddExtension hφ₁
  have hpos' : ∀ r > 0, φ₂ r < φ r ∧ φ r < hφ₁_odd.orderIso.symm r := fun r hr ↦ by
    obtain ⟨h1, h2⟩ := hpos r hr
    refine ⟨h1, ?_⟩
    have hφ_pos : 0 < φ r := (hφ₂.isClassK.pos hr).trans h1
    have h2' : oddExtension φ₁ (φ r) < r := by rwa [oddExtension_of_nonneg hφ_pos.le]
    simpa only [hφ₁_odd.symm_apply_apply] using hφ₁_odd.orderIso.symm.strictMono h2'
  refine ⟨φ, hodd, ⟨⟨hcont, h0, hmono⟩, htop, hbot⟩, hcd, hder, hpos', fun r hr ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hpos' (-r) (neg_pos.mpr hr)
  rw [hodd r] at h1 h2
  exact ⟨by linarith, by linarith⟩

end Lemmas34

/-! ## 3. Small-Gain Theorem for Safety Verification (Theorem 2 & Remark 1) -/

section Theorem2

variable {E₁ E₂ U₁ U₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [NormedAddCommGroup U₁] [NormedAddCommGroup U₂]

private lemma composite_gain_isClassK {φ γ₁ γ₂ : ℝ → ℝ}
    (hφ : IsExtendedClassKInf φ) (hγ₁ : ODE.IsClassK γ₁) (hγ₂ : ODE.IsClassK γ₂) :
    ODE.IsClassK (fun r ↦ -φ (-γ₁ r) + γ₂ r) := by
  have h1 : ContinuousOn (fun r ↦ -φ (-γ₁ r) + γ₂ r) (Ici 0) :=
    ((hφ.isExtendedClassK.continuous.comp_continuousOn hγ₁.continuousOn.neg).neg).add
      hγ₂.continuousOn
  have h0 : -φ (-γ₁ 0) + γ₂ 0 = 0 := by
    simp [hγ₁.map_zero, hγ₂.map_zero, hφ.isExtendedClassK.map_zero]
  refine ⟨h1, h0, fun a ha b hb hab ↦ ?_⟩
  have hlt1 : φ (-γ₁ b) < φ (-γ₁ a) :=
    hφ.isExtendedClassK.strictMono (neg_lt_neg (hγ₁.strictMonoOn ha hb hab))
  have hlt2 : γ₂ a < γ₂ b := hγ₂.strictMonoOn ha hb hab
  linarith

private lemma composite_gain_isClassKInf {φ γ₁ γ₂ : ℝ → ℝ}
    (hφ : IsExtendedClassKInf φ) (hγ₁ : ODE.IsClassK γ₁) (hγ₂ : ODE.IsClassK γ₂)
    (hinf : ODE.IsClassKInf γ₁ ∨ ODE.IsClassKInf γ₂) :
    ODE.IsClassKInf (fun r ↦ -φ (-γ₁ r) + γ₂ r) := by
  refine ⟨composite_gain_isClassK hφ hγ₁ hγ₂, ?_⟩
  rcases hinf with h1 | h2
  · have htop1 : Tendsto (fun r ↦ -φ (-γ₁ r)) atTop atTop :=
      tendsto_neg_atTop_iff.mpr
        (hφ.tendsto_atBot.comp (tendsto_neg_atBot_iff.mpr h1.tendsto_atTop))
    exact tendsto_atTop_mono' atTop (eventually_ge_atTop (0 : ℝ) |>.mono fun r hr ↦ by
      linarith [hγ₂.nonneg hr]) htop1
  · exact tendsto_atTop_mono' atTop (eventually_ge_atTop (0 : ℝ) |>.mono fun r hr ↦ by
      have hneg : φ (-γ₁ r) ≤ 0 :=
        hφ.isExtendedClassK.nonpos_of_nonpos (neg_nonpos.mpr (hγ₁.nonneg hr))
      linarith) h2.tendsto_atTop

omit [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] in
private lemma branch_one_ineq {f₁ : E₁ → E₂ → U₁ → E₁} {h₁ : E₁ → ℝ} {h₂ : E₂ → ℝ}
    {α₁ ϕ₁ γ₁ φ γ₂ : ℝ → ℝ}
    (hφ_odd : ∀ r, φ (-r) = -φ r) (hφ_k : IsExtendedClassKInf φ)
    (hϕ₁ : ODE.IsClassKInf ϕ₁) (hγ₁ : ODE.IsClassK γ₁) (hγ₂ : ODE.IsClassK γ₂)
    (hφ_lt_inv : ∀ r > 0, φ r < (isExtendedClassKInf_oddExtension hϕ₁).orderIso.symm r)
    (hcond₁ : ∀ x₁ x₂ u₁, h₁ x₁ ≤ -max (ϕ₁ (max 0 (-h₂ x₂))) (γ₁ ‖u₁‖) →
      -α₁ (h₁ x₁) ≤ fderiv ℝ h₁ x₁ (f₁ x₁ x₂ u₁))
    {x₁ : E₁} {x₂ : E₂} {u : U₁ × U₂}
    (hlt : φ (h₁ x₁) ≤ h₂ x₂) (hneg : φ (h₁ x₁) < 0)
    (hleγ : φ (h₁ x₁) ≤ -(-φ (-γ₁ ‖u‖) + γ₂ ‖u‖)) :
    h₁ x₁ < 0 ∧ -α₁ (h₁ x₁) ≤ fderiv ℝ h₁ x₁ (f₁ x₁ x₂ u.1) := by
  have hh₁_neg : h₁ x₁ < 0 := by
    by_contra hge; push Not at hge
    have hnn := hφ_k.isExtendedClassK.nonneg_of_nonneg hge
    linarith
  have h1_u : h₁ x₁ ≤ -γ₁ ‖u.1‖ := by
    have hγ₂_nn : 0 ≤ γ₂ ‖u‖ := hγ₂.nonneg (norm_nonneg u)
    have hle_φ : φ (h₁ x₁) ≤ φ (-γ₁ ‖u‖) := by linarith
    have hle_u : h₁ x₁ ≤ -γ₁ ‖u‖ := hφ_k.isExtendedClassK.le_iff_le.mp hle_φ
    have hγ₁_mono : γ₁ ‖u.1‖ ≤ γ₁ ‖u‖ :=
      hγ₁.monotoneOn (norm_nonneg u.1) (norm_nonneg u) (norm_fst_le u)
    linarith
  have h1_phi : h₁ x₁ ≤ -ϕ₁ (max 0 (-h₂ x₂)) := by
    rcases le_or_gt 0 (h₂ x₂) with h₂_nn | h₂_neg
    · have hmax0 : max 0 (-h₂ x₂) = 0 := max_eq_left (neg_nonpos.mpr h₂_nn)
      rw [hmax0, hϕ₁.isClassK.map_zero, neg_zero]
      exact hh₁_neg.le
    · have hmax_eq : max 0 (-h₂ x₂) = -h₂ x₂ := max_eq_right (neg_pos.mpr h₂_neg).le
      rw [hmax_eq]
      have hpos_neg1 : 0 < -h₁ x₁ := neg_pos.mpr hh₁_neg
      have hφ_lt_symm := hφ_lt_inv (-h₁ x₁) hpos_neg1
      have h_ineq : -h₂ x₂ ≤ φ (-h₁ x₁) := by
        have hodd : φ (-h₁ x₁) = -φ (h₁ x₁) := hφ_odd (h₁ x₁)
        linarith
      have hlt_symm : -h₂ x₂ < (isExtendedClassKInf_oddExtension hϕ₁).orderIso.symm (-h₁ x₁) :=
        h_ineq.trans_lt hφ_lt_symm
      have hlt_apply := (isExtendedClassKInf_oddExtension hϕ₁).isExtendedClassK.strictMono hlt_symm
      rw [(isExtendedClassKInf_oddExtension hϕ₁).coe_apply_symm_apply] at hlt_apply
      rw [oddExtension_of_nonneg (neg_pos.mpr h₂_neg).le] at hlt_apply
      linarith
  exact ⟨hh₁_neg,
    hcond₁ x₁ x₂ u.1 (by rw [le_neg]; exact max_le (le_neg.mpr h1_phi) (le_neg.mpr h1_u))⟩

omit [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] in
private lemma branch_two_ineq {f₂ : E₁ → E₂ → U₂ → E₂} {h₁ : E₁ → ℝ} {h₂ : E₂ → ℝ}
    {α₂ ϕ₂ γ₁ φ γ₂ : ℝ → ℝ}
    (hφ_odd : ∀ r, φ (-r) = -φ r) (hφ_k : IsExtendedClassKInf φ)
    (hϕ₂ : ODE.IsClassKInf ϕ₂) (hγ₁ : ODE.IsClassK γ₁) (hγ₂ : ODE.IsClassK γ₂)
    (hφ_gt : ∀ r > 0, ϕ₂ r < φ r)
    (hcond₂ : ∀ x₁ x₂ u₂, h₂ x₂ ≤ -max (ϕ₂ (max 0 (-h₁ x₁))) (γ₂ ‖u₂‖) →
      -α₂ (h₂ x₂) ≤ fderiv ℝ h₂ x₂ (f₂ x₁ x₂ u₂))
    {x₁ : E₁} {x₂ : E₂} {u : U₁ × U₂}
    (hlt : h₂ x₂ ≤ φ (h₁ x₁)) (hneg : h₂ x₂ < 0)
    (hleγ : h₂ x₂ ≤ -(-φ (-γ₁ ‖u‖) + γ₂ ‖u‖)) :
    -α₂ (h₂ x₂) ≤ fderiv ℝ h₂ x₂ (f₂ x₁ x₂ u.2) := by
  have h2_u : h₂ x₂ ≤ -γ₂ ‖u.2‖ := by
    have h1_nn : 0 ≤ -φ (-γ₁ ‖u‖) := neg_nonneg.mpr
      (hφ_k.isExtendedClassK.nonpos_of_nonpos (neg_nonpos.mpr (hγ₁.nonneg (norm_nonneg u))))
    have hγ₂_mono : γ₂ ‖u.2‖ ≤ γ₂ ‖u‖ :=
      hγ₂.monotoneOn (norm_nonneg u.2) (norm_nonneg u) (norm_snd_le u)
    linarith
  have h2_phi : h₂ x₂ ≤ -ϕ₂ (max 0 (-h₁ x₁)) := by
    rcases le_or_gt 0 (h₁ x₁) with h₁_nn | h₁_neg
    · have hmax0 : max 0 (-h₁ x₁) = 0 := max_eq_left (neg_nonpos.mpr h₁_nn)
      rw [hmax0, hϕ₂.isClassK.map_zero, neg_zero]
      exact hneg.le
    · have hmax_eq : max 0 (-h₁ x₁) = -h₁ x₁ := max_eq_right (neg_pos.mpr h₁_neg).le
      rw [hmax_eq]
      have hgt := hφ_gt (-h₁ x₁) (neg_pos.mpr h₁_neg)
      have hodd : φ (-h₁ x₁) = -φ (h₁ x₁) := hφ_odd (h₁ x₁)
      linarith
  exact hcond₂ x₁ x₂ u.2 (by rw [le_neg]; exact max_le (le_neg.mpr h2_phi) (le_neg.mpr h2_u))

private lemma continuousOn_deriv_compl_zero {φ : ℝ → ℝ} (hφ_cd : ContDiffOn ℝ 1 φ {0}ᶜ) :
    ContinuousOn (deriv φ) {0}ᶜ :=
  (hφ_cd.continuousOn_derivWithin isOpen_compl_singleton.uniqueDiffOn le_rfl).congr
    fun _ hr ↦ (derivWithin_of_isOpen isOpen_compl_singleton hr).symm

private lemma thm2_dini_barrier_ineq_of_sep
    {f₁ : E₁ → E₂ → U₁ → E₁} {f₂ : E₁ → E₂ → U₂ → E₂}
    {h₁ : E₁ → ℝ} {h₂ : E₂ → ℝ} {α₁ α₂ ϕ₁ ϕ₂ γ₁ γ₂ φ : ℝ → ℝ}
    (hsub : IsInterconnectedISSfSubsystems f₁ f₂ h₁ h₂ α₁ α₂ ϕ₁ ϕ₂ γ₁ γ₂)
    (hφ_odd : ∀ r, φ (-r) = -φ r) (hφ_k : IsExtendedClassKInf φ)
    (hφ_cd : ContDiffOn ℝ 1 φ {0}ᶜ) (hφ_deriv : ∀ r ≠ 0, 0 < deriv φ r)
    (hφ_pos : ∀ r > 0,
      ϕ₂ r < φ r ∧ φ r < (isExtendedClassKInf_oddExtension hsub.2.2.2.2.1).orderIso.symm r)
    {u : ℝ → U₁ × U₂} {t₀ T : ℝ} {x₀ : E₁ × E₂} {x : ℝ → E₁ × E₂}
    (hx : IsControlledODESolOn (interconnectedField f₁ f₂) u t₀ (Ico t₀ T) x₀ x)
    {t : ℝ} (ht : t ∈ Ico t₀ T)
    (ht_neg : min (φ (h₁ (x t).1)) (h₂ (x t).2) < 0)
    (ht_le : min (φ (h₁ (x t).1)) (h₂ (x t).2) ≤
      -(-φ (-γ₁ ‖u t‖) + γ₂ ‖u t‖)) :
    let φInv := hφ_k.orderIso.symm
    let μ : ℝ → ℝ := fun r ↦ min (-deriv φ (φInv r) * α₁ (φInv r)) (-α₂ r)
    0 < μ (min (φ (h₁ (x t).1)) (h₂ (x t).2)) ∧
      ((μ (min (φ (h₁ (x t).1)) (h₂ (x t).2)) : ℝ) : EReal) ≤
        Real.lowerRightDini (fun s ↦ min (φ (h₁ (x s).1)) (h₂ (x s).2)) t := by
  rcases hsub with ⟨hh₁, hh₂, hα₁, hα₂, hϕ₁, hϕ₂, hγ₁, hγ₂, hcond₁, hcond₂⟩
  let φInv := hφ_k.orderIso.symm
  let μ : ℝ → ℝ := fun r ↦ min (-deriv φ (φInv r) * α₁ (φInv r)) (-α₂ r)
  let r : ℝ := min (φ (h₁ (x t).1)) (h₂ (x t).2)
  have hφInv_neg : φInv r < 0 := by
    simpa only [φInv, hφ_k.symm_zero] using hφ_k.orderIso.symm.strictMono ht_neg
  have hμ_pos : 0 < μ r := by
    have hder_pos : 0 < deriv φ (φInv r) := hφ_deriv (φInv r) hφInv_neg.ne
    have hα₁_pos : 0 < -α₁ (φInv r) := neg_pos.mpr (hα₁.neg_of_neg hφInv_neg)
    have hα₂_pos : 0 < -α₂ r := neg_pos.mpr (hα₂.neg_of_neg ht_neg)
    exact lt_min (by nlinarith) hα₂_pos
  have hsol := isControlledODESolOn_interconnectedField_iff.mp hx
  have hIci_sub : Ico t₀ T ∈ 𝓝[Ici t] t := by
    refine mem_of_superset (inter_mem_nhdsWithin (Ici t) (Iio_mem_nhds ht.2)) fun s hs ↦ ?_
    exact ⟨ht.1.trans hs.1, hs.2⟩
  have hcont₁ : ContinuousWithinAt (fun s ↦ φ (h₁ (x s).1)) (Ici t) t :=
    hφ_k.isExtendedClassK.continuous.continuousAt.comp_continuousWithinAt
      (hh₁.continuous.continuousAt.comp_continuousWithinAt
        ((hsol.1 t ht).fst.mono_of_mem_nhdsWithin hIci_sub))
  have hcont₂ : ContinuousWithinAt (fun s ↦ h₂ (x s).2) (Ici t) t :=
    hh₂.continuous.continuousAt.comp_continuousWithinAt
      ((hsol.1 t ht).snd.mono_of_mem_nhdsWithin hIci_sub)
  have hd₂ : HasDerivWithinAt (fun s ↦ h₂ (x s).2)
      (fderiv ℝ h₂ (x t).2 (f₂ (x t).1 (x t).2 (u t).2)) (Ici t) t :=
    ((hh₂.differentiable one_ne_zero (x t).2).hasFDerivAt.comp_hasDerivWithinAt t
      ((hsol.2.2 t ht).2.mono_of_mem_nhdsWithin hIci_sub))
  have hmin := Real.lowerRightDini_min_eq hcont₁ hcont₂
  have hb1 : φ (h₁ (x t).1) ≤ h₂ (x t).2 →
      ((μ r : ℝ) : EReal) ≤ Real.lowerRightDini (fun s ↦ φ (h₁ (x s).1)) t := fun hle ↦ by
    have hr_eq : r = φ (h₁ (x t).1) := min_eq_left hle
    have hφ_lt : φ (h₁ (x t).1) < 0 := hr_eq ▸ ht_neg
    have hφ_leγ : φ (h₁ (x t).1) ≤ -(-φ (-γ₁ ‖u t‖) + γ₂ ‖u t‖) := hr_eq ▸ ht_le
    obtain ⟨hh₁_neg, hder₁⟩ := branch_one_ineq hφ_odd hφ_k hϕ₁ hγ₁ hγ₂
      (fun s hs ↦ (hφ_pos s hs).2) hcond₁ hle hφ_lt hφ_leγ
    have hφ_at : HasDerivAt φ (deriv φ (h₁ (x t).1)) (h₁ (x t).1) :=
      ((hφ_cd.contDiffAt (isOpen_compl_singleton.mem_nhds hh₁_neg.ne)).differentiableAt
        one_ne_zero).hasDerivAt
    have hd₁ : HasDerivWithinAt (fun s ↦ φ (h₁ (x s).1))
        (deriv φ (h₁ (x t).1) * fderiv ℝ h₁ (x t).1 (f₁ (x t).1 (x t).2 (u t).1)) (Ici t) t :=
      hφ_at.comp_hasDerivWithinAt t
        ((hh₁.differentiable one_ne_zero (x t).1).hasFDerivAt.comp_hasDerivWithinAt t
          ((hsol.2.2 t ht).1.mono_of_mem_nhdsWithin hIci_sub))
    have hdini₁ := (Real.hasDerivWithinAt_Ioi_iff_dini.mp (hd₁.mono Ioi_subset_Ici_self)).2
    rw [hdini₁, EReal.coe_le_coe_iff]
    have hφInv_eq : φInv r = h₁ (x t).1 := by
      dsimp [φInv, r]; rw [min_eq_left hle, hφ_k.symm_apply_apply]
    have hpos_der : 0 < deriv φ (h₁ (x t).1) := hφ_deriv _ hh₁_neg.ne
    have h1 : -deriv φ (h₁ (x t).1) * α₁ (h₁ (x t).1) ≤
        deriv φ (h₁ (x t).1) * fderiv ℝ h₁ (x t).1 (f₁ (x t).1 (x t).2 (u t).1) := by
      nlinarith
    have h2 : μ r ≤ -deriv φ (φInv r) * α₁ (φInv r) := min_le_left _ _
    rw [hφInv_eq] at h2
    exact h2.trans h1
  have hb2 : h₂ (x t).2 ≤ φ (h₁ (x t).1) →
      ((μ r : ℝ) : EReal) ≤ Real.lowerRightDini (fun s ↦ h₂ (x s).2) t := fun hle ↦ by
    have hr_eq : r = h₂ (x t).2 := min_eq_right hle
    have h₂_lt : h₂ (x t).2 < 0 := hr_eq ▸ ht_neg
    have h₂_leγ : h₂ (x t).2 ≤ -(-φ (-γ₁ ‖u t‖) + γ₂ ‖u t‖) := hr_eq ▸ ht_le
    have hder₂ := branch_two_ineq hφ_odd hφ_k hϕ₂ hγ₁ hγ₂
      (fun s hs ↦ (hφ_pos s hs).1) hcond₂ hle h₂_lt h₂_leγ
    have hdini₂ := (Real.hasDerivWithinAt_Ioi_iff_dini.mp (hd₂.mono Ioi_subset_Ici_self)).2
    rw [hdini₂, EReal.coe_le_coe_iff]
    exact (min_le_right _ _).trans (by rw [hr_eq]; exact hder₂)
  refine ⟨hμ_pos, ?_⟩
  rcases lt_trichotomy (φ (h₁ (x t).1)) (h₂ (x t).2) with h1 | heq | h2
  · rw [hmin.1 h1]; exact hb1 h1.le
  · rw [hmin.2.2 heq]; exact le_min (hb1 heq.le) (hb2 heq.symm.le)
  · rw [hmin.2.1 h2]; exact hb2 h2.le

/-- **Theorem 2 (Composite Barrier Dini Inequality)**: under the repaired subsystem barrier
conditions (`IsInterconnectedISSfSubsystems`) and small-gain condition `∀ r > 0, ϕ₁ (ϕ₂ r) < r`,
there exist an odd extended class-$\mathcal{K}_\infty$ separator `φ`, a continuous composite
barrier `h(x₁, x₂) = min (φ (h₁ x₁)) (h₂ x₂)`, a class-$\mathcal{K}$ composite gain
`γ(r) = -φ (-γ₁ r) + γ₂ r` (`IsClassKInf` whenever `γ₁` or `γ₂` is), and a positive continuous
lower-rate function `μ` on `(-∞, 0)` such that `0 < μ (h (x t))` and
`(μ (h (x t)) : EReal) ≤ Real.lowerRightDini (h ∘ x) t` whenever `h (x t) < 0` and
`h (x t) ≤ -γ ‖u t‖`. -/
theorem thm2_dini_barrier_ineq
    {f₁ : E₁ → E₂ → U₁ → E₁} {f₂ : E₁ → E₂ → U₂ → E₂}
    {h₁ : E₁ → ℝ} {h₂ : E₂ → ℝ} {α₁ α₂ ϕ₁ ϕ₂ γ₁ γ₂ : ℝ → ℝ}
    (hsub : IsInterconnectedISSfSubsystems f₁ f₂ h₁ h₂ α₁ α₂ ϕ₁ ϕ₂ γ₁ γ₂)
    (hsg : ∀ r > 0, ϕ₁ (ϕ₂ r) < r) :
    ∃ (φ : ℝ → ℝ) (h : E₁ × E₂ → ℝ) (γ : ℝ → ℝ) (μ : ℝ → ℝ),
      IsExtendedClassKInf φ ∧ (∀ x, h x = min (φ (h₁ x.1)) (h₂ x.2)) ∧
      (∀ r, γ r = -φ (-γ₁ r) + γ₂ r) ∧
      Continuous h ∧ ODE.IsClassK γ ∧
      ((ODE.IsClassKInf γ₁ ∨ ODE.IsClassKInf γ₂) → ODE.IsClassKInf γ) ∧
      ContinuousOn μ (Iio 0) ∧ (∀ r < 0, 0 < μ r) ∧
      ∀ {u : ℝ → U₁ × U₂} {t₀ T : ℝ} {x₀ : E₁ × E₂} {x : ℝ → E₁ × E₂},
        IsControlledODESolOn (interconnectedField f₁ f₂) u t₀ (Ico t₀ T) x₀ x →
        ∀ t ∈ Ico t₀ T, h (x t) < 0 → h (x t) ≤ -γ ‖u t‖ →
          ((μ (h (x t)) : ℝ) : EReal) ≤ Real.lowerRightDini (h ∘ x) t := by
  rcases hsub with ⟨hh₁, hh₂, hα₁, hα₂, hϕ₁, hϕ₂, hγ₁, hγ₂, hcond₁, hcond₂⟩
  obtain ⟨φ, hφ_odd, hφ_k, hφ_cd, hφ_deriv, hφ_pos, _⟩ := lemma4_odd_smallGain_sep hϕ₁ hϕ₂ hsg
  let h : E₁ × E₂ → ℝ := fun x ↦ min (φ (h₁ x.1)) (h₂ x.2)
  let γ : ℝ → ℝ := fun r ↦ -φ (-γ₁ r) + γ₂ r
  let φInv := hφ_k.orderIso.symm
  let μ : ℝ → ℝ := fun r ↦ min (-deriv φ (φInv r) * α₁ (φInv r)) (-α₂ r)
  have hh_cont : Continuous h :=
    (hφ_k.isExtendedClassK.continuous.comp (hh₁.continuous.comp continuous_fst)).min
      (hh₂.continuous.comp continuous_snd)
  have hμ_cont : ContinuousOn μ (Iio 0) := by
    have hφInv_cont : Continuous φInv := hφ_k.symm_isExtendedClassKInf.isExtendedClassK.continuous
    have hmap : MapsTo φInv (Iio 0) {0}ᶜ := fun r hr ↦ by
      have hneg : φInv r < 0 := by
        simpa only [φInv, hφ_k.symm_zero] using hφ_k.orderIso.symm.strictMono hr
      exact hneg.ne
    have hder_cont : ContinuousOn (fun r ↦ deriv φ (φInv r)) (Iio 0) :=
      (continuousOn_deriv_compl_zero hφ_cd).comp hφInv_cont.continuousOn hmap
    exact continuous_min.comp_continuousOn
      ((hder_cont.neg.mul (hα₁.continuous.comp hφInv_cont).continuousOn).prodMk
        hα₂.continuous.continuousOn.neg)
  have hμ_pos : ∀ r < 0, 0 < μ r := fun r hr ↦ by
    have hneg : φInv r < 0 := by
      simpa only [φInv, hφ_k.symm_zero] using hφ_k.orderIso.symm.strictMono hr
    exact lt_min (by nlinarith [hφ_deriv (φInv r) hneg.ne, hα₁.neg_of_neg hneg])
      (neg_pos.mpr (hα₂.neg_of_neg hr))
  refine ⟨φ, h, γ, μ, hφ_k, fun _ ↦ rfl, fun _ ↦ rfl, hh_cont,
    composite_gain_isClassK hφ_k hγ₁ hγ₂,
    composite_gain_isClassKInf hφ_k hγ₁ hγ₂, hμ_cont, hμ_pos, fun hx t ht ht_neg ht_le ↦ ?_⟩
  exact (thm2_dini_barrier_ineq_of_sep ⟨hh₁, hh₂, hα₁, hα₂, hϕ₁, hϕ₂, hγ₁, hγ₂, hcond₁, hcond₂⟩
    hφ_odd hφ_k hφ_cd hφ_deriv hφ_pos hx ht ht_neg ht_le).2

/-- **Theorem 2 (Repaired Small-Gain Safety Verification)**: under the repaired subsystem
ISSf-barrier conditions (`IsInterconnectedISSfSubsystems`) and small-gain condition
`∀ r > 0, ϕ₁ (ϕ₂ r) < r`, there exist an extended class-$\mathcal{K}_\infty$ separator `φ`, a
continuous composite barrier `h(x₁, x₂) = min (φ (h₁ x₁)) (h₂ x₂)`, and a class-$\mathcal{K}$ gain
`γ(r) = -φ (-γ₁ r) + γ₂ r` (`IsClassKInf` whenever `γ₁` or `γ₂` is) such that:
1. for every `M ≥ 0` and input `u` bounded by `M` on `[t₀, T)`, `safetySet h (γ M)` is forward
   invariant along every solution on `[t₀, T)`;
2. for every bounded input `u` on `[t₀, ∞)`, `IsInvariantUnderInputOn` holds on
   `safetySet h (γ (supNorm t₀ u))`;
3. assuming global forward completeness for `u`, `safetySet h (γ (supNorm t₀ u))` is forward
   robustly invariant (`ForwardRobustInvariant`). -/
theorem thm2_repaired_smallGain_invariant
    {f₁ : E₁ → E₂ → U₁ → E₁} {f₂ : E₁ → E₂ → U₂ → E₂}
    {h₁ : E₁ → ℝ} {h₂ : E₂ → ℝ} {α₁ α₂ ϕ₁ ϕ₂ γ₁ γ₂ : ℝ → ℝ}
    (hsub : IsInterconnectedISSfSubsystems f₁ f₂ h₁ h₂ α₁ α₂ ϕ₁ ϕ₂ γ₁ γ₂)
    (hsg : ∀ r > 0, ϕ₁ (ϕ₂ r) < r) :
    ∃ (φ : ℝ → ℝ) (h : E₁ × E₂ → ℝ) (γ : ℝ → ℝ),
      IsExtendedClassKInf φ ∧ (∀ x, h x = min (φ (h₁ x.1)) (h₂ x.2)) ∧
      (∀ r, γ r = -φ (-γ₁ r) + γ₂ r) ∧
      Continuous h ∧ ODE.IsClassK γ ∧
      ((ODE.IsClassKInf γ₁ ∨ ODE.IsClassKInf γ₂) → ODE.IsClassKInf γ) ∧
      (∀ {u : ℝ → U₁ × U₂} {t₀ T M : ℝ} {x₀ : E₁ × E₂} {x : ℝ → E₁ × E₂},
        0 ≤ M → (∀ t ∈ Ico t₀ T, ‖u t‖ ≤ M) →
        IsControlledODESolOn (interconnectedField f₁ f₂) u t₀ (Ico t₀ T) x₀ x →
        x₀ ∈ safetySet h (γ M) → ∀ t ∈ Ico t₀ T, x t ∈ safetySet h (γ M)) ∧
      (∀ {u : ℝ → U₁ × U₂} {t₀ : ℝ}, IsBoundedInputOn (Ici t₀) u →
        IsInvariantUnderInputOn (interconnectedField f₁ f₂) u t₀ (Ici t₀)
          (safetySet h (γ (supNorm t₀ u)))) ∧
      (∀ {u : ℝ → U₁ × U₂} {t₀ : ℝ}, IsBoundedInputOn (Ici t₀) u →
        (∀ x₀ ∈ safetySet h (γ (supNorm t₀ u)),
          ∃ x : ℝ → E₁ × E₂,
            IsControlledODESolOn (interconnectedField f₁ f₂) u t₀ (Ici t₀) x₀ x) →
        ForwardRobustInvariant (interconnectedField f₁ f₂) t₀
          (safetySet h (γ (supNorm t₀ u)))) := by
  obtain ⟨φ, h, γ, μ, hφ_k, hh_eq, hγ_eq, hh_cont, hγ_k, hγ_inf, _, hμ_pos, hdini⟩ :=
    thm2_dini_barrier_ineq hsub hsg
  have hIco : ∀ {u : ℝ → U₁ × U₂} {t₀ T M : ℝ} {x₀ : E₁ × E₂} {x : ℝ → E₁ × E₂},
      0 ≤ M → (∀ t ∈ Ico t₀ T, ‖u t‖ ≤ M) →
      IsControlledODESolOn (interconnectedField f₁ f₂) u t₀ (Ico t₀ T) x₀ x →
      x₀ ∈ safetySet h (γ M) → ∀ t ∈ Ico t₀ T, x t ∈ safetySet h (γ M) := by
    intro u t₀ T M x₀ x hM_nn hu hx hx₀ t ht
    by_contra hnot
    rw [mem_safetySet_iff, not_le] at hnot
    let B : Set ℝ := {s ∈ Icc t₀ t | -γ M ≤ h (x s)}
    have hIcc_sub : Icc t₀ t ⊆ Ico t₀ T := Icc_subset_Ico_right ht.2
    have hx_cont : ContinuousOn (fun s ↦ h (x s)) (Icc t₀ t) :=
      hh_cont.comp_continuousOn (hx.1.mono hIcc_sub)
    have hB_closed : IsClosed B :=
      hx_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hB_ne : B.Nonempty := ⟨t₀, left_mem_Icc.mpr ht.1, by
      rw [hx.2.1]; linarith [mem_safetySet_iff.mp hx₀]⟩
    have hB_bdd : BddAbove B := ⟨t, fun _ hs ↦ hs.1.2⟩
    let τ : ℝ := sSup B
    have hτ_mem : τ ∈ B := hB_closed.csSup_mem hB_ne hB_bdd
    have hτ_lt : τ < t := lt_of_le_of_ne hτ_mem.1.2 fun heq ↦ by linarith [heq ▸ hτ_mem.2]
    have hmono : MonotoneOn (fun s ↦ h (x s)) (Icc τ t) := by
      refine Real.monotoneOn_of_upperRightDini_nonneg_off_countable (convex_Icc τ t)
        (hx_cont.mono (Icc_subset_Icc_left hτ_mem.1.1)) ((countable_singleton τ).insert t)
        fun s hs ↦ ?_
      have hs_gt : τ < s := lt_of_le_of_ne hs.1.1 (fun heq ↦ hs.2 (Or.inr heq.symm))
      have hs_lt : s < t := lt_of_le_of_ne hs.1.2 (fun heq ↦ hs.2 (Or.inl heq))
      have hs_Ico : s ∈ Ico t₀ T := hIcc_sub ⟨hτ_mem.1.1.trans hs_gt.le, hs_lt.le⟩
      have hs_not_B : s ∉ B := fun hm ↦ not_lt_of_ge (le_csSup hB_bdd hm) hs_gt
      have hs_ltγ : h (x s) < -γ M := by
        by_contra hge; exact hs_not_B ⟨⟨hs_Ico.1, hs_lt.le⟩, not_lt.mp hge⟩
      have hγ_nn : 0 ≤ γ M := hγ_k.nonneg hM_nn
      have hs_neg : h (x s) < 0 := by linarith
      have hγu_le : γ ‖u s‖ ≤ γ M := hγ_k.monotoneOn (norm_nonneg (u s)) hM_nn (hu s hs_Ico)
      have hs_le_u : h (x s) ≤ -γ ‖u s‖ := by linarith
      have hlow := hdini hx s hs_Ico hs_neg hs_le_u
      have hpos : (0 : EReal) ≤ ((μ (h (x s)) : ℝ) : EReal) :=
        EReal.coe_nonneg.mpr (hμ_pos _ hs_neg).le
      exact hpos.trans (hlow.trans (Real.lowerRightDini_le_upperRightDini _ s))
    have hle := hmono (left_mem_Icc.mpr hτ_lt.le) (right_mem_Icc.mpr hτ_lt.le) hτ_lt.le
    linarith [hτ_mem.2]
  refine ⟨φ, h, γ, hφ_k, hh_eq, hγ_eq, hh_cont, hγ_k, hγ_inf, hIco, ?_, ?_⟩
  · intro u t₀ hu x₀ hx₀ x hx t ht
    let T : ℝ := t + 1
    exact hIco (supNorm_nonneg t₀ u) (fun s hs ↦ norm_le_supNorm hu hs.1)
      (hx.mono Ico_subset_Ici_self) hx₀ t ⟨ht, lt_add_one t⟩
  · intro u t₀ hu hglobal x₀ hx₀
    obtain ⟨x, hx⟩ := hglobal x₀ hx₀
    refine ⟨u, x, hx, fun t ht ↦ ?_⟩
    exact hIco (supNorm_nonneg t₀ u) (fun s hs ↦ norm_le_supNorm hu hs.1)
      (hx.mono Ico_subset_Ici_self) hx₀ t ⟨ht, lt_add_one t⟩

private lemma lowerRightDini_comp_of_hasDerivAt_pos {β g : ℝ → ℝ} {t c m : ℝ}
    (hcont : ContinuousWithinAt g (Ici t) t) (hβ : HasDerivAt β c (g t))
    (hc : 0 < c) (hm : 0 < m) (hd : (m : EReal) ≤ Real.lowerRightDini g t) :
    ((c * m : ℝ) : EReal) ≤ Real.lowerRightDini (β ∘ g) t := by
  have hev_pos : ∀ a : ℝ, 0 < a → a < m →
      ∀ᶠ s in 𝓝[>] t, a < slope g t s ∧ g t < g s := fun a _ ham ↦ by
    have hlim : (a : EReal) < Real.lowerRightDini g t := (EReal.coe_lt_coe_iff.mpr ham).trans_le hd
    filter_upwards [Filter.eventually_lt_of_lt_liminf hlim, self_mem_nhdsWithin]
      with s hs (hts : t < s)
    have hpos_st : 0 < s - t := sub_pos.mpr hts
    have hs_real : a < slope g t s := EReal.coe_lt_coe_iff.mp hs
    refine ⟨hs_real, ?_⟩
    rw [slope_def_field, lt_div_iff₀ hpos_st] at hs_real
    nlinarith
  have htend : Tendsto g (𝓝[>] t) (𝓝 (g t)) :=
    hcont.mono_left (nhdsWithin_mono t Ioi_subset_Ici_self)
  have hslope_β : Tendsto (slope β (g t)) (𝓝[≠] (g t)) (𝓝 c) :=
    hasDerivAt_iff_tendsto_slope.mp hβ
  have hev_bound : ∀ c' ∈ Ioo 0 c, ∀ a ∈ Ioo 0 m,
      ((c' * a : ℝ) : EReal) ≤ Real.lowerRightDini (β ∘ g) t := fun c' hc' a ha ↦ by
    have hg_ne : Tendsto g (𝓝[>] t) (𝓝[≠] (g t)) :=
      tendsto_nhdsWithin_iff.mpr ⟨htend, (hev_pos a ha.1 ha.2).mono fun _ h ↦ h.2.ne'⟩
    have hcomp_slope : Tendsto (fun s ↦ slope β (g t) (g s)) (𝓝[>] t) (𝓝 c) :=
      hslope_β.comp hg_ne
    refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [hev_pos a ha.1 ha.2, hcomp_slope.eventually (Ioi_mem_nhds hc'.2)]
      with s hs hβs
    rw [EReal.coe_le_coe_iff]
    have hneq : g s - g t ≠ 0 := (sub_pos.mpr hs.2).ne'
    have hmul : slope (β ∘ g) t s = slope β (g t) (g s) * slope g t s := by
      simp only [slope_def_field, Function.comp_def]
      field_simp [hneq]
    rw [hmul]
    exact mul_le_mul hβs.le hs.1.le ha.1.le (hc'.1.trans hβs).le
  refine le_of_forall_lt fun z hz ↦ ?_
  rcases z with _ | _ | r
  · exact (EReal.bot_lt_coe ((c / 2) * (m / 2))).trans_le
      (hev_bound (c / 2) ⟨half_pos hc, half_lt_self hc⟩ (m / 2) ⟨half_pos hm, half_lt_self hm⟩)
  · exact absurd hz (not_lt_of_ge le_top)
  · have hz' : r < c * m := EReal.coe_lt_coe_iff.mp hz
    let δ : ℝ := min (m / 2) ((c * m - r) / (c + m + 1))
    have hδ_pos : 0 < δ := lt_min (half_pos hm) (div_pos (sub_pos.mpr hz') (by positivity))
    let c' : ℝ := max (c / 2) (c - δ)
    let a : ℝ := max (m / 2) (m - δ)
    have hc'_mem : c' ∈ Ioo 0 c := ⟨lt_max_of_lt_left (half_pos hc),
      max_lt (half_lt_self hc) (by linarith)⟩
    have ha_mem : a ∈ Ioo 0 m := ⟨lt_max_of_lt_left (half_pos hm),
      max_lt (half_lt_self hm) (by linarith)⟩
    have hca : r < c' * a := by
      have h1 : c - δ ≤ c' := le_max_right _ _
      have h2 : m - δ ≤ a := le_max_right _ _
      have hδ_le : δ ≤ (c * m - r) / (c + m + 1) := min_le_right _ _
      have hδ_hm : δ ≤ m / 2 := min_le_left _ _
      have hmul_le : (c - δ) * (m - δ) ≤ c' * a :=
        mul_le_mul h1 h2 (by linarith) hc'_mem.1.le
      have hcm_r : δ * (c + m + 1) ≤ c * m - r := (le_div_iff₀ (by positivity)).mp hδ_le
      have h_lin : r < (c - δ) * (m - δ) := by nlinarith [sq_nonneg δ]
      exact h_lin.trans_le hmul_le
    exact (EReal.coe_lt_coe_iff.mpr hca).trans_le (hev_bound c' hc'_mem a ha_mem)

private lemma continuousOn_F_of_p {p : ℝ → ℝ} (hp_cont : ContinuousOn p (Ioi 0))
    (hp_pos : ∀ v > 0, 0 < p v) :
    let F : ℝ → ℝ := fun v ↦ if v ≤ 0 then 0 else min 1 (sInf (p '' Icc (min v 2) 2))
    (∀ v, 0 ≤ F v ∧ F v ≤ 1) ∧ (∀ v > 0, 0 < F v) ∧ (∀ v ∈ Ioc 0 2, F v ≤ p v) ∧
      Monotone F := by
  intro F
  have hcompact_bdd : ∀ v > 0, 0 < sInf (p '' Icc (min v 2) 2) ∧ BddBelow (p '' Icc (min v 2) 2) :=
    fun v hv ↦ by
    have hmin_pos : 0 < min v 2 := lt_min hv zero_lt_two
    have hmin_le : min v 2 ≤ 2 := min_le_right v 2
    have hsub : Icc (min v 2) 2 ⊆ Ioi 0 := fun w hw ↦ hmin_pos.trans_le hw.1
    have hne : (Icc (min v 2) 2).Nonempty := ⟨2, hmin_le, le_rfl⟩
    obtain ⟨wStar, hwStar, hmin⟩ := isCompact_Icc.exists_isMinOn hne (hp_cont.mono hsub)
    have hbdd : BddBelow (p '' Icc (min v 2) 2) := ⟨p wStar, by
      rintro _ ⟨w, hw, rfl⟩; exact hmin hw⟩
    have hpos : p wStar ≤ sInf (p '' Icc (min v 2) 2) :=
      le_csInf (hne.image p) fun _ ⟨w, hw, heq⟩ ↦ heq ▸ hmin hw
    exact ⟨(hp_pos wStar (hsub hwStar)).trans_le hpos, hbdd⟩
  have hF_bounds : ∀ v, 0 ≤ F v ∧ F v ≤ 1 := fun v ↦ by
    dsimp [F]; split_ifs with hv
    · exact ⟨le_rfl, zero_le_one⟩
    · have hlt : 0 < v := not_le.mp hv
      exact ⟨le_min zero_le_one (hcompact_bdd v hlt).1.le, min_le_left _ _⟩
  have hF_pos : ∀ v > 0, 0 < F v := fun v hv ↦ by
    dsimp [F]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd hv h.not_gt)]
    exact lt_min zero_lt_one (hcompact_bdd v hv).1
  have hF_le_p : ∀ v ∈ Ioc 0 2, F v ≤ p v := fun v hv ↦ by
    dsimp [F]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd hv.1 h.not_gt)]
    have hmin_eq : min v 2 = v := min_eq_left hv.2
    rw [hmin_eq]
    have hle_sInf : sInf (p '' Icc v 2) ≤ p v :=
      csInf_le (hmin_eq ▸ (hcompact_bdd v hv.1).2) ⟨v, ⟨le_rfl, hv.2⟩, rfl⟩
    exact (min_le_right _ _).trans hle_sInf
  have hF_mono : Monotone F := fun v₁ v₂ hv₁₂ ↦ by
    rcases le_or_gt v₁ 0 with h1 | h1
    · dsimp [F]; rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h]
      exact (hF_bounds v₂).1
    · have h2 : 0 < v₂ := h1.trans_le hv₁₂
      dsimp [F]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h1 h.not_gt),
        ite_eq_right_iff.mpr (fun h ↦ absurd h2 h.not_gt)]
      refine min_le_min le_rfl (csInf_le_csInf (hcompact_bdd v₁ h1).2
        (Set.Nonempty.image p ⟨2, min_le_right _ _, le_rfl⟩)
        (image_mono (Icc_subset_Icc_left (min_le_min hv₁₂ le_rfl))))
  exact ⟨hF_bounds, hF_pos, hF_le_p, hF_mono⟩

/-- **Theorem 2 ($C^1$ Rescaling Comparison Rate, Lin–Sontag–Wang Technique)**: under
`IsInterconnectedISSfSubsystems` and the small-gain condition `∀ r > 0, ϕ₁ (ϕ₂ r) < r`, there
exist a composite barrier `h` and gain `γ` as in `thm2_repaired_smallGain_invariant`, together with
a `C^1` strictly increasing extended class-$\mathcal{K}_\infty$ rescaling `β : ℝ → ℝ`
(`ContDiff ℝ 1 β`) and an extended class-$\mathcal{K}$ comparison rate `alphaTilde : ℝ → ℝ`
(`IsExtendedClassK alphaTilde`) such that along every controlled solution `x` on `[t₀, T)`,
whenever `h (x t) < 0` and `h (x t) ≤ -γ ‖u t‖`,
`(-alphaTilde (h (x t)) : EReal) ≤ Real.lowerRightDini (β ∘ h ∘ x) t` (and symmetrically
`(-αHat (β (h (x t))) : EReal) ≤ Real.lowerRightDini (β ∘ h ∘ x) t` for
`αHat = alphaTilde ∘ hβ.orderIso.symm`). -/
theorem thm2_smoothed_comparison_rate
    {f₁ : E₁ → E₂ → U₁ → E₁} {f₂ : E₁ → E₂ → U₂ → E₂}
    {h₁ : E₁ → ℝ} {h₂ : E₂ → ℝ} {α₁ α₂ ϕ₁ ϕ₂ γ₁ γ₂ : ℝ → ℝ}
    (hsub : IsInterconnectedISSfSubsystems f₁ f₂ h₁ h₂ α₁ α₂ ϕ₁ ϕ₂ γ₁ γ₂)
    (hsg : ∀ r > 0, ϕ₁ (ϕ₂ r) < r) :
    ∃ (φ : ℝ → ℝ) (h : E₁ × E₂ → ℝ) (γ β alphaTilde αHat : ℝ → ℝ),
      IsExtendedClassKInf φ ∧ (∀ x, h x = min (φ (h₁ x.1)) (h₂ x.2)) ∧
      (∀ r, γ r = -φ (-γ₁ r) + γ₂ r) ∧
      Continuous h ∧ ODE.IsClassK γ ∧ ContDiff ℝ 1 β ∧
      IsExtendedClassKInf β ∧ IsExtendedClassK alphaTilde ∧ IsExtendedClassK αHat ∧
      ∀ {u : ℝ → U₁ × U₂} {t₀ T : ℝ} {x₀ : E₁ × E₂} {x : ℝ → E₁ × E₂},
        IsControlledODESolOn (interconnectedField f₁ f₂) u t₀ (Ico t₀ T) x₀ x →
        ∀ t ∈ Ico t₀ T, h (x t) < 0 → h (x t) ≤ -γ ‖u t‖ →
          ((-alphaTilde (h (x t)) : ℝ) : EReal) ≤ Real.lowerRightDini (β ∘ h ∘ x) t ∧
          ((-αHat (β (h (x t))) : ℝ) : EReal) ≤ Real.lowerRightDini (β ∘ h ∘ x) t := by
  rcases hsub with ⟨hh₁, hh₂, hα₁, hα₂, hϕ₁, hϕ₂, hγ₁, hγ₂, hcond₁, hcond₂⟩
  obtain ⟨φ, hφ_odd, hφ_k, hφ_cd, hφ_deriv, hφ_pos, _⟩ := lemma4_odd_smallGain_sep hϕ₁ hϕ₂ hsg
  let h : E₁ × E₂ → ℝ := fun x ↦ min (φ (h₁ x.1)) (h₂ x.2)
  let γ : ℝ → ℝ := fun r ↦ -φ (-γ₁ r) + γ₂ r
  let φInv := hφ_k.orderIso.symm
  let μ : ℝ → ℝ := fun r ↦ min (-deriv φ (φInv r) * α₁ (φInv r)) (-α₂ r)
  let p : ℝ → ℝ := fun v ↦ μ (-v)
  have hh_cont : Continuous h :=
    (hφ_k.isExtendedClassK.continuous.comp (hh₁.continuous.comp continuous_fst)).min
      (hh₂.continuous.comp continuous_snd)
  have hp_cont : ContinuousOn p (Ioi 0) := by
    have hφInv_cont : Continuous φInv := hφ_k.symm_isExtendedClassKInf.isExtendedClassK.continuous
    have hmap : MapsTo (fun v : ℝ ↦ φInv (-v)) (Ioi 0) {0}ᶜ := fun v hv ↦ by
      have hneg : φInv (-v) < 0 := by
        simpa only [φInv, hφ_k.symm_zero] using
          hφ_k.orderIso.symm.strictMono (neg_lt_zero.mpr hv)
      exact hneg.ne
    have hder_cont : ContinuousOn (fun v ↦ deriv φ (φInv (-v))) (Ioi 0) :=
      (continuousOn_deriv_compl_zero hφ_cd).comp
        (hφInv_cont.comp continuous_neg).continuousOn hmap
    exact continuous_min.comp_continuousOn ((hder_cont.neg.mul
      (hα₁.continuous.comp (hφInv_cont.comp continuous_neg)).continuousOn).prodMk
      (hα₂.continuous.comp continuous_neg).continuousOn.neg)
  have hp_pos : ∀ v > 0, 0 < p v := fun v hv ↦ by
    have hneg : φInv (-v) < 0 := by
      simpa only [φInv, hφ_k.symm_zero] using hφ_k.orderIso.symm.strictMono (neg_lt_zero.mpr hv)
    exact lt_min (by nlinarith [hφ_deriv (φInv (-v)) hneg.ne, hα₁.neg_of_neg hneg])
      (neg_pos.mpr (hα₂.neg_of_neg (neg_lt_zero.mpr hv)))
  let F : ℝ → ℝ := fun v ↦ if v ≤ 0 then 0 else min 1 (sInf (p '' Icc (min v 2) 2))
  obtain ⟨hF_bounds, hF_pos, hF_le_p, hF_mono⟩ := continuousOn_F_of_p hp_cont hp_pos
  have hint_F : ∀ a b : ℝ, IntervalIntegrable F volume a b := fun a b ↦
    hF_mono.intervalIntegrable
  let G : ℝ → ℝ := fun v ↦ if v ≤ 0 then 0 else (v / (1 + v)) * ∫ u in (1 / 2 : ℝ)..1, F (v * u)
  have hG_zero : G 0 = 0 := by simp [G]
  have hG_pos : ∀ v > 0, 0 < G v := fun v hv ↦ by
    dsimp [G]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd hv h.not_gt)]
    have hi : 0 < ∫ u in (1 / 2 : ℝ)..1, F (v * u) := by
      have hlo : (1 / 2 : ℝ) * F (v / 2) ≤ ∫ u in (1 / 2 : ℝ)..1, F (v * u) := by
        have hle := intervalIntegral.integral_mono_on (by norm_num : (1 / 2 : ℝ) ≤ 1)
          (intervalIntegrable_const (μ := MeasureTheory.volume))
          (hF_mono.comp (monotone_id.const_mul hv.le) |>.intervalIntegrable)
          fun u hu ↦ hF_mono (show v / 2 ≤ v * id u by dsimp; nlinarith [hu.1, hv])
        rw [intervalIntegral.integral_const, smul_eq_mul] at hle
        dsimp only [Function.comp_def, id_eq] at hle
        linarith
      exact lt_of_lt_of_le (mul_pos (by norm_num) (hF_pos (v / 2) (half_pos hv))) hlo
    exact mul_pos (div_pos hv (by positivity)) hi
  have hG_nonneg : ∀ v, 0 ≤ G v := fun v ↦ by
    rcases le_or_gt v 0 with hv | hv
    · dsimp [G]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hv h]
    · exact (hG_pos v hv).le
  have hG_le_p : ∀ v ∈ Ioc 0 2, G v ≤ p v := fun v hv ↦ by
    dsimp [G]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd hv.1 h.not_gt)]
    have hi_le : ∫ u in (1 / 2 : ℝ)..1, F (v * u) ≤ F v := by
      have h1 := intervalIntegral.integral_mono_on (by norm_num : (1 / 2 : ℝ) ≤ 1)
        (hF_mono.comp (monotone_id.const_mul hv.1.le) |>.intervalIntegrable)
        (intervalIntegrable_const (μ := MeasureTheory.volume))
        fun u hu ↦ hF_mono (show v * id u ≤ v by dsimp; nlinarith [hv.1, hu.2])
      have h2 : ∫ _ in (1 / 2 : ℝ)..1, F v = (1 / 2 : ℝ) * F v := by
        simp [intervalIntegral.integral_const, smul_eq_mul]; norm_num
      dsimp only [Function.comp_def, id_eq] at h1
      linarith [(hF_bounds v).1]
    have hfrac : v / (1 + v) ≤ 1 := (div_le_one (by linarith [hv.1])).mpr (by linarith [hv.1])
    have hi_nn : 0 ≤ ∫ u in (1 / 2 : ℝ)..1, F (v * u) :=
      intervalIntegral.integral_nonneg (by norm_num) fun u _ ↦ (hF_bounds _).1
    exact (mul_le_of_le_one_left hi_nn hfrac).trans (hi_le.trans (hF_le_p v hv))
  have hG_strictMono : StrictMonoOn G (Ici 0) := fun v₁ hv₁ v₂ hv₂ hv₁₂ ↦ by
    rcases eq_or_lt_of_le (mem_Ici.mp hv₁) with rfl | hv₁_pos
    · rw [hG_zero]; exact hG_pos v₂ hv₁₂
    · have hv₂_pos : 0 < v₂ := hv₁_pos.trans hv₁₂
      dsimp [G]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd hv₁_pos h.not_gt),
        ite_eq_right_iff.mpr (fun h ↦ absurd hv₂_pos h.not_gt)]
      have hfrac : v₁ / (1 + v₁) < v₂ / (1 + v₂) := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
      have hi_le : ∫ u in (1 / 2 : ℝ)..1, F (v₁ * u) ≤ ∫ u in (1 / 2 : ℝ)..1, F (v₂ * u) :=
        intervalIntegral.integral_mono_on (by norm_num)
          (hF_mono.comp (monotone_id.const_mul hv₁_pos.le) |>.intervalIntegrable)
          (hF_mono.comp (monotone_id.const_mul hv₂_pos.le) |>.intervalIntegrable)
          fun u hu ↦ hF_mono (mul_le_mul_of_nonneg_right hv₁₂.le (by linarith [hu.1]))
      have hi₂_pos : 0 < ∫ u in (1 / 2 : ℝ)..1, F (v₂ * u) := by
        have h1 : (1 / 2 : ℝ) * F (v₂ / 2) ≤ ∫ u in (1 / 2 : ℝ)..1, F (v₂ * u) := by
          have hle := intervalIntegral.integral_mono_on (by norm_num : (1 / 2 : ℝ) ≤ 1)
            (intervalIntegrable_const (μ := MeasureTheory.volume))
            (hF_mono.comp (monotone_id.const_mul hv₂_pos.le) |>.intervalIntegrable)
            fun u hu ↦ hF_mono (show v₂ / 2 ≤ v₂ * id u by dsimp; nlinarith [hu.1, hv₂_pos])
          rw [intervalIntegral.integral_const, smul_eq_mul] at hle
          dsimp only [Function.comp_def, id_eq] at hle
          linarith
        exact lt_of_lt_of_le (mul_pos (by norm_num) (hF_pos (v₂ / 2) (half_pos hv₂_pos))) h1
      exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hfrac hi_le
        (div_nonneg hv₁_pos.le (by positivity)) hi₂_pos
  have hG_cont : ContinuousOn G (Ici 0) := fun v hv ↦ by
    rcases eq_or_lt_of_le (mem_Ici.mp hv) with rfl | hv_pos
    · rw [ContinuousWithinAt, hG_zero, Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      refine ⟨ε, hε, fun s hs hs_dist ↦ ?_⟩
      have hs0 : 0 ≤ s := mem_Ici.mp hs
      have hs_lt : s < ε := by simpa only [Real.dist_eq, sub_zero, abs_of_nonneg hs0] using hs_dist
      have hG_le_s : G s ≤ s := by
        rcases eq_or_lt_of_le hs0 with rfl | hs_pos
        · simp [hG_zero]
        · dsimp [G]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd hs_pos h.not_gt)]
          have hi_le : ∫ u in (1 / 2 : ℝ)..1, F (s * u) ≤ 1 := by
            have h1 := intervalIntegral.integral_mono_on (by norm_num : (1 / 2 : ℝ) ≤ 1)
              (hF_mono.comp (monotone_id.const_mul hs_pos.le) |>.intervalIntegrable)
              (intervalIntegrable_const (μ := MeasureTheory.volume)) fun u _ ↦ (hF_bounds _).2
            have h2 : (∫ _ in (1 / 2 : ℝ)..1, (1 : ℝ)) = 1 / 2 := by
              simp [intervalIntegral.integral_const, smul_eq_mul]; norm_num
            dsimp only [Function.comp_def, id_eq] at h1
            linarith
          have hs_div : s / (1 + s) ≤ s := div_le_self hs0 (by linarith)
          have hmul : (s / (1 + s)) * ∫ u in (1 / 2 : ℝ)..1, F (s * u) ≤ s / (1 + s) :=
            mul_le_of_le_one_right (div_nonneg hs0 (by positivity)) hi_le
          linarith
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hG_nonneg s)]
      exact hG_le_s.trans_lt hs_lt
    · let K : ℝ → ℝ := fun s ↦ ∫ w in (s / 2)..s, F w
      have hK_cont : ContinuousAt K v := by
        rw [Metric.continuousAt_iff]
        intro ε hε
        refine ⟨ε / 2, half_pos hε, fun s hs_dist ↦ ?_⟩
        have hadj1 := intervalIntegral.integral_add_adjacent_intervals
          (hint_F (v / 2) (s / 2)) (hint_F (s / 2) s)
        have hadj2 := intervalIntegral.integral_add_adjacent_intervals
          (hint_F (v / 2) v) (hint_F v s)
        have hdiff : K s - K v = (∫ w in v..s, F w) - ∫ w in (v / 2)..(s / 2), F w := by
          dsimp [K]; linarith
        have hn1 : |∫ w in v..s, F w| ≤ 1 * |s - v| := by
          simpa only [Real.norm_eq_abs] using
            intervalIntegral.norm_integral_le_of_norm_le_const (f := F) (C := 1) (a := v) (b := s)
              fun w _ ↦ by
                rw [Real.norm_eq_abs, abs_of_nonneg (hF_bounds w).1]; exact (hF_bounds w).2
        have hn2 : |∫ w in (v / 2)..(s / 2), F w| ≤ 1 * |(s / 2) - (v / 2)| := by
          simpa only [Real.norm_eq_abs] using
            intervalIntegral.norm_integral_le_of_norm_le_const (f := F) (C := 1)
              (a := v / 2) (b := s / 2) fun w _ ↦ by
                rw [Real.norm_eq_abs, abs_of_nonneg (hF_bounds w).1]; exact (hF_bounds w).2
        have hhalf : |(s / 2) - (v / 2)| = |s - v| / 2 := by
          rw [show s / 2 - v / 2 = (s - v) / 2 by ring, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
        rw [Real.dist_eq] at hs_dist ⊢
        have htri : |K s - K v| ≤ |∫ w in v..s, F w| + |∫ w in (v / 2)..(s / 2), F w| := by
          rw [hdiff]; exact abs_sub _ _
        linarith
      have hev : G =ᶠ[𝓝 v] fun s ↦ (s / (1 + s)) * (s⁻¹ * K s) := by
        filter_upwards [Ioi_mem_nhds hv_pos] with s (hs : 0 < s)
        dsimp [G]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd hs h.not_gt)]
        have hsub := intervalIntegral.integral_comp_mul_left (f := F) (a := (1 / 2 : ℝ)) (b := 1)
          hs.ne'
        rw [mul_one, show s * (1 / 2 : ℝ) = s / 2 by ring, smul_eq_mul] at hsub
        exact congrArg ((s / (1 + s)) * ·) hsub
      have hcont_rhs : ContinuousAt (fun s : ℝ ↦ (s / (1 + s)) * (s⁻¹ * K s)) v :=
        ((continuousAt_id.div (continuousAt_const.add continuousAt_id)
          (ne_of_gt (by positivity : (0 : ℝ) < 1 + v))).mul
          ((continuousAt_inv₀ hv_pos.ne').mul hK_cont))
      exact (hcont_rhs.congr hev.symm).continuousWithinAt
  have hG_classK : ODE.IsClassK G := ⟨hG_cont, hG_zero, hG_strictMono⟩
  let alphaTilde : ℝ → ℝ := oddExtension G
  have halphaTilde_k : IsExtendedClassK alphaTilde := isExtendedClassK_oddExtension hG_classK
  let m : ℝ → ℝ := fun v ↦ min 1 (p (max v 1))
  have hm_cont : Continuous m := continuous_const.min
    (hp_cont.comp_continuous (continuous_id.max continuous_const) fun v ↦
      zero_lt_one.trans_le (le_max_right v 1))
  have hm_pos : ∀ v, 0 < m v := fun v ↦
    lt_min zero_lt_one (hp_pos _ (zero_lt_one.trans_le (le_max_right v 1)))
  have hm_le : ∀ v ≥ (1 : ℝ), m v ≤ p v := fun v hv ↦ by
    dsimp [m]; rw [max_eq_left hv]; exact min_le_right _ _
  let η : ℝ → ℝ := fun s ↦ 1 + max 0 (min 1 (-s - 1)) * (G (max (-s) 0) / m (-s))
  have hη_cont : Continuous η := by
    have hG_max_cont : Continuous (fun s : ℝ ↦ G (max (-s) 0)) :=
      hG_cont.comp_continuous (continuous_neg.max continuous_const) fun s ↦ le_max_right (-s) 0
    have hclamp : Continuous (fun s : ℝ ↦ max 0 (min 1 (-s - 1))) :=
      continuous_const.max (continuous_const.min (continuous_neg.sub continuous_const))
    exact continuous_const.add
      (hclamp.mul (hG_max_cont.div (hm_cont.comp continuous_neg) fun s ↦ (hm_pos (-s)).ne'))
  have hη_ge_one : ∀ s, 1 ≤ η s := fun s ↦ by
    have h1 : 0 ≤ max 0 (min 1 (-s - 1)) := le_max_left _ _
    have h2 : 0 ≤ G (max (-s) 0) / m (-s) :=
      div_nonneg (hG_nonneg _) (hm_pos (-s)).le
    dsimp [η]; linarith [mul_nonneg h1 h2]
  let β : ℝ → ℝ := fun r ↦ ∫ u in (0 : ℝ)..r, η u
  have hβ_deriv : ∀ r, HasDerivAt β (η r) r := fun r ↦
    intervalIntegral.integral_hasDerivAt_right (hη_cont.intervalIntegrable 0 r)
      (hη_cont.stronglyMeasurableAtFilter _ _) hη_cont.continuousAt
  have hβ_cd : ContDiff ℝ 1 β := contDiff_one_iff_deriv.mpr
    ⟨fun r ↦ (hβ_deriv r).differentiableAt,
      by simpa only [show deriv β = η from funext fun r ↦ (hβ_deriv r).deriv] using hη_cont⟩
  have hβ_strictMono : StrictMono β :=
    strictMono_of_deriv_pos fun r ↦ by
      rw [(hβ_deriv r).deriv]; exact zero_lt_one.trans_le (hη_ge_one r)
  have hβ_zero : β 0 = 0 := by simp [β]
  have hβ_top : Tendsto β atTop atTop :=
    tendsto_atTop_mono' atTop (eventually_ge_atTop (0 : ℝ) |>.mono fun r hr ↦ by
      have hi := intervalIntegral.integral_mono_on hr
        (intervalIntegrable_const (μ := MeasureTheory.volume))
        (hη_cont.intervalIntegrable 0 r) fun s _ ↦ hη_ge_one s
      simp only [id_eq]
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one] at hi
      exact hi) tendsto_id
  have hβ_bot : Tendsto β atBot atBot :=
    tendsto_atBot_mono' atBot (eventually_le_atBot (0 : ℝ) |>.mono fun r hr ↦ by
      have hi := intervalIntegral.integral_mono_on hr
        (intervalIntegrable_const (μ := MeasureTheory.volume))
        (hη_cont.intervalIntegrable r 0) fun s _ ↦ hη_ge_one s
      simp only [id_eq]
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hi
      dsimp [β]
      rw [intervalIntegral.integral_symm r 0]
      linarith) tendsto_id
  have hβ_kInf : IsExtendedClassKInf β :=
    ⟨⟨hβ_cd.continuous, hβ_zero, hβ_strictMono⟩, hβ_top, hβ_bot⟩
  let αHat : ℝ → ℝ := alphaTilde ∘ hβ_kInf.orderIso.symm
  have hαHat_k : IsExtendedClassK αHat :=
    halphaTilde_k.comp hβ_kInf.symm_isExtendedClassKInf.isExtendedClassK
  have hη_mul_ge : ∀ s < 0, -alphaTilde s ≤ η s * μ s := fun s hs ↦ by
    have hns : 0 < -s := neg_pos.mpr hs
    have halphaTilde_eq : -alphaTilde s = G (-s) := by
      dsimp [alphaTilde]; rw [oddExtension_of_neg hs, neg_neg]
    have hμ_eq : μ s = p (-s) := by dsimp [p]; rw [neg_neg]
    rw [halphaTilde_eq, hμ_eq]
    rcases le_or_gt (-s) 2 with hle2 | hgt2
    · exact (hG_le_p (-s) ⟨hns, hle2⟩).trans
        (le_mul_of_one_le_left (hp_pos _ hns).le (hη_ge_one s))
    · have hge1 : 1 ≤ -s - 1 := by linarith
      have hclamp1 : max 0 (min 1 (-s - 1)) = 1 := by
        rw [min_eq_left hge1, max_eq_right zero_le_one]
      have hmax0 : max (-s) 0 = -s := max_eq_left hns.le
      have hη_ge_rat : G (-s) / m (-s) ≤ η s := by
        dsimp [η]; rw [hclamp1, hmax0, one_mul]; linarith
      have hm_le_p : m (-s) ≤ p (-s) := hm_le (-s) (by linarith)
      have hdiv_ge : G (-s) ≤ (G (-s) / m (-s)) * p (-s) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (hm_pos (-s))]
        exact mul_le_mul_of_nonneg_left hm_le_p (hG_nonneg (-s))
      exact hdiv_ge.trans (mul_le_mul_of_nonneg_right hη_ge_rat (hp_pos (-s) hns).le)
  refine ⟨φ, h, γ, β, alphaTilde, αHat, hφ_k, fun _ ↦ rfl, fun _ ↦ rfl, hh_cont,
    composite_gain_isClassK hφ_k hγ₁ hγ₂, hβ_cd, hβ_kInf, halphaTilde_k, hαHat_k,
    fun {u t₀ T x₀ x} hx t ht ht_neg ht_le ↦ ?_⟩
  obtain ⟨hμ_pos_t, hdini_t⟩ := thm2_dini_barrier_ineq_of_sep
    ⟨hh₁, hh₂, hα₁, hα₂, hϕ₁, hϕ₂, hγ₁, hγ₂, hcond₁, hcond₂⟩
    hφ_odd hφ_k hφ_cd hφ_deriv hφ_pos (hx := hx) ht ht_neg ht_le
  have hsol := isControlledODESolOn_interconnectedField_iff.mp hx
  have hIci_sub : Ico t₀ T ∈ 𝓝[Ici t] t := by
    refine mem_of_superset (inter_mem_nhdsWithin (Ici t) (Iio_mem_nhds ht.2)) fun s hs ↦ ?_
    exact ⟨ht.1.trans hs.1, hs.2⟩
  have hcont_g : ContinuousWithinAt (fun s ↦ h (x s)) (Ici t) t :=
    hh_cont.continuousAt.comp_continuousWithinAt ((hsol.1 t ht).mono_of_mem_nhdsWithin hIci_sub)
  have h_comp := lowerRightDini_comp_of_hasDerivAt_pos hcont_g (hβ_deriv (h (x t)))
    (zero_lt_one.trans_le (hη_ge_one (h (x t)))) hμ_pos_t hdini_t
  have hle1 : ((-alphaTilde (h (x t)) : ℝ) : EReal) ≤ Real.lowerRightDini (β ∘ h ∘ x) t :=
    (EReal.coe_le_coe_iff.mpr (hη_mul_ge (h (x t)) ht_neg)).trans h_comp
  have h_eq : αHat (β (h (x t))) = alphaTilde (h (x t)) := by
    dsimp [αHat]; rw [← hβ_kInf.orderIso_apply, hβ_kInf.orderIso.symm_apply_apply]
  exact ⟨hle1, by rwa [h_eq]⟩

/-- **Remark 1 (Trajectory Envelope Form)**: along any subsystem trajectory `x₁` solving
$\dot{x}_1 = f_1(x_1, x_2, u_1)$ on `[t₀, T)` with bounded violation `max 0 (-h₂ (x₂ t)) ≤ M₂` and
bounded input `‖u₁ t‖ ≤ M₁`, if `x₁ t₀ ∈ safetySet h₁ (max (ϕ₁ M₂) (γ₁ M₁))` then
`x₁ t ∈ safetySet h₁ (max (ϕ₁ M₂) (γ₁ M₁))` for all `t ∈ [t₀, T)` (and symmetrically for the
`x₂`-subsystem via `IsInterconnectedISSfSubsystems.symm`). -/
theorem remark1_subsystem_safety_invariance
    {f₁ : E₁ → E₂ → U₁ → E₁} {f₂ : E₁ → E₂ → U₂ → E₂}
    {h₁ : E₁ → ℝ} {h₂ : E₂ → ℝ} {α₁ α₂ ϕ₁ ϕ₂ γ₁ γ₂ : ℝ → ℝ}
    (hsub : IsInterconnectedISSfSubsystems f₁ f₂ h₁ h₂ α₁ α₂ ϕ₁ ϕ₂ γ₁ γ₂)
    {t₀ T M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    {x₁ : ℝ → E₁} {x₂ : ℝ → E₂} {u₁ : ℝ → U₁} {x₁₀ : E₁}
    (hx₁ : IsControlledODESolOn (fun z p ↦ f₁ z p.1 p.2) (fun t ↦ (x₂ t, u₁ t))
      t₀ (Ico t₀ T) x₁₀ x₁)
    (hx₂ : ∀ t ∈ Ico t₀ T, max 0 (-h₂ (x₂ t)) ≤ M₂)
    (hu₁ : ∀ t ∈ Ico t₀ T, ‖u₁ t‖ ≤ M₁)
    (hx₁₀ : x₁₀ ∈ safetySet h₁ (max (ϕ₁ M₂) (γ₁ M₁))) :
    ∀ t ∈ Ico t₀ T, x₁ t ∈ safetySet h₁ (max (ϕ₁ M₂) (γ₁ M₁)) := by
  rcases hsub with ⟨hh₁, _, hα₁, _, hϕ₁, _, hγ₁, _, hcond₁, _⟩
  let c : ℝ := max (ϕ₁ M₂) (γ₁ M₁)
  have hc_nn : 0 ≤ c := le_max_of_le_right (hγ₁.nonneg hM₁)
  intro t ht
  by_contra hnot
  rw [mem_safetySet_iff, not_le] at hnot
  let A : Set ℝ := {s ∈ Icc t₀ t | h₁ (x₁ s) + c ≤ (h₁ (x₁ t) + c) / 2}
  have hIcc_sub : Icc t₀ t ⊆ Ico t₀ T := Icc_subset_Ico_right ht.2
  have hcomp_cont : ContinuousOn (fun s ↦ h₁ (x₁ s) + c) (Icc t₀ t) :=
    (hh₁.continuous.comp_continuousOn (hx₁.1.mono hIcc_sub)).add continuousOn_const
  have hA_closed : IsClosed A := hcomp_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hA_ne : A.Nonempty := ⟨t, right_mem_Icc.mpr ht.1, by linarith⟩
  have hA_bdd : BddBelow A := ⟨t₀, fun _ hs ↦ hs.1.1⟩
  let τ : ℝ := sInf A
  have hτ_mem : τ ∈ A := hA_closed.csInf_mem hA_ne hA_bdd
  have hτ_gt : t₀ < τ := lt_of_le_of_ne hτ_mem.1.1 fun heq ↦ by
    have h0 := hτ_mem.2
    rw [← heq, hx₁.2.1] at h0
    linarith [mem_safetySet_iff.mp hx₁₀]
  have hτ_Ico : τ ∈ Ico t₀ T := hIcc_sub hτ_mem.1
  have hτ_lt_negc : h₁ (x₁ τ) < -c := by linarith [hτ_mem.2]
  have hτ_neg : h₁ (x₁ τ) < 0 := by linarith
  have hτ_bound : h₁ (x₁ τ) ≤ -max (ϕ₁ (max 0 (-h₂ (x₂ τ)))) (γ₁ ‖u₁ τ‖) := by
    have h1 : ϕ₁ (max 0 (-h₂ (x₂ τ))) ≤ ϕ₁ M₂ :=
      hϕ₁.isClassK.monotoneOn (le_max_left _ _) hM₂ (hx₂ τ hτ_Ico)
    have h2 : γ₁ ‖u₁ τ‖ ≤ γ₁ M₁ := hγ₁.monotoneOn (norm_nonneg (u₁ τ)) hM₁ (hu₁ τ hτ_Ico)
    linarith [max_le_max h1 h2]
  have hderiv_pos : 0 < fderiv ℝ h₁ (x₁ τ) (f₁ (x₁ τ) (x₂ τ) (u₁ τ)) :=
    lt_of_lt_of_le (neg_pos.mpr (hα₁.neg_of_neg hτ_neg)) (hcond₁ _ _ _ hτ_bound)
  have hx_deriv : HasDerivWithinAt (h₁ ∘ x₁)
      (fderiv ℝ h₁ (x₁ τ) (f₁ (x₁ τ) (x₂ τ) (u₁ τ))) (Ico t₀ T) τ :=
    (hh₁.differentiable one_ne_zero (x₁ τ)).hasFDerivAt.comp_hasDerivWithinAt τ
      (hx₁.2.2 τ hτ_Ico)
  have h_slope : Tendsto (fun s ↦ slope (h₁ ∘ x₁) τ s) (𝓝[Ioo t₀ τ] τ)
      (𝓝 (fderiv ℝ h₁ (x₁ τ) (f₁ (x₁ τ) (x₂ τ) (u₁ τ)))) := by
    have hmono : HasDerivWithinAt (h₁ ∘ x₁)
        (fderiv ℝ h₁ (x₁ τ) (f₁ (x₁ τ) (x₂ τ) (u₁ τ))) (Ioo t₀ τ) τ :=
      hx_deriv.mono fun _ hs ↦ ⟨hs.1.le, hs.2.le.trans_lt hτ_Ico.2⟩
    rw [hasDerivWithinAt_iff_tendsto_slope] at hmono
    exact hmono.mono_left (nhdsWithin_mono τ fun _ hs ↦ ⟨hs, ne_of_lt hs.2⟩)
  have hIoo_ne : (𝓝[Ioo t₀ τ] τ).NeBot := by
    rw [nhdsWithin_Ioo_eq_nhdsLT hτ_gt]; infer_instance
  obtain ⟨s, hs_slope, hs_mem⟩ :=
    ((h_slope.eventually (Ioi_mem_nhds hderiv_pos)).and self_mem_nhdsWithin).exists
  have hs_lt : h₁ (x₁ s) < h₁ (x₁ τ) := by
    rw [slope_def_field, lt_div_iff_of_neg (sub_neg.mpr hs_mem.2), zero_mul] at hs_slope
    dsimp only [Function.comp_def] at hs_slope
    linarith
  have hs_in_A : s ∈ A :=
    ⟨⟨hs_mem.1.le, hs_mem.2.le.trans hτ_mem.1.2⟩, by linarith [hτ_mem.2]⟩
  exact not_lt_of_ge (csInf_le hA_bdd hs_in_A) hs_mem.2

/-- **Remark 1 (Direct Reduction to `IsISSfBarrier` / Theorem 1)**: whenever subsystem 1's
interconnection term satisfies `max 0 (-h₂ x₂) ≤ ψ ‖x₂‖` for some `ψ ∈ \mathcal{K}`, the
`x₁`-subsystem with augmented input `(x₂, u₁) : E₂ × U₁` is literally an `IsISSfBarrier` system
with gain `fun r ↦ max (ϕ₁ (ψ r)) (γ₁ r)`. -/
theorem remark1_subsystem_isISSfBarrier
    {f₁ : E₁ → E₂ → U₁ → E₁} {f₂ : E₁ → E₂ → U₂ → E₂}
    {h₁ : E₁ → ℝ} {h₂ : E₂ → ℝ} {α₁ α₂ ϕ₁ ϕ₂ γ₁ γ₂ ψ : ℝ → ℝ}
    (hsub : IsInterconnectedISSfSubsystems f₁ f₂ h₁ h₂ α₁ α₂ ϕ₁ ϕ₂ γ₁ γ₂)
    (hψ : ODE.IsClassK ψ) (hbound : ∀ x₂ : E₂, max 0 (-h₂ x₂) ≤ ψ ‖x₂‖) :
    IsISSfBarrier (fun x₁ (w : E₂ × U₁) ↦ f₁ x₁ w.1 w.2) h₁
      (fun r ↦ max (ϕ₁ (ψ r)) (γ₁ r)) α₁ := by
  rcases hsub with ⟨hh₁, _, hα₁, _, hϕ₁, _, hγ₁, _, hcond₁, _⟩
  refine ⟨hh₁, ⟨?_, ?_, ?_⟩, hα₁, fun x₁ w hle ↦ ?_⟩
  · exact continuous_max.comp_continuousOn
      ((hϕ₁.isClassK.continuousOn.comp hψ.continuousOn fun _ hr ↦ hψ.nonneg hr).prodMk
        hγ₁.continuousOn)
  · simp [hψ.map_zero, hϕ₁.isClassK.map_zero, hγ₁.map_zero]
  · intro a ha b hb hab
    have hlt1 : ϕ₁ (ψ a) < ϕ₁ (ψ b) :=
      hϕ₁.isClassK.strictMonoOn (hψ.nonneg ha) (hψ.nonneg hb) (hψ.strictMonoOn ha hb hab)
    have hlt2 : γ₁ a < γ₁ b := hγ₁.strictMonoOn ha hb hab
    exact max_lt_max hlt1 hlt2
  · have h1 : ϕ₁ (max 0 (-h₂ w.1)) ≤ ϕ₁ (ψ ‖w‖) :=
      hϕ₁.isClassK.monotoneOn (le_max_left _ _) (hψ.nonneg (norm_nonneg w))
        ((hbound w.1).trans (hψ.monotoneOn (norm_nonneg w.1) (norm_nonneg w) (norm_fst_le w)))
    have h2 : γ₁ ‖w.2‖ ≤ γ₁ ‖w‖ :=
      hγ₁.monotoneOn (norm_nonneg w.2) (norm_nonneg w) (norm_snd_le w)
    exact hcond₁ x₁ w.1 w.2 (hle.trans (neg_le_neg (max_le_max h1 h2)))

end Theorem2

end Papers.arxiv_2011_09173

