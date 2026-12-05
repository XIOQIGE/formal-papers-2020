module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonid Zelenko, "Criterion of holomorphy
   with respect to a coupling constant of continuous functions of a perturbed self-adjoint
   operator", arXiv:2012.01070v1, https://arxiv.org/abs/2012.01070v1. Original paper copyright (c)
   2020 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_01070.BorelBTB
public import Papers.arxiv_2012_01070.Defs
public import Papers.arxiv_2012_01070.GammaTransformer
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Function.Lp.AbsolutelyContinuous
import TauCeti.MeasureTheory.Function.Lp.One

/-!
# Rank-One Transformer Formulas (`arXiv:2012.01070`)

Formalization of `lGmep`, `rprGmep`, and `prGmR` (lines 733–850) of Leonid Zelenko,
*Criterion of holomorphy with respect to a coupling constant of continuous functions of a
perturbed self-adjoint operator* (`arXiv:2012.01070v1`).

## Contents

- **Part 1 (Condition `(A)` helpers)**: measure-change, bounded-density domination, and
  `L∞(ℝ) → L∞(ℝ, ρ)` / `L∞(ℝ) → L²(ℝ, ρ)` embeddings under `ρ ≪ volume` and
  `btbDensity ρ ∈ L∞(ℝ)`.
- **Part 2 (Embedding `J` and adjoint `M_{\tilde\rho}`)**: bounded embedding
  `embedL2ToRho : L²(ℝ) →L[ℂ] L²(ℝ, ρ)`, its adjoint `mulDensityToL2 : L²(ℝ, ρ) →L[ℂ] L²(ℝ)`,
  intertwining with `L∞(ℝ)` multipliers, and `mulConjDensityToL2` (`M_{\bar r \tilde\rho}`).
- **Part 3 (Rank-one transformer formulas `lGmep`, `rprGmep`, `prGmR`)**:
  - `gammaReg_rankOne_ae_rho` & `gammaReg_rankOne_ae`: integral kernel of `Γ_ε R` (`lGmep`).
  - `gammaReg_rankOne_eq`: factorization `Γ_ε R = -2πi J M_{r₂} P_{+,ε} M_{\bar r₁ \tilde\rho}`
    (`rprGmep`).
  - `memDomGamma_rankOne` & `gammaLim_rankOne_eq`: `R ∈ Dom(Γ)` and
    `Γ R = -2πi J M_{r₂} P_+ M_{\bar r₁ \tilde\rho}` (`prGmR`).
-/

public section

noncomputable section

open scoped ComplexInnerProductSpace ENNReal Topology
open Complex ContinuousLinearMap Filter InnerProductSpace MeasureTheory Set

namespace Papers.arxiv_2012_01070

/-! ### Part 1: Condition `(A)` Helpers and `L∞` Embeddings -/

section ConditionAHelpers

private lemma btbDensity_eq_zero_of_rnDeriv_eq_zero {ρ : Measure ℝ} {t : ℝ}
    (ht : ρ.rnDeriv volume t = 0) : btbDensity ρ t = 0 := by
  rw [btbDensity_def, ht, ENNReal.toReal_zero, Complex.ofReal_zero]

private lemma ae_mul_btbDensity_congr_of_ae_rho {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    {f g : ℝ → ℂ} (hfg : f =ᵐ[ρ] g) :
    (fun t : ℝ ↦ btbDensity ρ t * f t) =ᵐ[volume] fun t : ℝ ↦ btbDensity ρ t * g t := by
  filter_upwards [Measure.ae_rnDeriv_ne_zero_imp_of_ae (μ := ρ) (ν := volume) hfg] with t ht
  by_cases h0 : ρ.rnDeriv volume t = 0
  · rw [btbDensity_eq_zero_of_rnDeriv_eq_zero h0, zero_mul, zero_mul]
  · rw [ht h0]

/-- Change of measure for Bochner integrals under absolute continuity `ρ ≪ volume`:
`∫ t, f t ∂ρ = ∫ t, f t * btbDensity ρ t ∂volume`. -/
theorem integral_eq_integral_mul_btbDensity_of_ac (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hAC : ρ ≪ volume) (f : ℝ → ℂ) :
    ∫ t : ℝ, f t ∂ρ = ∫ t : ℝ, f t * btbDensity ρ t ∂volume := by
  rw [← MeasureTheory.integral_rnDeriv_smul hAC]
  exact integral_congr_ae (.of_forall fun t ↦ by
    dsimp only; rw [Complex.real_smul, btbDensity_def, mul_comm])

private lemma ae_btbRealDensity_le_norm_toLp {ρ : Measure ℝ}
    (hden : MemLp (btbDensity ρ) ∞ volume) :
    ∀ᵐ t ∂volume, btbRealDensity ρ t ≤ ‖hden.toLp (btbDensity ρ)‖ := by
  have htop : eLpNormEssSup (btbDensity ρ) volume ≠ ∞ :=
    eLpNorm_exponent_top hden.aestronglyMeasurable ▸ hden.eLpNorm_lt_top.ne
  filter_upwards [ae_le_eLpNormEssSup (μ := volume) (f := btbDensity ρ)] with t ht
  have hnorm : ‖btbDensity ρ t‖ = btbRealDensity ρ t := by
    rw [btbDensity_eq_ofReal_btbRealDensity, Complex.norm_real,
      Real.norm_of_nonneg (btbRealDensity_nonneg ρ t)]
  rw [Lp.norm_toLp, eLpNorm_exponent_top hden.aestronglyMeasurable, ← hnorm, ← toReal_eNorm]
  exact ENNReal.toReal_mono htop ht

/-- Existence of a nonnegative essential upper bound `M` on `btbRealDensity ρ` under
`btbDensity ρ ∈ L∞(volume)`. -/
theorem ae_btbRealDensity_le_of_memLp_top {ρ : Measure ℝ}
    (hden : MemLp (btbDensity ρ) ∞ volume) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ t ∂volume, btbRealDensity ρ t ≤ M :=
  ⟨‖hden.toLp (btbDensity ρ)‖, norm_nonneg _, ae_btbRealDensity_le_norm_toLp hden⟩

/-- Measure domination `ρ ≤ ENNReal.ofReal M • volume` from `ρ ≪ volume` and
`btbRealDensity ρ ≤ᵐ[volume] M`. -/
theorem measure_le_smul_volume_of_ac {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    (hAC : ρ ≪ volume) {M : ℝ} (hbound : ∀ᵐ t ∂volume, btbRealDensity ρ t ≤ M) :
    ρ ≤ ENNReal.ofReal M • (volume : Measure ℝ) := by
  have hrn : ρ.rnDeriv volume ≤ᵐ[volume] fun _ : ℝ ↦ ENNReal.ofReal M := by
    filter_upwards [hbound, Measure.rnDeriv_lt_top ρ volume] with t ht hlt
    exact ENNReal.ofReal_toReal hlt.ne ▸ ENNReal.ofReal_le_ofReal (by rwa [← btbRealDensity_def])
  refine Measure.le_iff.mpr fun s hs ↦ ?_
  rw [← Measure.withDensity_rnDeriv_eq ρ volume hAC, withDensity_apply _ hs, smul_apply,
    smul_eq_mul, ← setLIntegral_const]
  exact setLIntegral_mono_ae' hs (hrn.mono fun _ ht _ ↦ ht)

/-- `L²` seminorm comparison `eLpNorm f 2 ρ ≤ √M * eLpNorm f 2 volume` under Condition `(A)`. -/
theorem eLpNorm_two_rho_le_of_ac {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    (hAC : ρ ≪ volume) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ᵐ t ∂volume, btbRealDensity ρ t ≤ M) (f : ℝ → ℂ) :
    eLpNorm f 2 ρ ≤ ENNReal.ofReal (Real.sqrt M) * eLpNorm f 2 volume := by
  have h1 := MeasureTheory.eLpNorm_mono_measure (p := 2) f (measure_le_smul_volume_of_ac hAC hbound)
  have h2 := MeasureTheory.eLpNorm_smul_measure_le (ENNReal.ofReal M) f 2 volume
  have hpow : (ENNReal.ofReal M) ^ (1 / (2 : ℝ≥0∞)).toReal = ENNReal.ofReal (Real.sqrt M) := by
    rw [one_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat, ← one_div,
      ENNReal.ofReal_rpow_of_nonneg hM (by positivity), Real.sqrt_eq_rpow]
  rw [smul_eq_mul, hpow] at h2
  exact h1.trans h2

/-- Under Condition `(A)`, every `f ∈ L²(ℝ)` belongs to `L²(ℝ, ρ)`. -/
theorem memLp_two_rho_of_memLp_two_volume {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    (hAC : ρ ≪ volume) (hden : MemLp (btbDensity ρ) ∞ volume)
    {f : ℝ → ℂ} (hf : MemLp f 2 volume) : MemLp f 2 ρ := by
  obtain ⟨M, hM, hbound⟩ := ae_btbRealDensity_le_of_memLp_top hden
  exact lt_of_le_of_lt (eLpNorm_two_rho_le_of_ac hAC hM hbound f)
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top)

/-- Under `ρ ≪ volume`, every `f ∈ L∞(ℝ)` belongs to `L∞(ℝ, ρ)`. -/
theorem memLp_top_rho_of_ac {ρ : Measure ℝ} (hAC : ρ ≪ volume) {f : ℝ → ℂ}
    (hf : MemLp f ∞ volume) : MemLp f ∞ ρ := hf.mono_ac_top hAC

/-- Canonical restriction `L∞(ℝ) → L∞(ℝ, ρ)` for `ρ ≪ volume`. -/
def embedLinfToLinfRho (ρ : Measure ℝ) (hAC : ρ ≪ volume)
    (r : Lp ℂ ∞ (volume : Measure ℝ)) : Lp ℂ ∞ ρ :=
  Lp.linftyOfAbsolutelyContinuous ℂ hAC r

theorem coeFn_embedLinfToLinfRho (ρ : Measure ℝ) (hAC : ρ ≪ volume)
    (r : Lp ℂ ∞ (volume : Measure ℝ)) : ⇑(embedLinfToLinfRho ρ hAC r) =ᵐ[ρ] ⇑r := by
  rw [embedLinfToLinfRho]; exact Lp.coeFn_linftyOfAbsolutelyContinuous hAC r

theorem embedLinfToLinfRho_one (ρ : Measure ℝ) (hAC : ρ ≪ volume) :
    embedLinfToLinfRho ρ hAC (1 : Lp ℂ ∞ (volume : Measure ℝ)) = (1 : Lp ℂ ∞ ρ) := by
  apply Lp.ext
  filter_upwards [coeFn_embedLinfToLinfRho ρ hAC 1, hAC.ae_eq (Lp.coeFn_one (E := ℂ) (μ := volume)),
    Lp.coeFn_one (E := ℂ) (μ := ρ)] with t h1 h2 h3
  rw [h1, h2, h3]

/-- Canonical embedding `L∞(ℝ) → L²(ℝ, ρ)` for a finite measure `ρ ≪ volume`. -/
def embedLinfToL2Rho (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hAC : ρ ≪ volume)
    (r : Lp ℂ ∞ (volume : Measure ℝ)) : Lp ℂ 2 ρ :=
  (((Lp.memLp r).mono_ac_top hAC).mono_exponent le_top).toLp r

theorem coeFn_embedLinfToL2Rho (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hAC : ρ ≪ volume)
    (r : Lp ℂ ∞ (volume : Measure ℝ)) : ⇑(embedLinfToL2Rho ρ hAC r) =ᵐ[ρ] ⇑r := by
  rw [embedLinfToL2Rho]; exact (((Lp.memLp r).mono_ac_top hAC).mono_exponent le_top).coeFn_toLp

theorem embedLinfToL2Rho_of_ae_eq_one (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hAC : ρ ≪ volume)
    {r : Lp ℂ ∞ (volume : Measure ℝ)} (hr : ⇑r =ᵐ[ρ] fun _ : ℝ ↦ (1 : ℂ)) :
    embedLinfToL2Rho ρ hAC r = unitConstLp ρ := by
  apply Lp.ext
  filter_upwards [coeFn_embedLinfToL2Rho ρ hAC r, hr, coeFn_unitConstLp ρ] with t h1 h2 h3
  rw [h1, h2, h3]

theorem embedLinfToL2Rho_one (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hAC : ρ ≪ volume) :
    embedLinfToL2Rho ρ hAC (1 : Lp ℂ ∞ (volume : Measure ℝ)) = unitConstLp ρ :=
  embedLinfToL2Rho_of_ae_eq_one ρ hAC (hAC.ae_eq (Lp.coeFn_one (E := ℂ) (μ := volume)))

theorem embedLinfToL2Rho_smul (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hAC : ρ ≪ volume)
    (c : ℂ) (r : Lp ℂ ∞ (volume : Measure ℝ)) :
    embedLinfToL2Rho ρ hAC (c • r) = c • embedLinfToL2Rho ρ hAC r := by
  apply Lp.ext
  filter_upwards [coeFn_embedLinfToL2Rho ρ hAC (c • r), hAC.ae_eq (Lp.coeFn_smul c r),
    Lp.coeFn_smul c (embedLinfToL2Rho ρ hAC r), coeFn_embedLinfToL2Rho ρ hAC r] with t h1 h2 h3 h4
  rw [h1, h2, Pi.smul_apply, h3, Pi.smul_apply, h4]

theorem embedLinfToL2Rho_mul (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hAC : ρ ≪ volume)
    (r₁ r₂ : Lp ℂ ∞ (volume : Measure ℝ)) :
    embedLinfToL2Rho ρ hAC (r₁ * r₂) =
      Lp.multiplicationOperator (embedLinfToLinfRho ρ hAC r₁) (embedLinfToL2Rho ρ hAC r₂) := by
  apply Lp.ext
  filter_upwards [coeFn_embedLinfToL2Rho ρ hAC (r₁ * r₂), hAC.ae_eq (Lp.coeFn_mul r₁ r₂),
    Lp.multiplicationOperator_ae (embedLinfToLinfRho ρ hAC r₁) (embedLinfToL2Rho ρ hAC r₂),
    coeFn_embedLinfToLinfRho ρ hAC r₁, coeFn_embedLinfToL2Rho ρ hAC r₂] with t h1 h2 h3 h4 h5
  rw [h1, h2, Pi.mul_apply, h3, h4, h5, smul_eq_mul]

end ConditionAHelpers

/-! ### Part 2: Embedding `J : L²(ℝ) → L²(ℝ, ρ)` and Adjoint `M_{\tilde\rho}` -/

section EmbeddingAndDensityMultiplier

private def embedL2ToRhoLinear (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hAC : ρ ≪ volume)
    (hden : MemLp (btbDensity ρ) ∞ volume) : Lp ℂ 2 (volume : Measure ℝ) →ₗ[ℂ] Lp ℂ 2 ρ where
  toFun h := (memLp_two_rho_of_memLp_two_volume hAC hden (Lp.memLp h)).toLp h
  map_add' h₁ h₂ := Lp.ext <| by
    filter_upwards [(memLp_two_rho_of_memLp_two_volume hAC hden (Lp.memLp (h₁ + h₂))).coeFn_toLp,
      hAC.ae_eq (Lp.coeFn_add h₁ h₂),
      Lp.coeFn_add ((memLp_two_rho_of_memLp_two_volume hAC hden (Lp.memLp h₁)).toLp h₁)
        ((memLp_two_rho_of_memLp_two_volume hAC hden (Lp.memLp h₂)).toLp h₂),
      (memLp_two_rho_of_memLp_two_volume hAC hden (Lp.memLp h₁)).coeFn_toLp,
      (memLp_two_rho_of_memLp_two_volume hAC hden (Lp.memLp h₂)).coeFn_toLp] with
        t hsum hadd hlhs h1 h2
    rw [hsum, hadd, Pi.add_apply, hlhs, Pi.add_apply, h1, h2]
  map_smul' c h := Lp.ext <| by
    filter_upwards [(memLp_two_rho_of_memLp_two_volume hAC hden (Lp.memLp (c • h))).coeFn_toLp,
      hAC.ae_eq (Lp.coeFn_smul c h),
      Lp.coeFn_smul c ((memLp_two_rho_of_memLp_two_volume hAC hden (Lp.memLp h)).toLp h),
      (memLp_two_rho_of_memLp_two_volume hAC hden (Lp.memLp h)).coeFn_toLp] with
        t hsmul hc hlhs h1
    rw [hsmul, hc, Pi.smul_apply, RingHom.id_apply, hlhs, Pi.smul_apply, h1]

/-- **Continuous embedding `J : L²(ℝ) →L[ℂ] L²(ℝ, ρ)`** (line 810 of `arXiv:2012.01070v1`) under
Condition `(A)`. -/
def embedL2ToRho (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hAC : ρ ≪ volume)
    (hden : MemLp (btbDensity ρ) ∞ volume) : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 ρ :=
  (embedL2ToRhoLinear ρ hAC hden).mkContinuous (Real.sqrt ‖hden.toLp (btbDensity ρ)‖) fun h ↦ by
    set M : ℝ := ‖hden.toLp (btbDensity ρ)‖
    have hle := eLpNorm_two_rho_le_of_ac hAC (norm_nonneg _) (ae_btbRealDensity_le_norm_toLp hden) h
    have hfin : ENNReal.ofReal (Real.sqrt M) * eLpNorm h 2 volume ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.memLp h).eLpNorm_lt_top.ne
    rw [embedL2ToRhoLinear, LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp, Lp.norm_def]
    exact (ENNReal.toReal_mono hfin hle).trans_eq
      (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg M)])

theorem coeFn_embedL2ToRho (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hAC : ρ ≪ volume)
    (hden : MemLp (btbDensity ρ) ∞ volume) (h : Lp ℂ 2 (volume : Measure ℝ)) :
    ⇑(embedL2ToRho ρ hAC hden h) =ᵐ[ρ] ⇑h := by
  rw [embedL2ToRho, LinearMap.mkContinuous_apply, embedL2ToRhoLinear, LinearMap.coe_mk,
    AddHom.coe_mk]
  exact (memLp_two_rho_of_memLp_two_volume hAC hden (Lp.memLp h)).coeFn_toLp

/-- `embedL2ToRho` intertwines multiplication by `φ ∈ L∞(ℝ)` with multiplication by its
restriction to `L∞(ℝ, ρ)`. -/
theorem embedL2ToRho_mulOp_comm (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hAC : ρ ≪ volume)
    (hden : MemLp (btbDensity ρ) ∞ volume) (φ : Lp ℂ ∞ (volume : Measure ℝ)) :
    Lp.multiplicationOperator (embedLinfToLinfRho ρ hAC φ) ∘L embedL2ToRho ρ hAC hden =
      embedL2ToRho ρ hAC hden ∘L Lp.multiplicationOperator φ := by
  ext h
  filter_upwards [Lp.multiplicationOperator_ae (embedLinfToLinfRho ρ hAC φ)
      (embedL2ToRho ρ hAC hden h),
    coeFn_embedLinfToLinfRho ρ hAC φ, coeFn_embedL2ToRho ρ hAC hden h,
    coeFn_embedL2ToRho ρ hAC hden (Lp.multiplicationOperator φ h),
    hAC.ae_eq (Lp.multiplicationOperator_ae φ h)] with t h1 h2 h3 h4 h5
  simp only [comp_apply, h1, h2, h3, h4, h5]

private lemma eLpNorm_btbDensity_mul_le (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hAC : ρ ≪ volume) (hden : MemLp (btbDensity ρ) ∞ volume) (f : Lp ℂ 2 ρ) :
    eLpNorm (fun t : ℝ ↦ btbDensity ρ t * f t) 2 volume ≤
      ENNReal.ofReal (Real.sqrt ‖hden.toLp (btbDensity ρ)‖) * eLpNorm f 2 ρ := by
  set M : ℝ := ‖hden.toLp (btbDensity ρ)‖
  let f₀ : ℝ → ℂ := (Lp.aestronglyMeasurable f).mk f
  have hf₀_ae : ⇑f =ᵐ[ρ] f₀ := (Lp.aestronglyMeasurable f).ae_eq_mk
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ btbDensity ρ t * f t) volume :=
    ((measurable_btbDensity ρ).stronglyMeasurable.mul
        (Lp.aestronglyMeasurable f).stronglyMeasurable_mk).aestronglyMeasurable.congr
      (ae_mul_btbDensity_congr_of_ae_rho hf₀_ae.symm)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hmeas,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (Lp.aestronglyMeasurable f)]
  have hlint : ∫⁻ t : ℝ, ‖btbDensity ρ t * f t‖ₑ ^ (2 : ℝ≥0∞).toReal ∂volume ≤
      ENNReal.ofReal M * ∫⁻ t : ℝ, ‖f t‖ₑ ^ (2 : ℝ≥0∞).toReal ∂ρ := by
    have h_ae : ∀ᵐ t ∂volume,
        ‖btbDensity ρ t * f t‖ₑ ^ (2 : ℝ≥0∞).toReal ≤
          ENNReal.ofReal M * (ρ.rnDeriv volume t * ‖f₀ t‖ₑ ^ (2 : ℝ≥0∞).toReal) := by
      filter_upwards [ae_btbRealDensity_le_norm_toLp hden, Measure.rnDeriv_lt_top ρ volume,
        ae_mul_btbDensity_congr_of_ae_rho hf₀_ae] with t hle hlt hcongr
      rw [hcongr, ENNReal.toReal_ofNat, eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
      have hden_enorm : ‖btbDensity ρ t‖ₑ = ρ.rnDeriv volume t := by
        rw [btbDensity_eq_ofReal_btbRealDensity, ← ofReal_norm, Complex.norm_real,
          Real.norm_of_nonneg (btbRealDensity_nonneg ρ t), btbRealDensity_def,
          ENNReal.ofReal_toReal hlt.ne]
      have hden_le : ρ.rnDeriv volume t ≤ ENNReal.ofReal M :=
        ENNReal.ofReal_toReal hlt.ne ▸ ENNReal.ofReal_le_ofReal (by rwa [← btbRealDensity_def])
      rw [hden_enorm, ENNReal.rpow_two, sq, mul_assoc]
      exact mul_le_mul_left hden_le _
    calc ∫⁻ t : ℝ, ‖btbDensity ρ t * f t‖ₑ ^ (2 : ℝ≥0∞).toReal ∂volume
        ≤ ∫⁻ t : ℝ, ENNReal.ofReal M *
            (ρ.rnDeriv volume t * ‖f₀ t‖ₑ ^ (2 : ℝ≥0∞).toReal) ∂volume := lintegral_mono_ae h_ae
      _ = ENNReal.ofReal M *
            ∫⁻ t : ℝ, ρ.rnDeriv volume t * ‖f₀ t‖ₑ ^ (2 : ℝ≥0∞).toReal ∂volume :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal M * ∫⁻ t : ℝ, ‖f₀ t‖ₑ ^ (2 : ℝ≥0∞).toReal ∂ρ := by
          rw [MeasureTheory.lintegral_rnDeriv_mul hAC
            ((Lp.aestronglyMeasurable f).stronglyMeasurable_mk.measurable.eNorm.pow_const
              (2 : ℝ≥0∞).toReal).aemeasurable]
      _ = ENNReal.ofReal M * ∫⁻ t : ℝ, ‖f t‖ₑ ^ (2 : ℝ≥0∞).toReal ∂ρ := by
          congr 1; exact lintegral_congr_ae (hf₀_ae.symm.mono fun t ht ↦ by dsimp only; rw [ht])
  calc (∫⁻ t : ℝ, ‖btbDensity ρ t * f t‖ₑ ^ (2 : ℝ≥0∞).toReal ∂volume) ^ (1 / (2 : ℝ≥0∞).toReal)
      ≤ (ENNReal.ofReal M * ∫⁻ t : ℝ, ‖f t‖ₑ ^ (2 : ℝ≥0∞).toReal ∂ρ) ^
          (1 / (2 : ℝ≥0∞).toReal) := ENNReal.rpow_le_rpow hlint (by positivity)
    _ = ENNReal.ofReal M ^ (1 / (2 : ℝ≥0∞).toReal) *
          (∫⁻ t : ℝ, ‖f t‖ₑ ^ (2 : ℝ≥0∞).toReal ∂ρ) ^ (1 / (2 : ℝ≥0∞).toReal) :=
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
    _ = ENNReal.ofReal (Real.sqrt M) *
          (∫⁻ t : ℝ, ‖f t‖ₑ ^ (2 : ℝ≥0∞).toReal ∂ρ) ^ (1 / (2 : ℝ≥0∞).toReal) := by
        rw [ENNReal.toReal_ofNat, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by positivity),
          Real.sqrt_eq_rpow]

private lemma memLp_two_btbDensity_mul (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hAC : ρ ≪ volume) (hden : MemLp (btbDensity ρ) ∞ volume) (f : Lp ℂ 2 ρ) :
    MemLp (fun t : ℝ ↦ btbDensity ρ t * f t) 2 volume :=
  lt_of_le_of_lt (eLpNorm_btbDensity_mul_le ρ hAC hden f)
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.memLp f).eLpNorm_lt_top)

private def mulDensityToL2Linear (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hAC : ρ ≪ volume)
    (hden : MemLp (btbDensity ρ) ∞ volume) : Lp ℂ 2 ρ →ₗ[ℂ] Lp ℂ 2 (volume : Measure ℝ) where
  toFun f := (memLp_two_btbDensity_mul ρ hAC hden f).toLp _
  map_add' f₁ f₂ := Lp.ext <| by
    filter_upwards [(memLp_two_btbDensity_mul ρ hAC hden (f₁ + f₂)).coeFn_toLp,
      ae_mul_btbDensity_congr_of_ae_rho (Lp.coeFn_add f₁ f₂),
      Lp.coeFn_add ((memLp_two_btbDensity_mul ρ hAC hden f₁).toLp _)
        ((memLp_two_btbDensity_mul ρ hAC hden f₂).toLp _),
      (memLp_two_btbDensity_mul ρ hAC hden f₁).coeFn_toLp,
      (memLp_two_btbDensity_mul ρ hAC hden f₂).coeFn_toLp] with t hsum hadd hlhs h1 h2
    rw [hsum, hadd, Pi.add_apply, mul_add, hlhs, Pi.add_apply, h1, h2]
  map_smul' c f := Lp.ext <| by
    filter_upwards [(memLp_two_btbDensity_mul ρ hAC hden (c • f)).coeFn_toLp,
      ae_mul_btbDensity_congr_of_ae_rho (Lp.coeFn_smul c f),
      Lp.coeFn_smul c ((memLp_two_btbDensity_mul ρ hAC hden f).toLp _),
      (memLp_two_btbDensity_mul ρ hAC hden f).coeFn_toLp] with t hsmul hc hlhs h1
    rw [hsmul, hc, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, hlhs, Pi.smul_apply, smul_eq_mul,
      h1, mul_left_comm]

/-- **Density multiplication operator `M_{\tilde\rho} : L²(ℝ, ρ) →L[ℂ] L²(ℝ)`** (lines 819 and
932 of `arXiv:2012.01070v1`) under Condition `(A)`. -/
def mulDensityToL2 (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hAC : ρ ≪ volume)
    (hden : MemLp (btbDensity ρ) ∞ volume) : Lp ℂ 2 ρ →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  (mulDensityToL2Linear ρ hAC hden).mkContinuous (Real.sqrt ‖hden.toLp (btbDensity ρ)‖) fun f ↦ by
    set M : ℝ := ‖hden.toLp (btbDensity ρ)‖
    have hfin : ENNReal.ofReal (Real.sqrt M) * eLpNorm f 2 ρ ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.memLp f).eLpNorm_lt_top.ne
    rw [mulDensityToL2Linear, LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp, Lp.norm_def]
    exact (ENNReal.toReal_mono hfin (eLpNorm_btbDensity_mul_le ρ hAC hden f)).trans_eq
      (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg M)])

theorem coeFn_mulDensityToL2 (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hAC : ρ ≪ volume)
    (hden : MemLp (btbDensity ρ) ∞ volume) (f : Lp ℂ 2 ρ) :
    ⇑(mulDensityToL2 ρ hAC hden f) =ᵐ[volume] fun t : ℝ ↦ btbDensity ρ t * f t := by
  rw [mulDensityToL2, LinearMap.mkContinuous_apply, mulDensityToL2Linear, LinearMap.coe_mk,
    AddHom.coe_mk]
  exact (memLp_two_btbDensity_mul ρ hAC hden f).coeFn_toLp

/-- **Adjoint identity `J⋆ = M_{\tilde\rho}`** (line 932 of `arXiv:2012.01070v1`). -/
theorem adjoint_embedL2ToRho (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hAC : ρ ≪ volume)
    (hden : MemLp (btbDensity ρ) ∞ volume) :
    ContinuousLinearMap.adjoint (embedL2ToRho ρ hAC hden) = mulDensityToL2 ρ hAC hden := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun f h ↦ ?_).symm
  rw [L2.inner_def, L2.inner_def, integral_eq_integral_mul_btbDensity_of_ac ρ hAC]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_mulDensityToL2 ρ hAC hden f,
    Measure.ae_rnDeriv_ne_zero_imp_of_ae (μ := ρ) (ν := volume)
      (coeFn_embedL2ToRho ρ hAC hden h)] with t hmul hJ
  rw [hmul, RCLike.inner_apply, RCLike.inner_apply]
  by_cases h0 : ρ.rnDeriv volume t = 0
  · rw [btbDensity_eq_zero_of_rnDeriv_eq_zero h0, zero_mul, map_zero, mul_zero, mul_zero]
  · rw [hJ h0, map_mul, btbDensity_eq_ofReal_btbRealDensity, Complex.conj_ofReal]; ring

/-- **Adjoint identity `(M_{\tilde\rho})⋆ = J`**. -/
theorem adjoint_mulDensityToL2 (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hAC : ρ ≪ volume)
    (hden : MemLp (btbDensity ρ) ∞ volume) :
    ContinuousLinearMap.adjoint (mulDensityToL2 ρ hAC hden) = embedL2ToRho ρ hAC hden := by
  rw [← adjoint_embedL2ToRho ρ hAC hden, ContinuousLinearMap.adjoint_adjoint]

/-- Action of `M_{\tilde\rho}` on the unit constant vector `g ≡ 1`: `(M_{\tilde\rho} g)(t) = ρ̃(t)`
for Lebesgue-almost every `t`. -/
theorem mulDensityToL2_unitConstLp (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hAC : ρ ≪ volume)
    (hden : MemLp (btbDensity ρ) ∞ volume) :
    ⇑(mulDensityToL2 ρ hAC hden (unitConstLp ρ)) =ᵐ[volume] btbDensity ρ := by
  filter_upwards [coeFn_mulDensityToL2 ρ hAC hden (unitConstLp ρ),
    ae_mul_btbDensity_congr_of_ae_rho (coeFn_unitConstLp ρ)] with t h1 h2
  rw [h1, h2, mul_one]

/-- `mulDensityToL2` intertwines multiplication by `embedLinfToLinfRho ρ hAC φ` with
multiplication by `φ` on `L²(ℝ)`. -/
theorem mulDensityToL2_mulOp_comm (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hAC : ρ ≪ volume)
    (hden : MemLp (btbDensity ρ) ∞ volume) (φ : Lp ℂ ∞ (volume : Measure ℝ)) :
    mulDensityToL2 ρ hAC hden ∘L Lp.multiplicationOperator (embedLinfToLinfRho ρ hAC φ) =
      Lp.multiplicationOperator φ ∘L mulDensityToL2 ρ hAC hden := by
  ext f
  filter_upwards [coeFn_mulDensityToL2 ρ hAC hden
      (Lp.multiplicationOperator (embedLinfToLinfRho ρ hAC φ) f),
    ae_mul_btbDensity_congr_of_ae_rho
      (Lp.multiplicationOperator_ae (embedLinfToLinfRho ρ hAC φ) f),
    Measure.ae_rnDeriv_ne_zero_imp_of_ae (μ := ρ) (ν := volume)
      (coeFn_embedLinfToLinfRho ρ hAC φ),
    Lp.multiplicationOperator_ae φ (mulDensityToL2 ρ hAC hden f),
    coeFn_mulDensityToL2 ρ hAC hden f] with t h1 h2 h3 h4 h5
  simp only [comp_apply, h1, h2, h4, h5, smul_eq_mul]
  by_cases h0 : ρ.rnDeriv volume t = 0
  · rw [btbDensity_eq_zero_of_rnDeriv_eq_zero h0, zero_mul, zero_mul, mul_zero]
  · rw [h3 h0]; ring

/-- **Conjugate-weighted density multiplication `M_{\bar r \tilde\rho} : L²(ℝ, ρ) →L[ℂ] L²(ℝ)`**
(equation `rprGmep`, lines 808 and 819 of `arXiv:2012.01070v1`). -/
def mulConjDensityToL2 (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hAC : ρ ≪ volume)
    (hden : MemLp (btbDensity ρ) ∞ volume) (r : Lp ℂ ∞ (volume : Measure ℝ)) :
    Lp ℂ 2 ρ →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  Lp.multiplicationOperator (star r) ∘L mulDensityToL2 ρ hAC hden

theorem mulConjDensityToL2_def (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hAC : ρ ≪ volume)
    (hden : MemLp (btbDensity ρ) ∞ volume) (r : Lp ℂ ∞ (volume : Measure ℝ)) :
    mulConjDensityToL2 ρ hAC hden r =
      Lp.multiplicationOperator (star r) ∘L mulDensityToL2 ρ hAC hden := by rw [mulConjDensityToL2]

theorem coeFn_mulConjDensityToL2 (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hAC : ρ ≪ volume)
    (hden : MemLp (btbDensity ρ) ∞ volume) (r : Lp ℂ ∞ (volume : Measure ℝ)) (f : Lp ℂ 2 ρ) :
    ⇑(mulConjDensityToL2 ρ hAC hden r f) =ᵐ[volume]
      fun t : ℝ ↦ starRingEnd ℂ (r t) * btbDensity ρ t * f t := by
  rw [mulConjDensityToL2_def]
  filter_upwards [Lp.multiplicationOperator_ae (star r) (mulDensityToL2 ρ hAC hden f),
    Lp.coeFn_star r, coeFn_mulDensityToL2 ρ hAC hden f] with t h1 h2 h3
  rw [comp_apply, h1, h2, Pi.star_apply, Complex.star_def, h3, smul_eq_mul, mul_assoc]

theorem adjoint_mulConjDensityToL2 (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hAC : ρ ≪ volume)
    (hden : MemLp (btbDensity ρ) ∞ volume) (r : Lp ℂ ∞ (volume : Measure ℝ)) :
    ContinuousLinearMap.adjoint (mulConjDensityToL2 ρ hAC hden r) =
      embedL2ToRho ρ hAC hden ∘L Lp.multiplicationOperator r := by
  rw [mulConjDensityToL2_def, ContinuousLinearMap.adjoint_comp, adjoint_mulDensityToL2,
    Lp.adjoint_multiplicationOperator, star_star]

theorem mulConjDensityToL2_one (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hAC : ρ ≪ volume)
    (hden : MemLp (btbDensity ρ) ∞ volume) :
    mulConjDensityToL2 ρ hAC hden (1 : Lp ℂ ∞ (volume : Measure ℝ)) =
      mulDensityToL2 ρ hAC hden := by
  rw [mulConjDensityToL2_def, star_one]
  ext f
  filter_upwards [Lp.multiplicationOperator_ae (1 : Lp ℂ ∞ (volume : Measure ℝ))
      (mulDensityToL2 ρ hAC hden f),
    Lp.coeFn_one (E := ℂ) (μ := volume)] with t h1 h2
  rw [comp_apply, h1, h2, Pi.one_apply, one_smul]

end EmbeddingAndDensityMultiplier

/-! ### Part 3: Rank-One Transformer Formulas (`lGmep`, `rprGmep`, `prGmR`) -/

section RankOneGammaFormulas

private lemma add_I_mul_sub_ne_zero {ε : ℝ} (hε : 0 < ε) (x t : ℝ) :
    (x : ℂ) + Complex.I * (ε : ℂ) - (t : ℂ) ≠ 0 := by
  intro h0
  have him := congrArg Complex.im h0
  simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.zero_im, zero_mul, one_mul, zero_add, sub_zero] at him
  exact hε.ne' him

private lemma norm_rankOneKernel_le {ρ : Measure ℝ} {ε : ℝ} (hε : 0 < ε)
    (r₁ f : Lp ℂ 2 ρ) (x t : ℝ) :
    ‖(starRingEnd ℂ (r₁ t) * f t) / ((x : ℂ) + Complex.I * (ε : ℂ) - (t : ℂ))‖ ≤
      ε⁻¹ * ‖⟪r₁ t, f t⟫_ℂ‖ := by
  have hinv : ‖((x : ℂ) + Complex.I * (ε : ℂ) - (t : ℂ))⁻¹‖ ≤ ε⁻¹ := by
    rw [norm_inv]
    refine inv_anti₀ hε ?_
    have him : ((x : ℂ) + Complex.I * (ε : ℂ) - (t : ℂ)).im = ε := by
      simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
        Complex.I_im, Complex.ofReal_re, zero_mul, one_mul, zero_add, sub_zero]
    simpa only [him] using Complex.im_le_norm ((x : ℂ) + Complex.I * (ε : ℂ) - (t : ℂ))
  rw [div_eq_mul_inv, norm_mul, RCLike.inner_apply, norm_mul, norm_mul, mul_comm ‖f t‖, mul_comm]
  exact mul_le_mul_of_nonneg_right hinv (mul_nonneg (norm_nonneg _) (norm_nonneg _))

private lemma integrable_rankOneKernel {ρ : Measure ℝ} {ε : ℝ} (hε : 0 < ε)
    (r₁ f : Lp ℂ 2 ρ) (x : ℝ) :
    Integrable
      (fun t : ℝ ↦ (starRingEnd ℂ (r₁ t) * f t) / ((x : ℂ) + Complex.I * (ε : ℂ) - (t : ℂ)))
      ρ := by
  have hint : Integrable (fun t : ℝ ↦ ⟪r₁ t, f t⟫_ℂ) ρ := L2.integrable_inner r₁ f
  have hnum : AEStronglyMeasurable (fun t : ℝ ↦ starRingEnd ℂ (r₁ t) * f t) ρ :=
    hint.aestronglyMeasurable.congr
      (.of_forall fun t ↦ by dsimp only; rw [RCLike.inner_apply, mul_comm])
  have hinv : Continuous (fun t : ℝ ↦ ((x : ℂ) + Complex.I * (ε : ℂ) - (t : ℂ))⁻¹) :=
    (continuous_const.sub Complex.continuous_ofReal).inv₀ fun t ↦ add_I_mul_sub_ne_zero hε x t
  refine (hint.norm.const_mul ε⁻¹).mono'
    ((hnum.mul hinv.aestronglyMeasurable).congr (.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm))
    (.of_forall (norm_rankOneKernel_le hε r₁ f x))

private def rankOneCauchyFactor {ρ : Measure ℝ} (ε : ℝ) (r₁ f : Lp ℂ 2 ρ) (x : ℝ) : ℂ :=
  ∫ t : ℝ, (starRingEnd ℂ (r₁ t) * f t) / ((x : ℂ) + Complex.I * (ε : ℂ) - (t : ℂ)) ∂ρ

private lemma continuous_rankOneCauchyFactor {ρ : Measure ℝ} {ε : ℝ} (hε : 0 < ε)
    (r₁ f : Lp ℂ 2 ρ) : Continuous (rankOneCauchyFactor ε r₁ f) := by
  have hint : Integrable (fun t : ℝ ↦ ⟪r₁ t, f t⟫_ℂ) ρ := L2.integrable_inner r₁ f
  refine MeasureTheory.continuous_of_dominated (bound := fun t ↦ ε⁻¹ * ‖⟪r₁ t, f t⟫_ℂ‖)
    (fun x ↦ (integrable_rankOneKernel hε r₁ f x).aestronglyMeasurable)
    (fun x ↦ .of_forall (norm_rankOneKernel_le hε r₁ f x)) (hint.norm.const_mul ε⁻¹)
    (.of_forall fun t ↦ continuous_const.div
      ((Complex.continuous_ofReal.add continuous_const).sub continuous_const)
      fun x ↦ add_I_mul_sub_ne_zero hε x t)

private lemma norm_rankOneCauchyFactor_le {ρ : Measure ℝ} {ε : ℝ} (hε : 0 < ε)
    (r₁ f : Lp ℂ 2 ρ) (x : ℝ) :
    ‖rankOneCauchyFactor ε r₁ f x‖ ≤ ε⁻¹ * (‖r₁‖ * ‖f‖) := by
  have hint : Integrable (fun t : ℝ ↦ ⟪r₁ t, f t⟫_ℂ) ρ := L2.integrable_inner r₁ f
  let a : Lp ℝ 2 ρ := (Lp.memLp r₁).norm.toLp _
  let b : Lp ℝ 2 ρ := (Lp.memLp f).norm.toLp _
  have hab : ∫ t : ℝ, ‖⟪r₁ t, f t⟫_ℂ‖ ∂ρ ≤ ‖r₁‖ * ‖f‖ := by
    have ha : ‖a‖ = ‖r₁‖ := by
      rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_norm (⇑r₁) (Lp.aestronglyMeasurable r₁)]
    have hb : ‖b‖ = ‖f‖ := by
      rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_norm (⇑f) (Lp.aestronglyMeasurable f)]
    have heq : ∫ t : ℝ, ‖⟪r₁ t, f t⟫_ℂ‖ ∂ρ = ⟪a, b⟫_ℝ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(Lp.memLp r₁).norm.coeFn_toLp, (Lp.memLp f).norm.coeFn_toLp] with t hta htb
      rw [hta, htb, RCLike.inner_apply, RCLike.inner_apply, norm_mul, Complex.norm_conj,
        conj_trivial]
    rw [heq, ← ha, ← hb]; exact real_inner_le_norm a b
  calc ‖rankOneCauchyFactor ε r₁ f x‖
      ≤ ∫ t : ℝ, ‖(starRingEnd ℂ (r₁ t) * f t) /
          ((x : ℂ) + Complex.I * (ε : ℂ) - (t : ℂ))‖ ∂ρ := norm_integral_le_integral_norm _
    _ ≤ ∫ t : ℝ, ε⁻¹ * ‖⟪r₁ t, f t⟫_ℂ‖ ∂ρ :=
        integral_mono (integrable_rankOneKernel hε r₁ f x).norm
          (hint.norm.const_mul ε⁻¹) (norm_rankOneKernel_le hε r₁ f x)
    _ = ε⁻¹ * ∫ t : ℝ, ‖⟪r₁ t, f t⟫_ℂ‖ ∂ρ := integral_const_mul _ _
    _ ≤ ε⁻¹ * (‖r₁‖ * ‖f‖) := mul_le_mul_of_nonneg_left hab (inv_nonneg.mpr hε.le)

private lemma memLp_rankOneKernelOp {ρ : Measure ℝ} {ε : ℝ} (hε : 0 < ε)
    (r₁ r₂ f : Lp ℂ 2 ρ) :
    MemLp (fun x : ℝ ↦ r₂ x * rankOneCauchyFactor ε r₁ f x) 2 ρ := by
  refine ((Lp.memLp r₂).const_smul ((ε⁻¹ * (‖r₁‖ * ‖f‖) : ℝ) : ℂ)).mono
    ((Lp.aestronglyMeasurable r₂).mul (continuous_rankOneCauchyFactor hε r₁ f).aestronglyMeasurable)
    (.of_forall fun x ↦ ?_)
  rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), mul_comm ‖r₂ x‖]
  exact mul_le_mul_of_nonneg_right (norm_rankOneCauchyFactor_le hε r₁ f x) (norm_nonneg _)

private def rankOneKernelLinear {ρ : Measure ℝ} {ε : ℝ} (hε : 0 < ε) (r₁ r₂ : Lp ℂ 2 ρ) :
    Lp ℂ 2 ρ →ₗ[ℂ] Lp ℂ 2 ρ where
  toFun f := (memLp_rankOneKernelOp hε r₁ r₂ f).toLp _
  map_add' f₁ f₂ := Lp.ext <| by
    filter_upwards [(memLp_rankOneKernelOp hε r₁ r₂ (f₁ + f₂)).coeFn_toLp,
      Lp.coeFn_add ((memLp_rankOneKernelOp hε r₁ r₂ f₁).toLp _)
        ((memLp_rankOneKernelOp hε r₁ r₂ f₂).toLp _),
      (memLp_rankOneKernelOp hε r₁ r₂ f₁).coeFn_toLp,
      (memLp_rankOneKernelOp hε r₁ r₂ f₂).coeFn_toLp] with x hsum hlhs h1 h2
    rw [hsum, hlhs, Pi.add_apply, h1, h2, ← mul_add]; congr 1
    rw [rankOneCauchyFactor, rankOneCauchyFactor, rankOneCauchyFactor,
      ← integral_add (integrable_rankOneKernel hε r₁ f₁ x) (integrable_rankOneKernel hε r₁ f₂ x)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add f₁ f₂] with t ht
    rw [ht, Pi.add_apply, mul_add, add_div]
  map_smul' c f := Lp.ext <| by
    filter_upwards [(memLp_rankOneKernelOp hε r₁ r₂ (c • f)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_rankOneKernelOp hε r₁ r₂ f).toLp _),
      (memLp_rankOneKernelOp hε r₁ r₂ f).coeFn_toLp] with x hsmul hlhs h1
    rw [hsmul, RingHom.id_apply, hlhs, Pi.smul_apply, smul_eq_mul, h1, ← mul_left_comm]; congr 1
    rw [rankOneCauchyFactor, rankOneCauchyFactor, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul c f] with t ht
    rw [ht, Pi.smul_apply, smul_eq_mul]; ring

private def rankOneKernelCLM {ρ : Measure ℝ} {ε : ℝ} (hε : 0 < ε) (r₁ r₂ : Lp ℂ 2 ρ) :
    Lp ℂ 2 ρ →L[ℂ] Lp ℂ 2 ρ :=
  (rankOneKernelLinear hε r₁ r₂).mkContinuous (ε⁻¹ * ‖r₁‖ * ‖r₂‖) fun f ↦ by
    let c : ℂ := ((ε⁻¹ * (‖r₁‖ * ‖f‖) : ℝ) : ℂ)
    have hle : ∀ᵐ x ∂ρ, ‖rankOneKernelLinear hε r₁ r₂ f x‖ ≤ ‖(c • r₂) x‖ := by
      filter_upwards [(memLp_rankOneKernelOp hε r₁ r₂ f).coeFn_toLp, Lp.coeFn_smul c r₂] with
        x h1 h2
      change ‖((memLp_rankOneKernelOp hε r₁ r₂ f).toLp _) x‖ ≤ _
      rw [h1, h2, Pi.smul_apply, smul_eq_mul, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), mul_comm ‖r₂ x‖]
      exact mul_le_mul_of_nonneg_right (norm_rankOneCauchyFactor_le hε r₁ f x) (norm_nonneg _)
    calc ‖rankOneKernelLinear hε r₁ r₂ f‖
        ≤ ‖c • r₂‖ := Lp.norm_le_norm_of_ae_le hle
      _ = (ε⁻¹ * (‖r₁‖ * ‖f‖)) * ‖r₂‖ := by
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      _ = (ε⁻¹ * ‖r₁‖ * ‖r₂‖) * ‖f‖ := by ring

private lemma coeFn_rankOneKernelCLM {ρ : Measure ℝ} {ε : ℝ} (hε : 0 < ε) (r₁ r₂ f : Lp ℂ 2 ρ) :
    ⇑(rankOneKernelCLM hε r₁ r₂ f) =ᵐ[ρ] fun x : ℝ ↦ r₂ x * rankOneCauchyFactor ε r₁ f x := by
  rw [rankOneKernelCLM, LinearMap.mkContinuous_apply, rankOneKernelLinear, LinearMap.coe_mk,
    AddHom.coe_mk]
  exact (memLp_rankOneKernelOp hε r₁ r₂ f).coeFn_toLp

/-- **`lGmep` (`arXiv:2012.01070v1`, `∂ρ` form)**: for any rank-one operator
`R = rankOne ℂ r₂ r₁` on `L²(ℝ, ρ)` and `ε > 0`, `Γ_ε R` acts almost everywhere by the
Cauchy-type integral kernel `(r₂ x * conj(r₁ t)) / (x + iε - t)` against `ρ`. -/
theorem gammaReg_rankOne_ae_rho (ρ : Measure ℝ) (hcomp : IsCompact ρ.support)
    (r₁ r₂ : Lp ℂ 2 ρ) {ε : ℝ} (hε : 0 < ε) (f : Lp ℂ 2 ρ) :
    ⇑(gammaReg (multIdOp ρ hcomp) ε (rankOne ℂ r₂ r₁) f) =ᵐ[ρ]
      fun x : ℝ ↦ r₂ x *
        ∫ t : ℝ, (starRingEnd ℂ (r₁ t) * f t) / ((x : ℂ) + Complex.I * (ε : ℂ) - (t : ℂ)) ∂ρ := by
  set A := multIdOp ρ hcomp
  set Z := rankOneKernelCLM hε r₁ r₂
  have hZ_eq : Z = gammaReg A ε (rankOne ℂ r₂ r₁) := by
    rw [eq_gammaReg_iff (isSelfAdjoint_multIdOp ρ hcomp) hε.ne']
    ext g
    have hLHS :
        (((A + (Complex.I * (ε : ℂ)) • (1 : Lp ℂ 2 ρ →L[ℂ] Lp ℂ 2 ρ)) * Z - Z * A) g : ℝ → ℂ) =
          ⇑(A (Z g) + (Complex.I * (ε : ℂ)) • Z g - Z (A g)) := by congr 1
    rw [hLHS]
    filter_upwards [Lp.coeFn_sub (A (Z g) + (Complex.I * (ε : ℂ)) • Z g) (Z (A g)),
      Lp.coeFn_add (A (Z g)) ((Complex.I * (ε : ℂ)) • Z g),
      Lp.coeFn_smul (Complex.I * (ε : ℂ)) (Z g), multIdOp_ae ρ hcomp (Z g),
      coeFn_rankOneKernelCLM hε r₁ r₂ g, coeFn_rankOneKernelCLM hε r₁ r₂ (A g),
      Lp.coeFn_smul ⟪r₁, g⟫_ℂ r₂] with x hsub hadd hsmul hAZ hZg hZAg hrk
    rw [hsub, Pi.sub_apply, hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hAZ, hZg, hZAg,
      rankOne_apply, hrk, Pi.smul_apply, smul_eq_mul]
    have hfactor :
        (x : ℂ) * (r₂ x * rankOneCauchyFactor ε r₁ g x) +
            Complex.I * (ε : ℂ) * (r₂ x * rankOneCauchyFactor ε r₁ g x) -
            r₂ x * rankOneCauchyFactor ε r₁ (A g) x =
          r₂ x * (((x : ℂ) + Complex.I * (ε : ℂ)) * rankOneCauchyFactor ε r₁ g x -
            rankOneCauchyFactor ε r₁ (A g) x) := by ring
    have hint_diff :
        ((x : ℂ) + Complex.I * (ε : ℂ)) * rankOneCauchyFactor ε r₁ g x -
            rankOneCauchyFactor ε r₁ (A g) x = ⟪r₁, g⟫_ℂ := by
      rw [rankOneCauchyFactor, rankOneCauchyFactor, ← integral_const_mul,
        ← integral_sub ((integrable_rankOneKernel hε r₁ g x).const_mul _)
          (integrable_rankOneKernel hε r₁ (A g) x), L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [multIdOp_ae ρ hcomp g] with t ht
      rw [ht, RCLike.inner_apply]
      calc ((x : ℂ) + Complex.I * (ε : ℂ)) *
              (starRingEnd ℂ (r₁ t) * g t / ((x : ℂ) + Complex.I * (ε : ℂ) - (t : ℂ))) -
            starRingEnd ℂ (r₁ t) * ((t : ℂ) * g t) / ((x : ℂ) + Complex.I * (ε : ℂ) - (t : ℂ))
          = (((x : ℂ) + Complex.I * (ε : ℂ) - (t : ℂ)) * (g t * starRingEnd ℂ (r₁ t))) /
              ((x : ℂ) + Complex.I * (ε : ℂ) - (t : ℂ)) := by ring
        _ = g t * starRingEnd ℂ (r₁ t) := mul_div_cancel_left₀ _ (add_I_mul_sub_ne_zero hε x t)
    rw [hfactor, hint_diff, mul_comm]
  rw [← hZ_eq]
  exact coeFn_rankOneKernelCLM hε r₁ r₂ f

/-- **`lGmep` (equation `frmGmep` in `arXiv:2012.01070v1`)**: under `ρ ≪ volume`,
for any rank-one operator `R = rankOne ℂ r₂ r₁` on `L²(ℝ, ρ)` and `ε > 0`,
`(Γ_ε R f)(x) = ∫_ℝ (r₂(x) * conj(r₁(t)) * ρ̃(t) * f(t)) / (x + iε - t) dt` for `ρ`-a.e. `x`. -/
theorem gammaReg_rankOne_ae (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hcomp : IsCompact ρ.support)
    (hAC : ρ ≪ volume) (r₁ r₂ : Lp ℂ 2 ρ) {ε : ℝ} (hε : 0 < ε) (f : Lp ℂ 2 ρ) :
    ⇑(gammaReg (multIdOp ρ hcomp) ε (rankOne ℂ r₂ r₁) f) =ᵐ[ρ]
      fun x : ℝ ↦ ∫ t : ℝ,
        (r₂ x * starRingEnd ℂ (r₁ t) * btbDensity ρ t * f t) /
          ((x : ℂ) + Complex.I * (ε : ℂ) - (t : ℂ)) := by
  filter_upwards [gammaReg_rankOne_ae_rho ρ hcomp r₁ r₂ hε f] with x hx
  rw [hx, integral_eq_integral_mul_btbDensity_of_ac ρ hAC, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun _ ↦ by ring)

/-- **`rprGmep` (lines 802–823 of `arXiv:2012.01070v1`)**: under Conditions `(A)`
and `(B)`, for every `ε > 0`,
`Γ_ε ((·, r₁) r₂) = -2πi · J ∘ M_{r₂} ∘ P_{+,ε} ∘ M_{\bar r₁ \tilde\rho}`. -/
theorem gammaReg_rankOne_eq (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hcomp : IsCompact ρ.support)
    (hAC : ρ ≪ volume) (hden : MemLp (btbDensity ρ) ∞ volume)
    (r₁ r₂ : Lp ℂ ∞ (volume : Measure ℝ)) {ε : ℝ} (hε : 0 < ε) :
    gammaReg (multIdOp ρ hcomp) ε
        (rankOne ℂ (embedLinfToL2Rho ρ hAC r₂) (embedLinfToL2Rho ρ hAC r₁)) =
      (-2 * (Real.pi : ℂ) * Complex.I) •
        (embedL2ToRho ρ hAC hden ∘L Lp.multiplicationOperator r₂ ∘L
          hardyRieszReg ε ∘L mulConjDensityToL2 ρ hAC hden r₁) := by
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  ext f
  set h : Lp ℂ 2 (volume : Measure ℝ) := mulConjDensityToL2 ρ hAC hden r₁ f
  filter_upwards [gammaReg_rankOne_ae ρ hcomp hAC
      (embedLinfToL2Rho ρ hAC r₁) (embedLinfToL2Rho ρ hAC r₂) hε f,
    coeFn_embedLinfToL2Rho ρ hAC r₂,
    Lp.coeFn_smul (-2 * (Real.pi : ℂ) * Complex.I)
      (embedL2ToRho ρ hAC hden (Lp.multiplicationOperator r₂ (hardyRieszReg ε h))),
    coeFn_embedL2ToRho ρ hAC hden (Lp.multiplicationOperator r₂ (hardyRieszReg ε h)),
    hAC.ae_eq (Lp.multiplicationOperator_ae r₂ (hardyRieszReg ε h)),
    hAC.ae_eq (coeFn_hardyRieszReg_eq_integral hε h)] with x hgam hr₂ hsmul hJ hMr₂ hP
  rw [hgam, hr₂, smul_apply, comp_apply, comp_apply, comp_apply, hsmul, Pi.smul_apply, smul_eq_mul,
    hJ, hMr₂, smul_eq_mul, hP]
  have hcoeff :
      (-2 * (Real.pi : ℂ) * Complex.I) * (r₂ x * ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ∫ t : ℝ, h t / ((t : ℂ) - (x : ℂ) - Complex.I * (ε : ℂ)))) =
      (-r₂ x) * ∫ t : ℝ, h t / ((t : ℂ) - (x : ℂ) - Complex.I * (ε : ℂ)) := by
    calc (-2 * (Real.pi : ℂ) * Complex.I) * (r₂ x * ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
            ∫ t : ℝ, h t / ((t : ℂ) - (x : ℂ) - Complex.I * (ε : ℂ))))
        = -(((2 * (Real.pi : ℂ) * Complex.I) * (2 * (Real.pi : ℂ) * Complex.I)⁻¹) *
            (r₂ x * ∫ t : ℝ, h t / ((t : ℂ) - (x : ℂ) - Complex.I * (ε : ℂ)))) := by ring
      _ = (-r₂ x) * ∫ t : ℝ, h t / ((t : ℂ) - (x : ℂ) - Complex.I * (ε : ℂ)) := by
          rw [mul_inv_cancel₀ h2piI, one_mul, neg_mul]
  rw [hcoeff, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_mulConjDensityToL2 ρ hAC hden r₁ f,
    Measure.ae_rnDeriv_ne_zero_imp_of_ae (μ := ρ) (ν := volume)
      (coeFn_embedLinfToL2Rho ρ hAC r₁)] with t hht hr₁
  have hr₁_den :
      starRingEnd ℂ ((embedLinfToL2Rho ρ hAC r₁) t) * btbDensity ρ t =
        starRingEnd ℂ (r₁ t) * btbDensity ρ t := by
    by_cases h0 : ρ.rnDeriv volume t = 0
    · rw [btbDensity_eq_zero_of_rnDeriv_eq_zero h0, mul_zero, mul_zero]
    · rw [hr₁ h0]
  rw [hht, mul_assoc (r₂ x), hr₁_den,
    show (x : ℂ) + Complex.I * (ε : ℂ) - (t : ℂ) =
      -((t : ℂ) - (x : ℂ) - Complex.I * (ε : ℂ)) by ring, div_neg]
  ring

private lemma tendsto_gammaReg_rankOne_apply (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hcomp : IsCompact ρ.support) (hAC : ρ ≪ volume) (hden : MemLp (btbDensity ρ) ∞ volume)
    (r₁ r₂ : Lp ℂ ∞ (volume : Measure ℝ)) (f : Lp ℂ 2 ρ) :
    Tendsto
      (fun ε : ℝ ↦ gammaReg (multIdOp ρ hcomp) ε
        (rankOne ℂ (embedLinfToL2Rho ρ hAC r₂) (embedLinfToL2Rho ρ hAC r₁)) f)
      (𝓝[>] (0 : ℝ))
      (𝓝 (((-2 * (Real.pi : ℂ) * Complex.I) •
        (embedL2ToRho ρ hAC hden ∘L Lp.multiplicationOperator r₂ ∘L
          hardyRieszProj ∘L mulConjDensityToL2 ρ hAC hden r₁)) f)) := by
  let L : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 ρ :=
    (-2 * (Real.pi : ℂ) * Complex.I) • (embedL2ToRho ρ hAC hden ∘L Lp.multiplicationOperator r₂)
  refine ((L.continuous.tendsto _).comp
    (tendsto_hardyRieszReg_apply (mulConjDensityToL2 ρ hAC hden r₁ f))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [gammaReg_rankOne_eq ρ hcomp hAC hden r₁ r₂ hε]; rfl

/-- **`prGmR` (membership in `Dom(Γ)`, lines 824–849 of `arXiv:2012.01070v1`)**:
under Conditions `(A)` and `(B)`, `rankOne ℂ r₂ r₁ ∈ Dom(Γ)`. -/
theorem memDomGamma_rankOne (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hcomp : IsCompact ρ.support)
    (hAC : ρ ≪ volume) (hden : MemLp (btbDensity ρ) ∞ volume)
    (r₁ r₂ : Lp ℂ ∞ (volume : Measure ℝ)) :
    MemDomGamma (multIdOp ρ hcomp)
      (rankOne ℂ (embedLinfToL2Rho ρ hAC r₂) (embedLinfToL2Rho ρ hAC r₁)) := by
  rw [memDomGamma_iff]
  exact ⟨(-2 * (Real.pi : ℂ) * Complex.I) •
    (embedL2ToRho ρ hAC hden ∘L Lp.multiplicationOperator r₂ ∘L
      hardyRieszProj ∘L mulConjDensityToL2 ρ hAC hden r₁),
    tendsto_gammaReg_rankOne_apply ρ hcomp hAC hden r₁ r₂⟩

/-- **`prGmR` (equation `rprGmR`, lines 824–849 of `arXiv:2012.01070v1`)**:
under Conditions `(A)` and `(B)`,
`Γ ((·, r₁) r₂) = -2πi · J ∘ M_{r₂} ∘ P_+ ∘ M_{\bar r₁ \tilde\rho}`. -/
theorem gammaLim_rankOne_eq (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hcomp : IsCompact ρ.support)
    (hAC : ρ ≪ volume) (hden : MemLp (btbDensity ρ) ∞ volume)
    (r₁ r₂ : Lp ℂ ∞ (volume : Measure ℝ)) :
    gammaLim (multIdOp ρ hcomp)
        (rankOne ℂ (embedLinfToL2Rho ρ hAC r₂) (embedLinfToL2Rho ρ hAC r₁)) =
      (-2 * (Real.pi : ℂ) * Complex.I) •
        (embedL2ToRho ρ hAC hden ∘L Lp.multiplicationOperator r₂ ∘L
          hardyRieszProj ∘L mulConjDensityToL2 ρ hAC hden r₁) :=
  gammaLim_eq_of_tendsto (tendsto_gammaReg_rankOne_apply ρ hcomp hAC hden r₁ r₂)

end RankOneGammaFormulas

end Papers.arxiv_2012_01070
