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

public import Papers.arxiv_2012_01070.RankOneGamma
public import TauCeti.MeasureTheory.Function.Lp.LinftyAlgebra
import PaperLib.Analysis.Normed.NeumannExpansion
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Friedrichs Equations and Hardy Boundedness of `P_+ ρ̃` (`arXiv:2012.01070`)

Formalization of the BTB consequences (`dfBBT`, `dfps`, and `solRplmn`, lines 853–985) of
Leonid Zelenko, *Criterion of holomorphy with respect to a coupling constant of continuous functions
of a perturbed self-adjoint operator* (`arXiv:2012.01070v1`).

## Contents

- `btbDensityL2`, `coeFn_hardyRieszReg_btbDensityL2`, `memLp_hardyRieszProj_btbDensityL2_top`,
  `hardyProjBtbLinf`: `P_+ ρ̃ ∈ L∞(ℝ)` under `HasBTBProperty ρ`, proved via the uniform `L∞`
  bound on `P_{+,ε} ρ̃ = (2πi)⁻¹ B ρ(· + iε)` and `L²` convergence `P_{+,ε} → P_+`.
- `btbSmallRadius`, `psiDenom`, `psiGamma`, `psiGammaConjStar`,
  `differentiableOn_psiGamma`, `differentiableOn_psiGammaConjStar`,
  `hasDerivAt_id_smul_psiGamma_zero`, `hasDerivAt_id_smul_psiGammaConjStar_zero`: bounded
  multiplier symbols `ψ_γ(x) = (1 + 2πi γ (P_+ ρ̃)(x))⁻¹` and `(ψ_{γ⋆})⋆(x)`, their holomorphy
  on `ball 0 (btbSmallRadius ρ hBTB)`, and their derivatives at `0`.
- `friedrichsRPlus`, `friedrichsRMinus`, `friedrichsRPlus_eq`, `friedrichsRMinus_eq`,
  `friedrichsRPlus_unique`, `friedrichsRMinus_unique`, `gammaLim_friedrichsRPlus`,
  `gammaLim_friedrichsRMinus`: **`solRplmn` (repaired)** — existence and
  uniqueness of solutions `R⁺` and `R⁻` under Condition `(B)` (with `R⁻ = γ (·, M_{ψ_{γ⋆}} g) g`
  correcting `ψ_γ` to `ψ_{γ⋆}`).
-/

public section

noncomputable section

open scoped ComplexInnerProductSpace ENNReal Topology
open Complex ContinuousLinearMap Filter InnerProductSpace MeasureTheory Metric Set

namespace Papers.arxiv_2012_01070

/-! ### Part 1: Boundedness of `P_+ ρ̃` and the Symbol `ψ_γ` -/

section HardyProjBTBDensity

/-- The density `btbDensity ρ` viewed as an element of `L²(ℝ; ℂ)` under `HasBTBProperty ρ`. -/
def btbDensityL2 (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hBTB : HasBTBProperty ρ) :
    Lp ℂ 2 (volume : Measure ℝ) :=
  (memLp_btbDensity_two_of_hasBTBProperty ρ hBTB).toLp (btbDensity ρ)

lemma btbDensityL2_def (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hBTB : HasBTBProperty ρ) :
    btbDensityL2 ρ hBTB = (memLp_btbDensity_two_of_hasBTBProperty ρ hBTB).toLp (btbDensity ρ) := by
  rw [btbDensityL2]

lemma coeFn_btbDensityL2 (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hBTB : HasBTBProperty ρ) :
    ⇑(btbDensityL2 ρ hBTB) =ᵐ[volume] btbDensity ρ := by
  rw [btbDensityL2_def]
  exact (memLp_btbDensity_two_of_hasBTBProperty ρ hBTB).coeFn_toLp

lemma mulDensityToL2_unitConstLp_eq_btbDensityL2 (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hBTB : HasBTBProperty ρ) :
    mulDensityToL2 ρ (absolutelyContinuous_of_hasBTBProperty ρ hBTB)
        (memLp_btbDensity_top_of_hasBTBProperty ρ hBTB) (unitConstLp ρ) =
      btbDensityL2 ρ hBTB := by
  apply Lp.ext
  exact (mulDensityToL2_unitConstLp ρ _ _).trans (coeFn_btbDensityL2 ρ hBTB).symm

/-- For every `ε > 0`, `(P_{+,ε} ρ̃)(u) = (2πi)⁻¹ B ρ(u + iε)` for Lebesgue-a.e. `u ∈ ℝ`. -/
theorem coeFn_hardyRieszReg_btbDensityL2 (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hBTB : HasBTBProperty ρ) {ε : ℝ} (hε : 0 < ε) :
    ⇑(hardyRieszReg ε (btbDensityL2 ρ hBTB)) =ᵐ[volume]
      fun u : ℝ ↦
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          borelTransform ρ ((u : ℂ) + Complex.I * (ε : ℂ)) := by
  filter_upwards [coeFn_hardyRieszReg_eq_integral hε (btbDensityL2 ρ hBTB)] with u hu
  rw [hu]; congr 1
  rw [borelTransform_def, integral_eq_integral_mul_btbDensity ρ hBTB]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_btbDensityL2 ρ hBTB] with s hs
  rw [hs, div_eq_mul_inv, mul_comm (btbDensity ρ s)]
  congr 1; ring

/-- Under `HasBTBProperty ρ`, `P_+ ρ̃` belongs to `L∞(ℝ)`. -/
theorem memLp_hardyRieszProj_btbDensityL2_top (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hBTB : HasBTBProperty ρ) :
    MemLp ⇑(hardyRieszProj (btbDensityL2 ρ hBTB)) ∞ (volume : Measure ℝ) := by
  obtain ⟨C, hC⟩ := (hasBTBProperty_iff ρ).mp hBTB
  let ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hε_pos : ∀ n : ℕ, 0 < ε n := fun n ↦ by positivity
  have htend_ε : Tendsto ε atTop (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ), .of_forall hε_pos⟩
  have htend_L2 : Tendsto (fun n ↦ hardyRieszReg (ε n) (btbDensityL2 ρ hBTB)) atTop
      (𝓝 (hardyRieszProj (btbDensityL2 ρ hBTB))) :=
    (tendsto_hardyRieszReg_apply (btbDensityL2 ρ hBTB)).comp htend_ε
  obtain ⟨ns, -, hae_lim⟩ :=
    (MeasureTheory.tendstoInMeasure_of_tendsto_Lp htend_L2).exists_seq_tendsto_ae
  have hae_reg : ∀ᵐ u : ℝ ∂volume, ∀ k : ℕ,
      hardyRieszReg (ε (ns k)) (btbDensityL2 ρ hBTB) u =
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          borelTransform ρ ((u : ℂ) + Complex.I * (ε (ns k) : ℂ)) :=
    ae_all_iff.mpr fun k ↦ coeFn_hardyRieszReg_btbDensityL2 ρ hBTB (hε_pos (ns k))
  refine memLp_top_of_bound (Lp.aestronglyMeasurable _) (C / (2 * Real.pi)) ?_
  filter_upwards [hae_lim, hae_reg] with u hu_lim hu_reg
  have hle_k : ∀ k : ℕ,
      ‖hardyRieszReg (ε (ns k)) (btbDensityL2 ρ hBTB) u‖ ≤ C / (2 * Real.pi) := fun k ↦ by
    rw [hu_reg k, norm_mul, norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, inv_mul_eq_div]
    have him : 0 < ((u : ℂ) + Complex.I * (ε (ns k) : ℂ)).im := by
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, zero_mul, one_mul, zero_add]
      exact hε_pos (ns k)
    exact div_le_div_of_nonneg_right (hC _ him) (by positivity)
  exact le_of_tendsto hu_lim.norm (.of_forall hle_k)

/-- The essentially bounded symbol `P_+ ρ̃ ∈ L∞(ℝ; ℂ)` under `HasBTBProperty ρ`. -/
def hardyProjBtbLinf (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hBTB : HasBTBProperty ρ) :
    Lp ℂ ∞ (volume : Measure ℝ) :=
  (memLp_hardyRieszProj_btbDensityL2_top ρ hBTB).toLp
    ⇑(hardyRieszProj (btbDensityL2 ρ hBTB))

lemma hardyProjBtbLinf_def (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hBTB : HasBTBProperty ρ) :
    hardyProjBtbLinf ρ hBTB =
      (memLp_hardyRieszProj_btbDensityL2_top ρ hBTB).toLp
        ⇑(hardyRieszProj (btbDensityL2 ρ hBTB)) := by
  rw [hardyProjBtbLinf]

lemma coeFn_hardyProjBtbLinf (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hBTB : HasBTBProperty ρ) :
    ⇑(hardyProjBtbLinf ρ hBTB) =ᵐ[volume] ⇑(hardyRieszProj (btbDensityL2 ρ hBTB)) := by
  rw [hardyProjBtbLinf_def]
  exact (memLp_hardyRieszProj_btbDensityL2_top ρ hBTB).coeFn_toLp

lemma embedL2ToRho_hardyRieszProj_btbDensityL2 (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hBTB : HasBTBProperty ρ) :
    embedL2ToRho ρ (absolutelyContinuous_of_hasBTBProperty ρ hBTB)
        (memLp_btbDensity_top_of_hasBTBProperty ρ hBTB)
        (hardyRieszProj (btbDensityL2 ρ hBTB)) =
      embedLinfToL2Rho ρ (absolutelyContinuous_of_hasBTBProperty ρ hBTB)
        (hardyProjBtbLinf ρ hBTB) := by
  have hAC := absolutelyContinuous_of_hasBTBProperty ρ hBTB
  apply Lp.ext
  filter_upwards [coeFn_embedL2ToRho ρ hAC _ (hardyRieszProj (btbDensityL2 ρ hBTB)),
    coeFn_embedLinfToL2Rho ρ hAC (hardyProjBtbLinf ρ hBTB),
    hAC.ae_eq (coeFn_hardyProjBtbLinf ρ hBTB)] with t h1 h2 h3
  rw [h1, h2, h3]

/-- Radius `(2π ‖P_+ ρ̃‖_∞ + 1)⁻¹ > 0` on which `1 + 2πi γ P_+ ρ̃` is invertible in `L∞(ℝ)`. -/
def btbSmallRadius (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hBTB : HasBTBProperty ρ) : ℝ :=
  (2 * Real.pi * ‖hardyProjBtbLinf ρ hBTB‖ + 1)⁻¹

lemma btbSmallRadius_def (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hBTB : HasBTBProperty ρ) :
    btbSmallRadius ρ hBTB = (2 * Real.pi * ‖hardyProjBtbLinf ρ hBTB‖ + 1)⁻¹ := by
  rw [btbSmallRadius]

lemma btbSmallRadius_pos (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hBTB : HasBTBProperty ρ) :
    0 < btbSmallRadius ρ hBTB := by
  rw [btbSmallRadius]; positivity

lemma two_pi_mul_norm_mul_hardyProj_lt_one {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    {hBTB : HasBTBProperty ρ} {γ : ℂ} (hγ : γ ∈ Metric.ball (0 : ℂ) (btbSmallRadius ρ hBTB)) :
    ‖(2 * (Real.pi : ℂ) * Complex.I * γ) • hardyProjBtbLinf ρ hBTB‖ < 1 := by
  rw [norm_smul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  have hball : ‖γ‖ < (2 * Real.pi * ‖hardyProjBtbLinf ρ hBTB‖ + 1)⁻¹ := by
    simpa only [Metric.mem_ball, dist_zero_right, btbSmallRadius] using hγ
  have hden : 0 < 2 * Real.pi * ‖hardyProjBtbLinf ρ hBTB‖ + 1 := by positivity
  have h1 : ‖γ‖ * (2 * Real.pi * ‖hardyProjBtbLinf ρ hBTB‖ + 1) < 1 :=
    (lt_div_iff₀ hden).mp (by rwa [← inv_eq_one_div])
  nlinarith [norm_nonneg γ, norm_nonneg (hardyProjBtbLinf ρ hBTB)]

/-- Denominator symbol `1 + 2πi γ P_+ ρ̃` in `L∞(ℝ)`. -/
def psiDenom (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hBTB : HasBTBProperty ρ) (γ : ℂ) :
    Lp ℂ ∞ (volume : Measure ℝ) :=
  1 + (2 * (Real.pi : ℂ) * Complex.I * γ) • hardyProjBtbLinf ρ hBTB

lemma psiDenom_def (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hBTB : HasBTBProperty ρ) (γ : ℂ) :
    psiDenom ρ hBTB γ = 1 + (2 * (Real.pi : ℂ) * Complex.I * γ) • hardyProjBtbLinf ρ hBTB := by
  rw [psiDenom]

lemma psiDenom_zero (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hBTB : HasBTBProperty ρ) :
    psiDenom ρ hBTB 0 = 1 := by
  rw [psiDenom_def, mul_zero, zero_smul, add_zero]

lemma isUnit_psiDenom {ρ : Measure ℝ} [IsFiniteMeasure ρ] {hBTB : HasBTBProperty ρ}
    {γ : ℂ} (hγ : γ ∈ Metric.ball (0 : ℂ) (btbSmallRadius ρ hBTB)) :
    IsUnit (psiDenom ρ hBTB γ) := by
  rw [psiDenom_def]
  exact NormedRing.isUnit_one_add_of_norm_lt_one (two_pi_mul_norm_mul_hardyProj_lt_one hγ)

/-- Multiplier symbol `ψ_γ = (1 + 2πi γ P_+ ρ̃)⁻¹ ∈ L∞(ℝ)` (`dfps`). -/
def psiGamma (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hBTB : HasBTBProperty ρ) (γ : ℂ) :
    Lp ℂ ∞ (volume : Measure ℝ) :=
  Ring.inverse (psiDenom ρ hBTB γ)

lemma psiGamma_def (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hBTB : HasBTBProperty ρ) (γ : ℂ) :
    psiGamma ρ hBTB γ = Ring.inverse (psiDenom ρ hBTB γ) := by
  rw [psiGamma]

@[simp]
lemma psiGamma_zero (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hBTB : HasBTBProperty ρ) :
    psiGamma ρ hBTB 0 = 1 := by
  rw [psiGamma_def, psiDenom_zero, Ring.inverse_one]

lemma psiGamma_mul_psiDenom {ρ : Measure ℝ} [IsFiniteMeasure ρ] {hBTB : HasBTBProperty ρ}
    {γ : ℂ} (hγ : γ ∈ Metric.ball (0 : ℂ) (btbSmallRadius ρ hBTB)) :
    psiGamma ρ hBTB γ * psiDenom ρ hBTB γ = 1 := by
  rw [psiGamma_def]
  exact Ring.inverse_mul_cancel _ (isUnit_psiDenom hγ)

lemma psiDenom_mul_psiGamma {ρ : Measure ℝ} [IsFiniteMeasure ρ] {hBTB : HasBTBProperty ρ}
    {γ : ℂ} (hγ : γ ∈ Metric.ball (0 : ℂ) (btbSmallRadius ρ hBTB)) :
    psiDenom ρ hBTB γ * psiGamma ρ hBTB γ = 1 := by
  rw [mul_comm]; exact psiGamma_mul_psiDenom hγ

lemma one_sub_two_pi_I_mul_psiGamma {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    {hBTB : HasBTBProperty ρ} {γ : ℂ}
    (hγ : γ ∈ Metric.ball (0 : ℂ) (btbSmallRadius ρ hBTB)) :
    (1 : Lp ℂ ∞ (volume : Measure ℝ)) -
        (2 * (Real.pi : ℂ) * Complex.I * γ) • (psiGamma ρ hBTB γ * hardyProjBtbLinf ρ hBTB) =
      psiGamma ρ hBTB γ := by
  have hmul : psiGamma ρ hBTB γ +
      (2 * (Real.pi : ℂ) * Complex.I * γ) • (psiGamma ρ hBTB γ * hardyProjBtbLinf ρ hBTB) = 1 := by
    calc psiGamma ρ hBTB γ +
          (2 * (Real.pi : ℂ) * Complex.I * γ) •
            (psiGamma ρ hBTB γ * hardyProjBtbLinf ρ hBTB)
        = psiGamma ρ hBTB γ *
            (1 + (2 * (Real.pi : ℂ) * Complex.I * γ) • hardyProjBtbLinf ρ hBTB) := by
          rw [mul_add, mul_one, mul_smul_comm]
      _ = psiGamma ρ hBTB γ * psiDenom ρ hBTB γ := by rw [← psiDenom_def]
      _ = 1 := psiGamma_mul_psiDenom hγ
  exact sub_eq_of_eq_add hmul.symm

lemma differentiableOn_psiGamma (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hBTB : HasBTBProperty ρ) :
    DifferentiableOn ℂ (psiGamma ρ hBTB) (Metric.ball (0 : ℂ) (btbSmallRadius ρ hBTB)) := by
  intro γ hγ
  have hden : DifferentiableAt ℂ (psiDenom ρ hBTB) γ := by
    change DifferentiableAt ℂ
      (fun w : ℂ ↦ 1 + (2 * (Real.pi : ℂ) * Complex.I * w) • hardyProjBtbLinf ρ hBTB) γ
    exact (differentiableAt_const _).add
      (((differentiableAt_const _).mul differentiableAt_id).smul_const _)
  exact ((differentiableAt_inverse (𝕜 := ℂ) (isUnit_psiDenom hγ)).comp γ hden)
    |>.differentiableWithinAt

/-- Holomorphic conjugate symbol `star (ψ_{star γ}) = (1 - 2πi γ star(P_+ ρ̃))⁻¹` in `L∞(ℝ)`. -/
def psiGammaConjStar (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hBTB : HasBTBProperty ρ) (γ : ℂ) :
    Lp ℂ ∞ (volume : Measure ℝ) :=
  star (psiGamma ρ hBTB (starRingEnd ℂ γ))

lemma psiGammaConjStar_def (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hBTB : HasBTBProperty ρ)
    (γ : ℂ) :
    psiGammaConjStar ρ hBTB γ = star (psiGamma ρ hBTB (starRingEnd ℂ γ)) := by
  rw [psiGammaConjStar]

lemma psiGammaConjStar_of_real (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hBTB : HasBTBProperty ρ)
    (γ : ℝ) :
    psiGammaConjStar ρ hBTB (γ : ℂ) = star (psiGamma ρ hBTB (γ : ℂ)) := by
  rw [psiGammaConjStar_def, Complex.conj_ofReal]

@[simp]
lemma psiGammaConjStar_zero (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hBTB : HasBTBProperty ρ) :
    psiGammaConjStar ρ hBTB 0 = 1 := by
  rw [psiGammaConjStar_def, map_zero, psiGamma_zero, star_one]

lemma psiGammaConjStar_eq_inverse (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hBTB : HasBTBProperty ρ)
    (γ : ℂ) :
    psiGammaConjStar ρ hBTB γ =
      Ring.inverse
        (1 - (2 * (Real.pi : ℂ) * Complex.I * γ) • star (hardyProjBtbLinf ρ hBTB)) := by
  have hstar : star (psiDenom ρ hBTB (starRingEnd ℂ γ)) =
      1 - (2 * (Real.pi : ℂ) * Complex.I * γ) • star (hardyProjBtbLinf ρ hBTB) := by
    rw [psiDenom_def, star_add, star_one, star_smul, Complex.star_def, map_mul, map_mul, map_mul,
      map_ofNat, Complex.conj_ofReal, Complex.conj_I, RingHomCompTriple.comp_apply,
      RingHom.id_apply]
    have heq : 2 * (Real.pi : ℂ) * -Complex.I * γ = -(2 * (Real.pi : ℂ) * Complex.I * γ) := by
      ring
    rw [heq, neg_smul, ← sub_eq_add_neg]
  rw [psiGammaConjStar_def, psiGamma_def, ← Ring.inverse_star, hstar]

lemma isUnit_psiConjDenom {ρ : Measure ℝ} [IsFiniteMeasure ρ] {hBTB : HasBTBProperty ρ}
    {γ : ℂ} (hγ : γ ∈ Metric.ball (0 : ℂ) (btbSmallRadius ρ hBTB)) :
    IsUnit (1 - (2 * (Real.pi : ℂ) * Complex.I * γ) • star (hardyProjBtbLinf ρ hBTB)) := by
  have hγ' : starRingEnd ℂ γ ∈ Metric.ball (0 : ℂ) (btbSmallRadius ρ hBTB) := by
    simpa only [Metric.mem_ball, dist_zero_right, Complex.norm_conj] using hγ
  have hlt : ‖-((2 * (Real.pi : ℂ) * Complex.I * γ) • star (hardyProjBtbLinf ρ hBTB))‖ < 1 := by
    have hnorm : ‖2 * (Real.pi : ℂ) * Complex.I * γ‖ =
        ‖2 * (Real.pi : ℂ) * Complex.I * starRingEnd ℂ γ‖ := by
      simp only [norm_mul, Complex.norm_conj]
    rw [norm_neg, norm_smul, norm_star, hnorm]
    simpa only [norm_smul] using two_pi_mul_norm_mul_hardyProj_lt_one hγ'
  rw [sub_eq_add_neg]
  exact NormedRing.isUnit_one_add_of_norm_lt_one hlt

lemma differentiableOn_psiGammaConjStar (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hBTB : HasBTBProperty ρ) :
    DifferentiableOn ℂ (psiGammaConjStar ρ hBTB)
      (Metric.ball (0 : ℂ) (btbSmallRadius ρ hBTB)) := by
  intro γ hγ
  have hfun : psiGammaConjStar ρ hBTB = fun w ↦
      Ring.inverse (1 - (2 * (Real.pi : ℂ) * Complex.I * w) • star (hardyProjBtbLinf ρ hBTB)) :=
    funext (psiGammaConjStar_eq_inverse ρ hBTB)
  rw [hfun]
  have hden : DifferentiableAt ℂ (fun w : ℂ ↦
      1 - (2 * (Real.pi : ℂ) * Complex.I * w) • star (hardyProjBtbLinf ρ hBTB)) γ :=
    (differentiableAt_const _).sub
      (((differentiableAt_const _).mul differentiableAt_id).smul_const _)
  exact ((differentiableAt_inverse (𝕜 := ℂ) (isUnit_psiConjDenom hγ)).comp γ hden)
    |>.differentiableWithinAt

lemma hasDerivAt_id_smul_psiGamma_zero (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hBTB : HasBTBProperty ρ) :
    HasDerivAt (fun γ : ℂ ↦ γ • psiGamma ρ hBTB γ) 1 0 := by
  have hcont : ContinuousAt (psiGamma ρ hBTB) 0 :=
    ((differentiableOn_psiGamma ρ hBTB).continuousOn.continuousAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (btbSmallRadius_pos ρ hBTB))))
  rw [hasDerivAt_iff_tendsto]
  refine squeeze_zero (g := fun x' : ℂ ↦ ‖psiGamma ρ hBTB x' - 1‖)
    (fun _ ↦ by positivity) (fun γ ↦ ?_) ?_
  · rw [zero_smul, sub_zero, sub_zero, ← smul_sub, norm_smul]
    by_cases hγ : ‖γ‖ = 0
    · simp [hγ]
    · rw [← mul_assoc, inv_mul_cancel₀ hγ, one_mul]
  · simpa only [psiGamma_zero, sub_self, norm_zero] using
      (hcont.tendsto.sub_const (1 : Lp ℂ ∞ (volume : Measure ℝ))).norm

lemma hasDerivAt_id_smul_psiGammaConjStar_zero (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hBTB : HasBTBProperty ρ) :
    HasDerivAt (fun γ : ℂ ↦ γ • psiGammaConjStar ρ hBTB γ) 1 0 := by
  have hcont : ContinuousAt (psiGammaConjStar ρ hBTB) 0 :=
    ((differentiableOn_psiGammaConjStar ρ hBTB).continuousOn.continuousAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (btbSmallRadius_pos ρ hBTB))))
  rw [hasDerivAt_iff_tendsto]
  refine squeeze_zero (g := fun x' : ℂ ↦ ‖psiGammaConjStar ρ hBTB x' - 1‖)
    (fun _ ↦ by positivity) (fun γ ↦ ?_) ?_
  · rw [zero_smul, sub_zero, sub_zero, ← smul_sub, norm_smul]
    by_cases hγ : ‖γ‖ = 0
    · simp [hγ]
    · rw [← mul_assoc, inv_mul_cancel₀ hγ, one_mul]
  · simpa only [psiGammaConjStar_zero, sub_self, norm_zero] using
      (hcont.tendsto.sub_const (1 : Lp ℂ ∞ (volume : Measure ℝ))).norm

end HardyProjBTBDensity

/-! ### Part 2: Solutions of Friedrichs Equations (`solRplmn`, Repaired) -/

section FriedrichsSolutions

private lemma unitConstLp_ne_zero_of_ne_zero {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    (hρ : ρ ≠ 0) : unitConstLp ρ ≠ 0 := by
  intro h0
  have hae : (fun _ : ℝ ↦ (1 : ℂ)) =ᵐ[ρ] 0 :=
    (coeFn_unitConstLp ρ).symm.trans (h0 ▸ Lp.coeFn_zero ℂ 2 ρ)
  have hzero : ρ {t : ℝ | (1 : ℂ) ≠ 0} = 0 := by
    rw [Filter.EventuallyEq, ae_iff] at hae; simpa only [Pi.zero_apply] using hae
  simp only [ne_eq, one_ne_zero, not_false_eq_true, Set.ofPred_true, Measure.measure_univ_eq_zero]
    at hzero
  exact hρ hzero

private lemma exists_smul_of_rankOne_eq_rankOne {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {y₁ x₁ y₂ x₂ : E}
    (h : rankOne ℂ y₁ x₁ = rankOne ℂ y₂ x₂) (hy₂ : y₂ ≠ 0) (hx₂ : x₂ ≠ 0) :
    ∃ α : ℂ, α ≠ 0 ∧ y₂ = α • y₁ ∧ x₁ = star α • x₂ := by
  have hnx : (‖x₂‖ : ℂ) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx₂))
  have hx2_eq := DFunLike.congr_fun h x₂
  simp only [rankOne_apply, inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap] at hx2_eq
  set c : ℂ := ⟪x₁, x₂⟫_ℂ
  have hc_ne : c ≠ 0 := by
    intro hc0
    rw [hc0, zero_smul] at hx2_eq
    exact smul_ne_zero hnx hy₂ hx2_eq.symm
  have hy1_ne : y₁ ≠ 0 := by
    intro hy1_0
    rw [hy1_0, smul_zero] at hx2_eq
    exact smul_ne_zero hnx hy₂ hx2_eq.symm
  let α : ℂ := c / (‖x₂‖ : ℂ) ^ 2
  have hα_ne : α ≠ 0 := div_ne_zero hc_ne hnx
  have hy2_eq : y₂ = α • y₁ := by
    calc y₂ = (((‖x₂‖ : ℂ) ^ 2)⁻¹ * (‖x₂‖ : ℂ) ^ 2) • y₂ := by
          rw [inv_mul_cancel₀ hnx, one_smul]
      _ = ((‖x₂‖ : ℂ) ^ 2)⁻¹ • (((‖x₂‖ : ℂ) ^ 2) • y₂) := (smul_smul _ _ _).symm
      _ = ((‖x₂‖ : ℂ) ^ 2)⁻¹ • (c • y₁) := by rw [← hx2_eq]
      _ = α • y₁ := by rw [smul_smul]; congr 1; simp only [α, div_eq_mul_inv, mul_comm]
  refine ⟨α, hα_ne, hy2_eq, ?_⟩
  apply ext_inner_right ℂ
  intro f
  have hf_eq := DFunLike.congr_fun h f
  simp only [rankOne_apply, hy2_eq, smul_smul] at hf_eq
  have hscal : ⟪x₁, f⟫_ℂ = ⟪x₂, f⟫_ℂ * α :=
    smul_left_injective ℂ hy1_ne hf_eq
  rw [inner_smul_left, Complex.star_def, starRingEnd_self_apply, mul_comm, hscal]

/-- Solution `R⁺_γ = γ (·, g) M_{ψ_γ} g` of `R⁺ = γ (1 + Γ R⁺) B` (`solRpl`). -/
def friedrichsRPlus (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hBTB : HasBTBProperty ρ) (γ : ℂ) :
    Lp ℂ 2 ρ →L[ℂ] Lp ℂ 2 ρ :=
  γ • rankOne ℂ (embedLinfToL2Rho ρ (absolutelyContinuous_of_hasBTBProperty ρ hBTB)
    (psiGamma ρ hBTB γ)) (unitConstLp ρ)

lemma friedrichsRPlus_def (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hBTB : HasBTBProperty ρ)
    (γ : ℂ) :
    friedrichsRPlus ρ hBTB γ =
      γ • rankOne ℂ (embedLinfToL2Rho ρ (absolutelyContinuous_of_hasBTBProperty ρ hBTB)
        (psiGamma ρ hBTB γ)) (unitConstLp ρ) := by
  rw [friedrichsRPlus]

lemma friedrichsRPlus_eq_rankOne_smul (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hBTB : HasBTBProperty ρ) (γ : ℂ) :
    friedrichsRPlus ρ hBTB γ =
      rankOne ℂ (embedLinfToL2Rho ρ (absolutelyContinuous_of_hasBTBProperty ρ hBTB)
        (γ • psiGamma ρ hBTB γ)) (embedLinfToL2Rho ρ (absolutelyContinuous_of_hasBTBProperty ρ hBTB)
          (1 : Lp ℂ ∞ (volume : Measure ℝ))) := by
  have hAC := absolutelyContinuous_of_hasBTBProperty ρ hBTB
  rw [friedrichsRPlus_def, embedLinfToL2Rho_one ρ hAC, embedLinfToL2Rho_smul ρ hAC]
  ext1 f; rw [smul_apply, rankOne_apply, rankOne_apply, smul_comm]

/-- Solution `R⁻_γ = γ (·, M_{ψ_{γ⋆}} g) g` of `R⁻ = γ B (1 - Γ R⁻)` (repaired `solRmn`). -/
def friedrichsRMinus (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hBTB : HasBTBProperty ρ) (γ : ℂ) :
    Lp ℂ 2 ρ →L[ℂ] Lp ℂ 2 ρ :=
  γ • rankOne ℂ (unitConstLp ρ)
    (embedLinfToL2Rho ρ (absolutelyContinuous_of_hasBTBProperty ρ hBTB)
      (psiGamma ρ hBTB (starRingEnd ℂ γ)))

lemma friedrichsRMinus_def (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hBTB : HasBTBProperty ρ)
    (γ : ℂ) :
    friedrichsRMinus ρ hBTB γ =
      γ • rankOne ℂ (unitConstLp ρ)
        (embedLinfToL2Rho ρ (absolutelyContinuous_of_hasBTBProperty ρ hBTB)
          (psiGamma ρ hBTB (starRingEnd ℂ γ))) := by
  rw [friedrichsRMinus]

lemma friedrichsRMinus_eq_rankOne_smul (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hBTB : HasBTBProperty ρ) (γ : ℂ) :
    friedrichsRMinus ρ hBTB γ =
      rankOne ℂ
        (embedLinfToL2Rho ρ (absolutelyContinuous_of_hasBTBProperty ρ hBTB)
          (1 : Lp ℂ ∞ (volume : Measure ℝ)))
        (embedLinfToL2Rho ρ (absolutelyContinuous_of_hasBTBProperty ρ hBTB)
          (starRingEnd ℂ γ • psiGamma ρ hBTB (starRingEnd ℂ γ))) := by
  have hAC := absolutelyContinuous_of_hasBTBProperty ρ hBTB
  rw [friedrichsRMinus_def, embedLinfToL2Rho_one ρ hAC, embedLinfToL2Rho_smul ρ hAC]
  ext1 f
  rw [smul_apply, rankOne_apply, rankOne_apply, inner_smul_left, starRingEnd_self_apply, smul_smul]

lemma memDomGamma_friedrichsRPlus (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hcomp : IsCompact ρ.support) (hBTB : HasBTBProperty ρ) (γ : ℂ) :
    MemDomGamma (multIdOp ρ hcomp) (friedrichsRPlus ρ hBTB γ) := by
  rw [friedrichsRPlus_eq_rankOne_smul]
  exact memDomGamma_rankOne ρ hcomp (absolutelyContinuous_of_hasBTBProperty ρ hBTB)
    (memLp_btbDensity_top_of_hasBTBProperty ρ hBTB) _ _

lemma memDomGamma_friedrichsRMinus (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hcomp : IsCompact ρ.support) (hBTB : HasBTBProperty ρ) (γ : ℂ) :
    MemDomGamma (multIdOp ρ hcomp) (friedrichsRMinus ρ hBTB γ) := by
  rw [friedrichsRMinus_eq_rankOne_smul]
  exact memDomGamma_rankOne ρ hcomp (absolutelyContinuous_of_hasBTBProperty ρ hBTB)
    (memLp_btbDensity_top_of_hasBTBProperty ρ hBTB) _ _

lemma gammaLim_friedrichsRPlus (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hcomp : IsCompact ρ.support) (hBTB : HasBTBProperty ρ) (γ : ℂ) :
    gammaLim (multIdOp ρ hcomp) (friedrichsRPlus ρ hBTB γ) =
      (-2 * (Real.pi : ℂ) * Complex.I * γ) •
        (embedL2ToRho ρ (absolutelyContinuous_of_hasBTBProperty ρ hBTB)
            (memLp_btbDensity_top_of_hasBTBProperty ρ hBTB) ∘L
          Lp.multiplicationOperator (psiGamma ρ hBTB γ) ∘L hardyRieszProj ∘L
          mulDensityToL2 ρ (absolutelyContinuous_of_hasBTBProperty ρ hBTB)
            (memLp_btbDensity_top_of_hasBTBProperty ρ hBTB)) := by
  have hAC := absolutelyContinuous_of_hasBTBProperty ρ hBTB
  have hden := memLp_btbDensity_top_of_hasBTBProperty ρ hBTB
  rw [friedrichsRPlus_eq_rankOne_smul, gammaLim_rankOne_eq ρ hcomp hAC hden,
    mulConjDensityToL2_one, Lp.multiplicationOperator_smul, smul_comp, comp_smul, smul_smul]

lemma gammaLim_friedrichsRMinus (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hcomp : IsCompact ρ.support) (hBTB : HasBTBProperty ρ) (γ : ℂ) :
    gammaLim (multIdOp ρ hcomp) (friedrichsRMinus ρ hBTB γ) =
      (-2 * (Real.pi : ℂ) * Complex.I * γ) •
        (embedL2ToRho ρ (absolutelyContinuous_of_hasBTBProperty ρ hBTB)
            (memLp_btbDensity_top_of_hasBTBProperty ρ hBTB) ∘L
          hardyRieszProj ∘L
          Lp.multiplicationOperator (psiGammaConjStar ρ hBTB γ) ∘L
          mulDensityToL2 ρ (absolutelyContinuous_of_hasBTBProperty ρ hBTB)
            (memLp_btbDensity_top_of_hasBTBProperty ρ hBTB)) := by
  have hAC := absolutelyContinuous_of_hasBTBProperty ρ hBTB
  have hden := memLp_btbDensity_top_of_hasBTBProperty ρ hBTB
  rw [friedrichsRMinus_eq_rankOne_smul, gammaLim_rankOne_eq ρ hcomp hAC hden]
  have hid : Lp.multiplicationOperator (1 : Lp ℂ ∞ (volume : Measure ℝ)) =
      ContinuousLinearMap.id ℂ (Lp ℂ 2 (volume : Measure ℝ)) := by
    ext1 f; apply Lp.ext
    filter_upwards [Lp.multiplicationOperator_ae (1 : Lp ℂ ∞ (volume : Measure ℝ)) f,
      Lp.coeFn_one (E := ℂ) (μ := volume)] with t h1 h2
    rw [h1, h2, Pi.one_apply, one_smul, id_apply]
  have hmul : mulConjDensityToL2 ρ hAC hden (starRingEnd ℂ γ • psiGamma ρ hBTB (starRingEnd ℂ γ)) =
      γ • (Lp.multiplicationOperator (psiGammaConjStar ρ hBTB γ) ∘L
        mulDensityToL2 ρ hAC hden) := by
    rw [mulConjDensityToL2_def, star_smul, Complex.star_def, starRingEnd_self_apply,
      ← psiGammaConjStar_def, Lp.multiplicationOperator_smul, smul_comp]
  rw [hid, id_comp, hmul, comp_smul, comp_smul, smul_smul]

/-- Existence direction of **`solRplmn`** for `R⁺`:
`friedrichsRPlus` satisfies Condition `(B)` and solves `R⁺ = γ (1 + Γ R⁺) B` (`eqRpl`). -/
theorem friedrichsRPlus_eq (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hcomp : IsCompact ρ.support)
    (hBTB : HasBTBProperty ρ) {γ : ℂ}
    (hγ : γ ∈ Metric.ball (0 : ℂ) (btbSmallRadius ρ hBTB)) :
    friedrichsRPlus ρ hBTB γ =
      γ • ((1 + gammaLim (multIdOp ρ hcomp) (friedrichsRPlus ρ hBTB γ)) *
        rankOneUnitPerturb ρ) := by
  have hAC := absolutelyContinuous_of_hasBTBProperty ρ hBTB
  have hden := memLp_btbDensity_top_of_hasBTBProperty ρ hBTB
  have hgam : gammaLim (multIdOp ρ hcomp) (friedrichsRPlus ρ hBTB γ) (unitConstLp ρ) =
      (-2 * (Real.pi : ℂ) * Complex.I * γ) •
        embedLinfToL2Rho ρ hAC (psiGamma ρ hBTB γ * hardyProjBtbLinf ρ hBTB) := by
    rw [gammaLim_friedrichsRPlus ρ hcomp hBTB γ, smul_apply, comp_apply, comp_apply, comp_apply,
      mulDensityToL2_unitConstLp_eq_btbDensityL2 ρ hBTB,
      ← comp_apply (embedL2ToRho ρ hAC hden) (Lp.multiplicationOperator (psiGamma ρ hBTB γ)),
      ← embedL2ToRho_mulOp_comm ρ hAC hden, comp_apply,
      embedL2ToRho_hardyRieszProj_btbDensityL2 ρ hBTB, ← embedLinfToL2Rho_mul ρ hAC]
  have hvec : ((1 + gammaLim (multIdOp ρ hcomp) (friedrichsRPlus ρ hBTB γ))
      (unitConstLp ρ)) = embedLinfToL2Rho ρ hAC (psiGamma ρ hBTB γ) := by
    rw [add_apply, one_apply_eq_self, hgam, ← embedLinfToL2Rho_one ρ hAC,
      ← embedLinfToL2Rho_smul ρ hAC]
    have hadd : embedLinfToL2Rho ρ hAC 1 +
        embedLinfToL2Rho ρ hAC
          ((-2 * (Real.pi : ℂ) * Complex.I * γ) •
            (psiGamma ρ hBTB γ * hardyProjBtbLinf ρ hBTB)) =
        embedLinfToL2Rho ρ hAC
          (1 - (2 * (Real.pi : ℂ) * Complex.I * γ) •
            (psiGamma ρ hBTB γ * hardyProjBtbLinf ρ hBTB)) := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_add (embedLinfToL2Rho ρ hAC 1)
          (embedLinfToL2Rho ρ hAC
            ((-2 * (Real.pi : ℂ) * Complex.I * γ) •
              (psiGamma ρ hBTB γ * hardyProjBtbLinf ρ hBTB))),
        coeFn_embedLinfToL2Rho ρ hAC 1,
        coeFn_embedLinfToL2Rho ρ hAC
          ((-2 * (Real.pi : ℂ) * Complex.I * γ) •
            (psiGamma ρ hBTB γ * hardyProjBtbLinf ρ hBTB)),
        coeFn_embedLinfToL2Rho ρ hAC
          (1 - (2 * (Real.pi : ℂ) * Complex.I * γ) •
            (psiGamma ρ hBTB γ * hardyProjBtbLinf ρ hBTB)),
        hAC.ae_eq (Lp.coeFn_sub (1 : Lp ℂ ∞ (volume : Measure ℝ))
          ((2 * (Real.pi : ℂ) * Complex.I * γ) •
            (psiGamma ρ hBTB γ * hardyProjBtbLinf ρ hBTB))),
        hAC.ae_eq (Lp.coeFn_smul (-2 * (Real.pi : ℂ) * Complex.I * γ)
          (psiGamma ρ hBTB γ * hardyProjBtbLinf ρ hBTB)),
        hAC.ae_eq (Lp.coeFn_smul (2 * (Real.pi : ℂ) * Complex.I * γ)
          (psiGamma ρ hBTB γ * hardyProjBtbLinf ρ hBTB))] with
          t h1 h2 h3 h4 h5 h6 h7
      rw [h1, Pi.add_apply, h2, h3, h4, h5, Pi.sub_apply, h6, h7, Pi.smul_apply, Pi.smul_apply,
        smul_eq_mul, smul_eq_mul]; ring
    rw [hadd, one_sub_two_pi_I_mul_psiGamma hγ]
  conv_lhs => rw [friedrichsRPlus_def]
  congr 1; ext1 f
  rw [rankOne_apply, mul_apply_eq_comp, rankOneUnitPerturb_apply, map_smul, hvec]

/-- Existence direction of **`solRplmn` (repaired)** for `R⁻`:
`friedrichsRMinus` satisfies Condition `(B)` and solves `R⁻ = γ B (1 - Γ R⁻)` (`eqRmn`). -/
theorem friedrichsRMinus_eq (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hcomp : IsCompact ρ.support)
    (hBTB : HasBTBProperty ρ) {γ : ℂ}
    (hγ : γ ∈ Metric.ball (0 : ℂ) (btbSmallRadius ρ hBTB)) :
    friedrichsRMinus ρ hBTB γ =
      γ • (rankOneUnitPerturb ρ *
        (1 - gammaLim (multIdOp ρ hcomp) (friedrichsRMinus ρ hBTB γ))) := by
  have hAC := absolutelyContinuous_of_hasBTBProperty ρ hBTB
  have hden := memLp_btbDensity_top_of_hasBTBProperty ρ hBTB
  have hγ' : starRingEnd ℂ γ ∈ Metric.ball (0 : ℂ) (btbSmallRadius ρ hBTB) := by
    simpa only [Metric.mem_ball, dist_zero_right, Complex.norm_conj] using hγ
  have hadj_gam : (ContinuousLinearMap.adjoint
      (gammaLim (multIdOp ρ hcomp) (friedrichsRMinus ρ hBTB γ))) (unitConstLp ρ) =
      (2 * (Real.pi : ℂ) * Complex.I * starRingEnd ℂ γ) •
        embedLinfToL2Rho ρ hAC
          (psiGamma ρ hBTB (starRingEnd ℂ γ) * hardyProjBtbLinf ρ hBTB) := by
    rw [gammaLim_friedrichsRMinus ρ hcomp hBTB γ, map_smulₛₗ, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
      adjoint_embedL2ToRho ρ hAC hden, adjoint_mulDensityToL2 ρ hAC hden,
      (isSelfAdjoint_hardyRieszProj).adjoint_eq, Lp.adjoint_multiplicationOperator,
      psiGammaConjStar_def, star_star, smul_apply, comp_apply, comp_apply, comp_apply,
      mulDensityToL2_unitConstLp_eq_btbDensityL2 ρ hBTB,
      ← comp_apply (embedL2ToRho ρ hAC hden)
        (Lp.multiplicationOperator (psiGamma ρ hBTB (starRingEnd ℂ γ))),
      ← embedL2ToRho_mulOp_comm ρ hAC hden, comp_apply,
      embedL2ToRho_hardyRieszProj_btbDensityL2 ρ hBTB, ← embedLinfToL2Rho_mul ρ hAC]
    congr 1
    simp only [map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I]; ring
  have hadj_vec : (ContinuousLinearMap.adjoint
      (1 - gammaLim (multIdOp ρ hcomp) (friedrichsRMinus ρ hBTB γ))) (unitConstLp ρ) =
      embedLinfToL2Rho ρ hAC (psiGamma ρ hBTB (starRingEnd ℂ γ)) := by
    have hadj1 : ContinuousLinearMap.adjoint (1 : Lp ℂ 2 ρ →L[ℂ] Lp ℂ 2 ρ) = 1 :=
      ContinuousLinearMap.adjoint_id
    rw [map_sub, hadj1, sub_apply, one_apply_eq_self, hadj_gam,
      ← embedLinfToL2Rho_one ρ hAC, ← embedLinfToL2Rho_smul ρ hAC]
    have hsub : embedLinfToL2Rho ρ hAC 1 -
        embedLinfToL2Rho ρ hAC
          ((2 * (Real.pi : ℂ) * Complex.I * starRingEnd ℂ γ) •
            (psiGamma ρ hBTB (starRingEnd ℂ γ) * hardyProjBtbLinf ρ hBTB)) =
        embedLinfToL2Rho ρ hAC
          (1 - (2 * (Real.pi : ℂ) * Complex.I * starRingEnd ℂ γ) •
            (psiGamma ρ hBTB (starRingEnd ℂ γ) * hardyProjBtbLinf ρ hBTB)) := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_sub (embedLinfToL2Rho ρ hAC 1)
          (embedLinfToL2Rho ρ hAC
            ((2 * (Real.pi : ℂ) * Complex.I * starRingEnd ℂ γ) •
              (psiGamma ρ hBTB (starRingEnd ℂ γ) * hardyProjBtbLinf ρ hBTB))),
        coeFn_embedLinfToL2Rho ρ hAC 1,
        coeFn_embedLinfToL2Rho ρ hAC
          ((2 * (Real.pi : ℂ) * Complex.I * starRingEnd ℂ γ) •
            (psiGamma ρ hBTB (starRingEnd ℂ γ) * hardyProjBtbLinf ρ hBTB)),
        coeFn_embedLinfToL2Rho ρ hAC
          (1 - (2 * (Real.pi : ℂ) * Complex.I * starRingEnd ℂ γ) •
            (psiGamma ρ hBTB (starRingEnd ℂ γ) * hardyProjBtbLinf ρ hBTB)),
        hAC.ae_eq (Lp.coeFn_sub (1 : Lp ℂ ∞ (volume : Measure ℝ))
          ((2 * (Real.pi : ℂ) * Complex.I * starRingEnd ℂ γ) •
            (psiGamma ρ hBTB (starRingEnd ℂ γ) * hardyProjBtbLinf ρ hBTB)))] with
          t h1 h2 h3 h4 h5
      rw [h1, Pi.sub_apply, h2, h3, h4, h5, Pi.sub_apply]
    rw [hsub, one_sub_two_pi_I_mul_psiGamma hγ']
  conv_lhs => rw [friedrichsRMinus_def]
  congr 1; ext1 f
  rw [rankOne_apply, mul_apply_eq_comp, rankOneUnitPerturb_apply,
    ← ContinuousLinearMap.adjoint_inner_left, hadj_vec]

private lemma embedLinfToL2Rho_eq_of_mul_psiDenom {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    (hBTB : HasBTBProperty ρ) {γ : ℂ}
    (hγ : γ ∈ Metric.ball (0 : ℂ) (btbSmallRadius ρ hBTB))
    {r : Lp ℂ ∞ (volume : Measure ℝ)}
    (heq : embedLinfToL2Rho ρ (absolutelyContinuous_of_hasBTBProperty ρ hBTB) r +
      (2 * (Real.pi : ℂ) * Complex.I * γ) •
        embedLinfToL2Rho ρ (absolutelyContinuous_of_hasBTBProperty ρ hBTB)
          (r * hardyProjBtbLinf ρ hBTB) =
      γ • unitConstLp ρ) :
    embedLinfToL2Rho ρ (absolutelyContinuous_of_hasBTBProperty ρ hBTB) r =
      γ • embedLinfToL2Rho ρ (absolutelyContinuous_of_hasBTBProperty ρ hBTB)
        (psiGamma ρ hBTB γ) := by
  have hAC := absolutelyContinuous_of_hasBTBProperty ρ hBTB
  have hlhs : embedLinfToL2Rho ρ hAC (r * psiDenom ρ hBTB γ) = γ • unitConstLp ρ := by
    rw [← heq]
    apply Lp.ext
    filter_upwards [coeFn_embedLinfToL2Rho ρ hAC (r * psiDenom ρ hBTB γ),
      hAC.ae_eq (Lp.coeFn_mul r (psiDenom ρ hBTB γ)),
      hAC.ae_eq (psiDenom_def ρ hBTB γ ▸ Lp.coeFn_add 1
        ((2 * (Real.pi : ℂ) * Complex.I * γ) • hardyProjBtbLinf ρ hBTB)),
      hAC.ae_eq (Lp.coeFn_one (E := ℂ) (μ := volume)),
      hAC.ae_eq (Lp.coeFn_smul (2 * (Real.pi : ℂ) * Complex.I * γ) (hardyProjBtbLinf ρ hBTB)),
      Lp.coeFn_add (embedLinfToL2Rho ρ hAC r)
        ((2 * (Real.pi : ℂ) * Complex.I * γ) •
          embedLinfToL2Rho ρ hAC (r * hardyProjBtbLinf ρ hBTB)),
      coeFn_embedLinfToL2Rho ρ hAC r,
      Lp.coeFn_smul (2 * (Real.pi : ℂ) * Complex.I * γ)
        (embedLinfToL2Rho ρ hAC (r * hardyProjBtbLinf ρ hBTB)),
      coeFn_embedLinfToL2Rho ρ hAC (r * hardyProjBtbLinf ρ hBTB),
      hAC.ae_eq (Lp.coeFn_mul r (hardyProjBtbLinf ρ hBTB))] with
        t h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    rw [h1, h2, Pi.mul_apply, h3, Pi.add_apply, h4, Pi.one_apply, h5, Pi.smul_apply, smul_eq_mul,
      h6, Pi.add_apply, h7, h8, Pi.smul_apply, smul_eq_mul, h9, h10, Pi.mul_apply]
    ring
  calc embedLinfToL2Rho ρ hAC r
      = embedLinfToL2Rho ρ hAC ((r * psiDenom ρ hBTB γ) * psiGamma ρ hBTB γ) := by
          rw [mul_assoc, psiDenom_mul_psiGamma hγ, mul_one]
    _ = Lp.multiplicationOperator (embedLinfToLinfRho ρ hAC (psiGamma ρ hBTB γ))
          (embedLinfToL2Rho ρ hAC (r * psiDenom ρ hBTB γ)) := by
          rw [mul_comm _ (psiGamma ρ hBTB γ), embedLinfToL2Rho_mul ρ hAC]
    _ = γ • embedLinfToL2Rho ρ hAC (psiGamma ρ hBTB γ) := by
          rw [hlhs, map_smul, ← embedLinfToL2Rho_one ρ hAC, ← embedLinfToL2Rho_mul ρ hAC, mul_one]

/-- Uniqueness direction of **`solRplmn`** for `R⁺`: any rank-one operator
`R = (·, r₁) r₂` with `r₁, r₂ ∈ L∞(ℝ)` solving `R = γ (1 + Γ R) B` equals `friedrichsRPlus`. -/
theorem friedrichsRPlus_unique (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hcomp : IsCompact ρ.support)
    (hBTB : HasBTBProperty ρ) {γ : ℂ}
    (hγ : γ ∈ Metric.ball (0 : ℂ) (btbSmallRadius ρ hBTB))
    {r₁ r₂ : Lp ℂ ∞ (volume : Measure ℝ)}
    (hEq : rankOne ℂ
        (embedLinfToL2Rho ρ (absolutelyContinuous_of_hasBTBProperty ρ hBTB) r₂)
        (embedLinfToL2Rho ρ (absolutelyContinuous_of_hasBTBProperty ρ hBTB) r₁) =
      γ • ((1 + gammaLim (multIdOp ρ hcomp)
        (rankOne ℂ
          (embedLinfToL2Rho ρ (absolutelyContinuous_of_hasBTBProperty ρ hBTB) r₂)
          (embedLinfToL2Rho ρ (absolutelyContinuous_of_hasBTBProperty ρ hBTB) r₁))) *
        rankOneUnitPerturb ρ)) :
    rankOne ℂ
        (embedLinfToL2Rho ρ (absolutelyContinuous_of_hasBTBProperty ρ hBTB) r₂)
        (embedLinfToL2Rho ρ (absolutelyContinuous_of_hasBTBProperty ρ hBTB) r₁) =
      friedrichsRPlus ρ hBTB γ := by
  have hAC := absolutelyContinuous_of_hasBTBProperty ρ hBTB
  have hden := memLp_btbDensity_top_of_hasBTBProperty ρ hBTB
  set R := rankOne ℂ (embedLinfToL2Rho ρ hAC r₂) (embedLinfToL2Rho ρ hAC r₁)
  by_cases hρ0 : ρ = 0
  · subst hρ0
    exact ContinuousLinearMap.ext fun f ↦ Lp.ext (by simp [Filter.EventuallyEq])
  by_cases hR0 : R = 0
  · have hγ0 : γ = 0 := by
      by_contra hγ_ne
      have h0 : ((1 + gammaLim (multIdOp ρ hcomp) 0) * rankOneUnitPerturb ρ) (unitConstLp ρ) =
          0 := by
        have hEq_app := DFunLike.congr_fun hEq (unitConstLp ρ)
        rw [hR0, zero_apply, smul_apply, eq_comm, smul_eq_zero] at hEq_app
        exact hEq_app.resolve_left hγ_ne
      rw [gammaLim_zero, add_zero, one_mul, rankOneUnitPerturb_apply,
        inner_self_eq_norm_sq_to_K, smul_eq_zero] at h0
      rcases h0 with hn0 | hg0
      · have : ‖unitConstLp ρ‖ = 0 :=
          sq_eq_zero_iff.mp (Complex.ofReal_eq_zero.mp (by simpa using hn0))
        exact unitConstLp_ne_zero_of_ne_zero hρ0 (norm_eq_zero.mp this)
      · exact unitConstLp_ne_zero_of_ne_zero hρ0 hg0
    rw [hR0, hγ0, friedrichsRPlus_def, zero_smul]
  · set y₂ := γ • ((1 + gammaLim (multIdOp ρ hcomp) R) (unitConstLp ρ))
    have hR_rk : R = rankOne ℂ y₂ (unitConstLp ρ) := by
      rw [hEq]; ext1 f
      rw [smul_apply, mul_apply_eq_comp, rankOneUnitPerturb_apply, rankOne_apply, map_smul,
        smul_comm]
    have hy₂_ne : y₂ ≠ 0 := by
      intro hy0
      have hrk0 : rankOne ℂ y₂ (unitConstLp ρ) = 0 := by
        ext1 f; simp only [rankOne_apply, hy0, smul_zero, zero_apply]
      rw [hrk0] at hR_rk; exact hR0 hR_rk
    obtain ⟨α, hα_ne, hy₂_smul, hr₁_smul⟩ :=
      exists_smul_of_rankOne_eq_rankOne hR_rk hy₂_ne (unitConstLp_ne_zero_of_ne_zero hρ0)
    let rplus : Lp ℂ ∞ (volume : Measure ℝ) := α • r₂
    have hrplus_eq : embedLinfToL2Rho ρ hAC rplus = y₂ := by
      rw [hy₂_smul, embedLinfToL2Rho_smul]
    have hR_ans : R = rankOne ℂ (embedLinfToL2Rho ρ hAC rplus) (embedLinfToL2Rho ρ hAC 1) := by
      rw [embedLinfToL2Rho_one, hrplus_eq, hR_rk]
    have hgam_R : gammaLim (multIdOp ρ hcomp) R (unitConstLp ρ) =
        (-2 * (Real.pi : ℂ) * Complex.I) •
          embedLinfToL2Rho ρ hAC (rplus * hardyProjBtbLinf ρ hBTB) := by
      rw [hR_ans, gammaLim_rankOne_eq ρ hcomp hAC hden, mulConjDensityToL2_one,
        smul_apply, comp_apply, comp_apply, comp_apply,
        mulDensityToL2_unitConstLp_eq_btbDensityL2 ρ hBTB,
        ← comp_apply (embedL2ToRho ρ hAC hden) (Lp.multiplicationOperator rplus),
        ← embedL2ToRho_mulOp_comm ρ hAC hden, comp_apply,
        embedL2ToRho_hardyRieszProj_btbDensityL2 ρ hBTB, ← embedLinfToL2Rho_mul ρ hAC]
    have hlin : embedLinfToL2Rho ρ hAC rplus +
        (2 * (Real.pi : ℂ) * Complex.I * γ) •
          embedLinfToL2Rho ρ hAC (rplus * hardyProjBtbLinf ρ hBTB) =
        γ • unitConstLp ρ := by
      have h1 : embedLinfToL2Rho ρ hAC rplus =
          γ • unitConstLp ρ +
            (γ * (-2 * (Real.pi : ℂ) * Complex.I)) •
              embedLinfToL2Rho ρ hAC (rplus * hardyProjBtbLinf ρ hBTB) := by
        rw [hrplus_eq]; dsimp only [y₂]
        rw [add_apply, one_apply_eq_self, hgam_R, smul_add, smul_smul]
      have h2 : -(γ * (-2 * (Real.pi : ℂ) * Complex.I)) = 2 * (Real.pi : ℂ) * Complex.I * γ := by
        ring
      calc embedLinfToL2Rho ρ hAC rplus +
              (2 * (Real.pi : ℂ) * Complex.I * γ) •
                embedLinfToL2Rho ρ hAC (rplus * hardyProjBtbLinf ρ hBTB)
          = (γ • unitConstLp ρ +
              (γ * (-2 * (Real.pi : ℂ) * Complex.I)) •
                embedLinfToL2Rho ρ hAC (rplus * hardyProjBtbLinf ρ hBTB)) +
              (-(γ * (-2 * (Real.pi : ℂ) * Complex.I))) •
                embedLinfToL2Rho ρ hAC (rplus * hardyProjBtbLinf ρ hBTB) := by rw [← h1, h2]
        _ = γ • unitConstLp ρ := by rw [add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero]
    have hrplus_sol := embedLinfToL2Rho_eq_of_mul_psiDenom hBTB hγ hlin
    rw [hR_ans, embedLinfToL2Rho_one, hrplus_sol, friedrichsRPlus_def]
    ext1 f; rw [rankOne_apply, smul_apply, rankOne_apply, smul_comm]

/-- Uniqueness direction of **`solRplmn`** (repaired) for `R⁻`: any rank-one
operator `R = (·, r₁) r₂` with `r₁, r₂ ∈ L∞(ℝ)` solving `R = γ B (1 - Γ R)` equals
`friedrichsRMinus`. -/
theorem friedrichsRMinus_unique (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hcomp : IsCompact ρ.support)
    (hBTB : HasBTBProperty ρ) {γ : ℂ}
    (hγ : γ ∈ Metric.ball (0 : ℂ) (btbSmallRadius ρ hBTB))
    {r₁ r₂ : Lp ℂ ∞ (volume : Measure ℝ)}
    (hEq : rankOne ℂ
        (embedLinfToL2Rho ρ (absolutelyContinuous_of_hasBTBProperty ρ hBTB) r₂)
        (embedLinfToL2Rho ρ (absolutelyContinuous_of_hasBTBProperty ρ hBTB) r₁) =
      γ • (rankOneUnitPerturb ρ *
        (1 - gammaLim (multIdOp ρ hcomp)
          (rankOne ℂ
            (embedLinfToL2Rho ρ (absolutelyContinuous_of_hasBTBProperty ρ hBTB) r₂)
            (embedLinfToL2Rho ρ (absolutelyContinuous_of_hasBTBProperty ρ hBTB) r₁))))) :
    rankOne ℂ
        (embedLinfToL2Rho ρ (absolutelyContinuous_of_hasBTBProperty ρ hBTB) r₂)
        (embedLinfToL2Rho ρ (absolutelyContinuous_of_hasBTBProperty ρ hBTB) r₁) =
      friedrichsRMinus ρ hBTB γ := by
  have hAC := absolutelyContinuous_of_hasBTBProperty ρ hBTB
  have hden := memLp_btbDensity_top_of_hasBTBProperty ρ hBTB
  have hγ' : starRingEnd ℂ γ ∈ Metric.ball (0 : ℂ) (btbSmallRadius ρ hBTB) := by
    simpa only [Metric.mem_ball, dist_zero_right, Complex.norm_conj] using hγ
  set R := rankOne ℂ (embedLinfToL2Rho ρ hAC r₂) (embedLinfToL2Rho ρ hAC r₁)
  by_cases hρ0 : ρ = 0
  · subst hρ0
    exact ContinuousLinearMap.ext fun f ↦ Lp.ext (by simp [Filter.EventuallyEq])
  by_cases hR0 : R = 0
  · have hγ0 : γ = 0 := by
      by_contra hγ_ne
      have h0 : (rankOneUnitPerturb ρ * (1 - gammaLim (multIdOp ρ hcomp) 0)) (unitConstLp ρ) =
          0 := by
        have hEq_app := DFunLike.congr_fun hEq (unitConstLp ρ)
        rw [hR0, zero_apply, smul_apply, eq_comm, smul_eq_zero] at hEq_app
        exact hEq_app.resolve_left hγ_ne
      rw [gammaLim_zero, sub_zero, mul_one, rankOneUnitPerturb_apply,
        inner_self_eq_norm_sq_to_K, smul_eq_zero] at h0
      rcases h0 with hn0 | hg0
      · have : ‖unitConstLp ρ‖ = 0 :=
          sq_eq_zero_iff.mp (Complex.ofReal_eq_zero.mp (by simpa using hn0))
        exact unitConstLp_ne_zero_of_ne_zero hρ0 (norm_eq_zero.mp this)
      · exact unitConstLp_ne_zero_of_ne_zero hρ0 hg0
    rw [hR0, hγ0, friedrichsRMinus_def, zero_smul]
  · set x₂ := starRingEnd ℂ γ •
        ((ContinuousLinearMap.adjoint (1 - gammaLim (multIdOp ρ hcomp) R)) (unitConstLp ρ))
    have hR_rk : R = rankOne ℂ (unitConstLp ρ) x₂ := by
      rw [hEq]; ext1 f
      rw [smul_apply, mul_apply_eq_comp, rankOneUnitPerturb_apply, rankOne_apply,
        ← ContinuousLinearMap.adjoint_inner_left, inner_smul_left, starRingEnd_self_apply,
        smul_smul]
    have hx₂_ne : x₂ ≠ 0 := by
      intro hx0
      have hrk0 : rankOne ℂ (unitConstLp ρ) x₂ = 0 := by
        ext1 f; simp only [rankOne_apply, hx0, inner_zero_left, zero_smul, zero_apply]
      rw [hrk0] at hR_rk; exact hR0 hR_rk
    obtain ⟨α, hα_ne, hunit_smul, hr₁_smul⟩ :=
      exists_smul_of_rankOne_eq_rankOne hR_rk (unitConstLp_ne_zero_of_ne_zero hρ0) hx₂_ne
    let rminus : Lp ℂ ∞ (volume : Measure ℝ) := (star α)⁻¹ • r₁
    have hrminus_eq : embedLinfToL2Rho ρ hAC rminus = x₂ := by
      rw [embedLinfToL2Rho_smul, hr₁_smul, smul_smul, inv_mul_cancel₀ (star_ne_zero.mpr hα_ne),
        one_smul]
    have hR_ans : R = rankOne ℂ (embedLinfToL2Rho ρ hAC 1) (embedLinfToL2Rho ρ hAC rminus) := by
      rw [embedLinfToL2Rho_one, hrminus_eq, hR_rk]
    have hadj_gam : (ContinuousLinearMap.adjoint (gammaLim (multIdOp ρ hcomp) R))
        (unitConstLp ρ) =
        (2 * (Real.pi : ℂ) * Complex.I) •
          embedLinfToL2Rho ρ hAC (rminus * hardyProjBtbLinf ρ hBTB) := by
      have hid : Lp.multiplicationOperator (1 : Lp ℂ ∞ (volume : Measure ℝ)) =
          ContinuousLinearMap.id ℂ (Lp ℂ 2 (volume : Measure ℝ)) := by
        ext1 f; apply Lp.ext
        filter_upwards [Lp.multiplicationOperator_ae (1 : Lp ℂ ∞ (volume : Measure ℝ)) f,
          Lp.coeFn_one (E := ℂ) (μ := volume)] with t h1 h2
        rw [h1, h2, Pi.one_apply, one_smul, id_apply]
      rw [hR_ans, gammaLim_rankOne_eq ρ hcomp hAC hden, hid, id_comp, map_smulₛₗ,
        ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
        adjoint_embedL2ToRho ρ hAC hden, adjoint_mulConjDensityToL2 ρ hAC hden,
        (isSelfAdjoint_hardyRieszProj).adjoint_eq, comp_assoc, smul_apply, comp_apply,
        comp_apply, comp_apply, mulDensityToL2_unitConstLp_eq_btbDensityL2 ρ hBTB,
        ← comp_apply (embedL2ToRho ρ hAC hden) (Lp.multiplicationOperator rminus),
        ← embedL2ToRho_mulOp_comm ρ hAC hden, comp_apply,
        embedL2ToRho_hardyRieszProj_btbDensityL2 ρ hBTB, ← embedLinfToL2Rho_mul ρ hAC]
      congr 1
      simp only [map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I]; ring
    have hlin : embedLinfToL2Rho ρ hAC rminus +
        (2 * (Real.pi : ℂ) * Complex.I * starRingEnd ℂ γ) •
          embedLinfToL2Rho ρ hAC (rminus * hardyProjBtbLinf ρ hBTB) =
        starRingEnd ℂ γ • unitConstLp ρ := by
      have h1 : embedLinfToL2Rho ρ hAC rminus =
          starRingEnd ℂ γ • unitConstLp ρ -
            (starRingEnd ℂ γ * (2 * (Real.pi : ℂ) * Complex.I)) •
              embedLinfToL2Rho ρ hAC (rminus * hardyProjBtbLinf ρ hBTB) := by
        have hadj1 : ContinuousLinearMap.adjoint (1 : Lp ℂ 2 ρ →L[ℂ] Lp ℂ 2 ρ) = 1 :=
          ContinuousLinearMap.adjoint_id
        rw [hrminus_eq]; dsimp only [x₂]
        rw [map_sub, hadj1, sub_apply, one_apply_eq_self, hadj_gam, smul_sub, smul_smul]
      have h2 : starRingEnd ℂ γ * (2 * (Real.pi : ℂ) * Complex.I) =
          2 * (Real.pi : ℂ) * Complex.I * starRingEnd ℂ γ := by ring
      rw [h2] at h1
      exact sub_eq_iff_eq_add.mp h1.symm |>.symm
    have hrminus_sol := embedLinfToL2Rho_eq_of_mul_psiDenom hBTB hγ' hlin
    rw [hR_ans, embedLinfToL2Rho_one, hrminus_sol, friedrichsRMinus_def]
    ext1 f
    rw [rankOne_apply, smul_apply, rankOne_apply, inner_smul_left, starRingEnd_self_apply,
      smul_smul]

end FriedrichsSolutions

end Papers.arxiv_2012_01070
