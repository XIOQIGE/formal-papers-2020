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

public import Papers.arxiv_2012_01070.FriedrichsEquations
import PaperLib.Analysis.Normed.NeumannExpansion
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Multiplicative `Γ` Identity and Friedrichs Operator Inverses (`arXiv:2012.01070`)

Formalization of the Friedrichs unitary formulas and inverses (`frmUpl`, `frmUmn`, `prpGm`,
and `invUpl`, lines 988–1192) of Leonid Zelenko, *Criterion of holomorphy with respect to a coupling
constant of continuous functions of a perturbed self-adjoint operator* (`arXiv:2012.01070v1`).

## Contents

- `friedrichsUPlus`, `friedrichsUPlus_eq`: operator
  `U_γ⁺ = 1 + Γ R⁺_γ = 1 - 2πi γ J M_{ψ_γ} P_+ M_{ρ̃}`.
- `friedrichsUMinus`, `friedrichsUMinus_eq`: operator
  `U_γ⁻ = 1 - Γ R⁻_γ = 1 + 2πi γ J P_+ M_{(ψ_{γ⋆})⋆} M_{ρ̃}` (repaired `frmUmn`).
- `gammaLim_friedrichsRPlus_mul_friedrichsRMinus`: **`prpGm` (repaired `mainprp1`)** —
  `Γ R⁺ · Γ R⁻ = Γ (Γ R⁺ · R⁻ + R⁺ · Γ R⁻)`.
- `friedrichsUnitaryRadius`, `friedrichsUPlus_mul_friedrichsUMinus`,
  `friedrichsUMinus_mul_friedrichsUPlus`, `friedrichsUPlus_and_UMinus_mul_eq_one`:
  **`invUpl`** — `U_γ⁺ U_γ⁻ = U_γ⁻ U_γ⁺ = 1` on
  `ball 0 (friedrichsUnitaryRadius ρ hBTB)`.
-/

public section

noncomputable section

open scoped ComplexInnerProductSpace ENNReal Topology
open Complex ContinuousLinearMap Filter InnerProductSpace MeasureTheory Metric Set

namespace Papers.arxiv_2012_01070

section MultiplicativeGammaAndInverses

/-- Operator `U_γ⁺ = 1 + Γ R⁺_γ` (`eqUplmn` / `frmUpl`). -/
def friedrichsUPlus (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hcomp : IsCompact ρ.support)
    (hBTB : HasBTBProperty ρ) (γ : ℂ) : Lp ℂ 2 ρ →L[ℂ] Lp ℂ 2 ρ :=
  1 + gammaLim (multIdOp ρ hcomp) (friedrichsRPlus ρ hBTB γ)

lemma friedrichsUPlus_def (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hcomp : IsCompact ρ.support)
    (hBTB : HasBTBProperty ρ) (γ : ℂ) :
    friedrichsUPlus ρ hcomp hBTB γ =
      1 + gammaLim (multIdOp ρ hcomp) (friedrichsRPlus ρ hBTB γ) := by
  rw [friedrichsUPlus]

/-- Explicit formula `U_γ⁺ = 1 - 2πi γ J M_{ψ_γ} P_+ M_{ρ̃}` (`frmUpl`). -/
theorem friedrichsUPlus_eq (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hcomp : IsCompact ρ.support)
    (hBTB : HasBTBProperty ρ) (γ : ℂ) :
    friedrichsUPlus ρ hcomp hBTB γ =
      1 - (2 * (Real.pi : ℂ) * Complex.I * γ) •
        (embedL2ToRho ρ (absolutelyContinuous_of_hasBTBProperty ρ hBTB)
            (memLp_btbDensity_top_of_hasBTBProperty ρ hBTB) ∘L
          Lp.multiplicationOperator (psiGamma ρ hBTB γ) ∘L hardyRieszProj ∘L
          mulDensityToL2 ρ (absolutelyContinuous_of_hasBTBProperty ρ hBTB)
            (memLp_btbDensity_top_of_hasBTBProperty ρ hBTB)) := by
  rw [friedrichsUPlus_def, gammaLim_friedrichsRPlus]
  have hneg : (-2 * (Real.pi : ℂ) * Complex.I * γ) = -(2 * (Real.pi : ℂ) * Complex.I * γ) := by
    ring
  rw [hneg, neg_smul, ← sub_eq_add_neg]

/-- Operator `U_γ⁻ = 1 - Γ R⁻_γ` (`eqUplmn` / repaired `frmUmn`). -/
def friedrichsUMinus (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hcomp : IsCompact ρ.support)
    (hBTB : HasBTBProperty ρ) (γ : ℂ) : Lp ℂ 2 ρ →L[ℂ] Lp ℂ 2 ρ :=
  1 - gammaLim (multIdOp ρ hcomp) (friedrichsRMinus ρ hBTB γ)

lemma friedrichsUMinus_def (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hcomp : IsCompact ρ.support)
    (hBTB : HasBTBProperty ρ) (γ : ℂ) :
    friedrichsUMinus ρ hcomp hBTB γ =
      1 - gammaLim (multIdOp ρ hcomp) (friedrichsRMinus ρ hBTB γ) := by
  rw [friedrichsUMinus]

/-- Explicit formula `U_γ⁻ = 1 + 2πi γ J P_+ M_{(ψ_{γ⋆})⋆} M_{ρ̃}` (repaired `frmUmn`). -/
theorem friedrichsUMinus_eq (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hcomp : IsCompact ρ.support)
    (hBTB : HasBTBProperty ρ) (γ : ℂ) :
    friedrichsUMinus ρ hcomp hBTB γ =
      1 + (2 * (Real.pi : ℂ) * Complex.I * γ) •
        (embedL2ToRho ρ (absolutelyContinuous_of_hasBTBProperty ρ hBTB)
            (memLp_btbDensity_top_of_hasBTBProperty ρ hBTB) ∘L
          hardyRieszProj ∘L Lp.multiplicationOperator (psiGammaConjStar ρ hBTB γ) ∘L
          mulDensityToL2 ρ (absolutelyContinuous_of_hasBTBProperty ρ hBTB)
            (memLp_btbDensity_top_of_hasBTBProperty ρ hBTB)) := by
  rw [friedrichsUMinus_def, gammaLim_friedrichsRMinus]
  have hneg : (-2 * (Real.pi : ℂ) * Complex.I * γ) = -(2 * (Real.pi : ℂ) * Complex.I * γ) := by
    ring
  rw [hneg, neg_smul, sub_neg_eq_add]

private lemma memLp_hardyRieszReg_btbDensityL2_top (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hBTB : HasBTBProperty ρ) {ε : ℝ} (hε : 0 < ε) :
    MemLp ⇑(hardyRieszReg ε (btbDensityL2 ρ hBTB)) ∞ (volume : Measure ℝ) := by
  obtain ⟨C, hC⟩ := (hasBTBProperty_iff ρ).mp hBTB
  refine memLp_top_of_bound (Lp.aestronglyMeasurable _) (C / (2 * Real.pi)) ?_
  filter_upwards [coeFn_hardyRieszReg_btbDensityL2 ρ hBTB hε] with u hu
  rw [hu, norm_mul, norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, inv_mul_eq_div]
  have him : 0 < ((u : ℂ) + Complex.I * (ε : ℂ)).im := by
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, zero_mul, one_mul, zero_add]
    exact hε
  exact div_le_div_of_nonneg_right (hC _ him) (by positivity)

private def hardyRegBtbLinf (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hBTB : HasBTBProperty ρ)
    {ε : ℝ} (hε : 0 < ε) : Lp ℂ ∞ (volume : Measure ℝ) :=
  (memLp_hardyRieszReg_btbDensityL2_top ρ hBTB hε).toLp ⇑(hardyRieszReg ε (btbDensityL2 ρ hBTB))

private lemma coeFn_hardyRegBtbLinf (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hBTB : HasBTBProperty ρ) {ε : ℝ} (hε : 0 < ε) :
    ⇑(hardyRegBtbLinf ρ hBTB hε) =ᵐ[volume] ⇑(hardyRieszReg ε (btbDensityL2 ρ hBTB)) :=
  (memLp_hardyRieszReg_btbDensityL2_top ρ hBTB hε).coeFn_toLp

private lemma norm_hardyRegBtbLinf_le (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    {C : ℝ} (hC : ∀ z : ℂ, 0 < z.im → ‖borelTransform ρ z‖ ≤ C)
    (hBTB : HasBTBProperty ρ) {ε : ℝ} (hε : 0 < ε) :
    ‖hardyRegBtbLinf ρ hBTB hε‖ ≤ C / (2 * Real.pi) := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC Complex.I (by simp))
  rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
  refine ENNReal.toReal_le_of_le_ofReal (div_nonneg hC0 (by positivity))
    (eLpNormEssSup_le_of_ae_bound ?_)
  filter_upwards [coeFn_hardyRegBtbLinf ρ hBTB hε,
    coeFn_hardyRieszReg_btbDensityL2 ρ hBTB hε] with u h1 h2
  rw [h1, h2, norm_mul, norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, inv_mul_eq_div]
  have him : 0 < ((u : ℂ) + Complex.I * (ε : ℂ)).im := by
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, zero_mul, one_mul, zero_add]
    exact hε
  exact div_le_div_of_nonneg_right (hC _ him) (by positivity)

private lemma ae_norm_le_lp_norm (φ : Lp ℂ ∞ (volume : Measure ℝ)) :
    ∀ᵐ u : ℝ ∂volume, ‖φ u‖ ≤ ‖φ‖ := by
  have htop : eLpNormEssSup (⇑φ) volume ≠ ∞ :=
    eLpNorm_exponent_top (Lp.aestronglyMeasurable φ) ▸ (Lp.memLp φ).eLpNorm_lt_top.ne
  filter_upwards [ae_le_eLpNormEssSup (μ := volume) (f := ⇑φ)] with u hu
  rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable φ), ← toReal_eNorm]
  exact ENNReal.toReal_mono htop hu

private lemma tendsto_mulOp_hardyRegBtbLinf_apply (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hBTB : HasBTBProperty ρ) (h : Lp ℂ 2 (volume : Measure ℝ)) :
    Tendsto
      (fun ε : ℝ ↦
        if hε : 0 < ε then Lp.multiplicationOperator (hardyRegBtbLinf ρ hBTB hε) h else 0)
      (𝓝[>] (0 : ℝ)) (𝓝 (Lp.multiplicationOperator (hardyProjBtbLinf ρ hBTB) h)) := by
  refine tendsto_iff_seq_tendsto.mpr fun s hs ↦ ?_
  have hs_pos : ∀ᶠ n in atTop, 0 < s n := hs.eventually self_mem_nhdsWithin
  obtain ⟨N, hN⟩ := eventually_atTop.mp hs_pos
  suffices ht : Tendsto
      (fun n : ℕ ↦
        Lp.multiplicationOperator (hardyRegBtbLinf ρ hBTB (hN (n + N) (Nat.le_add_left N n))) h)
      atTop (𝓝 (Lp.multiplicationOperator (hardyProjBtbLinf ρ hBTB) h)) by
    rw [← tendsto_add_atTop_iff_nat N]
    exact ht.congr fun n ↦ by
      dsimp only [Function.comp_apply]
      rw [dite_eq_left (hN (n + N) (Nat.le_add_left N n))]
  let sn : ℕ → ℝ := fun n ↦ s (n + N)
  have hsn_pos : ∀ n : ℕ, 0 < sn n := fun n ↦ hN (n + N) (Nat.le_add_left N n)
  have hsn_nhds : Tendsto sn atTop (𝓝[>] (0 : ℝ)) := hs.comp (tendsto_add_atTop_nat N)
  have hL2 : Tendsto (fun n ↦ hardyRieszReg (sn n) (btbDensityL2 ρ hBTB)) atTop
      (𝓝 (hardyRieszProj (btbDensityL2 ρ hBTB))) :=
    (tendsto_hardyRieszReg_apply (btbDensityL2 ρ hBTB)).comp hsn_nhds
  obtain ⟨C, hC⟩ := (hasBTBProperty_iff ρ).mp hBTB
  have hC0 : 0 ≤ C / (2 * Real.pi) :=
    div_nonneg ((norm_nonneg _).trans (hC Complex.I (by simp))) (by positivity)
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨ms, -, hae_lim⟩ :=
    (MeasureTheory.tendstoInMeasure_of_tendsto_Lp (hL2.comp hns)).exists_seq_tendsto_ae
  refine ⟨ms, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  set M : ℝ := max (C / (2 * Real.pi)) ‖hardyProjBtbLinf ρ hBTB‖
  have hM0 : 0 ≤ M := le_max_of_le_left hC0
  have hint_dom : Integrable (fun u : ℝ ↦ (2 * M) ^ 2 * ‖h u‖ ^ 2) volume :=
    ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable h)).mp (Lp.memLp h)).const_mul _
  let F : ℕ → ℝ → ℝ := fun k u ↦
    ‖(Lp.multiplicationOperator (hardyRegBtbLinf ρ hBTB (hsn_pos (ns (ms k)))) h -
        Lp.multiplicationOperator (hardyProjBtbLinf ρ hBTB) h) u‖ ^ 2
  have hF_int : ∀ k : ℕ, Integrable (F k) volume := fun k ↦
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)
  have hnorm_sq : ∀ k : ℕ,
      ‖Lp.multiplicationOperator (hardyRegBtbLinf ρ hBTB (hsn_pos (ns (ms k)))) h -
          Lp.multiplicationOperator (hardyProjBtbLinf ρ hBTB) h‖ =
        Real.sqrt (∫ u : ℝ, F k u) := fun k ↦ by
    set d := Lp.multiplicationOperator (hardyRegBtbLinf ρ hBTB (hsn_pos (ns (ms k)))) h -
      Lp.multiplicationOperator (hardyProjBtbLinf ρ hBTB) h
    have h1 := L2.inner_def (𝕜 := ℝ) (E := ℂ) (μ := volume) d d
    rw [real_inner_self_eq_norm_sq] at h1
    have h2 : ∫ u : ℝ, ⟪d u, d u⟫_ℝ = ∫ u : ℝ, F k u :=
      integral_congr_ae (.of_forall fun u ↦ real_inner_self_eq_norm_sq (d u))
    rw [← Real.sqrt_sq (norm_nonneg d), h1, h2]
  have hae_F0 : ∀ᵐ u : ℝ ∂volume, Tendsto (fun k ↦ F k u) atTop (𝓝 0) := by
    filter_upwards [hae_lim, coeFn_hardyProjBtbLinf ρ hBTB,
      ae_all_iff.mpr fun k ↦ Lp.coeFn_sub
        (Lp.multiplicationOperator (hardyRegBtbLinf ρ hBTB (hsn_pos (ns (ms k)))) h)
        (Lp.multiplicationOperator (hardyProjBtbLinf ρ hBTB) h),
      ae_all_iff.mpr fun k ↦
        Lp.multiplicationOperator_ae (hardyRegBtbLinf ρ hBTB (hsn_pos (ns (ms k)))) h,
      Lp.multiplicationOperator_ae (hardyProjBtbLinf ρ hBTB) h,
      ae_all_iff.mpr fun k ↦ coeFn_hardyRegBtbLinf ρ hBTB (hsn_pos (ns (ms k)))] with
        u hu_lim hu_proj hu_sub hu_mul1 hu_mul2 hu_reg
    have heq : (fun k ↦ F k u) = fun k ↦
        (‖hardyRieszReg (sn (ns (ms k))) (btbDensityL2 ρ hBTB) u -
          hardyRieszProj (btbDensityL2 ρ hBTB) u‖ * ‖h u‖) ^ 2 := by
      ext k; dsimp only [F]
      rw [hu_sub k, Pi.sub_apply, hu_mul1 k, hu_mul2, hu_reg k, hu_proj, smul_eq_mul, smul_eq_mul,
        ← sub_mul, norm_mul]
    rw [heq]
    have hu_lim' : Tendsto (fun k ↦ hardyRieszReg (sn (ns (ms k))) (btbDensityL2 ρ hBTB) u)
        atTop (𝓝 (hardyRieszProj (btbDensityL2 ρ hBTB) u)) := by
      simpa only [Function.comp_apply] using hu_lim
    simpa only [sub_self, norm_zero, zero_mul, sq] using
      (((hu_lim'.sub_const (hardyRieszProj (btbDensityL2 ρ hBTB) u)).norm.mul_const ‖h u‖).pow 2)
  have hae_Fbdd : ∀ k : ℕ, ∀ᵐ u : ℝ ∂volume, ‖F k u‖ ≤ (2 * M) ^ 2 * ‖h u‖ ^ 2 := fun k ↦ by
    have hreg_le : ∀ᵐ u : ℝ ∂volume,
        ‖hardyRegBtbLinf ρ hBTB (hsn_pos (ns (ms k))) u‖ ≤ M := by
      filter_upwards [ae_norm_le_lp_norm (hardyRegBtbLinf ρ hBTB (hsn_pos (ns (ms k))))] with u hu
      exact hu.trans ((norm_hardyRegBtbLinf_le ρ hC hBTB _).trans (le_max_left _ _))
    have hproj_le : ∀ᵐ u : ℝ ∂volume, ‖hardyProjBtbLinf ρ hBTB u‖ ≤ M := by
      filter_upwards [ae_norm_le_lp_norm (hardyProjBtbLinf ρ hBTB)] with u hu
      exact hu.trans (le_max_right _ _)
    filter_upwards [hreg_le, hproj_le,
      Lp.coeFn_sub (Lp.multiplicationOperator (hardyRegBtbLinf ρ hBTB (hsn_pos (ns (ms k)))) h)
        (Lp.multiplicationOperator (hardyProjBtbLinf ρ hBTB) h),
      Lp.multiplicationOperator_ae (hardyRegBtbLinf ρ hBTB (hsn_pos (ns (ms k)))) h,
      Lp.multiplicationOperator_ae (hardyProjBtbLinf ρ hBTB) h] with u h1 h2 hsub hm1 hm2
    dsimp only [F]
    rw [Real.norm_of_nonneg (sq_nonneg _), hsub, Pi.sub_apply, hm1, hm2, smul_eq_mul, smul_eq_mul,
      ← sub_mul, norm_mul, mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (by linarith)) 2
  have htend_int : Tendsto (fun k ↦ ∫ u : ℝ, F k u) atTop (𝓝 0) := by
    simpa only [integral_zero] using
      MeasureTheory.tendsto_integral_of_dominated_convergence (fun u ↦ (2 * M) ^ 2 * ‖h u‖ ^ 2)
        (fun k ↦ (hF_int k).aestronglyMeasurable) hint_dom hae_Fbdd hae_F0
  have htend_sqrt : Tendsto (fun k ↦ Real.sqrt (∫ u : ℝ, F k u)) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero, Function.comp_def] using
      (Real.continuous_sqrt.tendsto 0).comp htend_int
  exact htend_sqrt.congr fun k ↦ (hnorm_sq k).symm

private lemma tendsto_mulOp_star_hardyRegBtbLinf_apply (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hBTB : HasBTBProperty ρ) (h : Lp ℂ 2 (volume : Measure ℝ)) :
    Tendsto
      (fun ε : ℝ ↦
        if hε : 0 < ε then Lp.multiplicationOperator (star (hardyRegBtbLinf ρ hBTB hε)) h else 0)
      (𝓝[>] (0 : ℝ)) (𝓝 (Lp.multiplicationOperator (star (hardyProjBtbLinf ρ hBTB)) h)) := by
  have hnorm_star : ∀ (φ : Lp ℂ ∞ (volume : Measure ℝ)) (g : Lp ℂ 2 (volume : Measure ℝ)),
      ‖Lp.multiplicationOperator (star φ) g‖ = ‖Lp.multiplicationOperator φ (star g)‖ := by
    intro φ g
    have hae : ∀ᵐ u ∂volume,
        ‖Lp.multiplicationOperator (star φ) g u‖ =
          ‖Lp.multiplicationOperator φ (star g) u‖ := by
      filter_upwards [Lp.multiplicationOperator_ae (star φ) g, Lp.coeFn_star φ,
        Lp.multiplicationOperator_ae φ (star g), Lp.coeFn_star g] with u h1 h2 h3 h4
      rw [h1, h2, Pi.star_apply, h3, h4, Pi.star_apply, smul_eq_mul, smul_eq_mul, norm_mul,
        norm_mul, norm_star, norm_star]
    exact le_antisymm (Lp.norm_le_norm_of_ae_le (hae.mono fun _ h ↦ h.le))
      (Lp.norm_le_norm_of_ae_le (hae.mono fun _ h ↦ h.ge))
  have hmul_sub : ∀ (a b : Lp ℂ ∞ (volume : Measure ℝ)) (g : Lp ℂ 2 (volume : Measure ℝ)),
      Lp.multiplicationOperator a g - Lp.multiplicationOperator b g =
        Lp.multiplicationOperator (a - b) g := fun a b g ↦ by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (Lp.multiplicationOperator a g) (Lp.multiplicationOperator b g),
      Lp.multiplicationOperator_ae a g, Lp.multiplicationOperator_ae b g,
      Lp.multiplicationOperator_ae (a - b) g, Lp.coeFn_sub a b] with u h1 h2 h3 h4 h5
    rw [h1, Pi.sub_apply, h2, h3, h4, h5, Pi.sub_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      ← sub_mul]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have ht := tendsto_iff_norm_sub_tendsto_zero.mp
    (tendsto_mulOp_hardyRegBtbLinf_apply ρ hBTB (star h))
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [dite_eq_left hε, dite_eq_left hε, hmul_sub, hmul_sub, ← star_sub, hnorm_star]

private lemma mulOp_one_eq_id :
    Lp.multiplicationOperator (1 : Lp ℂ ∞ (volume : Measure ℝ)) =
      ContinuousLinearMap.id ℂ (Lp ℂ 2 (volume : Measure ℝ)) := by
  ext1 f; apply Lp.ext
  filter_upwards [Lp.multiplicationOperator_ae (1 : Lp ℂ ∞ (volume : Measure ℝ)) f,
    Lp.coeFn_one (E := ℂ) (μ := volume)] with t h1 h2
  rw [h1, h2, Pi.one_apply, one_smul, id_apply]

private lemma embedL2ToRho_hardyRieszReg_btbDensityL2 (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hBTB : HasBTBProperty ρ) {ε : ℝ} (hε : 0 < ε) :
    embedL2ToRho ρ (absolutelyContinuous_of_hasBTBProperty ρ hBTB)
        (memLp_btbDensity_top_of_hasBTBProperty ρ hBTB)
        (hardyRieszReg ε (btbDensityL2 ρ hBTB)) =
      embedLinfToL2Rho ρ (absolutelyContinuous_of_hasBTBProperty ρ hBTB)
        (hardyRegBtbLinf ρ hBTB hε) := by
  have hAC := absolutelyContinuous_of_hasBTBProperty ρ hBTB
  apply Lp.ext
  filter_upwards [coeFn_embedL2ToRho ρ hAC _ (hardyRieszReg ε (btbDensityL2 ρ hBTB)),
    coeFn_embedLinfToL2Rho ρ hAC (hardyRegBtbLinf ρ hBTB hε),
    hAC.ae_eq (coeFn_hardyRegBtbLinf ρ hBTB hε)] with t h1 h2 h3
  rw [h1, h2, h3]

private lemma adjoint_hardyRieszReg {ε : ℝ} (hε : 0 < ε) :
    ContinuousLinearMap.adjoint (hardyRieszReg ε) = hardyRieszReg ε := by
  rw [hardyRieszReg_def, Lp.adjoint_fourierMultiplierCLM]
  congr 1; apply Lp.ext
  filter_upwards [Lp.coeFn_star (hardyRieszRegSymbolLp ε), coeFn_hardyRieszRegSymbolLp ε] with
    ξ hst hξ
  rw [hst, Pi.star_apply, hξ, hardyRieszRegSymbolFun_def, ite_eq_left hε.le]
  by_cases h0 : ξ ∈ Set.Ici (0 : ℝ)
  · rw [Set.indicator_of_mem h0, Complex.star_def, Complex.conj_ofReal]
  · rw [Set.indicator_of_notMem h0, star_zero]

private lemma two_nhdsWithin_gt_zero :
    Tendsto (fun ε : ℝ ↦ 2 * ε) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, ?_⟩
  · have hcont : Continuous (fun ε : ℝ ↦ (2 : ℝ) * ε) := continuous_const.mul continuous_id
    simpa only [mul_zero] using (hcont.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact mul_pos zero_lt_two hε

private lemma gammaLim_friedrichsRPlus_mul_RMinus (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hcomp : IsCompact ρ.support) (hBTB : HasBTBProperty ρ) (γ : ℂ) :
    gammaLim (multIdOp ρ hcomp) (friedrichsRPlus ρ hBTB γ) * friedrichsRMinus ρ hBTB γ =
      rankOne ℂ
        (embedLinfToL2Rho ρ (absolutelyContinuous_of_hasBTBProperty ρ hBTB)
          ((-2 * (Real.pi : ℂ) * Complex.I) •
            ((γ • psiGamma ρ hBTB γ) * hardyProjBtbLinf ρ hBTB)))
        (embedLinfToL2Rho ρ (absolutelyContinuous_of_hasBTBProperty ρ hBTB)
          (starRingEnd ℂ γ • psiGamma ρ hBTB (starRingEnd ℂ γ))) := by
  have hAC := absolutelyContinuous_of_hasBTBProperty ρ hBTB
  have hden := memLp_btbDensity_top_of_hasBTBProperty ρ hBTB
  ext1 f
  rw [mul_apply_eq_comp, friedrichsRMinus_eq_rankOne_smul ρ hBTB γ, embedLinfToL2Rho_one,
    rankOne_apply, rankOne_apply, map_smul]
  congr 1
  rw [friedrichsRPlus_eq_rankOne_smul ρ hBTB γ, gammaLim_rankOne_eq ρ hcomp hAC hden,
    mulConjDensityToL2_one, smul_apply, comp_apply, comp_apply, comp_apply,
    mulDensityToL2_unitConstLp_eq_btbDensityL2 ρ hBTB,
    ← comp_apply (embedL2ToRho ρ hAC hden) (Lp.multiplicationOperator (γ • psiGamma ρ hBTB γ)),
    ← embedL2ToRho_mulOp_comm ρ hAC hden, comp_apply,
    embedL2ToRho_hardyRieszProj_btbDensityL2 ρ hBTB, ← embedLinfToL2Rho_mul ρ hAC,
    embedLinfToL2Rho_smul]

/-- Rank-one representation of `R⁺ · Γ R⁻`. -/
theorem friedrichsRPlus_mul_gammaLim_RMinus (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hcomp : IsCompact ρ.support) (hBTB : HasBTBProperty ρ) (γ : ℂ) :
    friedrichsRPlus ρ hBTB γ * gammaLim (multIdOp ρ hcomp) (friedrichsRMinus ρ hBTB γ) =
      rankOne ℂ
        (embedLinfToL2Rho ρ (absolutelyContinuous_of_hasBTBProperty ρ hBTB)
          (γ • psiGamma ρ hBTB γ))
        (embedLinfToL2Rho ρ (absolutelyContinuous_of_hasBTBProperty ρ hBTB)
          ((2 * (Real.pi : ℂ) * Complex.I) •
            ((starRingEnd ℂ γ • psiGamma ρ hBTB (starRingEnd ℂ γ)) *
              hardyProjBtbLinf ρ hBTB))) := by
  have hAC := absolutelyContinuous_of_hasBTBProperty ρ hBTB
  have hden := memLp_btbDensity_top_of_hasBTBProperty ρ hBTB
  set sγ := starRingEnd ℂ γ • psiGamma ρ hBTB (starRingEnd ℂ γ)
  ext1 f
  rw [mul_apply_eq_comp, friedrichsRPlus_eq_rankOne_smul ρ hBTB γ, embedLinfToL2Rho_one,
    rankOne_apply, rankOne_apply, ← ContinuousLinearMap.adjoint_inner_left]
  congr 2
  rw [friedrichsRMinus_eq_rankOne_smul ρ hBTB γ, gammaLim_rankOne_eq ρ hcomp hAC hden,
    mulOp_one_eq_id, id_comp, map_smulₛₗ, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_comp, adjoint_embedL2ToRho ρ hAC hden,
    adjoint_mulConjDensityToL2 ρ hAC hden, (isSelfAdjoint_hardyRieszProj).adjoint_eq,
    comp_assoc, smul_apply, comp_apply, comp_apply, comp_apply,
    mulDensityToL2_unitConstLp_eq_btbDensityL2 ρ hBTB,
    ← comp_apply (embedL2ToRho ρ hAC hden) (Lp.multiplicationOperator sγ),
    ← embedL2ToRho_mulOp_comm ρ hAC hden, comp_apply,
    embedL2ToRho_hardyRieszProj_btbDensityL2 ρ hBTB, ← embedLinfToL2Rho_mul ρ hAC,
    embedLinfToL2Rho_smul]
  congr 1
  simp only [map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  ring

private lemma gammaReg_RPlus_mul_RMinus (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hcomp : IsCompact ρ.support) (hBTB : HasBTBProperty ρ) (γ : ℂ) {ε : ℝ} (hε : 0 < ε) :
    gammaReg (multIdOp ρ hcomp) ε (friedrichsRPlus ρ hBTB γ) * friedrichsRMinus ρ hBTB γ =
      rankOne ℂ
        (embedLinfToL2Rho ρ (absolutelyContinuous_of_hasBTBProperty ρ hBTB)
          ((-2 * (Real.pi : ℂ) * Complex.I) •
            ((γ • psiGamma ρ hBTB γ) * hardyRegBtbLinf ρ hBTB hε)))
        (embedLinfToL2Rho ρ (absolutelyContinuous_of_hasBTBProperty ρ hBTB)
          (starRingEnd ℂ γ • psiGamma ρ hBTB (starRingEnd ℂ γ))) := by
  have hAC := absolutelyContinuous_of_hasBTBProperty ρ hBTB
  have hden := memLp_btbDensity_top_of_hasBTBProperty ρ hBTB
  ext1 g
  rw [mul_apply_eq_comp, friedrichsRMinus_eq_rankOne_smul ρ hBTB γ, embedLinfToL2Rho_one,
    rankOne_apply, rankOne_apply, map_smul]
  congr 1
  rw [friedrichsRPlus_eq_rankOne_smul ρ hBTB γ, gammaReg_rankOne_eq ρ hcomp hAC hden _ _ hε,
    mulConjDensityToL2_one, smul_apply, comp_apply, comp_apply, comp_apply,
    mulDensityToL2_unitConstLp_eq_btbDensityL2 ρ hBTB,
    ← comp_apply (embedL2ToRho ρ hAC hden) (Lp.multiplicationOperator (γ • psiGamma ρ hBTB γ)),
    ← embedL2ToRho_mulOp_comm ρ hAC hden, comp_apply,
    embedL2ToRho_hardyRieszReg_btbDensityL2 ρ hBTB hε, ← embedLinfToL2Rho_mul ρ hAC,
    embedLinfToL2Rho_smul]

private lemma RPlus_mul_gammaReg_RMinus (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hcomp : IsCompact ρ.support) (hBTB : HasBTBProperty ρ) (γ : ℂ) {ε : ℝ} (hε : 0 < ε) :
    friedrichsRPlus ρ hBTB γ * gammaReg (multIdOp ρ hcomp) ε (friedrichsRMinus ρ hBTB γ) =
      rankOne ℂ
        (embedLinfToL2Rho ρ (absolutelyContinuous_of_hasBTBProperty ρ hBTB)
          (γ • psiGamma ρ hBTB γ))
        (embedLinfToL2Rho ρ (absolutelyContinuous_of_hasBTBProperty ρ hBTB)
          ((2 * (Real.pi : ℂ) * Complex.I) •
            ((starRingEnd ℂ γ • psiGamma ρ hBTB (starRingEnd ℂ γ)) *
              hardyRegBtbLinf ρ hBTB hε))) := by
  have hAC := absolutelyContinuous_of_hasBTBProperty ρ hBTB
  have hden := memLp_btbDensity_top_of_hasBTBProperty ρ hBTB
  set sγ := starRingEnd ℂ γ • psiGamma ρ hBTB (starRingEnd ℂ γ)
  ext1 g
  rw [mul_apply_eq_comp, friedrichsRPlus_eq_rankOne_smul ρ hBTB γ, embedLinfToL2Rho_one,
    rankOne_apply, rankOne_apply, ← ContinuousLinearMap.adjoint_inner_left]
  congr 2
  rw [friedrichsRMinus_eq_rankOne_smul ρ hBTB γ, gammaReg_rankOne_eq ρ hcomp hAC hden _ _ hε,
    mulOp_one_eq_id, id_comp, map_smulₛₗ, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_comp, adjoint_embedL2ToRho ρ hAC hden,
    adjoint_mulConjDensityToL2 ρ hAC hden, adjoint_hardyRieszReg hε, comp_assoc, smul_apply,
    comp_apply, comp_apply, comp_apply, mulDensityToL2_unitConstLp_eq_btbDensityL2 ρ hBTB,
    ← comp_apply (embedL2ToRho ρ hAC hden) (Lp.multiplicationOperator sγ),
    ← embedL2ToRho_mulOp_comm ρ hAC hden, comp_apply,
    embedL2ToRho_hardyRieszReg_btbDensityL2 ρ hBTB hε, ← embedLinfToL2Rho_mul ρ hAC,
    ← embedLinfToL2Rho_smul ρ hAC]
  congr 2
  simp only [map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  ring

private lemma tendsto_gammaReg_RPlus_mul_RMinus (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hcomp : IsCompact ρ.support) (hBTB : HasBTBProperty ρ) (γ : ℂ) (f : Lp ℂ 2 ρ) :
    Tendsto
      (fun ε : ℝ ↦
        (gammaReg (multIdOp ρ hcomp) ε (friedrichsRPlus ρ hBTB γ) *
          gammaReg (multIdOp ρ hcomp) ε (friedrichsRMinus ρ hBTB γ)) f)
      (𝓝[>] (0 : ℝ))
      (𝓝 ((gammaLim (multIdOp ρ hcomp) (friedrichsRPlus ρ hBTB γ) *
        gammaLim (multIdOp ρ hcomp) (friedrichsRMinus ρ hBTB γ)) f)) := by
  have hAC := absolutelyContinuous_of_hasBTBProperty ρ hBTB
  have hden := memLp_btbDensity_top_of_hasBTBProperty ρ hBTB
  set A := multIdOp ρ hcomp
  set Rplus := friedrichsRPlus ρ hBTB γ
  set Rminus := friedrichsRMinus ρ hBTB γ
  set rγ := γ • psiGamma ρ hBTB γ
  have hdecomp : ∀ ε : ℝ, (gammaReg A ε Rplus * gammaReg A ε Rminus) f =
      gammaReg A ε Rplus (gammaLim A Rminus f) +
        gammaReg A ε Rplus (gammaReg A ε Rminus f - gammaLim A Rminus f) := fun ε ↦ by
    rw [mul_apply_eq_comp, ← map_add, add_sub_cancel]
  simp_rw [hdecomp]
  have ht1 :=
    tendsto_gammaReg_apply (memDomGamma_friedrichsRPlus ρ hcomp hBTB γ) (gammaLim A Rminus f)
  have ht2 : Tendsto
      (fun ε : ℝ ↦ gammaReg A ε Rplus (gammaReg A ε Rminus f - gammaLim A Rminus f))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    set L1 := (-2 * (Real.pi : ℂ) * Complex.I) •
      (embedL2ToRho ρ hAC hden ∘L Lp.multiplicationOperator rγ)
    set C_op : ℝ := ‖L1‖ * ‖mulConjDensityToL2 ρ hAC hden 1‖
    have hbd : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        ‖gammaReg A ε Rplus (gammaReg A ε Rminus f - gammaLim A Rminus f)‖ ≤
          C_op * ‖gammaReg A ε Rminus f - gammaLim A Rminus f‖ := by
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      dsimp only [Rplus]
      rw [friedrichsRPlus_eq_rankOne_smul ρ hBTB γ, gammaReg_rankOne_eq ρ hcomp hAC hden _ _ hε,
        mulConjDensityToL2_one]
      set v := gammaReg A ε Rminus f - gammaLim A Rminus f
      have heq : ((-2 * (Real.pi : ℂ) * Complex.I) •
            (embedL2ToRho ρ hAC hden ∘L Lp.multiplicationOperator rγ ∘L
              hardyRieszReg ε ∘L mulDensityToL2 ρ hAC hden)) v =
          L1 (hardyRieszReg ε (mulDensityToL2 ρ hAC hden v)) := by
        rw [smul_apply, comp_apply, comp_apply, comp_apply]
        rfl
      rw [heq]
      calc ‖L1 (hardyRieszReg ε (mulDensityToL2 ρ hAC hden v))‖
          ≤ ‖L1‖ * ‖hardyRieszReg ε (mulDensityToL2 ρ hAC hden v)‖ := L1.le_opNorm _
        _ ≤ ‖L1‖ * (1 * ‖mulDensityToL2 ρ hAC hden v‖) :=
            mul_le_mul_of_nonneg_left
              ((hardyRieszReg ε).le_opNorm _ |>.trans
                (mul_le_mul_of_nonneg_right (norm_hardyRieszReg_le_one ε) (norm_nonneg _)))
              (norm_nonneg _)
        _ ≤ ‖L1‖ * (‖mulConjDensityToL2 ρ hAC hden 1‖ * ‖v‖) := by
            rw [one_mul, ← mulConjDensityToL2_one]
            exact mul_le_mul_of_nonneg_left ((mulConjDensityToL2 ρ hAC hden 1).le_opNorm v)
              (norm_nonneg _)
        _ = C_op * ‖v‖ := by rw [← mul_assoc]
    have hv0 := tendsto_iff_norm_sub_tendsto_zero.mp
      (tendsto_gammaReg_apply (memDomGamma_friedrichsRMinus ρ hcomp hBTB γ) f)
    exact squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) hbd
      (by simpa only [mul_zero] using hv0.const_mul C_op)
  simpa only [add_zero, mul_apply_eq_comp] using ht1.add ht2

private lemma tendsto_gammaReg_two_mul_eps_lhs (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hcomp : IsCompact ρ.support) (hBTB : HasBTBProperty ρ) (γ : ℂ) (f : Lp ℂ 2 ρ) :
    Tendsto
      (fun ε : ℝ ↦
        gammaReg (multIdOp ρ hcomp) (2 * ε)
          (gammaReg (multIdOp ρ hcomp) ε (friedrichsRPlus ρ hBTB γ) *
            friedrichsRMinus ρ hBTB γ) f)
      (𝓝[>] (0 : ℝ))
      (𝓝 (gammaLim (multIdOp ρ hcomp)
        (gammaLim (multIdOp ρ hcomp) (friedrichsRPlus ρ hBTB γ) *
          friedrichsRMinus ρ hBTB γ) f)) := by
  have hAC := absolutelyContinuous_of_hasBTBProperty ρ hBTB
  have hden := memLp_btbDensity_top_of_hasBTBProperty ρ hBTB
  set A := multIdOp ρ hcomp
  set rγ := γ • psiGamma ρ hBTB γ
  set sγ := starRingEnd ℂ γ • psiGamma ρ hBTB (starRingEnd ℂ γ)
  have hform : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      gammaReg A (2 * ε) (gammaReg A ε (friedrichsRPlus ρ hBTB γ) * friedrichsRMinus ρ hBTB γ) f =
        if hε : 0 < ε then
          ((-2 * (Real.pi : ℂ) * Complex.I) ^ 2) •
            embedL2ToRho ρ hAC hden
              (Lp.multiplicationOperator rγ
                (Lp.multiplicationOperator (hardyRegBtbLinf ρ hBTB hε)
                  (hardyRieszReg (2 * ε) (mulConjDensityToL2 ρ hAC hden sγ f))))
        else 0 := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [dite_eq_left hε, gammaReg_RPlus_mul_RMinus ρ hcomp hBTB γ hε,
      gammaReg_rankOne_eq ρ hcomp hAC hden _ _ (by positivity : 0 < 2 * ε),
      Lp.multiplicationOperator_smul (-2 * (Real.pi : ℂ) * Complex.I),
      ← Lp.multiplicationOperator_comp_multiplicationOperator rγ (hardyRegBtbLinf ρ hBTB hε),
      smul_apply, comp_apply, comp_apply, comp_apply, smul_apply, comp_apply, map_smul, smul_smul,
      ← sq]
  have hlim_val : gammaLim A
      (gammaLim A (friedrichsRPlus ρ hBTB γ) * friedrichsRMinus ρ hBTB γ) f =
      ((-2 * (Real.pi : ℂ) * Complex.I) ^ 2) •
        embedL2ToRho ρ hAC hden
          (Lp.multiplicationOperator rγ
            (Lp.multiplicationOperator (hardyProjBtbLinf ρ hBTB)
              (hardyRieszProj (mulConjDensityToL2 ρ hAC hden sγ f)))) := by
    rw [gammaLim_friedrichsRPlus_mul_RMinus ρ hcomp hBTB γ, gammaLim_rankOne_eq ρ hcomp hAC hden,
      Lp.multiplicationOperator_smul (-2 * (Real.pi : ℂ) * Complex.I),
      ← Lp.multiplicationOperator_comp_multiplicationOperator rγ (hardyProjBtbLinf ρ hBTB),
      smul_apply, comp_apply, comp_apply, comp_apply, smul_apply, comp_apply, map_smul, smul_smul,
      ← sq]
  rw [hlim_val]
  refine Tendsto.congr' (hform.mono fun _ h ↦ h.symm) ?_
  set u₀ := mulConjDensityToL2 ρ hAC hden sγ f
  set L_out := ((-2 * (Real.pi : ℂ) * Complex.I) ^ 2) •
    (embedL2ToRho ρ hAC hden ∘L Lp.multiplicationOperator rγ)
  suffices hmid : Tendsto
      (fun ε : ℝ ↦
        if hε : 0 < ε then
          Lp.multiplicationOperator (hardyRegBtbLinf ρ hBTB hε) (hardyRieszReg (2 * ε) u₀)
        else 0)
      (𝓝[>] (0 : ℝ))
      (𝓝 (Lp.multiplicationOperator (hardyProjBtbLinf ρ hBTB) (hardyRieszProj u₀))) by
    refine ((L_out.continuous.tendsto _).comp hmid).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    simp only [Function.comp_apply, dite_eq_left hε, L_out, smul_apply, comp_apply]
  obtain ⟨C, hC⟩ := (hasBTBProperty_iff ρ).mp hBTB
  have ht_a := tendsto_mulOp_hardyRegBtbLinf_apply ρ hBTB (hardyRieszProj u₀)
  have ht_b : Tendsto
      (fun ε : ℝ ↦
        if hε : 0 < ε then
          Lp.multiplicationOperator (hardyRegBtbLinf ρ hBTB hε)
            (hardyRieszReg (2 * ε) u₀ - hardyRieszProj u₀)
        else 0)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbd : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        ‖if hε : 0 < ε then
            Lp.multiplicationOperator (hardyRegBtbLinf ρ hBTB hε)
              (hardyRieszReg (2 * ε) u₀ - hardyRieszProj u₀)
          else 0‖ ≤ (C / (2 * Real.pi)) * ‖hardyRieszReg (2 * ε) u₀ - hardyRieszProj u₀‖ := by
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      rw [dite_eq_left hε]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right
          ((Lp.norm_multiplicationOperator_le _).trans (norm_hardyRegBtbLinf_le ρ hC hBTB hε))
          (norm_nonneg _))
    have hu0_lim :
        Tendsto (fun ε : ℝ ↦ ‖hardyRieszReg (2 * ε) u₀ - hardyRieszProj u₀‖)
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa only [Function.comp_apply] using
        tendsto_iff_norm_sub_tendsto_zero.mp
          ((tendsto_hardyRieszReg_apply u₀).comp two_nhdsWithin_gt_zero)
    exact squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) hbd
      (by simpa only [mul_zero] using hu0_lim.const_mul (C / (2 * Real.pi)))
  refine (by simpa only [add_zero] using ht_a.add ht_b : Tendsto _ _ _).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  simp only [dite_eq_left hε, ← map_add, add_sub_cancel]

private lemma mulConjDensityToL2_smul_mul (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hAC : ρ ≪ volume) (hden : MemLp (btbDensity ρ) ∞ volume) (c : ℂ)
    (a b : Lp ℂ ∞ (volume : Measure ℝ)) (f : Lp ℂ 2 ρ) :
    mulConjDensityToL2 ρ hAC hden (c • (a * b)) f =
      star c • Lp.multiplicationOperator (star b) (mulConjDensityToL2 ρ hAC hden a f) := by
  rw [mulConjDensityToL2_def, star_smul, star_mul,
    Lp.multiplicationOperator_smul (star c) (star b * star a),
    ← Lp.multiplicationOperator_comp_multiplicationOperator (star b) (star a),
    smul_comp, smul_apply, comp_apply, comp_apply,
    ← comp_apply (Lp.multiplicationOperator (star a)) (mulDensityToL2 ρ hAC hden) f,
    ← mulConjDensityToL2_def]

private lemma tendsto_gammaReg_two_mul_eps_rhs (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hcomp : IsCompact ρ.support) (hBTB : HasBTBProperty ρ) (γ : ℂ) (f : Lp ℂ 2 ρ) :
    Tendsto
      (fun ε : ℝ ↦
        gammaReg (multIdOp ρ hcomp) (2 * ε)
          (friedrichsRPlus ρ hBTB γ *
            gammaReg (multIdOp ρ hcomp) ε (friedrichsRMinus ρ hBTB γ)) f)
      (𝓝[>] (0 : ℝ))
      (𝓝 (gammaLim (multIdOp ρ hcomp)
        (friedrichsRPlus ρ hBTB γ *
          gammaLim (multIdOp ρ hcomp) (friedrichsRMinus ρ hBTB γ)) f)) := by
  have hAC := absolutelyContinuous_of_hasBTBProperty ρ hBTB
  have hden := memLp_btbDensity_top_of_hasBTBProperty ρ hBTB
  set A := multIdOp ρ hcomp
  set rγ := γ • psiGamma ρ hBTB γ
  set sγ := starRingEnd ℂ γ • psiGamma ρ hBTB (starRingEnd ℂ γ)
  have hsc : (-2 * (Real.pi : ℂ) * Complex.I) * star (2 * (Real.pi : ℂ) * Complex.I) =
      (-2 * (Real.pi : ℂ) * Complex.I) ^ 2 := by
    simp only [Complex.star_def, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    ring
  have hform : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      gammaReg A (2 * ε) (friedrichsRPlus ρ hBTB γ * gammaReg A ε (friedrichsRMinus ρ hBTB γ)) f =
        if hε : 0 < ε then
          ((-2 * (Real.pi : ℂ) * Complex.I) ^ 2) •
            embedL2ToRho ρ hAC hden
              (Lp.multiplicationOperator rγ
                (hardyRieszReg (2 * ε)
                  (Lp.multiplicationOperator (star (hardyRegBtbLinf ρ hBTB hε))
                    (mulConjDensityToL2 ρ hAC hden sγ f))))
        else 0 := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [dite_eq_left hε, RPlus_mul_gammaReg_RMinus ρ hcomp hBTB γ hε,
      gammaReg_rankOne_eq ρ hcomp hAC hden _ _ (by positivity : 0 < 2 * ε),
      smul_apply, comp_apply, comp_apply, comp_apply, mulConjDensityToL2_smul_mul, map_smul,
      map_smul, map_smul, smul_smul, hsc]
  have hlim_val : gammaLim A
      (friedrichsRPlus ρ hBTB γ * gammaLim A (friedrichsRMinus ρ hBTB γ)) f =
      ((-2 * (Real.pi : ℂ) * Complex.I) ^ 2) •
        embedL2ToRho ρ hAC hden
          (Lp.multiplicationOperator rγ
            (hardyRieszProj
              (Lp.multiplicationOperator (star (hardyProjBtbLinf ρ hBTB))
                (mulConjDensityToL2 ρ hAC hden sγ f)))) := by
    rw [friedrichsRPlus_mul_gammaLim_RMinus ρ hcomp hBTB γ, gammaLim_rankOne_eq ρ hcomp hAC hden,
      smul_apply, comp_apply, comp_apply, comp_apply, mulConjDensityToL2_smul_mul, map_smul,
      map_smul, map_smul, smul_smul, hsc]
  rw [hlim_val]
  refine Tendsto.congr' (hform.mono fun _ h ↦ h.symm) ?_
  set u₀ := mulConjDensityToL2 ρ hAC hden sγ f
  set L_out := ((-2 * (Real.pi : ℂ) * Complex.I) ^ 2) •
    (embedL2ToRho ρ hAC hden ∘L Lp.multiplicationOperator rγ)
  suffices hmid : Tendsto
      (fun ε : ℝ ↦
        if hε : 0 < ε then
          hardyRieszReg (2 * ε)
            (Lp.multiplicationOperator (star (hardyRegBtbLinf ρ hBTB hε)) u₀)
        else 0)
      (𝓝[>] (0 : ℝ))
      (𝓝 (hardyRieszProj (Lp.multiplicationOperator (star (hardyProjBtbLinf ρ hBTB)) u₀))) by
    refine ((L_out.continuous.tendsto _).comp hmid).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    simp only [Function.comp_apply, dite_eq_left hε, L_out, smul_apply, comp_apply]
  set w₀ := Lp.multiplicationOperator (star (hardyProjBtbLinf ρ hBTB)) u₀
  have ht_a : Tendsto (fun ε : ℝ ↦ hardyRieszReg (2 * ε) w₀) (𝓝[>] (0 : ℝ))
      (𝓝 (hardyRieszProj w₀)) :=
    (tendsto_hardyRieszReg_apply w₀).comp two_nhdsWithin_gt_zero
  have ht_b : Tendsto
      (fun ε : ℝ ↦
        if hε : 0 < ε then
          hardyRieszReg (2 * ε)
            (Lp.multiplicationOperator (star (hardyRegBtbLinf ρ hBTB hε)) u₀ - w₀)
        else 0)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbd : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        ‖if hε : 0 < ε then
            hardyRieszReg (2 * ε)
              (Lp.multiplicationOperator (star (hardyRegBtbLinf ρ hBTB hε)) u₀ - w₀)
          else 0‖ ≤
          ‖(if hε : 0 < ε then
              Lp.multiplicationOperator (star (hardyRegBtbLinf ρ hBTB hε)) u₀
            else 0) - w₀‖ := by
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      rw [dite_eq_left hε, dite_eq_left hε]
      exact ((hardyRieszReg (2 * ε)).le_opNorm _).trans
        (mul_le_of_le_one_left (norm_nonneg _) (norm_hardyRieszReg_le_one _))
    have hw_lim := tendsto_iff_norm_sub_tendsto_zero.mp
      (tendsto_mulOp_star_hardyRegBtbLinf_apply ρ hBTB u₀)
    exact squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) hbd hw_lim
  refine (by simpa only [add_zero] using ht_a.add ht_b : Tendsto _ _ _).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  simp only [dite_eq_left hε, ← map_add, add_sub_cancel]

/-- **`prpGm` (repaired `mainprp1`)**: under `HasBTBProperty ρ`, `R⁺ = friedrichsRPlus`
and `R⁻ = friedrichsRMinus` satisfy
`Γ R⁺ · Γ R⁻ = Γ (Γ R⁺ · R⁻ + R⁺ · Γ R⁻)` and `Γ R⁺ · R⁻ + R⁺ · Γ R⁻ ∈ Dom(Γ)`. -/
theorem gammaLim_friedrichsRPlus_mul_friedrichsRMinus (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hcomp : IsCompact ρ.support) (hBTB : HasBTBProperty ρ) (γ : ℂ) :
    MemDomGamma (multIdOp ρ hcomp)
        (gammaLim (multIdOp ρ hcomp) (friedrichsRPlus ρ hBTB γ) * friedrichsRMinus ρ hBTB γ +
          friedrichsRPlus ρ hBTB γ * gammaLim (multIdOp ρ hcomp) (friedrichsRMinus ρ hBTB γ)) ∧
      gammaLim (multIdOp ρ hcomp) (friedrichsRPlus ρ hBTB γ) *
          gammaLim (multIdOp ρ hcomp) (friedrichsRMinus ρ hBTB γ) =
        gammaLim (multIdOp ρ hcomp)
          (gammaLim (multIdOp ρ hcomp) (friedrichsRPlus ρ hBTB γ) * friedrichsRMinus ρ hBTB γ +
            friedrichsRPlus ρ hBTB γ *
              gammaLim (multIdOp ρ hcomp) (friedrichsRMinus ρ hBTB γ)) := by
  have hAC := absolutelyContinuous_of_hasBTBProperty ρ hBTB
  have hden := memLp_btbDensity_top_of_hasBTBProperty ρ hBTB
  set A := multIdOp ρ hcomp
  set Rplus := friedrichsRPlus ρ hBTB γ
  set Rminus := friedrichsRMinus ρ hBTB γ
  have hdom1 : MemDomGamma A (gammaLim A Rplus * Rminus) := by
    rw [gammaLim_friedrichsRPlus_mul_RMinus]; exact memDomGamma_rankOne ρ hcomp hAC hden _ _
  have hdom2 : MemDomGamma A (Rplus * gammaLim A Rminus) := by
    rw [friedrichsRPlus_mul_gammaLim_RMinus]; exact memDomGamma_rankOne ρ hcomp hAC hden _ _
  refine ⟨hdom1.add hdom2, ?_⟩
  rw [gammaLim_add hdom1 hdom2]
  refine ContinuousLinearMap.ext fun f ↦ ?_
  have htend_rhs : Tendsto (fun ε : ℝ ↦ (gammaReg A ε Rplus * gammaReg A ε Rminus) f)
      (𝓝[>] (0 : ℝ))
      (𝓝 ((gammaLim A (gammaLim A Rplus * Rminus) +
        gammaLim A (Rplus * gammaLim A Rminus)) f)) := by
    refine ((tendsto_gammaReg_two_mul_eps_lhs ρ hcomp hBTB γ f).add
      (tendsto_gammaReg_two_mul_eps_rhs ρ hcomp hBTB γ f)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [gammaReg_mul_gammaReg (isSelfAdjoint_multIdOp ρ hcomp) hε, map_add, add_apply]
  exact tendsto_nhds_unique (tendsto_gammaReg_RPlus_mul_RMinus ρ hcomp hBTB γ f) htend_rhs

/-- Right-inverse half of **`invUpl`**: for `γ ∈ ball 0 (btbSmallRadius ρ hBTB)`,
`U_γ⁺ * U_γ⁻ = 1`. -/
theorem friedrichsUPlus_mul_friedrichsUMinus (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hcomp : IsCompact ρ.support) (hBTB : HasBTBProperty ρ) {γ : ℂ}
    (hγ : γ ∈ Metric.ball (0 : ℂ) (btbSmallRadius ρ hBTB)) :
    friedrichsUPlus ρ hcomp hBTB γ * friedrichsUMinus ρ hcomp hBTB γ = 1 := by
  set A := multIdOp ρ hcomp
  set B := rankOneUnitPerturb ρ
  set Rplus := friedrichsRPlus ρ hBTB γ
  set Rminus := friedrichsRMinus ρ hBTB γ
  have hdom_p := memDomGamma_friedrichsRPlus ρ hcomp hBTB γ
  have hdom_m := memDomGamma_friedrichsRMinus ρ hcomp hBTB γ
  obtain ⟨hdom_prod, hprod⟩ := gammaLim_friedrichsRPlus_mul_friedrichsRMinus ρ hcomp hBTB γ
  have hRp_eq := friedrichsRPlus_eq ρ hcomp hBTB hγ
  have hRm_eq := friedrichsRMinus_eq ρ hcomp hBTB hγ
  have hcancel : Rplus * (1 - gammaLim A Rminus) = (1 + gammaLim A Rplus) * Rminus := by
    calc Rplus * (1 - gammaLim A Rminus)
        = (γ • ((1 + gammaLim A Rplus) * B)) * (1 - gammaLim A Rminus) := by rw [← hRp_eq]
      _ = (1 + gammaLim A Rplus) * (γ • (B * (1 - gammaLim A Rminus))) := by
          rw [smul_mul_assoc, mul_smul_comm, mul_assoc]
      _ = (1 + gammaLim A Rplus) * Rminus := by rw [← hRm_eq]
  have hzero_arg :
      Rplus - Rminus - (gammaLim A Rplus * Rminus + Rplus * gammaLim A Rminus) = 0 := by
    have h1 : Rplus * (1 - gammaLim A Rminus) - (1 + gammaLim A Rplus) * Rminus = 0 :=
      sub_eq_zero.mpr hcancel
    rw [← h1, mul_sub, add_mul, mul_one, one_mul]
    abel
  suffices hsub0 : friedrichsUPlus ρ hcomp hBTB γ * friedrichsUMinus ρ hcomp hBTB γ - 1 = 0 from
    sub_eq_zero.mp hsub0
  rw [friedrichsUPlus_def, friedrichsUMinus_def]
  calc (1 + gammaLim A Rplus) * (1 - gammaLim A Rminus) - 1
      = (gammaLim A Rplus - gammaLim A Rminus) - gammaLim A Rplus * gammaLim A Rminus := by
          rw [add_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one]; abel
    _ = gammaLim A (Rplus - Rminus -
          (gammaLim A Rplus * Rminus + Rplus * gammaLim A Rminus)) := by
          rw [← gammaLim_sub hdom_p hdom_m, hprod, ← gammaLim_sub (hdom_p.sub hdom_m) hdom_prod]
    _ = 0 := by rw [hzero_arg, gammaLim_zero]

/-- Small coupling radius on which `‖Γ R⁺_γ‖ < 1` so `U_γ⁺ = 1 + Γ R⁺_γ` is invertible by Neumann
series (`invUpl`, lines 1180–1190 of `arXiv:2012.01070v1`). -/
def friedrichsUnitaryRadius (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hBTB : HasBTBProperty ρ) : ℝ :=
  min (btbSmallRadius ρ hBTB / 2)
    ((4 * Real.pi *
      (‖embedL2ToRho ρ (absolutelyContinuous_of_hasBTBProperty ρ hBTB)
          (memLp_btbDensity_top_of_hasBTBProperty ρ hBTB)‖ *
        ‖mulDensityToL2 ρ (absolutelyContinuous_of_hasBTBProperty ρ hBTB)
          (memLp_btbDensity_top_of_hasBTBProperty ρ hBTB)‖ + 1))⁻¹)

lemma friedrichsUnitaryRadius_pos (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hBTB : HasBTBProperty ρ) : 0 < friedrichsUnitaryRadius ρ hBTB := by
  rw [friedrichsUnitaryRadius]
  exact lt_min (half_pos (btbSmallRadius_pos ρ hBTB)) (by positivity)

lemma friedrichsUnitaryRadius_lt_btbSmallRadius (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hBTB : HasBTBProperty ρ) :
    friedrichsUnitaryRadius ρ hBTB < btbSmallRadius ρ hBTB :=
  (min_le_left _ _).trans_lt (half_lt_self (btbSmallRadius_pos ρ hBTB))

lemma norm_psiGamma_le_two {ρ : Measure ℝ} [IsFiniteMeasure ρ] {hBTB : HasBTBProperty ρ}
    {γ : ℂ} (hγ : γ ∈ Metric.ball (0 : ℂ) (btbSmallRadius ρ hBTB / 2)) :
    ‖psiGamma ρ hBTB γ‖ ≤ 2 := by
  have hhalf : ‖(2 * (Real.pi : ℂ) * Complex.I * γ) • hardyProjBtbLinf ρ hBTB‖ ≤ 1 / 2 := by
    rw [norm_smul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
    have hlt : ‖γ‖ < (2 * Real.pi * ‖hardyProjBtbLinf ρ hBTB‖ + 1)⁻¹ / 2 := by
      simpa only [Metric.mem_ball, dist_zero_right, btbSmallRadius_def] using hγ
    have hden : 0 < 2 * Real.pi * ‖hardyProjBtbLinf ρ hBTB‖ + 1 := by positivity
    have hmul : 2 * ‖γ‖ * (2 * Real.pi * ‖hardyProjBtbLinf ρ hBTB‖ + 1) < 1 := by
      have h1 : 2 * ‖γ‖ < (2 * Real.pi * ‖hardyProjBtbLinf ρ hBTB‖ + 1)⁻¹ := by linarith
      exact (lt_div_iff₀ hden).mp (by rwa [← inv_eq_one_div])
    nlinarith [norm_nonneg γ, norm_nonneg (hardyProjBtbLinf ρ hBTB)]
  have h1 := one_sub_two_pi_I_mul_psiGamma
    (Metric.ball_subset_ball (half_lt_self (btbSmallRadius_pos ρ hBTB)).le hγ)
  have hnorm : ‖psiGamma ρ hBTB γ‖ ≤ 1 + (1 / 2) * ‖psiGamma ρ hBTB γ‖ := by
    calc ‖psiGamma ρ hBTB γ‖
        = ‖(1 : Lp ℂ ∞ (volume : Measure ℝ)) -
            (2 * (Real.pi : ℂ) * Complex.I * γ) •
              (psiGamma ρ hBTB γ * hardyProjBtbLinf ρ hBTB)‖ := by rw [h1]
      _ ≤ ‖(1 : Lp ℂ ∞ (volume : Measure ℝ))‖ +
            ‖(2 * (Real.pi : ℂ) * Complex.I * γ) •
              (psiGamma ρ hBTB γ * hardyProjBtbLinf ρ hBTB)‖ := norm_sub_le _ _
      _ ≤ 1 + ‖psiGamma ρ hBTB γ *
            ((2 * (Real.pi : ℂ) * Complex.I * γ) • hardyProjBtbLinf ρ hBTB)‖ := by
          rw [norm_one, mul_smul_comm]
      _ ≤ 1 + ‖psiGamma ρ hBTB γ‖ *
            ‖(2 * (Real.pi : ℂ) * Complex.I * γ) • hardyProjBtbLinf ρ hBTB‖ := by
          gcongr; exact norm_mul_le _ _
      _ ≤ 1 + (1 / 2) * ‖psiGamma ρ hBTB γ‖ := by
          have := mul_le_mul_of_nonneg_left hhalf (norm_nonneg (psiGamma ρ hBTB γ))
          linarith
  linarith

lemma norm_gammaLim_friedrichsRPlus_lt_one {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    (hcomp : IsCompact ρ.support) {hBTB : HasBTBProperty ρ} {γ : ℂ}
    (hγ : γ ∈ Metric.ball (0 : ℂ) (friedrichsUnitaryRadius ρ hBTB)) :
    ‖gammaLim (multIdOp ρ hcomp) (friedrichsRPlus ρ hBTB γ)‖ < 1 := by
  have hAC := absolutelyContinuous_of_hasBTBProperty ρ hBTB
  have hden := memLp_btbDensity_top_of_hasBTBProperty ρ hBTB
  have hγ_half : γ ∈ Metric.ball (0 : ℂ) (btbSmallRadius ρ hBTB / 2) :=
    Metric.ball_subset_ball (min_le_left _ _) hγ
  have hψ2 : ‖psiGamma ρ hBTB γ‖ ≤ 2 := norm_psiGamma_le_two hγ_half
  set K : ℝ := ‖embedL2ToRho ρ hAC hden‖ * ‖mulDensityToL2 ρ hAC hden‖
  have hγ_K : ‖γ‖ < (4 * Real.pi * (K + 1))⁻¹ := by
    have := (Metric.mem_ball.mp hγ).trans_le (min_le_right _ _)
    simpa only [dist_zero_right] using this
  have hmul_lt : 4 * Real.pi * ‖γ‖ * (K + 1) < 1 := by
    have hpos : 0 < 4 * Real.pi * (K + 1) := by positivity
    have := (lt_div_iff₀ hpos).mp (by rwa [← inv_eq_one_div])
    linarith
  rw [gammaLim_friedrichsRPlus, norm_smul, norm_mul, norm_mul, norm_mul, norm_neg,
    Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I,
    mul_one]
  have hop : ‖embedL2ToRho ρ hAC hden ∘L Lp.multiplicationOperator (psiGamma ρ hBTB γ) ∘L
      hardyRieszProj ∘L mulDensityToL2 ρ hAC hden‖ ≤ 2 * K := by
    calc ‖embedL2ToRho ρ hAC hden ∘L Lp.multiplicationOperator (psiGamma ρ hBTB γ) ∘L
            hardyRieszProj ∘L mulDensityToL2 ρ hAC hden‖
        ≤ ‖embedL2ToRho ρ hAC hden‖ *
            ‖Lp.multiplicationOperator (psiGamma ρ hBTB γ) ∘L
              hardyRieszProj ∘L mulDensityToL2 ρ hAC hden‖ :=
          opNorm_comp_le (embedL2ToRho ρ hAC hden) _
      _ ≤ ‖embedL2ToRho ρ hAC hden‖ *
            (‖Lp.multiplicationOperator (E := ℂ) (psiGamma ρ hBTB γ)‖ *
              (‖hardyRieszProj‖ * ‖mulDensityToL2 ρ hAC hden‖)) := by
          gcongr
          exact (opNorm_comp_le (Lp.multiplicationOperator (E := ℂ) (psiGamma ρ hBTB γ))
            (hardyRieszProj ∘L mulDensityToL2 ρ hAC hden)).trans
            (mul_le_mul_of_nonneg_left
              (opNorm_comp_le hardyRieszProj (mulDensityToL2 ρ hAC hden)) (norm_nonneg _))
      _ ≤ ‖embedL2ToRho ρ hAC hden‖ * (2 * (1 * ‖mulDensityToL2 ρ hAC hden‖)) := by
          gcongr
          · exact (Lp.norm_multiplicationOperator_le _).trans hψ2
          · exact norm_hardyRieszProj_le_one
      _ = 2 * K := by ring
  calc 2 * Real.pi * ‖γ‖ *
        ‖embedL2ToRho ρ hAC hden ∘L Lp.multiplicationOperator (psiGamma ρ hBTB γ) ∘L
          hardyRieszProj ∘L mulDensityToL2 ρ hAC hden‖
      ≤ 2 * Real.pi * ‖γ‖ * (2 * K) := by gcongr
    _ = 4 * Real.pi * ‖γ‖ * K := by ring
    _ ≤ 4 * Real.pi * ‖γ‖ * (K + 1) := by gcongr; linarith
    _ < 1 := hmul_lt

/-- Left-inverse half of **`invUpl`**: for
`γ ∈ ball 0 (friedrichsUnitaryRadius ρ hBTB)`, `U_γ⁻ * U_γ⁺ = 1`. -/
theorem friedrichsUMinus_mul_friedrichsUPlus (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hcomp : IsCompact ρ.support) (hBTB : HasBTBProperty ρ) {γ : ℂ}
    (hγ : γ ∈ Metric.ball (0 : ℂ) (friedrichsUnitaryRadius ρ hBTB)) :
    friedrichsUMinus ρ hcomp hBTB γ * friedrichsUPlus ρ hcomp hBTB γ = 1 := by
  have hγ_small : γ ∈ Metric.ball (0 : ℂ) (btbSmallRadius ρ hBTB) :=
    Metric.ball_subset_ball (friedrichsUnitaryRadius_lt_btbSmallRadius ρ hBTB).le hγ
  have hunit : IsUnit (friedrichsUPlus ρ hcomp hBTB γ) := by
    rw [friedrichsUPlus_def]
    exact NormedRing.isUnit_one_add_of_norm_lt_one (norm_gammaLim_friedrichsRPlus_lt_one hcomp hγ)
  obtain ⟨u, hu⟩ := hunit
  have hright := friedrichsUPlus_mul_friedrichsUMinus ρ hcomp hBTB hγ_small
  have heq : friedrichsUMinus ρ hcomp hBTB γ = (u⁻¹ : (Lp ℂ 2 ρ →L[ℂ] Lp ℂ 2 ρ)ˣ) := by
    calc friedrichsUMinus ρ hcomp hBTB γ
        = ((u⁻¹ : (Lp ℂ 2 ρ →L[ℂ] Lp ℂ 2 ρ)ˣ) * (u : (Lp ℂ 2 ρ →L[ℂ] Lp ℂ 2 ρ)ˣ)) *
            friedrichsUMinus ρ hcomp hBTB γ := by rw [Units.inv_mul, one_mul]
      _ = (u⁻¹ : (Lp ℂ 2 ρ →L[ℂ] Lp ℂ 2 ρ)ˣ) *
            (friedrichsUPlus ρ hcomp hBTB γ * friedrichsUMinus ρ hcomp hBTB γ) := by
          rw [hu, mul_assoc]
      _ = (u⁻¹ : (Lp ℂ 2 ρ →L[ℂ] Lp ℂ 2 ρ)ˣ) := by rw [hright, mul_one]
  rw [heq, ← hu, Units.inv_mul]

/-- **`invUpl` (`arXiv:2012.01070v1`)**: under `HasBTBProperty ρ`, for all
`γ ∈ ball 0 (friedrichsUnitaryRadius ρ hBTB)`, `U_γ⁺ U_γ⁻ = 1 ∧ U_γ⁻ U_γ⁺ = 1`. -/
theorem friedrichsUPlus_and_UMinus_mul_eq_one (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hcomp : IsCompact ρ.support) (hBTB : HasBTBProperty ρ) {γ : ℂ}
    (hγ : γ ∈ Metric.ball (0 : ℂ) (friedrichsUnitaryRadius ρ hBTB)) :
    friedrichsUPlus ρ hcomp hBTB γ * friedrichsUMinus ρ hcomp hBTB γ = 1 ∧
      friedrichsUMinus ρ hcomp hBTB γ * friedrichsUPlus ρ hcomp hBTB γ = 1 :=
  ⟨friedrichsUPlus_mul_friedrichsUMinus ρ hcomp hBTB
      (Metric.ball_subset_ball (friedrichsUnitaryRadius_lt_btbSmallRadius ρ hBTB).le hγ),
    friedrichsUMinus_mul_friedrichsUPlus ρ hcomp hBTB hγ⟩

end MultiplicativeGammaAndInverses

end Papers.arxiv_2012_01070
