module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mutaz Melhem, Christiana Chamon, Shahriar
   Ferdous, Laszlo B. Kish, "AC Loop Current Attacks Against The KLJN Secure Key Exchange
   Scheme", arXiv:2005.11002, https://arxiv.org/abs/2005.11002, DOI:
   https://doi.org/10.1142/S0219477521500504. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2005_11002.Defs
public import Papers.arxiv_2005_11002.IdealKLJN
public import Papers.arxiv_2005_11002.LowFrequencyAttack
public import Papers.arxiv_2005_11002.HighFrequencyAttack
public import Mathlib.InformationTheory.KullbackLeibler.Basic

import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.Pinsker

/-!
# Information-Theoretic Security Bounds, Equation (16), and Defenses (Sections 4 and 5)

Formalizes the security criteria, empirical guessing-probability limit, universal
information-theoretic upper bounds, and all four defense protocols of Melhem, Chamon, Ferdous,
and Kish (`arXiv:2005.11002`, Sections 4 and 5):

- **Exact Gaussian KL divergence** between the `LH` and `HL` wire voltage sample laws via
  `TauCeti.klDiv_prod_prod` (`TauCeti.InformationTheory.KullbackLeibler.ChainRule`) and explicit
  Radon–Nikodym density ratios.
- **Universal eavesdropper advantage bound** via Pinsker's inequality
  (`TauCeti.two_mul_sq_measureReal_sub_le_klDiv`), bounding EVERY measurable attack (low-frequency,
  high-frequency, or computationally unbounded) by
  `(|R_H - R_L| / (4 (R_L + R_H))) · (√(∑ U_AAC²) / U_eff)`.
- **High-noise security limits (Sections 4.2, 4.3, and 5(iii))**: uniform convergence `p → 1/2` as
  `T_eff → ∞` for EVERY attack, including exact `highFreqCorrectProb → 1/2` (proving the
  zero-measure sphere tie set vanishes under product Gaussian noise).
- **All four Section 5 defenses**:
  (i) elimination of parasitic AC sources (`U_AAC = 0 ⇒ klDiv = 0`, exact `p = 1/2`);
  (ii) attenuation and notch filtering;
  (iii) raising `T_eff` (strict monotonicity of KL divergence and convergence to `1/2`);
  (iv) XOR privacy amplification over `m` independent leaked bits (`p_PA(m) = 1/2 + (2p - 1)^m / 2`,
  exponential convergence to `1/2` and 1-bit Shannon entropy).
- **Equation (16) empirical guessing frequency**: Chebyshev weak law of large numbers for
  `n_cor / n_tot → p` in probability.
- **Unconditional non-vacuity witness** on the paper's concrete simulation parameters
  (`R_L = 1 kΩ`, `R_H = 10 kΩ`, `f_B = 100 kHz`, `N = 200`, `m = 4`).
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Filter
open scoped Topology ENNReal NNReal BigOperators

namespace Papers.arxiv_2005_11002

/-! ### Section 1: Exact Gaussian KL Divergence and Universal Pinsker Bound -/

private lemma klDiv_gaussianReal_same_var (m₁ m₂ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    klDiv (gaussianReal m₁ v) (gaussianReal m₂ v) =
      ENNReal.ofReal ((m₁ - m₂) ^ 2 / (2 * (v : ℝ))) := by
  have hv_pos : (0 : ℝ) < v := by exact_mod_cast pos_iff_ne_zero.mpr hv
  let g : ℝ → ℝ≥0∞ := fun x ↦
    ENNReal.ofReal (Real.exp (((m₁ - m₂) * (2 * x - m₁ - m₂)) / (2 * (v : ℝ))))
  have hg_meas : Measurable g := by dsimp only [g]; fun_prop
  have hwith : gaussianReal m₁ v = (gaussianReal m₂ v).withDensity g := by
    rw [gaussianReal_of_var_ne_zero m₁ hv, gaussianReal_of_var_ne_zero m₂ hv,
      ← withDensity_mul _ (measurable_gaussianPDF m₂ v) hg_meas]
    congr 1
    ext x
    simp only [Pi.mul_apply, gaussianPDF_def, g,
      ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg m₂ v x)]
    congr 1
    unfold gaussianPDFReal
    conv_rhs => rw [mul_assoc, ← Real.exp_add]
    congr 2
    field_simp [hv_pos.ne']
    ring
  have hac : gaussianReal m₁ v ≪ gaussianReal m₂ v :=
    (gaussianReal_absolutelyContinuous m₁ hv).trans (gaussianReal_absolutelyContinuous' m₂ hv)
  have hrn : (gaussianReal m₁ v).rnDeriv (gaussianReal m₂ v) =ᵐ[gaussianReal m₁ v] g := by
    have hrn₂ : (gaussianReal m₁ v).rnDeriv (gaussianReal m₂ v) =ᵐ[gaussianReal m₂ v] g := by
      conv_lhs => rw [hwith]
      exact Measure.rnDeriv_withDensity (gaussianReal m₂ v) hg_meas
    exact hac.ae_eq hrn₂
  have hllr : llr (gaussianReal m₁ v) (gaussianReal m₂ v) =ᵐ[gaussianReal m₁ v]
      fun x : ℝ ↦ ((m₁ - m₂) * (2 * x - m₁ - m₂)) / (2 * (v : ℝ)) := by
    filter_upwards [hrn] with x hx
    unfold llr
    rw [hx]
    dsimp only [g]
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp]
  have hid_int : Integrable (fun x : ℝ ↦ x) (gaussianReal m₁ v) := by
    have hmem := memLp_id_gaussianReal (μ := m₁) (v := v) 1
    exact memLp_one_iff_integrable.mp hmem
  have hlin_int : Integrable (fun x : ℝ ↦ ((m₁ - m₂) * (2 * x - m₁ - m₂)) / (2 * (v : ℝ)))
      (gaussianReal m₁ v) := by
    have hrew : (fun x : ℝ ↦ ((m₁ - m₂) * (2 * x - m₁ - m₂)) / (2 * (v : ℝ))) =
        fun x ↦ ((m₁ - m₂) / (v : ℝ)) * x - ((m₁ - m₂) * (m₁ + m₂)) / (2 * (v : ℝ)) := by
      ext x; field_simp [hv_pos.ne']; ring
    rw [hrew]
    exact (hid_int.const_mul _).sub (integrable_const _)
  have hllr_int : Integrable (llr (gaussianReal m₁ v) (gaussianReal m₂ v)) (gaussianReal m₁ v) :=
    hlin_int.congr hllr.symm
  rw [klDiv_of_ac_of_integrable hac hllr_int, probReal_univ, probReal_univ, add_sub_cancel_right,
    integral_congr_ae hllr]
  have hrew : (fun x : ℝ ↦ ((m₁ - m₂) * (2 * x - m₁ - m₂)) / (2 * (v : ℝ))) =
      fun x ↦ ((m₁ - m₂) / (v : ℝ)) * x - ((m₁ - m₂) * (m₁ + m₂)) / (2 * (v : ℝ)) := by
    ext x; field_simp [hv_pos.ne']; ring
  rw [hrew, integral_sub (hid_int.const_mul _) (integrable_const _), integral_const_mul,
    integral_id_gaussianReal, integral_const, probReal_univ, one_smul]
  congr 1
  field_simp [hv_pos.ne']
  ring

private lemma klDiv_map_measurableEquiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (e : α ≃ᵐ β) (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν e.measurable) ?_
  have h := klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
  rwa [Measure.map_map e.symm.measurable e.measurable,
    Measure.map_map e.symm.measurable e.measurable,
    show (⇑e.symm ∘ ⇑e) = id from funext e.left_inv, Measure.map_id, Measure.map_id] at h

private lemma klDiv_pi_fin_eq_sum :
    ∀ {N : ℕ} (P Q : Fin N → Measure ℝ)
      [∀ k, IsProbabilityMeasure (P k)] [∀ k, IsProbabilityMeasure (Q k)],
      klDiv (Measure.pi P) (Measure.pi Q) = ∑ k : Fin N, klDiv (P k) (Q k)
  | 0, P, Q, _, _ => by
      have huniq : Measure.pi P = Measure.pi Q := by
        refine Measure.pi_eq fun s _ ↦ ?_
        have hs : Set.univ.pi s = Set.univ := by ext x; simp
        rw [hs, measure_univ, Finset.prod_eq_one fun i _ ↦ Fin.elim0 i]
      rw [huniq, klDiv_self]
      simp
  | N + 1, P, Q, _, _ => by
      let e : (Fin (N + 1) → ℝ) ≃ᵐ ℝ × (Fin N → ℝ) :=
        MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) ↦ ℝ) 0
      have hP : (Measure.pi P).map e = (P 0).prod (Measure.pi fun i : Fin N ↦ P i.succ) :=
        (MeasureTheory.measurePreserving_piFinSuccAbove P 0).map_eq
      have hQ : (Measure.pi Q).map e = (Q 0).prod (Measure.pi fun i : Fin N ↦ Q i.succ) :=
        (MeasureTheory.measurePreserving_piFinSuccAbove Q 0).map_eq
      rw [← klDiv_map_measurableEquiv e, hP, hQ, TauCeti.klDiv_prod_prod,
        klDiv_pi_fin_eq_sum (fun i : Fin N ↦ P i.succ) (fun i : Fin N ↦ Q i.succ),
        Fin.sum_univ_succ]

/-- Exact Kullback–Leibler divergence between the `N`-sample wire voltage probability laws in the
`LH` and `HL` states:
`D_KL(P_LH ‖ P_HL) = ((R_H - R_L) / (R_L + R_H))² · (∑_k U_AAC(k)²) / (2 σ_u²)`. -/
theorem klDiv_wireSampleMeasure_LH_HL (p : KLJNParams) {N : ℕ} (uAAC : Fin N → ℝ) :
    klDiv (p.wireSampleMeasure .LH uAAC) (p.wireSampleMeasure .HL uAAC) =
      ENNReal.ofReal (((p.rH - p.rL) / (p.rL + p.rH)) ^ 2 *
        (∑ k : Fin N, (uAAC k) ^ 2) / (2 * p.wireNoiseVar .LH)) := by
  have hv : p.wireNoiseVarNN .LH ≠ 0 := p.wireNoiseVarNN_ne_zero .LH
  have hv_pos : 0 < p.wireNoiseVar .LH := p.wireNoiseVar_pos .LH
  rw [p.wireSampleMeasure_eq, p.wireSampleMeasure_eq, ← p.wireNoiseVarNN_LH_eq_HL,
    klDiv_pi_fin_eq_sum]
  have hterm : ∀ k : Fin N,
      klDiv (gaussianReal (p.wireACVoltage .LH (uAAC k)) (p.wireNoiseVarNN .LH))
        (gaussianReal (p.wireACVoltage .HL (uAAC k)) (p.wireNoiseVarNN .LH)) =
      ENNReal.ofReal (((p.rH - p.rL) / (p.rL + p.rH)) ^ 2 * (uAAC k) ^ 2 /
        (2 * p.wireNoiseVar .LH)) := fun k ↦ by
    rw [klDiv_gaussianReal_same_var _ _ hv, p.wireNoiseVarNN_coe,
      wireACVoltage_LH_sub_HL p (uAAC k), mul_pow]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ by positivity]
  congr 1
  rw [← Finset.sum_div, ← Finset.mul_sum]

/-- Universal information-theoretic upper bound on ANY measurable eavesdropper's guessing
advantage (Sections 4.2, 4.3, and 5(iii)): for every measurable region `A ⊆ (Fin N → ℝ)`,
`|(1/2) P_LH(A) + (1/2) P_HL(Aᶜ) - 1/2| ≤ (|R_H - R_L| / (4 (R_L + R_H))) · √(∑ U_AAC²) / U_eff`.
-/
theorem universal_eavesdropper_advantage_bound (p : KLJNParams) {N : ℕ} (uAAC : Fin N → ℝ)
    {A : Set (Fin N → ℝ)} (hA : MeasurableSet A) :
    |(1 / 2 : ℝ) * (p.wireSampleMeasure .LH uAAC).real A +
        (1 / 2 : ℝ) * (p.wireSampleMeasure .HL uAAC).real Aᶜ - 1 / 2| ≤
      (|p.rH - p.rL| / (4 * (p.rL + p.rH))) *
        (Real.sqrt (∑ k : Fin N, (uAAC k) ^ 2) / p.wireNoiseRMS .LH) := by
  have hcompl : (p.wireSampleMeasure .HL uAAC).real Aᶜ =
      1 - (p.wireSampleMeasure .HL uAAC).real A := by
    rw [measureReal_compl hA, probReal_univ]
  have hdiff_eq :
      (1 / 2 : ℝ) * (p.wireSampleMeasure .LH uAAC).real A +
        (1 / 2 : ℝ) * (p.wireSampleMeasure .HL uAAC).real Aᶜ - 1 / 2 =
      (1 / 2 : ℝ) * ((p.wireSampleMeasure .LH uAAC).real A -
        (p.wireSampleMeasure .HL uAAC).real A) := by
    rw [hcompl]; ring
  rw [hdiff_eq]
  have hpin := TauCeti.two_mul_sq_measureReal_sub_le_klDiv
    (μ := p.wireSampleMeasure .LH uAAC) (ν := p.wireSampleMeasure .HL uAAC) hA
  rw [klDiv_wireSampleMeasure_LH_HL] at hpin
  have hsum_nn : 0 ≤ ∑ k : Fin N, (uAAC k) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hv_pos : 0 < p.wireNoiseVar .LH := p.wireNoiseVar_pos .LH
  have hrhs_nn : 0 ≤ ((p.rH - p.rL) / (p.rL + p.rH)) ^ 2 *
      (∑ k : Fin N, (uAAC k) ^ 2) / (2 * p.wireNoiseVar .LH) := by positivity
  have hreal : 2 * ((p.wireSampleMeasure .LH uAAC).real A -
      (p.wireSampleMeasure .HL uAAC).real A) ^ 2 ≤
      ((p.rH - p.rL) / (p.rL + p.rH)) ^ 2 *
        (∑ k : Fin N, (uAAC k) ^ 2) / (2 * p.wireNoiseVar .LH) :=
    (ENNReal.ofReal_le_ofReal_iff hrhs_nn).mp hpin
  set B : ℝ := (|p.rH - p.rL| / (4 * (p.rL + p.rH))) *
      (Real.sqrt (∑ k : Fin N, (uAAC k) ^ 2) / p.wireNoiseRMS .LH)
  have hB_nn : 0 ≤ B := by
    dsimp only [B]
    have hsum : 0 < p.rL + p.rH := add_pos p.hrL p.hrH
    have hrms : 0 < p.wireNoiseRMS .LH := p.wireNoiseRMS_pos .LH
    positivity
  have hB_sq : B ^ 2 = ((p.rH - p.rL) / (p.rL + p.rH)) ^ 2 *
      (∑ k : Fin N, (uAAC k) ^ 2) / (16 * p.wireNoiseVar .LH) := by
    dsimp only [B]
    have hrms_sq : (p.wireNoiseRMS .LH) ^ 2 = p.wireNoiseVar .LH := p.wireNoiseRMS_sq .LH
    rw [mul_pow, div_pow, div_pow, mul_pow, sq_abs, Real.sq_sqrt hsum_nn, hrms_sq]
    have hsum_ne : p.rL + p.rH ≠ 0 := (add_pos p.hrL p.hrH).ne'
    field_simp [hsum_ne, hv_pos.ne']
    ring
  have hsq_le : ((1 / 2 : ℝ) * ((p.wireSampleMeasure .LH uAAC).real A -
      (p.wireSampleMeasure .HL uAAC).real A)) ^ 2 ≤ B ^ 2 := by
    have h1 : ((1 / 2 : ℝ) * ((p.wireSampleMeasure .LH uAAC).real A -
        (p.wireSampleMeasure .HL uAAC).real A)) ^ 2 =
        (1 / 8 : ℝ) * (2 * ((p.wireSampleMeasure .LH uAAC).real A -
          (p.wireSampleMeasure .HL uAAC).real A) ^ 2) := by ring
    have h2 : (1 / 8 : ℝ) * (((p.rH - p.rL) / (p.rL + p.rH)) ^ 2 *
        (∑ k : Fin N, (uAAC k) ^ 2) / (2 * p.wireNoiseVar .LH)) =
        ((p.rH - p.rL) / (p.rL + p.rH)) ^ 2 *
          (∑ k : Fin N, (uAAC k) ^ 2) / (16 * p.wireNoiseVar .LH) := by ring
    rw [hB_sq, h1, ← h2]
    exact mul_le_mul_of_nonneg_left hreal (by norm_num)
  have hsqrt := Real.sqrt_le_sqrt hsq_le
  rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq hB_nn] at hsqrt

/-- Universal high-noise security limit (Defense Section 5(iii) and Sections 4.2–4.3): for ANY
temperature-dependent family of measurable guessing regions `A T`, Eve's correct-guessing
probability converges to `1/2` as `T_eff → ∞` (`U_eff → ∞`). -/
theorem tendsto_universal_guessing_prob_half_as_temp_atTop (p : KLJNParams) {N : ℕ}
    (uAAC : Fin N → ℝ) (A : ℝ → Set (Fin N → ℝ)) (hA : ∀ T, MeasurableSet (A T)) :
    Tendsto (fun T : ℝ ↦ if hT : 0 < T then
        (1 / 2 : ℝ) * ((p.withTemp T hT).wireSampleMeasure .LH uAAC).real (A T) +
          (1 / 2 : ℝ) * ((p.withTemp T hT).wireSampleMeasure .HL uAAC).real (A T)ᶜ else 1 / 2)
      atTop (𝓝 (1 / 2)) := by
  set C : ℝ := (|p.rH - p.rL| / (4 * (p.rL + p.rH))) *
      (Real.sqrt (∑ k : Fin N, (uAAC k) ^ 2) / p.wireNoiseRMS .LH)
  have hsqrt : Tendsto (fun T : ℝ ↦ Real.sqrt (T / p.tEff)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Filter.Tendsto.atTop_div_const p.htEff tendsto_id)
  have hCdiv : Tendsto (fun T : ℝ ↦ C / Real.sqrt (T / p.tEff)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hsqrt
  have hlo : Tendsto (fun T : ℝ ↦ 1 / 2 - C / Real.sqrt (T / p.tEff)) atTop (𝓝 (1 / 2)) := by
    simpa [sub_zero] using (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub hCdiv
  have hhi : Tendsto (fun T : ℝ ↦ 1 / 2 + C / Real.sqrt (T / p.tEff)) atTop (𝓝 (1 / 2)) := by
    simpa [add_zero] using (tendsto_const_nhds (x := (1 / 2 : ℝ))).add hCdiv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with T hT
    rw [dite_eq_left hT]
    have hbd := universal_eavesdropper_advantage_bound (p.withTemp T hT) uAAC (hA T)
    rw [p.withTemp_rL, p.withTemp_rH, p.wireNoiseRMS_withTemp .LH T hT] at hbd
    have hEq : (|p.rH - p.rL| / (4 * (p.rL + p.rH))) *
        (Real.sqrt (∑ k : Fin N, (uAAC k) ^ 2) /
          (Real.sqrt (T / p.tEff) * p.wireNoiseRMS .LH)) =
        C / Real.sqrt (T / p.tEff) := by
      dsimp only [C]; ring
    rw [hEq] at hbd
    linarith [(abs_le.mp hbd).1]
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with T hT
    rw [dite_eq_left hT]
    have hbd := universal_eavesdropper_advantage_bound (p.withTemp T hT) uAAC (hA T)
    rw [p.withTemp_rL, p.withTemp_rH, p.wireNoiseRMS_withTemp .LH T hT] at hbd
    have hEq : (|p.rH - p.rL| / (4 * (p.rL + p.rH))) *
        (Real.sqrt (∑ k : Fin N, (uAAC k) ^ 2) /
          (Real.sqrt (T / p.tEff) * p.wireNoiseRMS .LH)) =
        C / Real.sqrt (T / p.tEff) := by
      dsimp only [C]; ring
    rw [hEq] at hbd
    linarith [(abs_le.mp hbd).2]

/-! ### Section 2: High-Noise Security Limit for the High-Frequency Attack (§4.3) -/

private lemma measure_pi_gaussianReal_sphere_eq_zero {N : ℕ} [NeZero N]
    (μ : Fin N → ℝ) {v : ℝ≥0} (hv : v ≠ 0) (r : ℝ) :
    (Measure.pi fun n : Fin N ↦ gaussianReal (μ n) v)
      {u : Fin N → ℝ | ∑ n : Fin N, (u n) ^ 2 = r} = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
  let e : (Fin (m + 1) → ℝ) ≃ᵐ ℝ × (Fin m → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
  have hmp : MeasurePreserving e (Measure.pi fun n : Fin (m + 1) ↦ gaussianReal (μ n) v)
      ((gaussianReal (μ 0) v).prod
        (Measure.pi fun i : Fin m ↦ gaussianReal (μ i.succ) v)) :=
    MeasureTheory.measurePreserving_piFinSuccAbove (fun n : Fin (m + 1) ↦ gaussianReal (μ n) v) 0
  set S : Set (Fin (m + 1) → ℝ) := {u : Fin (m + 1) → ℝ | ∑ n : Fin (m + 1), (u n) ^ 2 = r}
  have hS_meas : MeasurableSet S :=
    measurableSet_eq_fun (Finset.measurable_sum _ fun n _ ↦ (measurable_pi_apply n).pow_const 2)
      measurable_const
  have hpre : S = e ⁻¹' (e.symm ⁻¹' S) := by
    ext u; simp
  rw [hpre, hmp.measure_preimage (e.symm.measurable hS_meas).nullMeasurableSet,
    Measure.prod_apply_symm (e.symm.measurable hS_meas)]
  have hslice : ∀ y : Fin m → ℝ,
      gaussianReal (μ 0) v ((fun x : ℝ ↦ (x, y)) ⁻¹' (e.symm ⁻¹' S)) = 0 := fun y ↦ by
    set c : ℝ := r - ∑ i : Fin m, (y i) ^ 2
    have hsub : ((fun x : ℝ ↦ (x, y)) ⁻¹' (e.symm ⁻¹' S)) ⊆ {Real.sqrt c, -Real.sqrt c} := by
      intro x hx
      have hsum : ∑ n : Fin (m + 1), ((e.symm (x, y)) n) ^ 2 = r := hx
      have hsplit : ∑ n : Fin (m + 1), ((e.symm (x, y)) n) ^ 2 =
          x ^ 2 + ∑ i : Fin m, (y i) ^ 2 := by
        rw [Fin.sum_univ_succ]
        have h0 : e.symm (x, y) 0 = x := by
          simp [e, MeasurableEquiv.piFinSuccAbove]
        have hs : ∀ i : Fin m, e.symm (x, y) i.succ = y i := fun i ↦ by
          simp [e, MeasurableEquiv.piFinSuccAbove]
        simp_rw [h0, hs]
      have hx2 : x ^ 2 = c := by dsimp only [c]; linarith
      have hc0 : 0 ≤ c := hx2 ▸ sq_nonneg x
      have hsq : x ^ 2 = (Real.sqrt c) ^ 2 := by rw [hx2, Real.sq_sqrt hc0]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with rfl | rfl
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
    have hnoAtom : NullSingletonClass (gaussianReal (μ 0) v) :=
      nullSingletonClass_gaussianReal hv
    have hpair : gaussianReal (μ 0) v ({Real.sqrt c, -Real.sqrt c} : Set ℝ) = 0 :=
      (Set.toFinite _).measure_zero (gaussianReal (μ 0) v)
    exact measure_mono_null hsub hpair
  simp_rw [hslice, lintegral_zero]

/-- High-noise security limit for the high-frequency attack (Section 4.3 and Section 5(iii)):
for any `N ≥ 1` and any AC waveform `uAAC`, as `T_eff → ∞` (`U_eff → ∞`), Eve's full-band
high-frequency correct-guessing probability converges to `1/2` (perfect security). -/
theorem tendsto_highFreqCorrectProb_half_as_temp_atTop (p : KLJNParams) {N : ℕ} [NeZero N]
    (uAAC : Fin N → ℝ) :
    Tendsto (fun T : ℝ ↦ if hT : 0 < T then
        highFreqCorrectProb (p.withTemp T hT) Finset.univ uAAC else 1 / 2)
      atTop (𝓝 (1 / 2)) := by
  let A : ℝ → Set (Fin N → ℝ) := fun T ↦
    if hT : 0 < T then
      highFreqCorrectEvent Finset.univ (fun _ ↦ (p.withTemp T hT).wireNoiseVar .LH)
        (acThreshold (p.withTemp T hT) Finset.univ uAAC) .LH
    else ∅
  have hmA : ∀ T : ℝ, MeasurableSet (A T) := fun T ↦ by
    dsimp only [A]
    split_ifs with hT
    · have hset : highFreqCorrectEvent Finset.univ (fun _ ↦ (p.withTemp T hT).wireNoiseVar .LH)
          (acThreshold (p.withTemp T hT) Finset.univ uAAC) .LH =
          {u : Fin N → ℝ | acThreshold (p.withTemp T hT) Finset.univ uAAC <
            (1 / (N : ℝ)) * (∑ n : Fin N, (u n) ^ 2) -
              (p.withTemp T hT).wireNoiseVar .LH} := by
        ext u
        rw [mem_highFreqCorrectEvent_iff, EveGuess.ofSecure_LH, highFreqGuess_eq_lh_iff,
          estimatedACPower_univ_const_eq, meanSquarePower_eq]
        rfl
      rw [hset]
      exact measurableSet_lt measurable_const
        ((measurable_const.mul (Finset.measurable_sum _ fun n _ ↦
          (measurable_pi_apply n).pow_const 2)).sub measurable_const)
    · exact MeasurableSet.empty
  have huniv := tendsto_universal_guessing_prob_half_as_temp_atTop p uAAC A hmA
  refine Filter.Tendsto.congr' ?_ huniv
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with T hT
  rw [dite_eq_left hT, dite_eq_left hT, highFreqCorrectProb_eq]
  have hAeq : A T = highFreqCorrectEvent Finset.univ (fun _ ↦ (p.withTemp T hT).wireNoiseVar .LH)
      (acThreshold (p.withTemp T hT) Finset.univ uAAC) .LH := dite_eq_left hT
  rw [hAeq]
  congr 1
  congr 1
  set pT := p.withTemp T hT
  set th := acThreshold pT Finset.univ uAAC
  set v := pT.wireNoiseVar .LH
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hHL_set :
      highFreqCorrectEvent Finset.univ (fun _ ↦ pT.wireNoiseVar .HL) th .HL =
        (highFreqCorrectEvent Finset.univ (fun _ ↦ v) th .LH)ᶜ \
        {u : Fin N → ℝ | ∑ n : Fin N, (u n) ^ 2 = (N : ℝ) * (th + v)} := by
    ext u
    simp only [Set.mem_sdiff, Set.mem_compl_iff, mem_highFreqCorrectEvent_iff,
      EveGuess.ofSecure_HL, EveGuess.ofSecure_LH, highFreqGuess_eq_hl_iff,
      highFreqGuess_eq_lh_iff, not_lt, ← pT.wireNoiseVar_LH_eq_HL,
      estimatedACPower_univ_const_eq, Set.mem_ofPred_eq]
    have heq_iff : meanSquarePower u - v = th ↔ ∑ n : Fin N, (u n) ^ 2 = (N : ℝ) * (th + v) := by
      rw [meanSquarePower_eq]
      constructor
      · intro h
        have h1 : (1 / (N : ℝ)) * ∑ n : Fin N, (u n) ^ 2 = th + v := by linarith
        have := congrArg (fun x ↦ (N : ℝ) * x) h1
        rw [← mul_assoc] at this
        have hcancel : (N : ℝ) * (1 / (N : ℝ)) = 1 := by field_simp [hNpos.ne']
        rwa [hcancel, one_mul] at this
      · intro h
        rw [h]
        have hcancel : (1 / (N : ℝ)) * ((N : ℝ) * (th + v)) = th + v := by field_simp [hNpos.ne']
        linarith
    rw [lt_iff_le_and_ne, ne_eq, heq_iff]
  have hnull : (pT.wireSampleMeasure .HL uAAC)
      {u : Fin N → ℝ | ∑ n : Fin N, (u n) ^ 2 = (N : ℝ) * (th + v)} = 0 := by
    rw [pT.wireSampleMeasure_eq]
    exact measure_pi_gaussianReal_sphere_eq_zero _ (pT.wireNoiseVarNN_ne_zero .HL) _
  rw [hHL_set, Measure.real, Measure.real, measure_sdiff_null hnull]

/-! ### Section 3: Section 5 Defense Protocols (i)–(iv) -/

/-- Defense Section 5(i) (Elimination of the parasitic source): when `U_AAC = 0`, the KL divergence
between `LH` and `HL` vanishes identically and every measurable attack has exact guessing
probability `1/2` (1 bit of Shannon uncertainty). -/
theorem defense_elimination_perfect_security (p : KLJNParams) {N : ℕ}
    {A : Set (Fin N → ℝ)} (hA : MeasurableSet A) :
    klDiv (p.wireSampleMeasure .LH (fun _ : Fin N ↦ 0))
        (p.wireSampleMeasure .HL (fun _ : Fin N ↦ 0)) = 0 ∧
      (1 / 2 : ℝ) * (p.wireSampleMeasure .LH (fun _ ↦ 0)).real A +
        (1 / 2 : ℝ) * (p.wireSampleMeasure .HL (fun _ ↦ 0)).real Aᶜ = 1 / 2 := by
  refine ⟨?_, ideal_eve_guessing_prob_eq_half p hA⟩
  rw [klDiv_wireSampleMeasure_LH_HL]
  simp

/-- Defense Section 5(ii) (Filtering / Attenuation): if filtering reduces the AC sample energy by
a factor `c²`, the KL divergence between `LH` and `HL` shrinks by at least `c²`. -/
theorem defense_filtering_reduces_kl (p : KLJNParams) {N : ℕ} (uAAC uFilt : Fin N → ℝ)
    {c : ℝ} (hfilt : ∑ k : Fin N, (uFilt k) ^ 2 ≤ c ^ 2 * ∑ k : Fin N, (uAAC k) ^ 2) :
    klDiv (p.wireSampleMeasure .LH uFilt) (p.wireSampleMeasure .HL uFilt) ≤
      ENNReal.ofReal (c ^ 2) *
        klDiv (p.wireSampleMeasure .LH uAAC) (p.wireSampleMeasure .HL uAAC) := by
  rw [klDiv_wireSampleMeasure_LH_HL, klDiv_wireSampleMeasure_LH_HL,
    ← ENNReal.ofReal_mul (sq_nonneg c)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hv : 0 < p.wireNoiseVar .LH := p.wireNoiseVar_pos .LH
  have hfac : 0 ≤ ((p.rH - p.rL) / (p.rL + p.rH)) ^ 2 / (2 * p.wireNoiseVar .LH) := by positivity
  calc
    ((p.rH - p.rL) / (p.rL + p.rH)) ^ 2 * (∑ k : Fin N, (uFilt k) ^ 2) / (2 * p.wireNoiseVar .LH)
      = (((p.rH - p.rL) / (p.rL + p.rH)) ^ 2 / (2 * p.wireNoiseVar .LH)) *
          (∑ k : Fin N, (uFilt k) ^ 2) := by ring
    _ ≤ (((p.rH - p.rL) / (p.rL + p.rH)) ^ 2 / (2 * p.wireNoiseVar .LH)) *
          (c ^ 2 * ∑ k : Fin N, (uAAC k) ^ 2) := mul_le_mul_of_nonneg_left hfilt hfac
    _ = c ^ 2 * (((p.rH - p.rL) / (p.rL + p.rH)) ^ 2 *
          (∑ k : Fin N, (uAAC k) ^ 2) / (2 * p.wireNoiseVar .LH)) := by ring

/-- Defense Section 5(iii) (Increasing noise temperature `T_eff`): raising `T_eff` from `T₁` to
`T₂ > T₁` strictly reduces the KL divergence between `LH` and `HL` whenever `R_L ≠ R_H` and the
AC waveform has nonzero energy. -/
theorem defense_increasing_temp_strictly_reduces_kl (p : KLJNParams) (hne : p.rL ≠ p.rH)
    {N : ℕ} (uAAC : Fin N → ℝ) (hE : 0 < ∑ k : Fin N, (uAAC k) ^ 2)
    {T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (hT : T₁ < T₂) :
    klDiv ((p.withTemp T₂ (hT₁.trans hT)).wireSampleMeasure .LH uAAC)
        ((p.withTemp T₂ (hT₁.trans hT)).wireSampleMeasure .HL uAAC) <
      klDiv ((p.withTemp T₁ hT₁).wireSampleMeasure .LH uAAC)
        ((p.withTemp T₁ hT₁).wireSampleMeasure .HL uAAC) := by
  have hT₂ : 0 < T₂ := hT₁.trans hT
  rw [klDiv_wireSampleMeasure_LH_HL, klDiv_wireSampleMeasure_LH_HL,
    p.withTemp_rL, p.withTemp_rH, p.withTemp_rL, p.withTemp_rH,
    p.wireNoiseVar_withTemp .LH T₁ hT₁, p.wireNoiseVar_withTemp .LH T₂ hT₂]
  have hnum_pos : 0 < ((p.rH - p.rL) / (p.rL + p.rH)) ^ 2 * ∑ k : Fin N, (uAAC k) ^ 2 := by
    have hdiff : p.rH - p.rL ≠ 0 := sub_ne_zero.mpr hne.symm
    have hsum : 0 < p.rL + p.rH := add_pos p.hrL p.hrH
    exact mul_pos (sq_pos_of_ne_zero (div_ne_zero hdiff hsum.ne')) hE
  have hv₁ : 0 < 2 * ((T₁ / p.tEff) * p.wireNoiseVar .LH) :=
    mul_pos two_pos (mul_pos (div_pos hT₁ p.htEff) (p.wireNoiseVar_pos .LH))
  have hv_lt : 2 * ((T₁ / p.tEff) * p.wireNoiseVar .LH) <
      2 * ((T₂ / p.tEff) * p.wireNoiseVar .LH) := by
    have h1 : T₁ / p.tEff < T₂ / p.tEff := div_lt_div_of_pos_right hT p.htEff
    exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right h1 (p.wireNoiseVar_pos .LH)) two_pos
  have hdiv_lt := div_lt_div_of_pos_left hnum_pos hv₁ hv_lt
  exact (ENNReal.ofReal_lt_ofReal_iff (div_pos hnum_pos hv₁)).mpr hdiv_lt

/-- Defense Section 5(iv) (XOR privacy amplification over `m` independent leaked key bits,
Kish–Horváth–Scheuer [52]): recurrence for Eve's probability of correctly guessing the XOR parity
of `m` independent bits when each bit is guessed correctly with probability `q`. -/
def xorPrivacyAmpProb (q : ℝ) : ℕ → ℝ
  | 0 => 1
  | m + 1 => xorPrivacyAmpProb q m * q + (1 - xorPrivacyAmpProb q m) * (1 - q)

/-- Closed-form XOR privacy amplification formula:
`p_PA(m, q) = 1/2 + (1/2) (2q - 1)^m`. -/
theorem xorPrivacyAmpProb_eq (q : ℝ) (m : ℕ) :
    xorPrivacyAmpProb q m = 1 / 2 + (1 / 2 : ℝ) * (2 * q - 1) ^ m := by
  induction m with
  | zero => unfold xorPrivacyAmpProb; norm_num
  | succ m ih =>
    unfold xorPrivacyAmpProb
    rw [ih, pow_succ]
    ring

/-- XOR privacy amplification exponentially drives Eve's guessing probability to `1/2` and her
Shannon binary entropy to `1` bit whenever each raw key bit has imperfect leakage `1/2 ≤ q < 1`
(Section 5(iv)). -/
theorem tendsto_xorPrivacyAmpProb_half {q : ℝ} (hq0 : 1 / 2 ≤ q) (hq1 : q < 1) :
    Tendsto (fun m : ℕ ↦ xorPrivacyAmpProb q m) atTop (𝓝 (1 / 2)) ∧
      Tendsto (fun m : ℕ ↦ Real.qaryEntropyReal 2 (xorPrivacyAmpProb q m)) atTop (𝓝 1) := by
  have hbias_nn : 0 ≤ 2 * q - 1 := by linarith
  have hbias_lt : 2 * q - 1 < 1 := by linarith
  have hpow : Tendsto (fun m : ℕ ↦ (2 * q - 1) ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hbias_nn hbias_lt
  have hpa : Tendsto (fun m : ℕ ↦ xorPrivacyAmpProb q m) atTop (𝓝 (1 / 2)) := by
    have h := (tendsto_const_nhds (x := (1 / 2 : ℝ))).add (hpow.const_mul (1 / 2 : ℝ))
    simp_rw [xorPrivacyAmpProb_eq]
    simpa [mul_zero, add_zero] using h
  refine ⟨hpa, ?_⟩
  rw [← Real.qaryEntropyReal_two_half]
  exact ((Real.qaryEntropyReal_continuous 2).continuousAt.tendsto).comp hpa

/-! ### Section 4: Equation (16) Empirical Guessing Frequency Limit -/

/-- Single-round Bernoulli measure on `Bool` assigning probability `q` to `true` and `1 - q` to
`false` (probability measure for `q ∈ [0, 1]`). -/
def bernoulliBoolMeasure (q : ℝ) : Measure Bool :=
  ENNReal.ofReal q • Measure.dirac true + ENNReal.ofReal (1 - q) • Measure.dirac false

/-- `bernoulliBoolMeasure q` is a probability measure whenever `0 ≤ q ≤ 1`. -/
theorem isProbabilityMeasure_bernoulliBoolMeasure {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    IsProbabilityMeasure (bernoulliBoolMeasure q) := by
  refine ⟨?_⟩
  unfold bernoulliBoolMeasure
  simp only [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem
    (Set.mem_univ _), mul_one, ← ENNReal.ofReal_add hq0 (sub_nonneg.mpr hq1), add_sub_cancel,
    ENNReal.ofReal_one]

/-- Empirical success ratio `n_cor / n_tot` over `n` bit exchange rounds (Equation (16)). -/
def empiricalSuccessRatio {n : ℕ} (outcomes : Fin n → Bool) : ℝ :=
  (∑ j : Fin n, if outcomes j then (1 : ℝ) else 0) / (n : ℝ)

/-- Equation (16) weak law of large numbers: for `n ≥ 1` independent bit exchange rounds each
guessed correctly with probability `q ∈ [0, 1]`, the empirical ratio `n_cor / n_tot` concentrates
around `q` with Chebyshev bound `P(|n_cor / n - q| ≥ ε) ≤ q (1 - q) / (n ε²)` (`→ 0` as
`n → ∞`). -/
theorem empiricalSuccessRatio_chebyshev {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    (Measure.pi fun _ : Fin n ↦ bernoulliBoolMeasure q).real
        {ω : Fin n → Bool | ε ≤ |empiricalSuccessRatio ω - q|} ≤
      q * (1 - q) / ((n : ℝ) * ε ^ 2) := by
  set μ : Measure Bool := bernoulliBoolMeasure q
  have : IsProbabilityMeasure μ := isProbabilityMeasure_bernoulliBoolMeasure hq0 hq1
  set P : Measure (Fin n → Bool) := Measure.pi fun _ : Fin n ↦ μ
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  let ind : Bool → ℝ := fun b ↦ if b then 1 else 0
  have hμ_true : μ {true} = ENNReal.ofReal q := by
    unfold μ bernoulliBoolMeasure
    simp
  have hμ_false : μ {false} = ENNReal.ofReal (1 - q) := by
    unfold μ bernoulliBoolMeasure
    simp
  have hint_bool : ∀ f : Bool → ℝ, ∫ b : Bool, f b ∂μ = q * f true + (1 - q) * f false := fun f ↦ by
    rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
    simp only [Measure.real, hμ_true, hμ_false, ENNReal.toReal_ofReal hq0,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hq1), smul_eq_mul]
  let Z : Bool → ℝ := fun b ↦ ind b - q
  have hZ_mean : ∫ b : Bool, Z b ∂μ = 0 := by
    rw [hint_bool]; dsimp only [Z, ind]; simp; ring
  have hZ_var : ∫ b : Bool, (Z b) ^ 2 ∂μ = q * (1 - q) := by
    rw [hint_bool]; dsimp only [Z, ind]; simp; ring
  have hdiff : ∀ ω : Fin n → Bool,
      empiricalSuccessRatio ω - q = (1 / (n : ℝ)) * ∑ j : Fin n, Z (ω j) := fun ω ↦ by
    unfold empiricalSuccessRatio
    have hq_eq : q = (1 / (n : ℝ)) * ∑ _j : Fin n, q := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hn_pos.ne']
    rw [div_eq_inv_mul, ← one_div, hq_eq, ← mul_sub, ← Finset.sum_sub_distrib]
  have hsec : ∫ ω : Fin n → Bool, (empiricalSuccessRatio ω - q) ^ 2 ∂P =
      q * (1 - q) / (n : ℝ) := by
    have hsq : ∀ ω : Fin n → Bool,
        (empiricalSuccessRatio ω - q) ^ 2 =
          (1 / (n : ℝ) ^ 2) * ∑ i : Fin n, ∑ j : Fin n, Z (ω i) * Z (ω j) := fun ω ↦ by
      rw [hdiff ω, mul_pow, one_div, inv_pow, ← one_div, sq (∑ j : Fin n, Z (ω j)),
        Finset.sum_mul_sum]
    simp_rw [hsq]
    rw [integral_const_mul, integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
    have hdiag : ∀ i : Fin n,
        (∫ ω : Fin n → Bool, ∑ j : Fin n, Z (ω i) * Z (ω j) ∂P) = q * (1 - q) := fun i ↦ by
      rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite, Finset.sum_eq_single i]
      · have h2 : (fun ω : Fin n → Bool ↦ Z (ω i) * Z (ω i)) = fun ω ↦ (Z (ω i)) ^ 2 := by
          ext ω; ring
        rw [h2, integral_comp_eval (μ := fun _ : Fin n ↦ μ) (i := i)
            (measurable_of_finite (fun b ↦ (Z b) ^ 2)).aestronglyMeasurable, hZ_var]
      · intro j _ hji
        have hind : IndepFun (fun ω : Fin n → Bool ↦ Z (ω i)) (fun ω ↦ Z (ω j)) P :=
          (iIndepFun_pi (fun _ : Fin n ↦ (measurable_of_finite Z).aemeasurable)).indepFun hji.symm
        rw [hind.integral_fun_mul_eq_mul_integral
            ((measurable_of_finite Z).comp (measurable_pi_apply i)).aestronglyMeasurable
            ((measurable_of_finite Z).comp (measurable_pi_apply j)).aestronglyMeasurable,
          integral_comp_eval (μ := fun _ : Fin n ↦ μ) (i := i)
            (measurable_of_finite Z).aestronglyMeasurable, hZ_mean, zero_mul]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    simp_rw [hdiag, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn_pos.ne']
  have hmeas : MeasurableSet {ω : Fin n → Bool | ε ≤ |empiricalSuccessRatio ω - q|} :=
    MeasurableSet.of_discrete
  have hle : ∫ _ω in {ω : Fin n → Bool | ε ≤ |empiricalSuccessRatio ω - q|}, (ε ^ 2 : ℝ) ∂P ≤
      ∫ ω : Fin n → Bool, (empiricalSuccessRatio ω - q) ^ 2 ∂P :=
    (setIntegral_mono_on integrableOn_const Integrable.of_finite.integrableOn hmeas fun ω hω ↦ by
      have h1 : ε ≤ |empiricalSuccessRatio ω - q| := hω
      have hsq : ε ^ 2 ≤ |empiricalSuccessRatio ω - q| ^ 2 := by nlinarith
      simpa [sq_abs] using hsq).trans
      (setIntegral_le_integral Integrable.of_finite (ae_of_all _ fun _ ↦ sq_nonneg _))
  rw [setIntegral_const, smul_eq_mul, hsec] at hle
  have hdiv := (le_div_iff₀ (sq_pos_of_pos hε)).mpr hle
  rwa [div_div] at hdiv

/-! ### Section 5: Unconditional Non-Degenerate Joint-Hypothesis Witness -/

/-- Unconditional non-degenerate joint-hypothesis witness on the paper's concrete Section 4
simulation parameters (`R_L = 1 kΩ`, `R_H = 10 kΩ`, `f_B = 100 kHz`, `N = 200` samples,
`m = 4` cycles corresponding to `f_A = 2 kHz` at `f_C = 500 Hz`, unit amplitude `A = 1 V`):
verifies simultaneously `R_L < R_H`, Figure 3 voltage dividers (`10/11` and `1/11`),
spectral power ratio `100`, strict low-frequency vulnerability (`N = 3`), zero-mean positive-energy
high-frequency sinusoid separation, and strictly positive finite KL divergence. -/
theorem nonvacuity_paperSimParams_witness :
    paperSimParams.rL < paperSimParams.rH ∧
      paperSimParams.acDivider .LH = 10 / 11 ∧
      paperSimParams.acDivider .HL = 1 / 11 ∧
      acSpectralPower paperSimParams .LH Finset.univ (discreteCosineWave 200 4 1) /
        acSpectralPower paperSimParams .HL Finset.univ (discreteCosineWave 200 4 1) = 100 ∧
      1 / 2 < lowFreqCorrectProb paperSimParams 3 (1 / 2) (fun _ ↦ 1) ∧
      (∑ n : Fin 200, discreteCosineWave 200 4 1 n) = 0 ∧
      0 < meanSquarePower (discreteCosineWave 200 4 1) ∧
      0 < klDiv (paperSimParams.wireSampleMeasure .LH (discreteCosineWave 200 4 1))
        (paperSimParams.wireSampleMeasure .HL (discreteCosineWave 200 4 1)) := by
  obtain ⟨hmean, hE⟩ := discreteCosineWave_zero_mean_pos_energy (N := 200) (m := 4)
    (by norm_num) (by norm_num) (A := 1) one_ne_zero
  obtain ⟨hLH, hHL, _, _, _⟩ := paperSimParams_acDivider_values
  have hE_spec : 0 < spectralAvg Finset.univ (powerSpectrum 200 (discreteCosineWave 200 4 1)) := by
    rwa [spectralAvg_univ_powerSpectrum_eq_meanSquarePower]
  have hratio : acSpectralPower paperSimParams .LH Finset.univ (discreteCosineWave 200 4 1) /
      acSpectralPower paperSimParams .HL Finset.univ (discreteCosineWave 200 4 1) = 100 := by
    rw [acSpectralPower_LH_div_HL paperSimParams Finset.univ _ hE_spec,
      paperSimParams_rL, paperSimParams_rH]
    norm_num
  have hlf : 1 / 2 < lowFreqCorrectProb paperSimParams 3 (1 / 2) (fun _ ↦ 1) :=
    lowFreq_strict_vulnerability_odd paperSimParams paperSimParams_rL_lt_rH 1 (c := 1) one_ne_zero
  have hsum_pos : 0 < ∑ n : Fin 200, (discreteCosineWave 200 4 1 n) ^ 2 := by
    rw [meanSquarePower_eq] at hE
    have h200 : (0 : ℝ) < (200 : ℕ) := by norm_num
    nlinarith [div_pos one_pos h200]
  have hkl_pos : 0 < klDiv (paperSimParams.wireSampleMeasure .LH (discreteCosineWave 200 4 1))
      (paperSimParams.wireSampleMeasure .HL (discreteCosineWave 200 4 1)) := by
    rw [klDiv_wireSampleMeasure_LH_HL, ENNReal.ofReal_pos]
    have hdiff : paperSimParams.rH - paperSimParams.rL ≠ 0 :=
      sub_ne_zero.mpr paperSimParams_rL_lt_rH.ne'
    have hsum : 0 < paperSimParams.rL + paperSimParams.rH :=
      add_pos paperSimParams.hrL paperSimParams.hrH
    have hv : 0 < paperSimParams.wireNoiseVar .LH := paperSimParams.wireNoiseVar_pos .LH
    exact div_pos (mul_pos (sq_pos_of_ne_zero (div_ne_zero hdiff hsum.ne')) hsum_pos)
      (mul_pos two_pos hv)
  exact ⟨paperSimParams_rL_lt_rH, hLH, hHL, hratio, hlf, hmean, hE, hkl_pos⟩

end Papers.arxiv_2005_11002
