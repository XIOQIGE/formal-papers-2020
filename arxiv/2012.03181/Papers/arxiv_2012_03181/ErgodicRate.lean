module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sanket S. Kalamkar, François Baccelli, Fuad M. Abinader Jr., Andrea S. Marcano Fani, and
Luis G. Uzeda Garcia, "Beam Management in 5G: A Stochastic Geometry Analysis",
arXiv:2012.03181 (v1), https://arxiv.org/abs/2012.03181. Original paper copyright (c) 2020 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2012_03181.Model

import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Success Probability and Ergodic Shannon Rate for 5G Directional Beam Management

This module formalizes the downlink SINR success probability and capped ergodic Shannon rate
analysis (Section III and Appendix A) of Kalamkar, Baccelli, Abinader, Marcano Fani, and Uzeda
Garcia, *Beam Management in 5G: A Stochastic Geometry Analysis* (`arXiv:2012.03181v1`), under
standard Lean axioms.

## Mathematical Overview

1. **Success Probability Measure-Theoretic Definition (Section III, Definition 1)**:
   For a random downlink signal-to-interference-plus-noise ratio $\mathsf{SINR}_{n,k}$ and
   threshold $\beta$, the success probability is
   $$p_{\mathrm{s}}(n, k, \beta) \triangleq \mathbb{P}(\mathsf{SINR}_{n,k} > \beta).$$

2. **Laplace-Transform Integrand and Success Probability Formula (Section III and Appendix A)**:
   Conditioning on the serving base-station distance $R = r$ and four-state serving antenna gain
   $G_0 \in \{G_{\mathrm{m}, n} G_{\mathrm{m}, k}, G_{\mathrm{m}, n} G_{\mathrm{s}, k},
   G_{\mathrm{s}, n} G_{\mathrm{m}, k}, G_{\mathrm{s}, n} G_{\mathrm{s}, k}\}$, Rayleigh fading on
   the serving link factors the conditional success probability into the thermal noise attenuation
   $\exp(-\beta r^{\alpha_{\mathrm{S}}} \sigma^2 / (P K G_0))$ times the interference Laplace
   functional. Averaging over independent exponential interfering channel gains and the four-state
   interfering beam gain $(p_{\mathrm{mm}}, p_{\mathrm{ms}}, p_{\mathrm{sm}}, p_{\mathrm{ss}})$,
   and applying the probability generating functional of the planar Poisson point process in polar
   coordinates, produces the radial integrand
   $$F(\alpha_{\mathrm{S}}, \alpha_{\mathrm{I}}, w, G_0)
     = 2\pi\lambda\Bigl(1
       - \frac{p_{\mathrm{mm}}}{1 + \beta r^{\alpha_{\mathrm{S}}} G_{\mathrm{m}, n}
           G_{\mathrm{m}, k} / (G_0 w^{\alpha_{\mathrm{I}}})}
       - \frac{p_{\mathrm{ms}}}{1 + \beta r^{\alpha_{\mathrm{S}}} G_{\mathrm{m}, n}
           G_{\mathrm{s}, k} / (G_0 w^{\alpha_{\mathrm{I}}})}
       - \frac{p_{\mathrm{sm}}}{1 + \beta r^{\alpha_{\mathrm{S}}} G_{\mathrm{s}, n}
           G_{\mathrm{m}, k} / (G_0 w^{\alpha_{\mathrm{I}}})}
       - \frac{p_{\mathrm{ss}}}{1 + \beta r^{\alpha_{\mathrm{S}}} G_{\mathrm{s}, n}
           G_{\mathrm{s}, k} / (G_0 w^{\alpha_{\mathrm{I}}})}\Bigr) w.$$
   Splitting the serving and interfering distances at the LOS ball radius $R_{\mathrm{c}}$ yields
   the conditional success probability $q_{\mathrm{s}}(n, k, \beta, G_0)$ and the four-state total
   success probability $p_{\mathrm{s}}(n, k, \beta)$.

3. **Sub-6 GHz Pure-NLOS Reduction (Section III)**:
   In the sub-6 GHz (FR1) regime without an LOS ball ($R_{\mathrm{c}} = 0$, or equivalently
   replacing $\alpha_{\mathrm{L}}$ by $\alpha_{\mathrm{N}}$ throughout), the conditional and total
   success probabilities simplify to single-regime NLOS integrals on $(0, \infty)$.

4. **Ergodic Shannon Rate with Maximum SINR Cap $Q_{\mathrm{max}}$ (Section III)**:
   Imposing a practical SINR ceiling $Q_{\mathrm{max}}$, the ergodic Shannon rate
   $\mathcal{R}(n, k) = W\,\mathbb{E}[\log(1 + \min(\mathsf{SINR}_{n,k}, Q_{\mathrm{max}}))]$ is
   evaluated via the tail-integral identity on $(0, \log(1 + Q_{\mathrm{max}}))$ and the smooth
   change of variables $z \mapsto e^z - 1$:
   $$\mathcal{R}(n, k)
     = W \int_0^{\log(1 + Q_{\mathrm{max}})} p_{\mathrm{s}}(n, k, e^z - 1)\,\mathrm{d}z
     = W \int_0^{Q_{\mathrm{max}}} \frac{p_{\mathrm{s}}(n, k, z)}{z + 1}\,\mathrm{d}z.$$

## Main declarations

- Section III, Definition 1 (Measure-theoretic success probability):
  - `Papers.«arxiv-2012.03181».sinrSuccessProb`
  - `Papers.«arxiv-2012.03181».sinrSuccessProb_nonneg`
  - `Papers.«arxiv-2012.03181».sinrSuccessProb_le_one`
  - `Papers.«arxiv-2012.03181».sinrSuccessProb_antitone`
- Section III and Appendix A (Interference Laplace integrand and success probability derivation):
  - `Papers.«arxiv-2012.03181».interferenceLaplaceIntegrand`
  - `Papers.«arxiv-2012.03181».one_sub_interfGainProb_div_eq`
  - `Papers.«arxiv-2012.03181».interferenceLaplaceIntegrand_eq_pos_sum`
  - `Papers.«arxiv-2012.03181».interferenceLaplaceIntegrand_nonneg`
  - `Papers.«arxiv-2012.03181».noiseAttenuation`
  - `Papers.«arxiv-2012.03181».downlinkSINR_gt_iff_fading_gt`
  - `Papers.«arxiv-2012.03181».integral_exp_neg_Ioi_sinr_threshold`
  - `Papers.«arxiv-2012.03181».interfererLaplaceFactor`
  - `Papers.«arxiv-2012.03181».interfererLaplaceFactor_eq`
  - `Papers.«arxiv-2012.03181».piecewiseInterferenceIntegrand`
  - `Papers.«arxiv-2012.03181».piecewiseInterferenceIntegrand_eq_of_lt`
  - `Papers.«arxiv-2012.03181».piecewiseInterferenceIntegrand_eq_of_le`
  - `Papers.«arxiv-2012.03181».integral_piecewiseInterferenceIntegrand_Ioi_of_le`
  - `Papers.«arxiv-2012.03181».integral_piecewiseInterferenceIntegrand_Ioi_of_ge`
  - `Papers.«arxiv-2012.03181».condSuccessProb`
  - `Papers.«arxiv-2012.03181».successProb`
  - `Papers.«arxiv-2012.03181».condSuccessProb_nonneg`
  - `Papers.«arxiv-2012.03181».successProb_nonneg`
  - `Papers.«arxiv-2012.03181».condSuccessProb_zero_threshold`
  - `Papers.«arxiv-2012.03181».successProb_zero_threshold`
- Section III (Sub-6 GHz pure-NLOS success probability):
  - `Papers.«arxiv-2012.03181».sub6CondSuccessProb`
  - `Papers.«arxiv-2012.03181».sub6SuccessProb`
  - `Papers.«arxiv-2012.03181».literalSub6NoiseIntegrand`
  - `Papers.«arxiv-2012.03181».literalSub6CondSuccessProb`
  - `Papers.«arxiv-2012.03181».condSuccessProb_zero_rc_eq_sub6CondSuccessProb`
  - `Papers.«arxiv-2012.03181».successProb_zero_rc_eq_sub6SuccessProb`
  - `Papers.«arxiv-2012.03181».literalSub6CondSuccessProb_eq_sub6CondSuccessProb`
  - `Papers.«arxiv-2012.03181».literalSub6NoiseIntegrand_ne_sub6_of_alphaL_ne_alphaN`
- Section III (Capped ergodic Shannon rate):
  - `Papers.«arxiv-2012.03181».ergodicShannonRate`
  - `Papers.«arxiv-2012.03181».modelErgodicShannonRate`
  - `Papers.«arxiv-2012.03181».ergodicShannonRate_eq_integral_log_cap`
  - `Papers.«arxiv-2012.03181».modelErgodicShannonRate_eq_integral_log_cap`
  - `Papers.«arxiv-2012.03181».log_one_add_min_gt_iff`
  - `Papers.«arxiv-2012.03181».integral_Ioi_sinrSuccessProb_log_one_add_min`
  - `Papers.«arxiv-2012.03181».integral_log_one_add_min_eq_ergodicShannonRate`
  - `Papers.«arxiv-2012.03181».literalEq14IntermediateIntegral_gt_ergodicShannonRate`
  - `Papers.«arxiv-2012.03181».exists_literalEq14IntermediateIntegral_ne_ergodicShannonRate`
  - `Papers.«arxiv-2012.03181».ergodicShannonRate_nonneg`
  - `Papers.«arxiv-2012.03181».modelErgodicShannonRate_nonneg`
  - `Papers.«arxiv-2012.03181».ergodicShannonRate_mono_bandwidth`
  - `Papers.«arxiv-2012.03181».ergodicShannonRate_mono_cap`
  - `Papers.«arxiv-2012.03181».ergodicShannonRate_mono_prob`

## Source correspondence

- `beam_management.tex`:
  - Section III, Definition 1 (lines 293–299) and Appendix A (Equation (24), line 733):
    `Papers.«arxiv-2012.03181».sinrSuccessProb`,
    `Papers.«arxiv-2012.03181».sinrSuccessProb_nonneg`,
    `Papers.«arxiv-2012.03181».sinrSuccessProb_le_one`,
    `Papers.«arxiv-2012.03181».sinrSuccessProb_antitone`.
  - Section III (Lemma 1, Equations (9)–(11), lines 301–326) and Appendix A (Equation (28),
    lines 728–775):
    `Papers.«arxiv-2012.03181».interferenceLaplaceIntegrand`,
    `Papers.«arxiv-2012.03181».one_sub_interfGainProb_div_eq`,
    `Papers.«arxiv-2012.03181».interferenceLaplaceIntegrand_eq_pos_sum`,
    `Papers.«arxiv-2012.03181».interferenceLaplaceIntegrand_nonneg`,
    `Papers.«arxiv-2012.03181».noiseAttenuation`,
    `Papers.«arxiv-2012.03181».downlinkSINR_gt_iff_fading_gt`,
    `Papers.«arxiv-2012.03181».integral_exp_neg_Ioi_sinr_threshold`,
    `Papers.«arxiv-2012.03181».interfererLaplaceFactor`,
    `Papers.«arxiv-2012.03181».interfererLaplaceFactor_eq`,
    `Papers.«arxiv-2012.03181».piecewiseInterferenceIntegrand`,
    `Papers.«arxiv-2012.03181».piecewiseInterferenceIntegrand_eq_of_lt`,
    `Papers.«arxiv-2012.03181».piecewiseInterferenceIntegrand_eq_of_le`,
    `Papers.«arxiv-2012.03181».integral_piecewiseInterferenceIntegrand_Ioi_of_le`,
    `Papers.«arxiv-2012.03181».integral_piecewiseInterferenceIntegrand_Ioi_of_ge`,
    `Papers.«arxiv-2012.03181».condSuccessProb`,
    `Papers.«arxiv-2012.03181».successProb`,
    `Papers.«arxiv-2012.03181».condSuccessProb_nonneg`,
    `Papers.«arxiv-2012.03181».successProb_nonneg`,
    `Papers.«arxiv-2012.03181».condSuccessProb_zero_threshold`,
    `Papers.«arxiv-2012.03181».successProb_zero_threshold`.
  - Section III (sub-6 GHz success probability, lines 328–336):
    `Papers.«arxiv-2012.03181».sub6CondSuccessProb`,
    `Papers.«arxiv-2012.03181».sub6SuccessProb`,
    `Papers.«arxiv-2012.03181».literalSub6NoiseIntegrand`,
    `Papers.«arxiv-2012.03181».literalSub6CondSuccessProb`,
    `Papers.«arxiv-2012.03181».condSuccessProb_zero_rc_eq_sub6CondSuccessProb`,
    `Papers.«arxiv-2012.03181».successProb_zero_rc_eq_sub6SuccessProb`,
    `Papers.«arxiv-2012.03181».literalSub6CondSuccessProb_eq_sub6CondSuccessProb`,
    `Papers.«arxiv-2012.03181».literalSub6NoiseIntegrand_ne_sub6_of_alphaL_ne_alphaN`.
  - Section III (Equation (13), lines 338–353, ergodic Shannon rate):
    `Papers.«arxiv-2012.03181».ergodicShannonRate`,
    `Papers.«arxiv-2012.03181».modelErgodicShannonRate`,
    `Papers.«arxiv-2012.03181».ergodicShannonRate_eq_integral_log_cap`,
    `Papers.«arxiv-2012.03181».modelErgodicShannonRate_eq_integral_log_cap`,
    `Papers.«arxiv-2012.03181».log_one_add_min_gt_iff`,
    `Papers.«arxiv-2012.03181».integral_Ioi_sinrSuccessProb_log_one_add_min`,
    `Papers.«arxiv-2012.03181».integral_log_one_add_min_eq_ergodicShannonRate`,
    `Papers.«arxiv-2012.03181».literalEq14IntermediateIntegral_gt_ergodicShannonRate`,
    `Papers.«arxiv-2012.03181».exists_literalEq14IntermediateIntegral_ne_ergodicShannonRate`,
    `Papers.«arxiv-2012.03181».ergodicShannonRate_nonneg`,
    `Papers.«arxiv-2012.03181».modelErgodicShannonRate_nonneg`,
    `Papers.«arxiv-2012.03181».ergodicShannonRate_mono_bandwidth`,
    `Papers.«arxiv-2012.03181».ergodicShannonRate_mono_cap`,
    `Papers.«arxiv-2012.03181».ergodicShannonRate_mono_prob`.

## Formalization notes

- In Section III, Equation (12) (line 331), the printed sub-6 GHz conditional success probability
  retains the LOS path-loss exponent $\alpha_{\mathrm{L}}$ inside the thermal noise exponential
  $\exp(-\beta r^{\alpha_{\mathrm{L}}}\sigma^2 / (P K G_0))$, whereas the proof on line 335
  explicitly states that the sub-6 GHz formula is obtained by replacing $\alpha_{\mathrm{L}}$ with
  $\alpha_{\mathrm{N}}$ in Equation (11) (reflecting pure NLOS propagation with path-loss law
  $l(r) = K r^{-\alpha_{\mathrm{N}}}$ from Section II-E, line 253). We formalize the intended
  pure-NLOS formula as `Papers.«arxiv-2012.03181».sub6CondSuccessProb` (proved equal to
  `condSuccessProb` at $R_{\mathrm{c}} = 0$ in
  `Papers.«arxiv-2012.03181».condSuccessProb_zero_rc_eq_sub6CondSuccessProb`), and also
  record the literal Equation (12) display as
  `Papers.«arxiv-2012.03181».literalSub6CondSuccessProb` together with the pointwise
  discrepancy theorem
  `Papers.«arxiv-2012.03181».literalSub6NoiseIntegrand_ne_sub6_of_alphaL_ne_alphaN`.
- In Section III, Equation (14) (line 350, intermediate step of the ergodic rate proof), the upper
  integration limit before the substitution $u = e^z - 1$ is printed as $Q_{\mathrm{max}}$ rather
  than $\log(1 + Q_{\mathrm{max}})$; the final formula Equation (13) (line
  341) has the correct upper limit $Q_{\mathrm{max}}$, which we verify from the
  $\log(1 + Q_{\mathrm{max}})$ tail integral via
  `Papers.«arxiv-2012.03181».ergodicShannonRate_eq_integral_log_cap`,
  `Papers.«arxiv-2012.03181».integral_Ioi_sinrSuccessProb_log_one_add_min`, and
  `Papers.«arxiv-2012.03181».integral_log_one_add_min_eq_ergodicShannonRate`, together with the
  strict-inequality and concrete probability-space counterexamples
  `Papers.«arxiv-2012.03181».literalEq14IntermediateIntegral_gt_ergodicShannonRate` and
  `Papers.«arxiv-2012.03181».exists_literalEq14IntermediateIntegral_ne_ergodicShannonRate`.
-/

public section

noncomputable section

namespace Papers.arxiv_2012_03181

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### Section III, Definition 1: Measure-Theoretic SINR Success Probability -/

/-- Success probability $p_{\mathrm{s}}(\beta) = \mathbb{P}(\mathsf{SINR} > \beta)$ that a
real-valued SINR random variable `sinr` under measure `P` exceeds the threshold `beta`. -/
def sinrSuccessProb {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (sinr : Ω → ℝ)
    (beta : ℝ) : ℝ :=
  (P {ω | beta < sinr ω}).toReal

/-- Defining equation for `sinrSuccessProb`. -/
theorem sinrSuccessProb_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (sinr : Ω → ℝ)
    (beta : ℝ) :
    sinrSuccessProb P sinr beta = (P {ω | beta < sinr ω}).toReal :=
  (rfl)

/-- The SINR success probability is always nonnegative. -/
theorem sinrSuccessProb_nonneg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (sinr : Ω → ℝ)
    (beta : ℝ) :
    0 ≤ sinrSuccessProb P sinr beta :=
  ENNReal.toReal_nonneg

/-- Under a probability measure `P`, the SINR success probability never exceeds `1`. -/
theorem sinrSuccessProb_le_one {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (sinr : Ω → ℝ) (beta : ℝ) :
    sinrSuccessProb P sinr beta ≤ 1 := by
  rw [sinrSuccessProb_def]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

/-- Under a finite measure `P`, the SINR success probability `beta ↦ sinrSuccessProb P sinr beta`
is antitone (monotonically nonincreasing) in the threshold `beta`. -/
theorem sinrSuccessProb_antitone {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] (sinr : Ω → ℝ) :
    Antitone (sinrSuccessProb P sinr) := by
  intro b₁ b₂ hb
  rw [sinrSuccessProb_def, sinrSuccessProb_def]
  refine ENNReal.toReal_mono (measure_ne_top P _) (measure_mono ?_)
  intro ω hω
  exact lt_of_le_of_lt hb hω

/-! ### Section III and Appendix A: Interference Laplace Integrand and Derivation -/

/-- Four-state interference Laplace radial integrand
$F(\alpha_{\mathrm{S}}, \alpha_{\mathrm{I}}, w, G_0)$ representing the polar-coordinate Poisson
point process PGFL exponent density at radial distance `w` when the serving BS is at distance `r`
with path-loss exponent `alphaS` and serving antenna gain `G0`, and the interfering BS at distance
`w` has path-loss exponent `alphaI`. -/
def interferenceLaplaceIntegrand (lam : ℝ) (n k : ℕ)
    (gMainBS gSideBS gMainMT gSideMT beta r alphaS alphaI w G0 : ℝ) : ℝ :=
  2 * Real.pi * lam *
    (1 - interfGainProbMM n k / (1 + beta * r ^ alphaS * gMainBS * gMainMT / (G0 * w ^ alphaI))
       - interfGainProbMS n k / (1 + beta * r ^ alphaS * gMainBS * gSideMT / (G0 * w ^ alphaI))
       - interfGainProbSM n k / (1 + beta * r ^ alphaS * gSideBS * gMainMT / (G0 * w ^ alphaI))
       - interfGainProbSS n k / (1 + beta * r ^ alphaS * gSideBS * gSideMT / (G0 * w ^ alphaI))) * w

/-- Defining equation for `interferenceLaplaceIntegrand`. -/
theorem interferenceLaplaceIntegrand_def (lam : ℝ) (n k : ℕ)
    (gMainBS gSideBS gMainMT gSideMT beta r alphaS alphaI w G0 : ℝ) :
    interferenceLaplaceIntegrand lam n k
        gMainBS gSideBS gMainMT gSideMT beta r alphaS alphaI w G0 =
      2 * Real.pi * lam *
        (1 - interfGainProbMM n k / (1 + beta * r ^ alphaS * gMainBS * gMainMT / (G0 * w ^ alphaI))
           - interfGainProbMS n k / (1 + beta * r ^ alphaS * gMainBS * gSideMT / (G0 * w ^ alphaI))
           - interfGainProbSM n k / (1 + beta * r ^ alphaS * gSideBS * gMainMT / (G0 * w ^ alphaI))
           - interfGainProbSS n k /
               (1 + beta * r ^ alphaS * gSideBS * gSideMT / (G0 * w ^ alphaI))) * w :=
  (rfl)

/-- At radial distance `w = 0`, `interferenceLaplaceIntegrand` vanishes. -/
@[simp, grind =]
theorem interferenceLaplaceIntegrand_zero_radius (lam : ℝ) (n k : ℕ)
    (gMainBS gSideBS gMainMT gSideMT beta r alphaS alphaI G0 : ℝ) :
    interferenceLaplaceIntegrand lam n k
      gMainBS gSideBS gMainMT gSideMT beta r alphaS alphaI 0 G0 = 0 := by
  simp [interferenceLaplaceIntegrand_def]

/-- At zero BS intensity `lam = 0`, `interferenceLaplaceIntegrand` vanishes. -/
@[simp, grind =]
theorem interferenceLaplaceIntegrand_zero_intensity (n k : ℕ)
    (gMainBS gSideBS gMainMT gSideMT beta r alphaS alphaI w G0 : ℝ) :
    interferenceLaplaceIntegrand 0 n k
      gMainBS gSideBS gMainMT gSideMT beta r alphaS alphaI w G0 = 0 := by
  simp [interferenceLaplaceIntegrand_def]

/-- At zero SINR threshold `beta = 0`, `interferenceLaplaceIntegrand` vanishes because the four
interfering antenna gain probabilities sum to `1`. -/
@[simp, grind =]
theorem interferenceLaplaceIntegrand_zero_threshold (lam : ℝ) (n k : ℕ)
    (gMainBS gSideBS gMainMT gSideMT r alphaS alphaI w G0 : ℝ) :
    interferenceLaplaceIntegrand lam n k
      gMainBS gSideBS gMainMT gSideMT 0 r alphaS alphaI w G0 = 0 := by
  rw [interferenceLaplaceIntegrand_def]
  simp only [ zero_mul, zero_div, add_zero, div_one]
  have hsum := sum_interfGainProb n k
  have h0 : 1 - interfGainProbMM n k - interfGainProbMS n k - interfGainProbSM n k -
      interfGainProbSS n k = 0 := by linarith
  rw [h0, mul_zero, zero_mul]

/-- Algebraic identity rewriting `1` minus the four Laplace-weighted interfering gain probabilities
as a manifestly positive convex combination of `A / (1 + A)` terms. -/
theorem one_sub_interfGainProb_div_eq (n k : ℕ) {Amm Ams Asm Ass : ℝ}
    (hmm : 1 + Amm ≠ 0) (hms : 1 + Ams ≠ 0) (hsm : 1 + Asm ≠ 0) (hss : 1 + Ass ≠ 0) :
    1 - interfGainProbMM n k / (1 + Amm) - interfGainProbMS n k / (1 + Ams) -
        interfGainProbSM n k / (1 + Asm) - interfGainProbSS n k / (1 + Ass) =
      interfGainProbMM n k * (Amm / (1 + Amm)) +
        interfGainProbMS n k * (Ams / (1 + Ams)) +
        interfGainProbSM n k * (Asm / (1 + Asm)) +
        interfGainProbSS n k * (Ass / (1 + Ass)) := by
  have h1 : 1 = interfGainProbMM n k + interfGainProbMS n k + interfGainProbSM n k +
      interfGainProbSS n k := (sum_interfGainProb n k).symm
  have hterm : ∀ (p A : ℝ), 1 + A ≠ 0 → p - p / (1 + A) = p * (A / (1 + A)) := by
    intro p A hA
    field_simp [hA]
    ring
  calc
    1 - interfGainProbMM n k / (1 + Amm) - interfGainProbMS n k / (1 + Ams) -
        interfGainProbSM n k / (1 + Asm) - interfGainProbSS n k / (1 + Ass)
      = (interfGainProbMM n k - interfGainProbMM n k / (1 + Amm)) +
          (interfGainProbMS n k - interfGainProbMS n k / (1 + Ams)) +
          (interfGainProbSM n k - interfGainProbSM n k / (1 + Asm)) +
          (interfGainProbSS n k - interfGainProbSS n k / (1 + Ass)) := by
         grind
    _ = interfGainProbMM n k * (Amm / (1 + Amm)) +
          interfGainProbMS n k * (Ams / (1 + Ams)) +
          interfGainProbSM n k * (Asm / (1 + Asm)) +
          interfGainProbSS n k * (Ass / (1 + Ass)) := by
        rw [hterm _ _ hmm, hterm _ _ hms, hterm _ _ hsm, hterm _ _ hss]

/-- Positive-sum reformulation of `interferenceLaplaceIntegrand` for nonnegative physical
parameters. -/
theorem interferenceLaplaceIntegrand_eq_pos_sum (lam : ℝ) (n k : ℕ)
    {gMainBS gSideBS gMainMT gSideMT beta r alphaS alphaI w G0 : ℝ}
    (hgMainBS : 0 ≤ gMainBS) (hgSideBS : 0 ≤ gSideBS)
    (hgMainMT : 0 ≤ gMainMT) (hgSideMT : 0 ≤ gSideMT)
    (hbeta : 0 ≤ beta) (hr : 0 ≤ r) (hw : 0 ≤ w) (hG0 : 0 ≤ G0) :
    interferenceLaplaceIntegrand lam n k
        gMainBS gSideBS gMainMT gSideMT beta r alphaS alphaI w G0 =
      2 * Real.pi * lam *
        (interfGainProbMM n k *
            ((beta * r ^ alphaS * gMainBS * gMainMT / (G0 * w ^ alphaI)) /
              (1 + beta * r ^ alphaS * gMainBS * gMainMT / (G0 * w ^ alphaI))) +
          interfGainProbMS n k *
            ((beta * r ^ alphaS * gMainBS * gSideMT / (G0 * w ^ alphaI)) /
              (1 + beta * r ^ alphaS * gMainBS * gSideMT / (G0 * w ^ alphaI))) +
          interfGainProbSM n k *
            ((beta * r ^ alphaS * gSideBS * gMainMT / (G0 * w ^ alphaI)) /
              (1 + beta * r ^ alphaS * gSideBS * gMainMT / (G0 * w ^ alphaI))) +
          interfGainProbSS n k *
            ((beta * r ^ alphaS * gSideBS * gSideMT / (G0 * w ^ alphaI)) /
              (1 + beta * r ^ alphaS * gSideBS * gSideMT / (G0 * w ^ alphaI)))) * w := by
  have hrpow : 0 ≤ r ^ alphaS := Real.rpow_nonneg hr alphaS
  have hwpow : 0 ≤ w ^ alphaI := Real.rpow_nonneg hw alphaI
  have hmm : 1 + beta * r ^ alphaS * gMainBS * gMainMT / (G0 * w ^ alphaI) ≠ 0 := by positivity
  have hms : 1 + beta * r ^ alphaS * gMainBS * gSideMT / (G0 * w ^ alphaI) ≠ 0 := by positivity
  have hsm : 1 + beta * r ^ alphaS * gSideBS * gMainMT / (G0 * w ^ alphaI) ≠ 0 := by positivity
  have hss : 1 + beta * r ^ alphaS * gSideBS * gSideMT / (G0 * w ^ alphaI) ≠ 0 := by positivity
  rw [interferenceLaplaceIntegrand_def, one_sub_interfGainProb_div_eq n k hmm hms hsm hss]

/-- For nonnegative physical parameters, the interference Laplace integrand
$F(\alpha_{\mathrm{S}}, \alpha_{\mathrm{I}}, w, G_0)$ is nonnegative. -/
theorem interferenceLaplaceIntegrand_nonneg {lam : ℝ} (n k : ℕ)
    {gMainBS gSideBS gMainMT gSideMT beta r alphaS alphaI w G0 : ℝ}
    (hlam : 0 ≤ lam) (hgMainBS : 0 ≤ gMainBS) (hgSideBS : 0 ≤ gSideBS)
    (hgMainMT : 0 ≤ gMainMT) (hgSideMT : 0 ≤ gSideMT)
    (hbeta : 0 ≤ beta) (hr : 0 ≤ r) (hw : 0 ≤ w) (hG0 : 0 ≤ G0) :
    0 ≤ interferenceLaplaceIntegrand lam n k
      gMainBS gSideBS gMainMT gSideMT beta r alphaS alphaI w G0 := by
  rw [interferenceLaplaceIntegrand_eq_pos_sum lam n k hgMainBS hgSideBS hgMainMT hgSideMT
    hbeta hr hw hG0]
  have hrpow : 0 ≤ r ^ alphaS := Real.rpow_nonneg hr alphaS
  have hwpow : 0 ≤ w ^ alphaI := Real.rpow_nonneg hw alphaI
  have hpMM := (interfGainProbMM_pos n k).le
  have hpMS := interfGainProbMS_nonneg n k
  have hpSM := interfGainProbSM_nonneg n k
  have hpSS := interfGainProbSS_nonneg n k
  positivity

/-- Thermal noise attenuation factor $\exp(-\beta r^\alpha \sigma^2 / (P K G_0))$ arising from
conditioning on the serving BS distance $r$ and serving antenna gain $G_0$ under unit-mean
exponential Rayleigh fading (Appendix A, Equation (26)). -/
def noiseAttenuation (beta r alpha P K G0 sigmaSq : ℝ) : ℝ :=
  Real.exp (-(beta * r ^ alpha * sigmaSq / (P * K * G0)))

/-- Defining equation for `noiseAttenuation`. -/
theorem noiseAttenuation_def (beta r alpha P K G0 sigmaSq : ℝ) :
    noiseAttenuation beta r alpha P K G0 sigmaSq =
      Real.exp (-(beta * r ^ alpha * sigmaSq / (P * K * G0))) :=
  (rfl)

/-- At zero SINR threshold `beta = 0`, the noise attenuation factor equals `1`. -/
@[simp, grind =]
theorem noiseAttenuation_zero_threshold (r alpha P K G0 sigmaSq : ℝ) :
    noiseAttenuation 0 r alpha P K G0 sigmaSq = 1 := by
  simp [noiseAttenuation_def]

/-- In the noiseless limit `sigmaSq = 0`, the noise attenuation factor equals `1`. -/
@[simp, grind =]
theorem noiseAttenuation_zero_noise (beta r alpha P K G0 : ℝ) :
    noiseAttenuation beta r alpha P K G0 0 = 1 := by
  simp [noiseAttenuation_def]

/-- The noise attenuation factor is strictly positive for all real parameters. -/
theorem noiseAttenuation_pos (beta r alpha P K G0 sigmaSq : ℝ) :
    0 < noiseAttenuation beta r alpha P K G0 sigmaSq :=
  Real.exp_pos _

/-- For nonnegative physical parameters, the noise attenuation factor is at most `1`. -/
theorem noiseAttenuation_le_one {beta r alpha P K G0 sigmaSq : ℝ}
    (hbeta : 0 ≤ beta) (hr : 0 ≤ r) (hP : 0 ≤ P) (hK : 0 ≤ K) (hG0 : 0 ≤ G0)
    (hsigma : 0 ≤ sigmaSq) :
    noiseAttenuation beta r alpha P K G0 sigmaSq ≤ 1 := by
  rw [noiseAttenuation_def, Real.exp_le_one_iff]
  have hrpow : 0 ≤ r ^ alpha := Real.rpow_nonneg hr alpha
  have : 0 ≤ beta * r ^ alpha * sigmaSq / (P * K * G0) := by positivity
  linarith

/-- Equivalence between the downlink SINR event $\mathsf{SINR}_{n,k} > \beta$ at serving distance
`r` with path-loss exponent `alpha` and the serving fading threshold event
$h_{X_0} > \beta r^\alpha (\sigma^2 + I) / (P K G_0)$ (Appendix A, lines 742–744). -/
theorem downlinkSINR_gt_iff_fading_gt {P K G0 hX0 r alpha sigmaSq I beta : ℝ}
    (hP : 0 < P) (hK : 0 < K) (hG0 : 0 < G0) (hr : 0 < r) (hdenom : 0 < sigmaSq + I) :
    beta < downlinkSINR P G0 hX0 (K * r ^ (-alpha)) sigmaSq I ↔
      beta * r ^ alpha * (sigmaSq + I) / (P * K * G0) < hX0 := by
  rw [downlinkSINR_def, lt_div_iff₀ hdenom]
  have hPKG : 0 < P * K * G0 := by positivity
  rw [div_lt_iff₀ hPKG]
  have hr_pos : 0 < r ^ alpha := Real.rpow_pos_of_pos hr alpha
  have hr_neg : r ^ (-alpha) = (r ^ alpha)⁻¹ := Real.rpow_neg hr.le alpha
  rw [hr_neg]
  constructor <;> intro h
  · have hmul := mul_lt_mul_of_pos_right h hr_pos
    have hcancel : P * G0 * hX0 * (K * (r ^ alpha)⁻¹) * r ^ alpha = hX0 * (P * K * G0) := by
      have hr_ne : r ^ alpha ≠ 0 := hr_pos.ne'
      field_simp [hr_ne]
    linarith
  · have hmul := mul_lt_mul_of_pos_right h (inv_pos.mpr hr_pos)
    have hcancel1 : beta * r ^ alpha * (sigmaSq + I) * (r ^ alpha)⁻¹ = beta * (sigmaSq + I) := by
      have hr_ne : r ^ alpha ≠ 0 := hr_pos.ne'
      field_simp [hr_ne]
    have hcancel2 : hX0 * (P * K * G0) * (r ^ alpha)⁻¹ = P * G0 * hX0 * (K * (r ^ alpha)⁻¹) := by
      ring
    linarith

/-- **Appendix A Step 1 (Conditional Rayleigh Fading Tail Factorization).** Integrating the
unit-mean exponential serving-link fading density $e^{-h}$ above the SINR threshold
$\beta r^\alpha (\sigma^2 + I) / (P K G_0)$ factors into the thermal noise attenuation
`noiseAttenuation beta r alpha P K G0 sigmaSq` times the interference exponential
$\exp(-\beta r^\alpha I / (P K G_0))$ (Appendix A, Equations (25)–(26), lines 742–746). -/
theorem integral_exp_neg_Ioi_sinr_threshold (beta r alpha P K G0 sigmaSq I : ℝ) :
    (∫ h in Ioi (beta * r ^ alpha * (sigmaSq + I) / (P * K * G0)), Real.exp (-h)) =
      noiseAttenuation beta r alpha P K G0 sigmaSq *
        Real.exp (-(beta * r ^ alpha * I / (P * K * G0))) := by
  rw [integral_exp_neg_Ioi_fading, noiseAttenuation_def, ← Real.exp_add]
  congr 1
  ring

/-- Single-interferer Laplace factor at radial distance `w` with path-loss value `pathLossW`,
defined as the expectation over the four-state interfering antenna gain
$G_X \in \{G_{\mathrm{m}, n} G_{\mathrm{m}, k}, G_{\mathrm{m}, n} G_{\mathrm{s}, k},
G_{\mathrm{s}, n} G_{\mathrm{m}, k}, G_{\mathrm{s}, n} G_{\mathrm{s}, k}\}$ and the unit-mean
exponential interfering channel fading $h_X \sim \mathrm{Exp}(1)$
(Appendix A, Equation (27), steps (a)–(c), lines 752–755). -/
def interfererLaplaceFactor (n k : ℕ)
    (gMainBS gSideBS gMainMT gSideMT beta r alphaS K G0 pathLossW : ℝ) : ℝ :=
  interfGainProbMM n k *
    (∫ h in Ioi (0 : ℝ),
      Real.exp (-(beta * r ^ alphaS * pathLossW * gMainBS * gMainMT / (K * G0)) * h) *
        Real.exp (-h)) +
  interfGainProbMS n k *
    (∫ h in Ioi (0 : ℝ),
      Real.exp (-(beta * r ^ alphaS * pathLossW * gMainBS * gSideMT / (K * G0)) * h) *
        Real.exp (-h)) +
  interfGainProbSM n k *
    (∫ h in Ioi (0 : ℝ),
      Real.exp (-(beta * r ^ alphaS * pathLossW * gSideBS * gMainMT / (K * G0)) * h) *
        Real.exp (-h)) +
  interfGainProbSS n k *
    (∫ h in Ioi (0 : ℝ),
      Real.exp (-(beta * r ^ alphaS * pathLossW * gSideBS * gSideMT / (K * G0)) * h) *
        Real.exp (-h))

/-- Defining equation for `interfererLaplaceFactor`. -/
theorem interfererLaplaceFactor_def (n k : ℕ)
    (gMainBS gSideBS gMainMT gSideMT beta r alphaS K G0 pathLossW : ℝ) :
    interfererLaplaceFactor n k gMainBS gSideBS gMainMT gSideMT beta r alphaS K G0 pathLossW =
      interfGainProbMM n k *
        (∫ h in Ioi (0 : ℝ),
          Real.exp (-(beta * r ^ alphaS * pathLossW * gMainBS * gMainMT / (K * G0)) * h) *
            Real.exp (-h)) +
      interfGainProbMS n k *
        (∫ h in Ioi (0 : ℝ),
          Real.exp (-(beta * r ^ alphaS * pathLossW * gMainBS * gSideMT / (K * G0)) * h) *
            Real.exp (-h)) +
      interfGainProbSM n k *
        (∫ h in Ioi (0 : ℝ),
          Real.exp (-(beta * r ^ alphaS * pathLossW * gSideBS * gMainMT / (K * G0)) * h) *
            Real.exp (-h)) +
      interfGainProbSS n k *
        (∫ h in Ioi (0 : ℝ),
          Real.exp (-(beta * r ^ alphaS * pathLossW * gSideBS * gSideMT / (K * G0)) * h) *
            Real.exp (-h)) :=
  (rfl)

/-- **Appendix A Step 2 (Four-State Interferer Fading Laplace Transform).** Evaluating the four
exponential fading integrals in `interfererLaplaceFactor` yields the rational four-term sum of
Appendix A, Equation (27), lines 754–755. -/
theorem interfererLaplaceFactor_eq (n k : ℕ)
    {gMainBS gSideBS gMainMT gSideMT beta r alphaS K G0 pathLossW : ℝ}
    (hgMainBS : 0 ≤ gMainBS) (hgSideBS : 0 ≤ gSideBS)
    (hgMainMT : 0 ≤ gMainMT) (hgSideMT : 0 ≤ gSideMT)
    (hbeta : 0 ≤ beta) (hr : 0 ≤ r) (hK : 0 ≤ K) (hG0 : 0 ≤ G0) (hl : 0 ≤ pathLossW) :
    interfererLaplaceFactor n k gMainBS gSideBS gMainMT gSideMT beta r alphaS K G0 pathLossW =
      interfGainProbMM n k /
          (1 + beta * r ^ alphaS * pathLossW * gMainBS * gMainMT / (K * G0)) +
        interfGainProbMS n k /
          (1 + beta * r ^ alphaS * pathLossW * gMainBS * gSideMT / (K * G0)) +
        interfGainProbSM n k /
          (1 + beta * r ^ alphaS * pathLossW * gSideBS * gMainMT / (K * G0)) +
        interfGainProbSS n k /
          (1 + beta * r ^ alphaS * pathLossW * gSideBS * gSideMT / (K * G0)) := by
  have hrpow : 0 ≤ r ^ alphaS := Real.rpow_nonneg hr alphaS
  have hsMM : 0 ≤ beta * r ^ alphaS * pathLossW * gMainBS * gMainMT / (K * G0) := by positivity
  have hsMS : 0 ≤ beta * r ^ alphaS * pathLossW * gMainBS * gSideMT / (K * G0) := by positivity
  have hsSM : 0 ≤ beta * r ^ alphaS * pathLossW * gSideBS * gMainMT / (K * G0) := by positivity
  have hsSS : 0 ≤ beta * r ^ alphaS * pathLossW * gSideBS * gSideMT / (K * G0) := by positivity
  rw [interfererLaplaceFactor_def,
    integral_fading_laplace hsMM, integral_fading_laplace hsMS,
    integral_fading_laplace hsSM, integral_fading_laplace hsSS]
  ring

/-- Piecewise radial PGFL integrand in Appendix A, Equation (28) (lines 761–762), written directly
in terms of the two-slope LOS-ball path-loss function `pathLoss K Rc alphaL alphaN w`. -/
def piecewiseInterferenceIntegrand (lam K Rc alphaL alphaN : ℝ) (n k : ℕ)
    (gMainBS gSideBS gMainMT gSideMT beta r alphaS w G0 : ℝ) : ℝ :=
  2 * Real.pi * lam *
    (1 - interfGainProbMM n k /
          (1 + beta * r ^ alphaS * pathLoss K Rc alphaL alphaN w * gMainBS * gMainMT / (K * G0))
       - interfGainProbMS n k /
          (1 + beta * r ^ alphaS * pathLoss K Rc alphaL alphaN w * gMainBS * gSideMT / (K * G0))
       - interfGainProbSM n k /
          (1 + beta * r ^ alphaS * pathLoss K Rc alphaL alphaN w * gSideBS * gMainMT / (K * G0))
       - interfGainProbSS n k /
          (1 + beta * r ^ alphaS * pathLoss K Rc alphaL alphaN w * gSideBS * gSideMT /
            (K * G0))) * w

/-- Defining equation for `piecewiseInterferenceIntegrand`. -/
theorem piecewiseInterferenceIntegrand_def (lam K Rc alphaL alphaN : ℝ) (n k : ℕ)
    (gMainBS gSideBS gMainMT gSideMT beta r alphaS w G0 : ℝ) :
    piecewiseInterferenceIntegrand lam K Rc alphaL alphaN n k
        gMainBS gSideBS gMainMT gSideMT beta r alphaS w G0 =
      2 * Real.pi * lam *
        (1 - interfGainProbMM n k /
              (1 + beta * r ^ alphaS * pathLoss K Rc alphaL alphaN w * gMainBS * gMainMT /
                (K * G0))
           - interfGainProbMS n k /
              (1 + beta * r ^ alphaS * pathLoss K Rc alphaL alphaN w * gMainBS * gSideMT /
                (K * G0))
           - interfGainProbSM n k /
              (1 + beta * r ^ alphaS * pathLoss K Rc alphaL alphaN w * gSideBS * gMainMT /
                (K * G0))
           - interfGainProbSS n k /
              (1 + beta * r ^ alphaS * pathLoss K Rc alphaL alphaN w * gSideBS * gSideMT /
                (K * G0))) * w :=
  (rfl)

/-- Bridge from the polar PGFL density `2 * π * λ * (1 - interfererLaplaceFactor ...) * w` to
`piecewiseInterferenceIntegrand` (Appendix A, step from Equation (27) to Equation (28)). -/
theorem two_pi_mul_one_sub_interfererLaplaceFactor_eq (lam K Rc alphaL alphaN : ℝ) (n k : ℕ)
    {gMainBS gSideBS gMainMT gSideMT beta r alphaS w G0 : ℝ}
    (hgMainBS : 0 ≤ gMainBS) (hgSideBS : 0 ≤ gSideBS)
    (hgMainMT : 0 ≤ gMainMT) (hgSideMT : 0 ≤ gSideMT)
    (hbeta : 0 ≤ beta) (hr : 0 ≤ r) (hK : 0 < K) (hw : 0 < w) (hG0 : 0 ≤ G0) :
    2 * Real.pi * lam *
        (1 - interfererLaplaceFactor n k gMainBS gSideBS gMainMT gSideMT beta r alphaS K G0
          (pathLoss K Rc alphaL alphaN w)) * w =
      piecewiseInterferenceIntegrand lam K Rc alphaL alphaN n k
        gMainBS gSideBS gMainMT gSideMT beta r alphaS w G0 := by
  have hl : 0 ≤ pathLoss K Rc alphaL alphaN w := (pathLoss_pos Rc alphaL alphaN hK hw).le
  rw [interfererLaplaceFactor_eq n k hgMainBS hgSideBS hgMainMT hgSideMT hbeta hr hK.le hG0 hl,
    piecewiseInterferenceIntegrand_def]
  ring

/-- Inside the LOS ball (`0 ≤ w` and `w < Rc`) with `K ≠ 0`, `piecewiseInterferenceIntegrand`
reduces to `interferenceLaplaceIntegrand` with interfering path-loss exponent `alphaL`. -/
theorem piecewiseInterferenceIntegrand_eq_of_lt (lam : ℝ) {K Rc : ℝ} (alphaL alphaN : ℝ) (n k : ℕ)
    (gMainBS gSideBS gMainMT gSideMT beta r alphaS : ℝ) {w : ℝ} (G0 : ℝ)
    (hK : K ≠ 0) (hw0 : 0 ≤ w) (hw : w < Rc) :
    piecewiseInterferenceIntegrand lam K Rc alphaL alphaN n k
        gMainBS gSideBS gMainMT gSideMT beta r alphaS w G0 =
      interferenceLaplaceIntegrand lam n k
        gMainBS gSideBS gMainMT gSideMT beta r alphaS alphaL w G0 := by
  rw [piecewiseInterferenceIntegrand_def, interferenceLaplaceIntegrand_def,
    pathLoss_of_lt K Rc alphaL alphaN hw, Real.rpow_neg hw0]
  have hcancel : ∀ gBS gMT : ℝ,
      beta * r ^ alphaS * (K * (w ^ alphaL)⁻¹) * gBS * gMT / (K * G0) =
        beta * r ^ alphaS * gBS * gMT / (G0 * w ^ alphaL) := by
    intro gBS gMT
    calc
      beta * r ^ alphaS * (K * (w ^ alphaL)⁻¹) * gBS * gMT / (K * G0)
        = (K * (beta * r ^ alphaS * gBS * gMT * (w ^ alphaL)⁻¹)) / (K * G0) := by ring
      _ = (beta * r ^ alphaS * gBS * gMT * (w ^ alphaL)⁻¹) / G0 :=
        mul_div_mul_left _ G0 hK
      _ = beta * r ^ alphaS * gBS * gMT / (G0 * w ^ alphaL) := by
        rw [← div_eq_mul_inv, div_div, mul_comm (w ^ alphaL) G0]
  rw [hcancel gMainBS gMainMT, hcancel gMainBS gSideMT, hcancel gSideBS gMainMT,
    hcancel gSideBS gSideMT]

/-- Outside the LOS ball (`0 ≤ w` and `Rc ≤ w`) with `K ≠ 0`, `piecewiseInterferenceIntegrand`
reduces to `interferenceLaplaceIntegrand` with interfering path-loss exponent `alphaN`. -/
theorem piecewiseInterferenceIntegrand_eq_of_le (lam : ℝ) {K Rc : ℝ} (alphaL alphaN : ℝ) (n k : ℕ)
    (gMainBS gSideBS gMainMT gSideMT beta r alphaS : ℝ) {w : ℝ} (G0 : ℝ)
    (hK : K ≠ 0) (hw0 : 0 ≤ w) (hw : Rc ≤ w) :
    piecewiseInterferenceIntegrand lam K Rc alphaL alphaN n k
        gMainBS gSideBS gMainMT gSideMT beta r alphaS w G0 =
      interferenceLaplaceIntegrand lam n k
        gMainBS gSideBS gMainMT gSideMT beta r alphaS alphaN w G0 := by
  rw [piecewiseInterferenceIntegrand_def, interferenceLaplaceIntegrand_def,
    pathLoss_of_le K Rc alphaL alphaN hw, Real.rpow_neg hw0]
  have hcancel : ∀ gBS gMT : ℝ,
      beta * r ^ alphaS * (K * (w ^ alphaN)⁻¹) * gBS * gMT / (K * G0) =
        beta * r ^ alphaS * gBS * gMT / (G0 * w ^ alphaN) := by
    intro gBS gMT
    calc
      beta * r ^ alphaS * (K * (w ^ alphaN)⁻¹) * gBS * gMT / (K * G0)
        = (K * (beta * r ^ alphaS * gBS * gMT * (w ^ alphaN)⁻¹)) / (K * G0) := by ring
      _ = (beta * r ^ alphaS * gBS * gMT * (w ^ alphaN)⁻¹) / G0 :=
        mul_div_mul_left _ G0 hK
      _ = beta * r ^ alphaS * gBS * gMT / (G0 * w ^ alphaN) := by
        rw [← div_eq_mul_inv, div_div, mul_comm (w ^ alphaN) G0]
  rw [hcancel gMainBS gMainMT, hcancel gMainBS gSideMT, hcancel gSideBS gMainMT,
    hcancel gSideBS gSideMT]

/-- **Appendix A Step 3a (Radial Integral Splitting at $R_{\mathrm{c}}$ for
$r \le R_{\mathrm{c}}$).**
When the serving BS lies within the LOS ball (`0 ≤ r` and `r ≤ Rc`), the radial interference
integral over $(r, \infty)$ splits at $R_{\mathrm{c}}$ into the LOS-interferer integral on
$(r, R_{\mathrm{c}}]$ plus the NLOS-interferer integral on $(R_{\mathrm{c}}, \infty)$
(Appendix A, Equation (28), lines 761–764). -/
theorem integral_piecewiseInterferenceIntegrand_Ioi_of_le (lam : ℝ) {K Rc : ℝ}
    (alphaL alphaN : ℝ) (n k : ℕ) (gMainBS gSideBS gMainMT gSideMT beta : ℝ) {r : ℝ}
    (alphaS G0 : ℝ) (hK : K ≠ 0) (hr0 : 0 ≤ r) (hr : r ≤ Rc)
    (hint : IntegrableOn
      (fun w ↦ piecewiseInterferenceIntegrand lam K Rc alphaL alphaN n k
        gMainBS gSideBS gMainMT gSideMT beta r alphaS w G0) (Ioi r)) :
    (∫ w in Ioi r,
        piecewiseInterferenceIntegrand lam K Rc alphaL alphaN n k
          gMainBS gSideBS gMainMT gSideMT beta r alphaS w G0) =
      (∫ w in Ioc r Rc,
        interferenceLaplaceIntegrand lam n k
          gMainBS gSideBS gMainMT gSideMT beta r alphaS alphaL w G0) +
      (∫ w in Ioi Rc,
        interferenceLaplaceIntegrand lam n k
          gMainBS gSideBS gMainMT gSideMT beta r alphaS alphaN w G0) := by
  have hunion : Ioi r = Ioc r Rc ∪ Ioi Rc := (Ioc_union_Ioi_eq_Ioi hr).symm
  have hdisj : Disjoint (Ioc r Rc) (Ioi Rc) := Ioc_disjoint_Ioi le_rfl
  rw [hunion, setIntegral_union hdisj measurableSet_Ioi
    (hint.mono_set (by rw [hunion]; exact subset_union_left))
    (hint.mono_set (by rw [hunion]; exact subset_union_right))]
  congr 1
  · rw [integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun w hw ↦ ?_
    exact piecewiseInterferenceIntegrand_eq_of_lt lam alphaL alphaN n k
      gMainBS gSideBS gMainMT gSideMT beta r alphaS G0 hK (hr0.trans hw.1.le) hw.2
  · refine setIntegral_congr_fun measurableSet_Ioi fun w hw ↦ ?_
    have hwRc : Rc ≤ w := (mem_Ioi.mp hw).le
    exact piecewiseInterferenceIntegrand_eq_of_le lam alphaL alphaN n k
      gMainBS gSideBS gMainMT gSideMT beta r alphaS G0 hK ((hr0.trans hr).trans hwRc) hwRc

/-- **Appendix A Step 3b (Radial Integral Reduction for $R_{\mathrm{c}} \le r$).** When the serving
BS lies outside the LOS ball (`0 ≤ r` and `Rc ≤ r`), every interfering BS at distance $w > r$ also
lies outside the LOS ball, so the radial interference integral over $(r, \infty)$ uses the NLOS
path-loss exponent `alphaN` throughout (Appendix A, lines 773–774). -/
theorem integral_piecewiseInterferenceIntegrand_Ioi_of_ge (lam : ℝ) {K Rc : ℝ}
    (alphaL alphaN : ℝ) (n k : ℕ) (gMainBS gSideBS gMainMT gSideMT beta : ℝ) {r : ℝ}
    (alphaS G0 : ℝ) (hK : K ≠ 0) (hr0 : 0 ≤ r) (hr : Rc ≤ r) :
    (∫ w in Ioi r,
        piecewiseInterferenceIntegrand lam K Rc alphaL alphaN n k
          gMainBS gSideBS gMainMT gSideMT beta r alphaS w G0) =
      ∫ w in Ioi r,
        interferenceLaplaceIntegrand lam n k
          gMainBS gSideBS gMainMT gSideMT beta r alphaS alphaN w G0 := by
  refine setIntegral_congr_fun measurableSet_Ioi fun w hw ↦ ?_
  have hwr : r ≤ w := (mem_Ioi.mp hw).le
  exact piecewiseInterferenceIntegrand_eq_of_le lam alphaL alphaN n k
    gMainBS gSideBS gMainMT gSideMT beta r alphaS G0 hK (hr0.trans hwr) (hr.trans hwr)

/-- Conditional success probability $q_{\mathrm{s}}(n, k, \beta, G_0)$ given a fixed serving-link
antenna gain `G0`, averaging over the nearest-BS distance $R$ across the LOS region
$(0, R_{\mathrm{c}}]$ and the NLOS region $(R_{\mathrm{c}}, \infty)$
(Section III, Equation (11)). -/
def condSuccessProb (lam Rc alphaL alphaN P K sigmaSq : ℝ) (n k : ℕ)
    (gMainBS gSideBS gMainMT gSideMT beta G0 : ℝ) : ℝ :=
  (∫ r in Ioc 0 Rc,
    nearestBSDistPdf lam r *
      Real.exp (-(beta * r ^ alphaL * sigmaSq / (P * K * G0))) *
      Real.exp (-(∫ w in Ioc r Rc,
          interferenceLaplaceIntegrand lam n k
            gMainBS gSideBS gMainMT gSideMT beta r alphaL alphaL w G0) -
        (∫ w in Ioi Rc,
          interferenceLaplaceIntegrand lam n k
            gMainBS gSideBS gMainMT gSideMT beta r alphaL alphaN w G0))) +
  (∫ r in Ioi Rc,
    Real.exp (-(beta * r ^ alphaN * sigmaSq / (P * K * G0)) -
      (∫ w in Ioi r,
        interferenceLaplaceIntegrand lam n k
          gMainBS gSideBS gMainMT gSideMT beta r alphaN alphaN w G0)) *
      nearestBSDistPdf lam r)

/-- Defining equation for `condSuccessProb`. -/
theorem condSuccessProb_def (lam Rc alphaL alphaN P K sigmaSq : ℝ) (n k : ℕ)
    (gMainBS gSideBS gMainMT gSideMT beta G0 : ℝ) :
    condSuccessProb lam Rc alphaL alphaN P K sigmaSq n k
        gMainBS gSideBS gMainMT gSideMT beta G0 =
      (∫ r in Ioc 0 Rc,
        nearestBSDistPdf lam r *
          Real.exp (-(beta * r ^ alphaL * sigmaSq / (P * K * G0))) *
          Real.exp (-(∫ w in Ioc r Rc,
              interferenceLaplaceIntegrand lam n k
                gMainBS gSideBS gMainMT gSideMT beta r alphaL alphaL w G0) -
            (∫ w in Ioi Rc,
              interferenceLaplaceIntegrand lam n k
                gMainBS gSideBS gMainMT gSideMT beta r alphaL alphaN w G0))) +
      (∫ r in Ioi Rc,
        Real.exp (-(beta * r ^ alphaN * sigmaSq / (P * K * G0)) -
          (∫ w in Ioi r,
            interferenceLaplaceIntegrand lam n k
              gMainBS gSideBS gMainMT gSideMT beta r alphaN alphaN w G0)) *
          nearestBSDistPdf lam r) :=
  (rfl)

/-- Total downlink SINR success probability $p_{\mathrm{s}}(n, k, \beta)$ obtained by averaging
`condSuccessProb` over the four-state serving-link antenna gain distribution
(Section III, Equation (10)). -/
def successProb (lam v tau Rc alphaL alphaN P K sigmaSq : ℝ) (n k : ℕ)
    (gMainBS gSideBS gMainMT gSideMT beta : ℝ) : ℝ :=
  servingGainProbMM lam v tau n k *
    condSuccessProb lam Rc alphaL alphaN P K sigmaSq n k
      gMainBS gSideBS gMainMT gSideMT beta (gMainBS * gMainMT) +
  servingGainProbMS lam v tau n k *
    condSuccessProb lam Rc alphaL alphaN P K sigmaSq n k
      gMainBS gSideBS gMainMT gSideMT beta (gMainBS * gSideMT) +
  servingGainProbSM lam v tau n k *
    condSuccessProb lam Rc alphaL alphaN P K sigmaSq n k
      gMainBS gSideBS gMainMT gSideMT beta (gSideBS * gMainMT) +
  servingGainProbSS lam v tau n k *
    condSuccessProb lam Rc alphaL alphaN P K sigmaSq n k
      gMainBS gSideBS gMainMT gSideMT beta (gSideBS * gSideMT)

/-- Defining equation for `successProb`. -/
theorem successProb_def (lam v tau Rc alphaL alphaN P K sigmaSq : ℝ) (n k : ℕ)
    (gMainBS gSideBS gMainMT gSideMT beta : ℝ) :
    successProb lam v tau Rc alphaL alphaN P K sigmaSq n k
        gMainBS gSideBS gMainMT gSideMT beta =
      servingGainProbMM lam v tau n k *
        condSuccessProb lam Rc alphaL alphaN P K sigmaSq n k
          gMainBS gSideBS gMainMT gSideMT beta (gMainBS * gMainMT) +
      servingGainProbMS lam v tau n k *
        condSuccessProb lam Rc alphaL alphaN P K sigmaSq n k
          gMainBS gSideBS gMainMT gSideMT beta (gMainBS * gSideMT) +
      servingGainProbSM lam v tau n k *
        condSuccessProb lam Rc alphaL alphaN P K sigmaSq n k
          gMainBS gSideBS gMainMT gSideMT beta (gSideBS * gMainMT) +
      servingGainProbSS lam v tau n k *
        condSuccessProb lam Rc alphaL alphaN P K sigmaSq n k
          gMainBS gSideBS gMainMT gSideMT beta (gSideBS * gSideMT) :=
  (rfl)

/-- For `0 ≤ lam` and `0 ≤ Rc`, the conditional success probability `condSuccessProb` is
nonnegative. -/
theorem condSuccessProb_nonneg {lam Rc : ℝ} (alphaL alphaN P K sigmaSq : ℝ) (n k : ℕ)
    (gMainBS gSideBS gMainMT gSideMT beta G0 : ℝ) (hlam : 0 ≤ lam) (hRc : 0 ≤ Rc) :
    0 ≤ condSuccessProb lam Rc alphaL alphaN P K sigmaSq n k
      gMainBS gSideBS gMainMT gSideMT beta G0 := by
  rw [condSuccessProb_def]
  refine add_nonneg (setIntegral_nonneg measurableSet_Ioc fun r hr ↦ ?_)
    (setIntegral_nonneg measurableSet_Ioi fun r hr ↦ ?_)
  · have hpdf : 0 ≤ nearestBSDistPdf lam r := nearestBSDistPdf_nonneg hlam hr.1.le
    positivity
  · have hpdf : 0 ≤ nearestBSDistPdf lam r :=
      nearestBSDistPdf_nonneg hlam (hRc.trans (mem_Ioi.mp hr).le)
    positivity

/-- For `0 ≤ lam`, `0 ≤ v`, `0 ≤ tau`, and `0 ≤ Rc`, the total success probability `successProb`
is nonnegative. -/
theorem successProb_nonneg {lam v tau Rc : ℝ} (alphaL alphaN P K sigmaSq : ℝ) (n k : ℕ)
    (gMainBS gSideBS gMainMT gSideMT beta : ℝ)
    (hlam : 0 ≤ lam) (hv : 0 ≤ v) (htau : 0 ≤ tau) (hRc : 0 ≤ Rc) :
    0 ≤ successProb lam v tau Rc alphaL alphaN P K sigmaSq n k
      gMainBS gSideBS gMainMT gSideMT beta := by
  rw [successProb_def]
  have hMM := (servingGainProbMM_pos lam v tau n k).le
  have hMS := servingGainProbMS_nonneg hlam hv htau n k
  have hSM := servingGainProbSM_nonneg hlam hv htau n k
  have hSS := servingGainProbSS_nonneg hlam hv htau n k
  have hqMM := condSuccessProb_nonneg alphaL alphaN P K sigmaSq n k
    gMainBS gSideBS gMainMT gSideMT beta (gMainBS * gMainMT) hlam hRc
  have hqMS := condSuccessProb_nonneg alphaL alphaN P K sigmaSq n k
    gMainBS gSideBS gMainMT gSideMT beta (gMainBS * gSideMT) hlam hRc
  have hqSM := condSuccessProb_nonneg alphaL alphaN P K sigmaSq n k
    gMainBS gSideBS gMainMT gSideMT beta (gSideBS * gMainMT) hlam hRc
  have hqSS := condSuccessProb_nonneg alphaL alphaN P K sigmaSq n k
    gMainBS gSideBS gMainMT gSideMT beta (gSideBS * gSideMT) hlam hRc
  positivity

/-- At threshold `beta = 0` with `0 < lam` and `0 ≤ Rc`, the conditional success probability
equals `1`. -/
@[simp, grind =]
theorem condSuccessProb_zero_threshold {lam Rc : ℝ} (alphaL alphaN P K sigmaSq : ℝ) (n k : ℕ)
    (gMainBS gSideBS gMainMT gSideMT G0 : ℝ) (hlam : 0 < lam) (hRc : 0 ≤ Rc) :
    condSuccessProb lam Rc alphaL alphaN P K sigmaSq n k
      gMainBS gSideBS gMainMT gSideMT 0 G0 = 1 := by
  rw [condSuccessProb_def]
  simp only [interferenceLaplaceIntegrand_zero_threshold, integral_zero, zero_mul, zero_div,
    neg_zero, sub_zero, Real.exp_zero, mul_one, one_mul]
  rw [integral_nearestBSDistPdf_Ioc lam hRc, integral_nearestBSDistPdf_Ioi hlam hRc,
    nearestBSDistCdf_eq_one_sub_survival]
  ring

/-- At threshold `beta = 0` with `0 < lam` and `0 ≤ Rc`, the total success probability equals `1`.
-/
@[simp, grind =]
theorem successProb_zero_threshold {lam Rc : ℝ} (v tau alphaL alphaN P K sigmaSq : ℝ) (n k : ℕ)
    (gMainBS gSideBS gMainMT gSideMT : ℝ) (hlam : 0 < lam) (hRc : 0 ≤ Rc) :
    successProb lam v tau Rc alphaL alphaN P K sigmaSq n k
      gMainBS gSideBS gMainMT gSideMT 0 = 1 := by
  rw [successProb_def]
  simp only [condSuccessProb_zero_threshold alphaL alphaN P K sigmaSq n k
    gMainBS gSideBS gMainMT gSideMT _ hlam hRc, mul_one]
  exact sum_servingGainProb lam v tau n k

/-! ### Section III: Sub-6 GHz Pure-NLOS Success Probability -/

/-- Repaired sub-6 GHz conditional success probability $q_{\mathrm{s}}(n, k, \beta, G_0)$ in the
pure-NLOS propagation regime (obtained by setting $R_{\mathrm{c}} = 0$ or replacing
$\alpha_{\mathrm{L}}$ with $\alpha_{\mathrm{N}}$ throughout Equation (11), as specified on line
335 of the source paper). -/
def sub6CondSuccessProb (lam alphaN P K sigmaSq : ℝ) (n k : ℕ)
    (gMainBS gSideBS gMainMT gSideMT beta G0 : ℝ) : ℝ :=
  ∫ r in Ioi (0 : ℝ),
    nearestBSDistPdf lam r *
      Real.exp (-(beta * r ^ alphaN * sigmaSq / (P * K * G0))) *
      Real.exp (-(∫ w in Ioi r,
        interferenceLaplaceIntegrand lam n k
          gMainBS gSideBS gMainMT gSideMT beta r alphaN alphaN w G0))

/-- Defining equation for `sub6CondSuccessProb`. -/
theorem sub6CondSuccessProb_def (lam alphaN P K sigmaSq : ℝ) (n k : ℕ)
    (gMainBS gSideBS gMainMT gSideMT beta G0 : ℝ) :
    sub6CondSuccessProb lam alphaN P K sigmaSq n k gMainBS gSideBS gMainMT gSideMT beta G0 =
      ∫ r in Ioi (0 : ℝ),
        nearestBSDistPdf lam r *
          Real.exp (-(beta * r ^ alphaN * sigmaSq / (P * K * G0))) *
          Real.exp (-(∫ w in Ioi r,
            interferenceLaplaceIntegrand lam n k
              gMainBS gSideBS gMainMT gSideMT beta r alphaN alphaN w G0)) :=
  (rfl)

/-- Sub-6 GHz total success probability $p_{\mathrm{s}}(n, k, \beta)$ averaging
`sub6CondSuccessProb` over the four-state serving antenna gain distribution. -/
def sub6SuccessProb (lam v tau alphaN P K sigmaSq : ℝ) (n k : ℕ)
    (gMainBS gSideBS gMainMT gSideMT beta : ℝ) : ℝ :=
  servingGainProbMM lam v tau n k *
    sub6CondSuccessProb lam alphaN P K sigmaSq n k
      gMainBS gSideBS gMainMT gSideMT beta (gMainBS * gMainMT) +
  servingGainProbMS lam v tau n k *
    sub6CondSuccessProb lam alphaN P K sigmaSq n k
      gMainBS gSideBS gMainMT gSideMT beta (gMainBS * gSideMT) +
  servingGainProbSM lam v tau n k *
    sub6CondSuccessProb lam alphaN P K sigmaSq n k
      gMainBS gSideBS gMainMT gSideMT beta (gSideBS * gMainMT) +
  servingGainProbSS lam v tau n k *
    sub6CondSuccessProb lam alphaN P K sigmaSq n k
      gMainBS gSideBS gMainMT gSideMT beta (gSideBS * gSideMT)

/-- Defining equation for `sub6SuccessProb`. -/
theorem sub6SuccessProb_def (lam v tau alphaN P K sigmaSq : ℝ) (n k : ℕ)
    (gMainBS gSideBS gMainMT gSideMT beta : ℝ) :
    sub6SuccessProb lam v tau alphaN P K sigmaSq n k gMainBS gSideBS gMainMT gSideMT beta =
      servingGainProbMM lam v tau n k *
        sub6CondSuccessProb lam alphaN P K sigmaSq n k
          gMainBS gSideBS gMainMT gSideMT beta (gMainBS * gMainMT) +
      servingGainProbMS lam v tau n k *
        sub6CondSuccessProb lam alphaN P K sigmaSq n k
          gMainBS gSideBS gMainMT gSideMT beta (gMainBS * gSideMT) +
      servingGainProbSM lam v tau n k *
        sub6CondSuccessProb lam alphaN P K sigmaSq n k
          gMainBS gSideBS gMainMT gSideMT beta (gSideBS * gMainMT) +
      servingGainProbSS lam v tau n k *
        sub6CondSuccessProb lam alphaN P K sigmaSq n k
          gMainBS gSideBS gMainMT gSideMT beta (gSideBS * gSideMT) :=
  (rfl)

/-- Setting the LOS ball cutoff radius to `Rc = 0` in `condSuccessProb` yields
`sub6CondSuccessProb` identically. -/
@[simp, grind =]
theorem condSuccessProb_zero_rc_eq_sub6CondSuccessProb (lam alphaL alphaN P K sigmaSq : ℝ)
    (n k : ℕ) (gMainBS gSideBS gMainMT gSideMT beta G0 : ℝ) :
    condSuccessProb lam 0 alphaL alphaN P K sigmaSq n k
        gMainBS gSideBS gMainMT gSideMT beta G0 =
      sub6CondSuccessProb lam alphaN P K sigmaSq n k
        gMainBS gSideBS gMainMT gSideMT beta G0 := by
  rw [condSuccessProb_def, sub6CondSuccessProb_def, Ioc_self, setIntegral_empty, zero_add]
  refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
  rw [sub_eq_add_neg, Real.exp_add]
  ring

/-- Setting the LOS ball cutoff radius to `Rc = 0` in `successProb` yields `sub6SuccessProb`
identically. -/
@[simp, grind =]
theorem successProb_zero_rc_eq_sub6SuccessProb (lam v tau alphaL alphaN P K sigmaSq : ℝ)
    (n k : ℕ) (gMainBS gSideBS gMainMT gSideMT beta : ℝ) :
    successProb lam v tau 0 alphaL alphaN P K sigmaSq n k
        gMainBS gSideBS gMainMT gSideMT beta =
      sub6SuccessProb lam v tau alphaN P K sigmaSq n k
        gMainBS gSideBS gMainMT gSideMT beta := by
  rw [successProb_def, sub6SuccessProb_def]
  simp only [condSuccessProb_zero_rc_eq_sub6CondSuccessProb]

/-- For `0 ≤ lam`, `sub6CondSuccessProb` is nonnegative. -/
theorem sub6CondSuccessProb_nonneg {lam : ℝ} (alphaN P K sigmaSq : ℝ) (n k : ℕ)
    (gMainBS gSideBS gMainMT gSideMT beta G0 : ℝ) (hlam : 0 ≤ lam) :
    0 ≤ sub6CondSuccessProb lam alphaN P K sigmaSq n k
      gMainBS gSideBS gMainMT gSideMT beta G0 := by
  rw [← condSuccessProb_zero_rc_eq_sub6CondSuccessProb lam alphaN]
  exact condSuccessProb_nonneg alphaN alphaN P K sigmaSq n k
    gMainBS gSideBS gMainMT gSideMT beta G0 hlam le_rfl

/-- For `0 ≤ lam`, `0 ≤ v`, and `0 ≤ tau`, `sub6SuccessProb` is nonnegative. -/
theorem sub6SuccessProb_nonneg {lam v tau : ℝ} (alphaN P K sigmaSq : ℝ) (n k : ℕ)
    (gMainBS gSideBS gMainMT gSideMT beta : ℝ)
    (hlam : 0 ≤ lam) (hv : 0 ≤ v) (htau : 0 ≤ tau) :
    0 ≤ sub6SuccessProb lam v tau alphaN P K sigmaSq n k
      gMainBS gSideBS gMainMT gSideMT beta := by
  rw [← successProb_zero_rc_eq_sub6SuccessProb lam v tau alphaN]
  exact successProb_nonneg alphaN alphaN P K sigmaSq n k
    gMainBS gSideBS gMainMT gSideMT beta hlam hv htau le_rfl

/-- At threshold `beta = 0` with `0 < lam`, `sub6CondSuccessProb` equals `1`. -/
@[simp, grind =]
theorem sub6CondSuccessProb_zero_threshold {lam : ℝ} (alphaN P K sigmaSq : ℝ) (n k : ℕ)
    (gMainBS gSideBS gMainMT gSideMT G0 : ℝ) (hlam : 0 < lam) :
    sub6CondSuccessProb lam alphaN P K sigmaSq n k
      gMainBS gSideBS gMainMT gSideMT 0 G0 = 1 := by
  rw [← condSuccessProb_zero_rc_eq_sub6CondSuccessProb lam alphaN]
  exact condSuccessProb_zero_threshold alphaN alphaN P K sigmaSq n k
    gMainBS gSideBS gMainMT gSideMT G0 hlam le_rfl

/-- At threshold `beta = 0` with `0 < lam`, `sub6SuccessProb` equals `1`. -/
@[simp, grind =]
theorem sub6SuccessProb_zero_threshold {lam : ℝ} (v tau alphaN P K sigmaSq : ℝ) (n k : ℕ)
    (gMainBS gSideBS gMainMT gSideMT : ℝ) (hlam : 0 < lam) :
    sub6SuccessProb lam v tau alphaN P K sigmaSq n k
      gMainBS gSideBS gMainMT gSideMT 0 = 1 := by
  rw [← successProb_zero_rc_eq_sub6SuccessProb lam v tau alphaN]
  exact successProb_zero_threshold v tau alphaN alphaN P K sigmaSq n k
    gMainBS gSideBS gMainMT gSideMT hlam le_rfl

/-- Literal radial integrand printed in Equation (12) (Section III, line 331), which retains the
LOS exponent `alphaL` in the thermal noise factor
$\exp(-\beta r^{\alpha_{\mathrm{L}}}\sigma^2 / (P K G_0))$ while using the NLOS exponent `alphaN`
in the interference factor. -/
def literalSub6NoiseIntegrand (lam alphaL alphaN P K sigmaSq : ℝ) (n k : ℕ)
    (gMainBS gSideBS gMainMT gSideMT beta G0 r : ℝ) : ℝ :=
  nearestBSDistPdf lam r *
    Real.exp (-(beta * r ^ alphaL * sigmaSq / (P * K * G0))) *
    Real.exp (-(∫ w in Ioi r,
      interferenceLaplaceIntegrand lam n k
        gMainBS gSideBS gMainMT gSideMT beta r alphaN alphaN w G0))

/-- Defining equation for `literalSub6NoiseIntegrand`. -/
theorem literalSub6NoiseIntegrand_def (lam alphaL alphaN P K sigmaSq : ℝ) (n k : ℕ)
    (gMainBS gSideBS gMainMT gSideMT beta G0 r : ℝ) :
    literalSub6NoiseIntegrand lam alphaL alphaN P K sigmaSq n k
        gMainBS gSideBS gMainMT gSideMT beta G0 r =
      nearestBSDistPdf lam r *
        Real.exp (-(beta * r ^ alphaL * sigmaSq / (P * K * G0))) *
        Real.exp (-(∫ w in Ioi r,
          interferenceLaplaceIntegrand lam n k
            gMainBS gSideBS gMainMT gSideMT beta r alphaN alphaN w G0)) :=
  (rfl)

/-- Literal conditional success probability display printed in Equation (12) (Section III, line
331) with `alphaL` in the noise exponential. -/
def literalSub6CondSuccessProb (lam alphaL alphaN P K sigmaSq : ℝ) (n k : ℕ)
    (gMainBS gSideBS gMainMT gSideMT beta G0 : ℝ) : ℝ :=
  ∫ r in Ioi (0 : ℝ),
    literalSub6NoiseIntegrand lam alphaL alphaN P K sigmaSq n k
      gMainBS gSideBS gMainMT gSideMT beta G0 r

/-- Defining equation for `literalSub6CondSuccessProb`. -/
theorem literalSub6CondSuccessProb_def (lam alphaL alphaN P K sigmaSq : ℝ) (n k : ℕ)
    (gMainBS gSideBS gMainMT gSideMT beta G0 : ℝ) :
    literalSub6CondSuccessProb lam alphaL alphaN P K sigmaSq n k
        gMainBS gSideBS gMainMT gSideMT beta G0 =
      ∫ r in Ioi (0 : ℝ),
        literalSub6NoiseIntegrand lam alphaL alphaN P K sigmaSq n k
          gMainBS gSideBS gMainMT gSideMT beta G0 r :=
  (rfl)

/-- When `alphaL = alphaN`, the literal Equation (12) integral `literalSub6CondSuccessProb`
coincides with `sub6CondSuccessProb`. -/
theorem literalSub6CondSuccessProb_eq_sub6CondSuccessProb
    (lam : ℝ) {alphaL alphaN : ℝ} (halpha : alphaL = alphaN) (P K sigmaSq : ℝ) (n k : ℕ)
    (gMainBS gSideBS gMainMT gSideMT beta G0 : ℝ) :
    literalSub6CondSuccessProb lam alphaL alphaN P K sigmaSq n k
        gMainBS gSideBS gMainMT gSideMT beta G0 =
      sub6CondSuccessProb lam alphaN P K sigmaSq n k
        gMainBS gSideBS gMainMT gSideMT beta G0 := by
  subst halpha
  rfl

/-- Pointwise discrepancy witness for Equation (12): whenever `alphaL ≠ alphaN`, `0 < lam`,
`0 < beta`, `0 < sigmaSq`, `0 < P`, `0 < K`, `0 < G0`, and `0 < r` with `r ≠ 1`, the literal
Equation (12) integrand `literalSub6NoiseIntegrand` with `alphaL` strictly differs from the pure
NLOS integrand with `alphaN`. -/
theorem literalSub6NoiseIntegrand_ne_sub6_of_alphaL_ne_alphaN
    {lam alphaL alphaN P K sigmaSq : ℝ} (n k : ℕ)
    (gMainBS gSideBS gMainMT gSideMT : ℝ) {beta G0 r : ℝ}
    (halpha : alphaL ≠ alphaN) (hlam : 0 < lam) (hP : 0 < P) (hK : 0 < K) (hG0 : 0 < G0)
    (hsigma : 0 < sigmaSq) (hbeta : 0 < beta) (hr : 0 < r) (hr1 : r ≠ 1) :
    literalSub6NoiseIntegrand lam alphaL alphaN P K sigmaSq n k
        gMainBS gSideBS gMainMT gSideMT beta G0 r ≠
      literalSub6NoiseIntegrand lam alphaN alphaN P K sigmaSq n k
        gMainBS gSideBS gMainMT gSideMT beta G0 r := by
  rw [literalSub6NoiseIntegrand_def, literalSub6NoiseIntegrand_def]
  intro h
  have hpdf : nearestBSDistPdf lam r ≠ 0 := (nearestBSDistPdf_pos hlam hr).ne'
  have hintf : Real.exp (-(∫ w in Ioi r,
      interferenceLaplaceIntegrand lam n k
        gMainBS gSideBS gMainMT gSideMT beta r alphaN alphaN w G0)) ≠ 0 :=
    (Real.exp_pos _).ne'
  have hexp_eq : Real.exp (-(beta * r ^ alphaL * sigmaSq / (P * K * G0))) =
      Real.exp (-(beta * r ^ alphaN * sigmaSq / (P * K * G0))) := by
    have h1 := mul_right_cancel₀ hintf h
    exact mul_left_cancel₀ hpdf h1
  have harg_eq := Real.exp_injective hexp_eq
  have hPKG : P * K * G0 ≠ 0 := by positivity
  have hbs : beta * sigmaSq ≠ 0 := by positivity
  have hrpow_eq : r ^ alphaL = r ^ alphaN := by
    have h2 : beta * r ^ alphaL * sigmaSq / (P * K * G0) =
        beta * r ^ alphaN * sigmaSq / (P * K * G0) := neg_injective harg_eq
    have h3 : (beta * sigmaSq) * r ^ alphaL = (beta * sigmaSq) * r ^ alphaN := by
      have := (div_left_inj₀ hPKG).mp h2
      linarith
    exact mul_left_cancel₀ hbs h3
  have hlog_eq : alphaL * Real.log r = alphaN * Real.log r := by
    have := congrArg Real.log hrpow_eq
    rwa [Real.log_rpow hr, Real.log_rpow hr] at this
  have hlog_ne : Real.log r ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hr hr1
  exact halpha (mul_right_cancel₀ hlog_ne hlog_eq)

/-! ### Section III: Capped Ergodic Shannon Rate -/

/-- Downlink ergodic Shannon rate per unit time
$$\mathcal{R} = W \int_0^{Q_{\mathrm{max}}} \frac{p_{\mathrm{s}}(z)}{z + 1}\,\mathrm{d}z$$
with carrier bandwidth `W`, maximum achievable SINR ceiling `Qmax`, and success probability profile
`ps : ℝ → ℝ` (Section III, Equation (13)). -/
def ergodicShannonRate (W Qmax : ℝ) (ps : ℝ → ℝ) : ℝ :=
  W * ∫ z in (0 : ℝ)..Qmax, ps z / (z + 1)

/-- Defining equation for `ergodicShannonRate`. -/
theorem ergodicShannonRate_def (W Qmax : ℝ) (ps : ℝ → ℝ) :
    ergodicShannonRate W Qmax ps = W * ∫ z in (0 : ℝ)..Qmax, ps z / (z + 1) :=
  (rfl)

/-- Model-specialized downlink ergodic Shannon rate $\mathcal{R}(n, k)$ obtained by substituting
`successProb lam v tau Rc alphaL alphaN P K sigmaSq n k gMainBS gSideBS gMainMT gSideMT` into
`ergodicShannonRate`. -/
def modelErgodicShannonRate (W Qmax lam v tau Rc alphaL alphaN P K sigmaSq : ℝ) (n k : ℕ)
    (gMainBS gSideBS gMainMT gSideMT : ℝ) : ℝ :=
  ergodicShannonRate W Qmax
    (successProb lam v tau Rc alphaL alphaN P K sigmaSq n k gMainBS gSideBS gMainMT gSideMT)

/-- Defining equation for `modelErgodicShannonRate`. -/
theorem modelErgodicShannonRate_def (W Qmax lam v tau Rc alphaL alphaN P K sigmaSq : ℝ) (n k : ℕ)
    (gMainBS gSideBS gMainMT gSideMT : ℝ) :
    modelErgodicShannonRate W Qmax lam v tau Rc alphaL alphaN P K sigmaSq n k
        gMainBS gSideBS gMainMT gSideMT =
      ergodicShannonRate W Qmax
        (successProb lam v tau Rc alphaL alphaN P K sigmaSq n k gMainBS gSideBS gMainMT gSideMT) :=
  (rfl)

/-- At zero carrier bandwidth `W = 0`, the ergodic Shannon rate vanishes. -/
@[simp, grind =]
theorem ergodicShannonRate_zero_bandwidth (Qmax : ℝ) (ps : ℝ → ℝ) :
    ergodicShannonRate 0 Qmax ps = 0 := by
  simp [ergodicShannonRate_def]

/-- At zero SINR cap `Qmax = 0`, the ergodic Shannon rate vanishes. -/
@[simp, grind =]
theorem ergodicShannonRate_zero_cap (W : ℝ) (ps : ℝ → ℝ) :
    ergodicShannonRate W 0 ps = 0 := by
  simp [ergodicShannonRate_def]

/-- At zero carrier bandwidth `W = 0`, `modelErgodicShannonRate` vanishes. -/
@[simp, grind =]
theorem modelErgodicShannonRate_zero_bandwidth
    (Qmax lam v tau Rc alphaL alphaN P K sigmaSq : ℝ) (n k : ℕ)
    (gMainBS gSideBS gMainMT gSideMT : ℝ) :
    modelErgodicShannonRate 0 Qmax lam v tau Rc alphaL alphaN P K sigmaSq n k
      gMainBS gSideBS gMainMT gSideMT = 0 := by
  simp [modelErgodicShannonRate_def]

/-- At zero SINR cap `Qmax = 0`, `modelErgodicShannonRate` vanishes. -/
@[simp, grind =]
theorem modelErgodicShannonRate_zero_cap
    (W lam v tau Rc alphaL alphaN P K sigmaSq : ℝ) (n k : ℕ)
    (gMainBS gSideBS gMainMT gSideMT : ℝ) :
    modelErgodicShannonRate W 0 lam v tau Rc alphaL alphaN P K sigmaSq n k
      gMainBS gSideBS gMainMT gSideMT = 0 := by
  simp [modelErgodicShannonRate_def]

/-- **Change-of-variables bridge for the capped ergodic Shannon rate.** For any `-1 < Qmax`
(in particular for `0 ≤ Qmax`) and any success probability function `ps : ℝ → ℝ`, substituting
$u = e^z - 1$ ($\mathrm{d}z = \mathrm{d}u / (u + 1)$) transforms the log-rate tail integral
$W \int_0^{\log(1 + Q_{\mathrm{max}})} p_{\mathrm{s}}(e^z - 1)\,\mathrm{d}z$ into
`ergodicShannonRate W Qmax ps` (Section III, Equations (13)–(14), lines 350–351). -/
theorem ergodicShannonRate_eq_integral_log_cap (W : ℝ) {Qmax : ℝ} (hQ : -1 < Qmax) (ps : ℝ → ℝ) :
    W * (∫ z in (0 : ℝ)..Real.log (1 + Qmax), ps (Real.exp z - 1)) =
      ergodicShannonRate W Qmax ps := by
  rw [ergodicShannonRate_def]
  congr 1
  set f : ℝ → ℝ := fun z ↦ Real.exp z - 1
  set g : ℝ → ℝ := fun u ↦ ps u / (u + 1)
  have hf_cont : ContinuousOn f (uIcc 0 (Real.log (1 + Qmax))) := by
    dsimp [f]
    fun_prop
  have hf_deriv : ∀ z ∈ Ioo (min 0 (Real.log (1 + Qmax))) (max 0 (Real.log (1 + Qmax))),
      HasDerivAt f (Real.exp z) z := by
    intro z _
    simpa [f] using Real.hasDerivAt_exp z
  have hf'_nonneg : ∀ z ∈ Ioo (min 0 (Real.log (1 + Qmax))) (max 0 (Real.log (1 + Qmax))),
      0 ≤ Real.exp z := fun z _ ↦ (Real.exp_pos z).le
  have hcongr : ∀ z : ℝ, ps (Real.exp z - 1) = (g ∘ f) z * Real.exp z := by
    intro z
    dsimp [f, g]
    rw [sub_add_cancel, div_mul_cancel₀ _ (Real.exp_pos z).ne']
  simp_rw [hcongr]
  rw [intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg hf_cont hf_deriv hf'_nonneg]
  have hf0 : f 0 = 0 := by simp [f]
  have hf1 : f (Real.log (1 + Qmax)) = Qmax := by
    dsimp [f]
    rw [Real.exp_log (by linarith)]
    ring
  rw [hf0, hf1]

/-- Model-specialized change-of-variables bridge from the $\log(1 + Q_{\mathrm{max}})$ integral of
$p_{\mathrm{s}}(n, k, e^z - 1)$ to `modelErgodicShannonRate`. -/
theorem modelErgodicShannonRate_eq_integral_log_cap
    (W : ℝ) {Qmax : ℝ} (hQ : -1 < Qmax) (lam v tau Rc alphaL alphaN P K sigmaSq : ℝ) (n k : ℕ)
    (gMainBS gSideBS gMainMT gSideMT : ℝ) :
    W * (∫ z in (0 : ℝ)..Real.log (1 + Qmax),
        successProb lam v tau Rc alphaL alphaN P K sigmaSq n k
          gMainBS gSideBS gMainMT gSideMT (Real.exp z - 1)) =
      modelErgodicShannonRate W Qmax lam v tau Rc alphaL alphaN P K sigmaSq n k
        gMainBS gSideBS gMainMT gSideMT :=
  ergodicShannonRate_eq_integral_log_cap W hQ _

/-- Capped SINR log-rate threshold equivalence: for `-1 < sinr` and `-1 < Qmax` (in particular for
`0 ≤ sinr` and `0 ≤ Qmax`), $\log(1 + \min(\mathsf{SINR}, Q_{\mathrm{max}})) > z$ holds if and only
if $z < \log(1 + Q_{\mathrm{max}})$ and $\mathsf{SINR} > e^z - 1$ (Section III, lines 349–350). -/
theorem log_one_add_min_gt_iff {sinr Qmax : ℝ} (hsinr : -1 < sinr) (hQ : -1 < Qmax) (z : ℝ) :
    z < Real.log (1 + min sinr Qmax) ↔ z < Real.log (1 + Qmax) ∧ Real.exp z - 1 < sinr := by
  have hmin : 0 < 1 + min sinr Qmax := by
    have : -1 < min sinr Qmax := lt_min hsinr hQ
    linarith
  have hQ1 : 0 < 1 + Qmax := by linarith
  rw [Real.lt_log_iff_exp_lt hmin, Real.lt_log_iff_exp_lt hQ1]
  have hsub : Real.exp z < 1 + min sinr Qmax ↔ Real.exp z - 1 < min sinr Qmax := by
    constructor <;> intro h <;> linarith
  rw [hsub, lt_min_iff, and_comm]
  exact and_congr_left' ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Above the maximum capped spectral efficiency $\log(1 + Q_{\mathrm{max}}) \le z$, the event
$\log(1 + \min(\mathsf{SINR}, Q_{\mathrm{max}})) > z$ is impossible. -/
private theorem not_log_one_add_min_gt_of_le {sinr Qmax z : ℝ} (hsinr : -1 < sinr) (hQ : -1 < Qmax)
    (hz : Real.log (1 + Qmax) ≤ z) :
    ¬ (z < Real.log (1 + min sinr Qmax)) := by
  rw [log_one_add_min_gt_iff hsinr hQ]
  exact fun h ↦ not_lt_of_ge hz h.1

/-- For `z < Real.log (1 + Qmax)`, the success probability of the capped log-rate
$\log(1 + \min(\mathsf{SINR}, Q_{\mathrm{max}}))$ at threshold `z` equals the SINR success
probability at threshold $e^z - 1$. -/
private theorem sinrSuccessProb_log_one_add_min_of_lt {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {sinr : Ω → ℝ} {Qmax z : ℝ} (hsinr : ∀ ω, -1 < sinr ω) (hQ : -1 < Qmax)
    (hz : z < Real.log (1 + Qmax)) :
    sinrSuccessProb P (fun ω ↦ Real.log (1 + min (sinr ω) Qmax)) z =
      sinrSuccessProb P sinr (Real.exp z - 1) := by
  rw [sinrSuccessProb_def, sinrSuccessProb_def]
  congr 2
  ext ω
  simp only [mem_ofPred, log_one_add_min_gt_iff (hsinr ω) hQ, hz, true_and]

/-- For `Real.log (1 + Qmax) ≤ z`, the success probability of the capped log-rate
$\log(1 + \min(\mathsf{SINR}, Q_{\mathrm{max}}))$ at threshold `z` vanishes. -/
private theorem sinrSuccessProb_log_one_add_min_of_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {sinr : Ω → ℝ} {Qmax z : ℝ} (hsinr : ∀ ω, -1 < sinr ω) (hQ : -1 < Qmax)
    (hz : Real.log (1 + Qmax) ≤ z) :
    sinrSuccessProb P (fun ω ↦ Real.log (1 + min (sinr ω) Qmax)) z = 0 := by
  rw [sinrSuccessProb_def]
  have hemp : {ω | z < Real.log (1 + min (sinr ω) Qmax)} = ∅ := by
    ext ω
    simp [not_log_one_add_min_gt_of_le (hsinr ω) hQ hz]
  rw [hemp, measure_empty, ENNReal.toReal_zero]

/-- **Tail-Integral Derivation of the Capped Ergodic Shannon Rate (Section III, Equations
(13)–(14), lines 349–351).** For any nonnegative SINR random variable `sinr : Ω → ℝ`
(`∀ ω, 0 ≤ sinr ω`) and any SINR cap `0 ≤ Qmax`, the tail integral of the capped log-rate over
$(0, \infty)$ equals `ergodicShannonRate W Qmax (sinrSuccessProb P sinr)`:
$$W \int_0^\infty \mathbb{P}(\log(1 + \min(\mathsf{SINR}, Q_{\mathrm{max}})) > z)\,\mathrm{d}z
  = W \int_0^{Q_{\mathrm{max}}} \frac{\mathbb{P}(\mathsf{SINR} > z)}{z + 1}\,\mathrm{d}z.$$ -/
theorem integral_Ioi_sinrSuccessProb_log_one_add_min {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {sinr : Ω → ℝ} (W : ℝ) {Qmax : ℝ}
    (hsinr : ∀ ω, 0 ≤ sinr ω) (hQ : 0 ≤ Qmax) :
    W * (∫ z in Ioi (0 : ℝ),
        sinrSuccessProb P (fun ω ↦ Real.log (1 + min (sinr ω) Qmax)) z) =
      ergodicShannonRate W Qmax (sinrSuccessProb P sinr) := by
  have hsinr' : ∀ ω, -1 < sinr ω := fun ω ↦ by linarith [hsinr ω]
  have hQ' : -1 < Qmax := by linarith
  have hlog_nonneg : 0 ≤ Real.log (1 + Qmax) := Real.log_nonneg (by linarith)
  set f : ℝ → ℝ := sinrSuccessProb P (fun ω ↦ Real.log (1 + min (sinr ω) Qmax))
  have hind : (Ioi (0 : ℝ)).indicator f = (Ioc 0 (Real.log (1 + Qmax))).indicator f := by
    ext z
    by_cases hz0 : 0 < z
    · by_cases hzL : z ≤ Real.log (1 + Qmax)
      · have hmem1 : z ∈ Ioi (0 : ℝ) := hz0
        have hmem2 : z ∈ Ioc 0 (Real.log (1 + Qmax)) := ⟨hz0, hzL⟩
        simp [hmem1, hmem2]
      · have hmem1 : z ∈ Ioi (0 : ℝ) := hz0
        have hmem2 : z ∉ Ioc 0 (Real.log (1 + Qmax)) := fun h ↦ hzL h.2
        have hf0 : f z = 0 :=
          sinrSuccessProb_log_one_add_min_of_le P hsinr' hQ' (le_of_not_ge hzL)
        simp [hmem1, hmem2, hf0]
    · have hmem1 : z ∉ Ioi (0 : ℝ) := hz0
      have hmem2 : z ∉ Ioc 0 (Real.log (1 + Qmax)) := fun h ↦ hz0 h.1
      simp [hmem1, hmem2]
  have hIoi_eq_Ioc : (∫ z in Ioi (0 : ℝ), f z) = ∫ z in Ioc 0 (Real.log (1 + Qmax)), f z := by
    rw [← integral_indicator measurableSet_Ioi, hind, integral_indicator measurableSet_Ioc]
  have hIoc_eq_Ioo : (∫ z in Ioc 0 (Real.log (1 + Qmax)), f z) =
      ∫ z in Ioc 0 (Real.log (1 + Qmax)), sinrSuccessProb P sinr (Real.exp z - 1) := by
    rw [integral_Ioc_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo (f := fun z ↦ sinrSuccessProb P sinr (Real.exp z - 1))]
    refine setIntegral_congr_fun measurableSet_Ioo fun z hz ↦ ?_
    exact sinrSuccessProb_log_one_add_min_of_lt P hsinr' hQ' hz.2
  rw [hIoi_eq_Ioc, hIoc_eq_Ioo, ← intervalIntegral.integral_of_le hlog_nonneg,
    ergodicShannonRate_eq_integral_log_cap W hQ']

/-- **Theorem 1 (Layer-Cake Expectation Formula for Capped Ergodic Shannon Rate, Section III,
Equations (13)–(14), lines 338–353).** For any probability space `(Ω, P)`, any measurable
nonnegative SINR random variable `sinr : Ω → ℝ`, any bandwidth `W`, and any SINR ceiling
`0 ≤ Qmax`, the expected capped Shannon rate equals the integral over `[0, Qmax]` of
`sinrSuccessProb P sinr z / (z + 1)`:
$$W\,\mathbb{E}\!\left[\log(1 + \min(\mathsf{SINR}, Q_{\mathrm{max}}))\right]
  = W \int_0^{Q_{\mathrm{max}}} \frac{\mathbb{P}(\mathsf{SINR} > z)}{z + 1}\,\mathrm{d}z.$$ -/
theorem integral_log_one_add_min_eq_ergodicShannonRate {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {sinr : Ω → ℝ} (W : ℝ) {Qmax : ℝ}
    (hmeas : AEMeasurable sinr P) (hsinr : ∀ ω, 0 ≤ sinr ω) (hQ : 0 ≤ Qmax) :
    W * (∫ ω, Real.log (1 + min (sinr ω) Qmax) ∂P) =
      ergodicShannonRate W Qmax (sinrSuccessProb P sinr) := by
  set g : Ω → ℝ := fun ω ↦ Real.log (1 + min (sinr ω) Qmax)
  have hg_nn : ∀ ω, 0 ≤ g ω := fun ω ↦
    Real.log_nonneg (by linarith [le_min (hsinr ω) hQ])
  have hg_le : ∀ ω, g ω ≤ Real.log (1 + Qmax) := fun ω ↦
    Real.log_le_log (by linarith [le_min (hsinr ω) hQ]) (by linarith [min_le_right (sinr ω) Qmax])
  have hg_meas : AEMeasurable g P :=
    (Real.measurable_log.comp
      (measurable_const.add (measurable_id.min measurable_const))).comp_aemeasurable hmeas
  have hg_int : Integrable g P := by
    refine Integrable.of_bound hg_meas.aestronglyMeasurable (Real.log (1 + Qmax)) ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_of_nonneg (hg_nn ω)]
    exact hg_le ω
  have hlayer : (∫ ω, g ω ∂P) =
      ∫ z in Ioi (0 : ℝ), sinrSuccessProb P g z := by
    rw [hg_int.integral_eq_integral_meas_lt (ae_of_all P hg_nn)]
    rfl
  rw [hlayer]
  exact integral_Ioi_sinrSuccessProb_log_one_add_min P W hsinr hQ

/-- Pointwise discrepancy witness for Equation (14) (`beam_management.tex:350`): for `0 < W`,
`0 < Qmax`, and any antitone success probability profile `ps` with `0 < ps (Real.exp Qmax - 1)`,
the literal printed intermediate integral `W * ∫ z in (0 : ℝ)..Qmax, ps (Real.exp z - 1)` is
strictly greater than the true intermediate integral
`W * ∫ z in (0 : ℝ)..Real.log (1 + Qmax), ps (Real.exp z - 1)`. -/
theorem literalEq14IntermediateIntegral_gt_ergodicShannonRate {W Qmax : ℝ} {ps : ℝ → ℝ}
    (hW : 0 < W) (hQ : 0 < Qmax) (hanti : Antitone ps) (hpos : 0 < ps (Real.exp Qmax - 1)) :
    W * (∫ z in (0 : ℝ)..Real.log (1 + Qmax), ps (Real.exp z - 1)) <
      W * (∫ z in (0 : ℝ)..Qmax, ps (Real.exp z - 1)) := by
  have hlog_lt : Real.log (1 + Qmax) < Qmax := calc
    Real.log (1 + Qmax) < Real.log (Real.exp Qmax) :=
      Real.log_lt_log (by linarith) (by linarith [Real.add_one_lt_exp hQ.ne'])
    _ = Qmax := Real.log_exp Qmax
  have hf_anti : Antitone fun z : ℝ ↦ ps (Real.exp z - 1) :=
    fun _ _ hab ↦ hanti (sub_le_sub_right (Real.exp_le_exp.mpr hab) 1)
  have hint₁ : IntervalIntegrable (fun z ↦ ps (Real.exp z - 1)) volume 0 (Real.log (1 + Qmax)) :=
    hf_anti.intervalIntegrable
  have hint₂ : IntervalIntegrable (fun z ↦ ps (Real.exp z - 1)) volume (Real.log (1 + Qmax)) Qmax :=
    hf_anti.intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals hint₁ hint₂]
  refine mul_lt_mul_of_pos_left (lt_add_of_pos_right _ ?_) hW
  have hlow : (Qmax - Real.log (1 + Qmax)) * ps (Real.exp Qmax - 1) ≤
      ∫ z in Real.log (1 + Qmax)..Qmax, ps (Real.exp z - 1) := by
    have hconst : (∫ _ in Real.log (1 + Qmax)..Qmax, ps (Real.exp Qmax - 1)) =
        (Qmax - Real.log (1 + Qmax)) * ps (Real.exp Qmax - 1) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    rw [← hconst]
    exact intervalIntegral.integral_mono_on hlog_lt.le intervalIntegrable_const hint₂
      fun _ hz ↦ hf_anti hz.2
  exact lt_of_lt_of_le (mul_pos (sub_pos.mpr hlog_lt) hpos) hlow

/-- Concrete non-degenerate probability-space counterexample for Equation (14)
(`beam_management.tex:350`): with `SINR ~ Unif[0, 2]` on `ℝ`, `W = 1`, and `Qmax = Real.log 2`,
the literal printed intermediate integral `W * ∫ z in (0 : ℝ)..Qmax, p_s(e^z - 1) dz` strictly
exceeds the true capped ergodic Shannon rate `W * E[log(1 + min(SINR, Qmax))]`. -/
theorem exists_literalEq14IntermediateIntegral_ne_ergodicShannonRate :
    ∃ (P : Measure ℝ) (_ : IsProbabilityMeasure P) (sinr : ℝ → ℝ) (W Qmax : ℝ),
      AEMeasurable sinr P ∧ (∀ x, 0 ≤ sinr x) ∧ 0 < W ∧ 0 < Qmax ∧
      W * (∫ x, Real.log (1 + min (sinr x) Qmax) ∂P) ≠
        W * (∫ z in (0 : ℝ)..Qmax, sinrSuccessProb P sinr (Real.exp z - 1)) := by
  let P : Measure ℝ := (1 / 2 : ℝ≥0∞) • volume.restrict (Icc (0 : ℝ) 2)
  have hP : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    simp only [P, smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero,
      ENNReal.ofReal_ofNat, one_div]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  let sinr : ℝ → ℝ := fun x ↦ max x 0
  have hmeas : AEMeasurable sinr P := (measurable_id.max measurable_const).aemeasurable
  have hnn : ∀ x, 0 ≤ sinr x := fun x ↦ le_max_right x 0
  have hQ : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨P, hP, sinr, 1, Real.log 2, hmeas, hnn, zero_lt_one, hQ, ?_⟩
  rw [integral_log_one_add_min_eq_ergodicShannonRate P 1 hmeas hnn hQ.le,
    ← ergodicShannonRate_eq_integral_log_cap 1 (by linarith : (-1 : ℝ) < Real.log 2)]
  refine ne_of_lt (literalEq14IntermediateIntegral_gt_ergodicShannonRate zero_lt_one hQ
    (sinrSuccessProb_antitone P sinr) ?_)
  rw [Real.exp_log two_pos, show (2 : ℝ) - 1 = 1 by norm_num, sinrSuccessProb_def]
  have hset : {x : ℝ | (1 : ℝ) < sinr x} ∩ Icc (0 : ℝ) 2 = Ioc 1 2 := by
    ext x
    simp only [mem_inter_iff, mem_ofPred_eq, mem_Icc, mem_Ioc, sinr, lt_max_iff]
    constructor
    · rintro ⟨h | h, _, h2⟩
      · exact ⟨h, h2⟩
      · linarith
    · rintro ⟨h1, h2⟩
      exact ⟨Or.inl h1, by linarith, h2⟩
  have hm : MeasurableSet {x : ℝ | (1 : ℝ) < sinr x} :=
    measurableSet_lt measurable_const (measurable_id.max measurable_const)
  simp only [P, smul_apply, smul_eq_mul, Measure.restrict_apply hm, hset, Real.volume_Ioc]
  norm_num

/-- When `0 ≤ W`, `0 ≤ Qmax`, and `ps` is nonnegative on `[0, Qmax]`, `ergodicShannonRate W Qmax ps`
is nonnegative. -/
theorem ergodicShannonRate_nonneg {W Qmax : ℝ} {ps : ℝ → ℝ}
    (hW : 0 ≤ W) (hQ : 0 ≤ Qmax) (hps : ∀ z ∈ Icc 0 Qmax, 0 ≤ ps z) :
    0 ≤ ergodicShannonRate W Qmax ps := by
  rw [ergodicShannonRate_def]
  refine mul_nonneg hW (intervalIntegral.integral_nonneg hQ fun z hz ↦ ?_)
  exact div_nonneg (hps z hz) (by linarith [hz.1])

/-- For nonnegative physical parameters `0 ≤ W`, `0 ≤ Qmax`, `0 ≤ lam`, `0 ≤ v`, `0 ≤ tau`, and
`0 ≤ Rc`, `modelErgodicShannonRate` is nonnegative. -/
theorem modelErgodicShannonRate_nonneg {W Qmax lam v tau Rc : ℝ}
    (alphaL alphaN P K sigmaSq : ℝ) (n k : ℕ) (gMainBS gSideBS gMainMT gSideMT : ℝ)
    (hW : 0 ≤ W) (hQ : 0 ≤ Qmax) (hlam : 0 ≤ lam) (hv : 0 ≤ v) (htau : 0 ≤ tau) (hRc : 0 ≤ Rc) :
    0 ≤ modelErgodicShannonRate W Qmax lam v tau Rc alphaL alphaN P K sigmaSq n k
      gMainBS gSideBS gMainMT gSideMT :=
  ergodicShannonRate_nonneg hW hQ fun z _ ↦
    successProb_nonneg alphaL alphaN P K sigmaSq n k gMainBS gSideBS gMainMT gSideMT z
      hlam hv htau hRc

/-- When `0 ≤ Qmax` and `ps` is nonnegative on `[0, Qmax]`, `ergodicShannonRate` is monotone in
the carrier bandwidth `W`. -/
theorem ergodicShannonRate_mono_bandwidth {W₁ W₂ Qmax : ℝ} {ps : ℝ → ℝ}
    (hW : W₁ ≤ W₂) (hQ : 0 ≤ Qmax) (hps : ∀ z ∈ Icc 0 Qmax, 0 ≤ ps z) :
    ergodicShannonRate W₁ Qmax ps ≤ ergodicShannonRate W₂ Qmax ps := by
  rw [ergodicShannonRate_def, ergodicShannonRate_def]
  refine mul_le_mul_of_nonneg_right hW (intervalIntegral.integral_nonneg hQ fun z hz ↦ ?_)
  exact div_nonneg (hps z hz) (by linarith [hz.1])

/-- For `0 ≤ W` and `0 ≤ Qmax`, `ergodicShannonRate W Qmax` is monotone with respect to pointwise
inequality of integrable success probability profiles on `[0, Qmax]`. -/
theorem ergodicShannonRate_mono_prob {W Qmax : ℝ} {ps₁ ps₂ : ℝ → ℝ}
    (hW : 0 ≤ W) (hQ : 0 ≤ Qmax)
    (hint₁ : IntervalIntegrable (fun z ↦ ps₁ z / (z + 1)) volume 0 Qmax)
    (hint₂ : IntervalIntegrable (fun z ↦ ps₂ z / (z + 1)) volume 0 Qmax)
    (hle : ∀ z ∈ Icc 0 Qmax, ps₁ z ≤ ps₂ z) :
    ergodicShannonRate W Qmax ps₁ ≤ ergodicShannonRate W Qmax ps₂ := by
  rw [ergodicShannonRate_def, ergodicShannonRate_def]
  refine mul_le_mul_of_nonneg_left ?_ hW
  exact intervalIntegral.integral_mono_on hQ hint₁ hint₂ fun z hz ↦
    div_le_div_of_nonneg_right (hle z hz) (by linarith [hz.1])

/-- For `0 ≤ W`, `0 ≤ Q₁ ≤ Q₂`, and a nonnegative integrable success probability profile `ps`,
increasing the SINR cap from `Q₁` to `Q₂` increases `ergodicShannonRate`. -/
theorem ergodicShannonRate_mono_cap {W Q₁ Q₂ : ℝ} {ps : ℝ → ℝ}
    (hW : 0 ≤ W) (hQ₁ : 0 ≤ Q₁) (hQ : Q₁ ≤ Q₂)
    (hint₁ : IntervalIntegrable (fun z ↦ ps z / (z + 1)) volume 0 Q₁)
    (hint₂ : IntervalIntegrable (fun z ↦ ps z / (z + 1)) volume Q₁ Q₂)
    (hps : ∀ z ∈ Icc Q₁ Q₂, 0 ≤ ps z) :
    ergodicShannonRate W Q₁ ps ≤ ergodicShannonRate W Q₂ ps := by
  rw [ergodicShannonRate_def, ergodicShannonRate_def,
    ← intervalIntegral.integral_add_adjacent_intervals hint₁ hint₂]
  refine mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ?_) hW
  exact intervalIntegral.integral_nonneg hQ fun z hz ↦
    div_nonneg (hps z hz) (by linarith [hQ₁, hz.1])

end Papers.arxiv_2012_03181

end
