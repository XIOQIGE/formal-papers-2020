module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sanket S. Kalamkar, François Baccelli, Fuad M. Abinader Jr., Andrea S. Marcano Fani, and
Luis G. Uzeda Garcia, "Beam Management in 5G: A Stochastic Geometry Analysis",
arXiv:2012.03181 (v1), https://arxiv.org/abs/2012.03181. Original paper copyright (c) 2020 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2012_03181.PoissonPPPBasics
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# System Model and 5G NR Network Setup for Directional Beam Management

This module formalizes the stochastic-geometry cellular network model (Section II) and 5G NR
network setup parameters (Section VI) of Kalamkar, Baccelli, Abinader, Marcano Fani, and Uzeda
Garcia, *Beam Management in 5G: A Stochastic Geometry Analysis* (`arXiv:2012.03181v1`).

## Mathematical Overview

1. **Planar Poisson Point Process and Nearest-BS Distance (Section II-A)**:
   Base station (BS) locations form a homogeneous planar Poisson point process
   $\Phi \subset \mathbb{R}^2$ of intensity $\lambda > 0$. Associating the typical mobile terminal
   (MT) at the origin with its nearest BS induces a Poisson–Voronoi tessellation whose contact
   distance $R$ has probability density function
   $$f_R(r) = 2\pi\lambda r \exp(-\lambda\pi r^2), \qquad r \ge 0,$$
   cumulative distribution function $F_R(r) = 1 - \exp(-\lambda\pi r^2)$, and survival function
   $\bar{F}_R(r) = \exp(-\lambda\pi r^2)$. We connect these directly to the void probability
   (`voidProb_eq_expNeg`) and spherical contact distribution
   (`sphericalContact_eq_one_sub_expNeg`) of a homogeneous
   `TauCeti.Probability.IsPoissonRandomMeasure` on `EuclideanSpace ℝ (Fin 2)`.

2. **Sectorized Directional Beamforming Model (Sections II-B and VI)**:
   A node equipped with $2^n$ directional beams has $2^{n-1}$ beam boundaries, beamwidth
   $\varphi_n = \frac{2\pi}{2^n} = \frac{\pi}{2^{n-1}}$, sectorized antenna gain pattern
   $G_n(\psi)$ taking value $G_{\mathrm{m}, n}$ for $|\psi| \le \varphi_n / 2$ and
   $G_{\mathrm{s}, n}$ otherwise, and canonical main/side lobe gains
   $G_{\mathrm{m}, n} = 2^n$ and $G_{\mathrm{s}, n} = 2^{-n}$.

3. **Mobility-Induced Beam Misalignment (Sections II-C and II-D)**:
   Given linear beam boundary crossing intensity
   $\mu_{\mathrm{s}, \mathrm{b}} = 2^n\sqrt{\lambda}/\pi$ and mean inter-boundary distance
   $1/\mu_{\mathrm{s}, \mathrm{b}} = \pi/(2^n\sqrt{\lambda})$, an MT moving at speed $v$ with
   synchronization signal block (SSB) measurement period $\tau$ experiences beam misalignment
   probability
   $$p_{\mathrm{bm}}(n) = 1 - \exp\!\left(-\frac{v\tau}{1/\mu_{\mathrm{s}, \mathrm{b}}}\right)
     = 1 - \exp\!\left(-\frac{2^n\sqrt{\lambda}\,v\tau}{\pi}\right),$$
   yielding the four-state serving-link antenna gain distribution $G_0(n, k)$.

4. **LOS Ball Blockage, Path-Loss, Rayleigh Fading, and Downlink SINR (Sections II-E and II-F)**:
   Under the LOS ball blockage model with cutoff radius $R_{\mathrm{c}}$, intercept
   $K = (c / (4\pi f_{\mathrm{c}}))^2$, LOS/NLOS path-loss exponents $\alpha_{\mathrm{L}}$ and
   $\alpha_{\mathrm{N}}$, unit-mean exponential Rayleigh fading $h_X \sim \mathrm{Exp}(1)$, and
   uniformly oriented interfering beams, we formalize the path-loss law $l(r)$, fading tail and
   Laplace transform identities, downlink $\mathsf{SINR}_{n,k}$, and the four-state interfering
   antenna gain probabilities
   $(p_{\mathrm{mm}}, p_{\mathrm{ms}}, p_{\mathrm{sm}}, p_{\mathrm{ss}})$.

5. **Poisson–Voronoi Cell Area, Cell Radius, and Inter-Site Distance (Section VI)**:
   For intensity $\lambda > 0$, the mean Voronoi cell area is $1/\lambda$ (bridged directly to
   `integral_volumeReal_voronoiCell_support_add_dirac_fin_two` on `Metric.voronoiCell`),
   the equivalent circular cell radius is $r_{\mathrm{cell}} = 1/\sqrt{\pi\lambda}$, and the
   average inter-site distance is $\mathrm{ISD} = 2r_{\mathrm{cell}} = 2/\sqrt{\pi\lambda}$ with
   inverse $\lambda(\mathrm{ISD}) = 4/(\pi\,\mathrm{ISD}^2)$.

## Main declarations

- Section II-A (Nearest-BS distance & planar PPP contact law):
  - `Papers.«arxiv-2012.03181».nearestBSDistPdf`,
    `Papers.«arxiv-2012.03181».nearestBSDistCdf`,
    `Papers.«arxiv-2012.03181».nearestBSDistSurvival`
  - `Papers.«arxiv-2012.03181».hasDerivAt_nearestBSDistCdf`,
    `Papers.«arxiv-2012.03181».hasDerivAt_neg_nearestBSDistSurvival`,
    `Papers.«arxiv-2012.03181».integral_nearestBSDistPdf_interval`,
    `Papers.«arxiv-2012.03181».integral_nearestBSDistPdf_Ioc`,
    `Papers.«arxiv-2012.03181».integral_nearestBSDistPdf_Ioi`,
    `Papers.«arxiv-2012.03181».integral_nearestBSDistPdf_Ioi_zero`
  - `Papers.«arxiv-2012.03181».toReal_voidProb_ball_eq_nearestBSDistSurvival`,
    `Papers.«arxiv-2012.03181».toReal_voidProb_closedBall_eq_nearestBSDistSurvival`,
    `Papers.«arxiv-2012.03181».toReal_sphericalContact_eq_nearestBSDistCdf`
- Sections II-B & VI (Beamforming & sectorized antenna gains):
  - `Papers.«arxiv-2012.03181».numBeams`,
    `Papers.«arxiv-2012.03181».numBeamBoundaries`,
    `Papers.«arxiv-2012.03181».two_mul_numBeamBoundaries`
  - `Papers.«arxiv-2012.03181».beamwidth`,
    `Papers.«arxiv-2012.03181».beamwidth_eq_pi_div_two_pow_sub_one`,
    `Papers.«arxiv-2012.03181».beamwidth_strictAnti`
  - `Papers.«arxiv-2012.03181».sectorAntennaGain`,
    `Papers.«arxiv-2012.03181».canonicalMainGain`,
    `Papers.«arxiv-2012.03181».canonicalSideGain`
- Sections II-C & II-D (Mobility-induced beam misalignment & serving antenna gain distribution):
  - `Papers.«arxiv-2012.03181».linearBeamReselectionIntensity`,
    `Papers.«arxiv-2012.03181».avgBeamBoundaryDist`,
    `Papers.«arxiv-2012.03181».beamMisalignmentProb`,
    `Papers.«arxiv-2012.03181».beamMisalignmentProb_eq_one_sub_exp_div_avgBeamBoundaryDist`,
    `Papers.«arxiv-2012.03181».integral_beamReselectionWaiting_Ioi`
  - `Papers.«arxiv-2012.03181».servingGainProbMM`,
    `Papers.«arxiv-2012.03181».servingGainProbMS`,
    `Papers.«arxiv-2012.03181».servingGainProbSM`,
    `Papers.«arxiv-2012.03181».servingGainProbSS`,
    `Papers.«arxiv-2012.03181».sum_servingGainProb`,
    `Papers.«arxiv-2012.03181».expectedServingGain_eq`
- Sections II-E & II-F (Blockage, path loss, Rayleigh fading, SINR & interfering antenna gains):
  - `Papers.«arxiv-2012.03181».pathLossIntercept`,
    `Papers.«arxiv-2012.03181».pathLoss`,
    `Papers.«arxiv-2012.03181».nlosPathLoss`,
    `Papers.«arxiv-2012.03181».integral_exp_neg_Ioi_fading`,
    `Papers.«arxiv-2012.03181».integral_fading_laplace`
  - `Papers.«arxiv-2012.03181».noisePower`,
    `Papers.«arxiv-2012.03181».downlinkSINR`
  - `Papers.«arxiv-2012.03181».interfGainProbMM`,
    `Papers.«arxiv-2012.03181».interfGainProbMS`,
    `Papers.«arxiv-2012.03181».interfGainProbSM`,
    `Papers.«arxiv-2012.03181».interfGainProbSS`,
    `Papers.«arxiv-2012.03181».sum_interfGainProb`
- Section VI (Voronoi cell area, cell radius & inter-site distance):
  - `Papers.«arxiv-2012.03181».avgCellArea`,
    `Papers.«arxiv-2012.03181».avgCellRadius`,
    `Papers.«arxiv-2012.03181».interSiteDistance`,
    `Papers.«arxiv-2012.03181».intensityOfISD`,
    `Papers.«arxiv-2012.03181».integral_volumeReal_voronoiCell_eq_avgCellArea`

## Source correspondence

- `beam_management.tex`:
  - Section II-A (lines 152–154) and Lemma 1 / Appendix A
    (lines 322, 740, nearest-BS distance law $f_R(r) = 2\pi\lambda r e^{-\lambda\pi r^2}$):
    `Papers.«arxiv-2012.03181».nearestBSDistPdf`,
    `Papers.«arxiv-2012.03181».nearestBSDistCdf`,
    `Papers.«arxiv-2012.03181».nearestBSDistSurvival`,
    `Papers.«arxiv-2012.03181».integral_nearestBSDistPdf_Ioc`,
    `Papers.«arxiv-2012.03181».integral_nearestBSDistPdf_Ioi`,
    `Papers.«arxiv-2012.03181».toReal_voidProb_ball_eq_nearestBSDistSurvival`,
    `Papers.«arxiv-2012.03181».toReal_sphericalContact_eq_nearestBSDistCdf`.
  - Section II-B (Equation (1), lines 160–184) and Section VI (line 523):
    `Papers.«arxiv-2012.03181».numBeams`,
    `Papers.«arxiv-2012.03181».numBeamBoundaries`,
    `Papers.«arxiv-2012.03181».beamwidth`,
    `Papers.«arxiv-2012.03181».beamwidth_eq_pi_div_two_pow_sub_one`,
    `Papers.«arxiv-2012.03181».sectorAntennaGain`,
    `Papers.«arxiv-2012.03181».canonicalMainGain`,
    `Papers.«arxiv-2012.03181».canonicalSideGain`.
  - Sections II-C and II-D (Equations (2)–(4), lines 186–238):
    `Papers.«arxiv-2012.03181».linearBeamReselectionIntensity`,
    `Papers.«arxiv-2012.03181».avgBeamBoundaryDist`,
    `Papers.«arxiv-2012.03181».beamMisalignmentProb`,
    `Papers.«arxiv-2012.03181».beamMisalignmentProb_eq_one_sub_exp_div_avgBeamBoundaryDist`,
    `Papers.«arxiv-2012.03181».integral_beamReselectionWaiting_Ioi`,
    `Papers.«arxiv-2012.03181».servingGainProbMM`,
    `Papers.«arxiv-2012.03181».servingGainProbMS`,
    `Papers.«arxiv-2012.03181».servingGainProbSM`,
    `Papers.«arxiv-2012.03181».servingGainProbSS`,
    `Papers.«arxiv-2012.03181».sum_servingGainProb`,
    `Papers.«arxiv-2012.03181».expectedServingGain_eq`.
  - Sections II-E and II-F (Equations (6) and (8), lines 240–284, and
    Appendix A lines 745, 753):
    `Papers.«arxiv-2012.03181».pathLossIntercept`,
    `Papers.«arxiv-2012.03181».pathLoss`,
    `Papers.«arxiv-2012.03181».nlosPathLoss`,
    `Papers.«arxiv-2012.03181».integral_exp_neg_Ioi_fading`,
    `Papers.«arxiv-2012.03181».integral_fading_laplace`,
    `Papers.«arxiv-2012.03181».noisePower`,
    `Papers.«arxiv-2012.03181».downlinkSINR`,
    `Papers.«arxiv-2012.03181».interfGainProbMM`,
    `Papers.«arxiv-2012.03181».interfGainProbMS`,
    `Papers.«arxiv-2012.03181».interfGainProbSM`,
    `Papers.«arxiv-2012.03181».interfGainProbSS`,
    `Papers.«arxiv-2012.03181».sum_interfGainProb`.
  - Section VI (lines 487–525, cell area, cell radius, and ISD):
    `Papers.«arxiv-2012.03181».avgCellArea`,
    `Papers.«arxiv-2012.03181».avgCellRadius`,
    `Papers.«arxiv-2012.03181».interSiteDistance`,
    `Papers.«arxiv-2012.03181».intensityOfISD`,
    `Papers.«arxiv-2012.03181».pi_mul_avgCellRadius_sq`,
    `Papers.«arxiv-2012.03181».interSiteDistance_intensityOfISD`,
    `Papers.«arxiv-2012.03181».intensityOfISD_interSiteDistance`,
    `Papers.«arxiv-2012.03181».integral_volumeReal_voronoiCell_eq_avgCellArea`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2012_03181

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### Section II-A: Planar PPP and Nearest-BS Distance Distribution -/

/-- Probability density function $f_R(r) = 2\pi\lambda r \exp(-\lambda\pi r^2)$ of the Euclidean
distance $R$ from the typical mobile terminal at the origin to its nearest base station in a
homogeneous planar Poisson point process of intensity `lam`. -/
def nearestBSDistPdf (lam r : ℝ) : ℝ :=
  2 * Real.pi * lam * r * Real.exp (-lam * Real.pi * r ^ 2)

/-- Defining equation for `nearestBSDistPdf`. -/
theorem nearestBSDistPdf_def (lam r : ℝ) :
    nearestBSDistPdf lam r = 2 * Real.pi * lam * r * Real.exp (-lam * Real.pi * r ^ 2) :=
  (rfl)

/-- Cumulative distribution function $F_R(r) = 1 - \exp(-\lambda\pi r^2)$ of the nearest-BS
distance $R$ in a homogeneous planar Poisson point process of intensity `lam`. -/
def nearestBSDistCdf (lam r : ℝ) : ℝ :=
  1 - Real.exp (-lam * Real.pi * r ^ 2)

/-- Defining equation for `nearestBSDistCdf`. -/
theorem nearestBSDistCdf_def (lam r : ℝ) :
    nearestBSDistCdf lam r = 1 - Real.exp (-lam * Real.pi * r ^ 2) :=
  (rfl)

/-- Survival (complementary cumulative distribution) function
$\bar{F}_R(r) = \mathbb{P}(R > r) = \exp(-\lambda\pi r^2)$ of the nearest-BS distance $R$ in a
homogeneous planar Poisson point process of intensity `lam`. -/
def nearestBSDistSurvival (lam r : ℝ) : ℝ :=
  Real.exp (-lam * Real.pi * r ^ 2)

/-- Defining equation for `nearestBSDistSurvival`. -/
theorem nearestBSDistSurvival_def (lam r : ℝ) :
    nearestBSDistSurvival lam r = Real.exp (-lam * Real.pi * r ^ 2) :=
  (rfl)

/-- At distance `r = 0`, the nearest-BS distance density vanishes. -/
@[simp, grind =]
theorem nearestBSDistPdf_zero_right (lam : ℝ) : nearestBSDistPdf lam 0 = 0 := by
  simp [nearestBSDistPdf_def]

/-- At zero BS intensity `lam = 0`, the nearest-BS distance density vanishes. -/
@[simp, grind =]
theorem nearestBSDistPdf_zero_left (r : ℝ) : nearestBSDistPdf 0 r = 0 := by
  simp [nearestBSDistPdf_def]

/-- At distance `r = 0`, the nearest-BS distance cumulative distribution function vanishes. -/
@[simp, grind =]
theorem nearestBSDistCdf_zero_right (lam : ℝ) : nearestBSDistCdf lam 0 = 0 := by
  simp [nearestBSDistCdf_def]

/-- At zero BS intensity `lam = 0`, the nearest-BS distance cumulative distribution function
vanishes. -/
@[simp, grind =]
theorem nearestBSDistCdf_zero_left (r : ℝ) : nearestBSDistCdf 0 r = 0 := by
  simp [nearestBSDistCdf_def]

/-- At distance `r = 0`, the nearest-BS distance survival probability equals `1`. -/
@[simp, grind =]
theorem nearestBSDistSurvival_zero_right (lam : ℝ) : nearestBSDistSurvival lam 0 = 1 := by
  simp [nearestBSDistSurvival_def]

/-- At zero BS intensity `lam = 0`, the nearest-BS distance survival probability equals `1`. -/
@[simp, grind =]
theorem nearestBSDistSurvival_zero_left (r : ℝ) : nearestBSDistSurvival 0 r = 1 := by
  simp [nearestBSDistSurvival_def]

/-- The nearest-BS distance CDF is `1` minus the nearest-BS distance survival probability. -/
theorem nearestBSDistCdf_eq_one_sub_survival (lam r : ℝ) :
    nearestBSDistCdf lam r = 1 - nearestBSDistSurvival lam r :=
  (rfl)

/-- The nearest-BS distance survival probability is strictly positive for all real parameters. -/
theorem nearestBSDistSurvival_pos (lam r : ℝ) : 0 < nearestBSDistSurvival lam r :=
  Real.exp_pos _

/-- For nonnegative intensity `0 ≤ lam`, the nearest-BS distance survival probability never exceeds
`1`. -/
theorem nearestBSDistSurvival_le_one {lam : ℝ} (hlam : 0 ≤ lam) (r : ℝ) :
    nearestBSDistSurvival lam r ≤ 1 := by
  rw [nearestBSDistSurvival_def, Real.exp_le_one_iff]
  have : 0 ≤ lam * Real.pi * r ^ 2 := by positivity
  linarith

/-- For nonnegative intensity `0 ≤ lam`, the nearest-BS distance CDF is nonnegative. -/
theorem nearestBSDistCdf_nonneg {lam : ℝ} (hlam : 0 ≤ lam) (r : ℝ) :
    0 ≤ nearestBSDistCdf lam r := by
  rw [nearestBSDistCdf_eq_one_sub_survival, sub_nonneg]
  exact nearestBSDistSurvival_le_one hlam r

/-- The nearest-BS distance CDF is strictly less than `1` for all real parameters. -/
theorem nearestBSDistCdf_lt_one (lam r : ℝ) : nearestBSDistCdf lam r < 1 := by
  rw [nearestBSDistCdf_eq_one_sub_survival, sub_lt_self_iff]
  exact nearestBSDistSurvival_pos lam r

/-- The nearest-BS distance PDF is nonnegative for `0 ≤ lam` and `0 ≤ r`. -/
theorem nearestBSDistPdf_nonneg {lam r : ℝ} (hlam : 0 ≤ lam) (hr : 0 ≤ r) :
    0 ≤ nearestBSDistPdf lam r := by
  rw [nearestBSDistPdf_def]
  positivity

/-- The nearest-BS distance PDF is strictly positive for `0 < lam` and `0 < r`. -/
theorem nearestBSDistPdf_pos {lam r : ℝ} (hlam : 0 < lam) (hr : 0 < r) :
    0 < nearestBSDistPdf lam r := by
  rw [nearestBSDistPdf_def]
  positivity

/-- The derivative of `nearestBSDistSurvival lam` at `r` is `-nearestBSDistPdf lam r`. -/
theorem hasDerivAt_nearestBSDistSurvival (lam r : ℝ) :
    HasDerivAt (nearestBSDistSurvival lam) (-nearestBSDistPdf lam r) r := by
  unfold nearestBSDistSurvival nearestBSDistPdf
  have hquad : HasDerivAt (fun x : ℝ ↦ -lam * Real.pi * x ^ 2) (-lam * Real.pi * (2 * r)) r := by
    have hpow : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * r) r := by
      simpa using hasDerivAt_pow 2 r
    exact hpow.const_mul (-lam * Real.pi)
  have hexp := hquad.exp
  convert hexp using 1
  ring

/-- The derivative of `x ↦ -nearestBSDistSurvival lam x` at `r` is `nearestBSDistPdf lam r`. -/
theorem hasDerivAt_neg_nearestBSDistSurvival (lam r : ℝ) :
    HasDerivAt (fun x ↦ -nearestBSDistSurvival lam x) (nearestBSDistPdf lam r) r := by
  convert (hasDerivAt_nearestBSDistSurvival lam r).neg using 1
  ring

/-- The derivative of the nearest-BS distance CDF `nearestBSDistCdf lam` at `r` is the PDF
`nearestBSDistPdf lam r`. -/
theorem hasDerivAt_nearestBSDistCdf (lam r : ℝ) :
    HasDerivAt (nearestBSDistCdf lam) (nearestBSDistPdf lam r) r := by
  rw [funext (nearestBSDistCdf_eq_one_sub_survival lam)]
  convert (hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_nearestBSDistSurvival lam r) using 1
  ring

/-- Continuous-function witness for `nearestBSDistPdf lam`. -/
theorem continuous_nearestBSDistPdf (lam : ℝ) : Continuous (nearestBSDistPdf lam) := by
  unfold nearestBSDistPdf
  fun_prop

/-- The interval integral of `nearestBSDistPdf lam` from `0` to `Rc` equals
`nearestBSDistCdf lam Rc`. -/
theorem integral_nearestBSDistPdf_interval (lam Rc : ℝ) :
    ∫ r in (0 : ℝ)..Rc, nearestBSDistPdf lam r = nearestBSDistCdf lam Rc := by
  have hint : IntervalIntegrable (nearestBSDistPdf lam) volume 0 Rc :=
    (continuous_nearestBSDistPdf lam).intervalIntegrable 0 Rc
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ ↦ hasDerivAt_nearestBSDistCdf lam r) hint,
    nearestBSDistCdf_zero_right, sub_zero]

/-- For `0 ≤ Rc`, the integral of `nearestBSDistPdf lam` over `Set.Ioc 0 Rc` equals
`nearestBSDistCdf lam Rc`. -/
theorem integral_nearestBSDistPdf_Ioc (lam : ℝ) {Rc : ℝ} (hRc : 0 ≤ Rc) :
    ∫ r in Ioc 0 Rc, nearestBSDistPdf lam r = nearestBSDistCdf lam Rc := by
  rw [← intervalIntegral.integral_of_le hRc, integral_nearestBSDistPdf_interval]

/-- For `0 < lam` and `0 ≤ Rc`, the tail integral of `nearestBSDistPdf lam` over `Set.Ioi Rc`
equals the survival probability `nearestBSDistSurvival lam Rc`. -/
theorem integral_nearestBSDistPdf_Ioi {lam Rc : ℝ} (hlam : 0 < lam) (hRc : 0 ≤ Rc) :
    ∫ r in Ioi Rc, nearestBSDistPdf lam r = nearestBSDistSurvival lam Rc := by
  have hderiv : ∀ r ∈ Ici Rc,
      HasDerivAt (fun x ↦ -nearestBSDistSurvival lam x) (nearestBSDistPdf lam r) r :=
    fun r _ ↦ hasDerivAt_neg_nearestBSDistSurvival lam r
  have hnn : ∀ r ∈ Ioi Rc, 0 ≤ nearestBSDistPdf lam r :=
    fun r hr ↦ nearestBSDistPdf_nonneg hlam.le (hRc.trans (mem_Ioi.mp hr).le)
  have htend : Tendsto (fun x ↦ -nearestBSDistSurvival lam x) atTop (𝓝 (0 : ℝ)) := by
    rw [← neg_zero]
    refine Tendsto.neg (Real.tendsto_exp_atBot.comp ?_)
    have hpi : 0 < lam * Real.pi := mul_pos hlam Real.pi_pos
    have hsq : Tendsto (fun x : ℝ ↦ x ^ 2) atTop atTop :=
      tendsto_pow_atTop (by norm_num : 2 ≠ 0)
    have hmul : Tendsto (fun x : ℝ ↦ (lam * Real.pi) * x ^ 2) atTop atTop :=
      Tendsto.const_mul_atTop hpi hsq
    have hneg : Tendsto (fun x : ℝ ↦ -((lam * Real.pi) * x ^ 2)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp hmul
    exact hneg.congr fun x ↦ by ring
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnn htend, zero_sub, neg_neg]

/-- Normalization of the nearest-BS distance density on `(0, ∞)`: for `0 < lam`,
`∫ r in Set.Ioi 0, nearestBSDistPdf lam r = 1`. -/
theorem integral_nearestBSDistPdf_Ioi_zero {lam : ℝ} (hlam : 0 < lam) :
    ∫ r in Ioi (0 : ℝ), nearestBSDistPdf lam r = 1 := by
  rw [integral_nearestBSDistPdf_Ioi hlam le_rfl, nearestBSDistSurvival_zero_right]

/-- **Planar PPP open-ball void probability bridge.** For a homogeneous Poisson random measure `N`
on the Euclidean plane `EuclideanSpace ℝ (Fin 2)` with intensity `rate • volume` and any `0 ≤ r`,
the open-ball void probability `(P {ω | N ω (Metric.ball x r) = 0}).toReal` equals
`nearestBSDistSurvival (rate : ℝ) r`. -/
theorem toReal_voidProb_ball_eq_nearestBSDistSurvival {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {rate : ℝ≥0}
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N
      ((rate : ℝ≥0∞) • (volume : Measure (EuclideanSpace ℝ (Fin 2)))))
    (x : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 ≤ r) :
    (P {ω | N ω (Metric.ball x r) = 0}).toReal = nearestBSDistSurvival (rate : ℝ) r := by
  rw [voidProb_eq_expNeg hN measurableSet_ball, smul_apply, EuclideanSpace.volume_ball_fin_two,
    smul_eq_mul]
  have harg : (rate : ℝ≥0∞) * (ENNReal.ofReal r ^ 2 * ENNReal.ofReal Real.pi) =
      ((rate * Real.toNNReal r ^ 2 * Real.toNNReal Real.pi : ℝ≥0) : ℝ≥0∞) := by
    simp [ENNReal.ofReal, mul_assoc]
  rw [harg, ENNReal.expNeg_coe, ENNReal.coe_toReal, Real.coe_toNNReal _ (Real.exp_pos _).le,
    nearestBSDistSurvival_def]
  congr 1
  push_cast
  rw [Real.coe_toNNReal r hr, Real.coe_toNNReal Real.pi Real.pi_pos.le]
  ring

/-- **Planar PPP closed-ball void probability bridge.** For a homogeneous Poisson random measure
`N` on `EuclideanSpace ℝ (Fin 2)` with intensity `rate • volume` and any `0 ≤ r`, the closed-ball
void probability `(P {ω | N ω (Metric.closedBall x r) = 0}).toReal` equals
`nearestBSDistSurvival (rate : ℝ) r`. -/
theorem toReal_voidProb_closedBall_eq_nearestBSDistSurvival {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {rate : ℝ≥0}
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N
      ((rate : ℝ≥0∞) • (volume : Measure (EuclideanSpace ℝ (Fin 2)))))
    (x : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 ≤ r) :
    (P {ω | N ω (Metric.closedBall x r) = 0}).toReal = nearestBSDistSurvival (rate : ℝ) r := by
  rw [voidProb_eq_expNeg hN measurableSet_closedBall, smul_apply,
    Measure.addHaar_closedBall_eq_addHaar_ball, ← smul_apply,
    ← voidProb_eq_expNeg hN measurableSet_ball,
    toReal_voidProb_ball_eq_nearestBSDistSurvival hN x hr]

/-- **Planar PPP spherical contact distribution bridge.** For a homogeneous Poisson random measure
`N` on `EuclideanSpace ℝ (Fin 2)` with intensity `rate • volume` and any `0 ≤ r`, the real-valued
spherical contact probability `(P {ω | N ω (Metric.closedBall x r) ≠ 0}).toReal` equals
`nearestBSDistCdf (rate : ℝ) r`. -/
theorem toReal_sphericalContact_eq_nearestBSDistCdf {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {rate : ℝ≥0}
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N
      ((rate : ℝ≥0∞) • (volume : Measure (EuclideanSpace ℝ (Fin 2)))))
    (x : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 ≤ r) :
    (P {ω | N ω (Metric.closedBall x r) ≠ 0}).toReal = nearestBSDistCdf (rate : ℝ) r := by
  rw [sphericalContact_eq_one_sub_expNeg hN measurableSet_closedBall,
    ← voidProb_eq_expNeg hN measurableSet_closedBall]
  have hle : P {ω | N ω (Metric.closedBall x r) = 0} ≤ 1 := by
    have := hN.isProbabilityMeasure
    exact prob_le_one
  rw [ENNReal.toReal_sub_of_le hle ENNReal.one_ne_top, ENNReal.toReal_one,
    toReal_voidProb_closedBall_eq_nearestBSDistSurvival hN x hr,
    nearestBSDistCdf_eq_one_sub_survival]

/-! ### Sections II-B and VI: Directional Beamforming and Sectorized Antenna Gains -/

/-- Number of directional beams $2^n$ at a base station or mobile terminal with beam resolution
index `n`. -/
def numBeams (n : ℕ) : ℕ := 2 ^ n

/-- Defining equation for `numBeams`. -/
theorem numBeams_def (n : ℕ) : numBeams n = 2 ^ n := (rfl)

/-- At beam index `n = 0` (omnidirectional pattern), there is `1` beam. -/
@[simp, grind =]
theorem numBeams_zero : numBeams 0 = 1 := (rfl)

/-- The number of directional beams $2^n$ is always positive. -/
theorem numBeams_pos (n : ℕ) : 0 < numBeams n := by
  rw [numBeams_def]
  positivity

/-- Number of diametral beam boundary lines $2^{n-1}$ passing through a node with $2^n$ beams. -/
def numBeamBoundaries (n : ℕ) : ℕ := 2 ^ (n - 1)

/-- Defining equation for `numBeamBoundaries`. -/
theorem numBeamBoundaries_def (n : ℕ) : numBeamBoundaries n = 2 ^ (n - 1) := (rfl)

/-- For `1 ≤ n`, each of the $2^{n-1}$ beam boundary lines passing through the node divides the
cell into two opposite ray boundaries, so `2 * numBeamBoundaries n = numBeams n`. -/
theorem two_mul_numBeamBoundaries {n : ℕ} (hn : 1 ≤ n) :
    2 * numBeamBoundaries n = numBeams n := by
  rw [numBeamBoundaries_def, numBeams_def, ← pow_succ', Nat.sub_add_cancel hn]

/-- Angular beamwidth $\varphi_n = \frac{2\pi}{2^n}$ of each sector in a $2^n$-beam antenna array.
-/
def beamwidth (n : ℕ) : ℝ :=
  2 * Real.pi / (2 : ℝ) ^ n

/-- Defining equation for `beamwidth`. -/
theorem beamwidth_def (n : ℕ) : beamwidth n = 2 * Real.pi / (2 : ℝ) ^ n := (rfl)

/-- At `n = 0` (omnidirectional antenna), the beamwidth is the full circle $2\pi$. -/
@[simp, grind =]
theorem beamwidth_zero : beamwidth 0 = 2 * Real.pi := by
  simp [beamwidth_def]

/-- The beamwidth $\varphi_n$ is strictly positive for every `n : ℕ`. -/
theorem beamwidth_pos (n : ℕ) : 0 < beamwidth n := by
  rw [beamwidth_def]
  positivity

/-- The beamwidth $\varphi_n$ never exceeds $2\pi$. -/
theorem beamwidth_le_two_pi (n : ℕ) : beamwidth n ≤ 2 * Real.pi := by
  rw [beamwidth_def]
  exact div_le_self (by positivity) (one_le_pow₀ (by norm_num))

/-- Incrementing the beam index `n` halves the beamwidth: $\varphi_{n+1} = \varphi_n / 2$. -/
theorem beamwidth_succ (n : ℕ) : beamwidth (n + 1) = beamwidth n / 2 := by
  rw [beamwidth_def, beamwidth_def, pow_succ, div_div]

/-- For `1 ≤ n`, the beamwidth satisfies $\varphi_n = \frac{2\pi}{2^n} = \frac{\pi}{2^{n-1}}$. -/
theorem beamwidth_eq_pi_div_two_pow_sub_one {n : ℕ} (hn : 1 ≤ n) :
    beamwidth n = Real.pi / (2 : ℝ) ^ (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [beamwidth_def, add_comm 1 m, Nat.add_sub_cancel, pow_succ']
  ring

/-- The beamwidth sequence $n \mapsto \varphi_n$ is strictly decreasing. -/
theorem beamwidth_strictAnti : StrictAnti beamwidth := by
  refine strictAnti_nat_of_succ_lt fun n ↦ ?_
  rw [beamwidth_succ]
  exact half_lt_self (beamwidth_pos n)

/-- Sectorized antenna power gain $G_n(\psi)$ taking main-lobe value `gMain` when the off-boresight
angle satisfies $|\psi| \le \varphi_n / 2$ and side-lobe value `gSide` otherwise. -/
def sectorAntennaGain (gMain gSide : ℝ) (n : ℕ) (psi : ℝ) : ℝ :=
  if |psi| ≤ beamwidth n / 2 then gMain else gSide

/-- Defining equation for `sectorAntennaGain`. -/
theorem sectorAntennaGain_def (gMain gSide : ℝ) (n : ℕ) (psi : ℝ) :
    sectorAntennaGain gMain gSide n psi =
      if |psi| ≤ beamwidth n / 2 then gMain else gSide :=
  (rfl)

/-- Within the main lobe $|\psi| \le \varphi_n / 2$, `sectorAntennaGain` evaluates to `gMain`. -/
theorem sectorAntennaGain_of_abs_le (gMain gSide : ℝ) (n : ℕ) {psi : ℝ}
    (hpsi : |psi| ≤ beamwidth n / 2) :
    sectorAntennaGain gMain gSide n psi = gMain := by
  simp [sectorAntennaGain_def, hpsi]

/-- Outside the main lobe $\varphi_n / 2 < |\psi|$, `sectorAntennaGain` evaluates to `gSide`. -/
theorem sectorAntennaGain_of_lt_abs (gMain gSide : ℝ) (n : ℕ) {psi : ℝ}
    (hpsi : beamwidth n / 2 < |psi|) :
    sectorAntennaGain gMain gSide n psi = gSide := by
  simp [sectorAntennaGain_def, not_le.mpr hpsi]

/-- At boresight $\psi = 0$, the sectorized antenna gain is always the main-lobe gain `gMain`. -/
@[simp, grind =]
theorem sectorAntennaGain_zero_angle (gMain gSide : ℝ) (n : ℕ) :
    sectorAntennaGain gMain gSide n 0 = gMain := by
  have hbw : 0 ≤ beamwidth n / 2 := div_nonneg (beamwidth_pos n).le zero_le_two
  simp [sectorAntennaGain_def, hbw]

/-- The sectorized antenna pattern is symmetric in the off-boresight angle $\psi$. -/
@[simp, grind =]
theorem sectorAntennaGain_neg (gMain gSide : ℝ) (n : ℕ) (psi : ℝ) :
    sectorAntennaGain gMain gSide n (-psi) = sectorAntennaGain gMain gSide n psi := by
  simp [sectorAntennaGain_def]

/-- Canonical main-lobe antenna gain $G_{\mathrm{m}, n} = 2^n$ for a $2^n$-beam array (Section VI).
-/
def canonicalMainGain (n : ℕ) : ℝ := (2 : ℝ) ^ n

/-- Defining equation for `canonicalMainGain`. -/
theorem canonicalMainGain_def (n : ℕ) : canonicalMainGain n = (2 : ℝ) ^ n := (rfl)

/-- Canonical side-lobe antenna gain $G_{\mathrm{s}, n} = 1 / 2^n$ for a $2^n$-beam array
(Section VI). -/
def canonicalSideGain (n : ℕ) : ℝ := 1 / (2 : ℝ) ^ n

/-- Defining equation for `canonicalSideGain`. -/
theorem canonicalSideGain_def (n : ℕ) : canonicalSideGain n = 1 / (2 : ℝ) ^ n := (rfl)

/-- For `n = 0` (omnidirectional antenna), the canonical main-lobe gain is `1`. -/
@[simp, grind =]
theorem canonicalMainGain_zero : canonicalMainGain 0 = 1 := by
  simp [canonicalMainGain_def]

/-- For `n = 0` (omnidirectional antenna), the canonical side-lobe gain is `1`. -/
@[simp, grind =]
theorem canonicalSideGain_zero : canonicalSideGain 0 = 1 := by
  simp [canonicalSideGain_def]

/-- The canonical main-lobe gain $2^n$ is strictly positive. -/
theorem canonicalMainGain_pos (n : ℕ) : 0 < canonicalMainGain n := by
  rw [canonicalMainGain_def]
  positivity

/-- The canonical side-lobe gain $2^{-n}$ is strictly positive. -/
theorem canonicalSideGain_pos (n : ℕ) : 0 < canonicalSideGain n := by
  rw [canonicalSideGain_def]
  positivity

/-- The canonical main-lobe and side-lobe gains are reciprocals:
$G_{\mathrm{m}, n} G_{\mathrm{s}, n} = 1$. -/
@[simp, grind =]
theorem canonicalMainGain_mul_canonicalSideGain (n : ℕ) :
    canonicalMainGain n * canonicalSideGain n = 1 := by
  rw [canonicalMainGain_def, canonicalSideGain_def]
  exact mul_one_div_cancel (by positivity)

/-- The canonical side-lobe gain never exceeds the canonical main-lobe gain. -/
theorem canonicalSideGain_le_canonicalMainGain (n : ℕ) :
    canonicalSideGain n ≤ canonicalMainGain n := by
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  have h2 : canonicalSideGain n ≤ 1 := by
    rw [canonicalSideGain_def]
    exact div_le_one_of_le₀ h1 (by positivity)
  exact h2.trans h1

/-- The canonical main-lobe gain $n \mapsto 2^n$ is strictly increasing. -/
theorem canonicalMainGain_strictMono : StrictMono canonicalMainGain :=
  fun _ _ hmn ↦ pow_lt_pow_right₀ (by norm_num) hmn

/-- The canonical side-lobe gain $n \mapsto 2^{-n}$ is strictly decreasing. -/
theorem canonicalSideGain_strictAnti : StrictAnti canonicalSideGain := by
  intro m n hmn
  rw [canonicalSideGain_def, canonicalSideGain_def]
  exact one_div_lt_one_div_of_lt (by positivity) (canonicalMainGain_strictMono hmn)

/-! ### Sections II-C and II-D: Mobility-Induced Beam Misalignment -/

/-- Linear spatial intensity $\mu_{\mathrm{s}, \mathrm{b}}(n) = \frac{2^n\sqrt{\lambda}}{\pi}$ of
beam boundary crossings per unit length for an MT moving along a straight line through a
Poisson–Voronoi tessellation of intensity `lam` with $2^n$ beams. -/
def linearBeamReselectionIntensity (lam : ℝ) (n : ℕ) : ℝ :=
  (2 : ℝ) ^ n * Real.sqrt lam / Real.pi

/-- Defining equation for `linearBeamReselectionIntensity`. -/
theorem linearBeamReselectionIntensity_def (lam : ℝ) (n : ℕ) :
    linearBeamReselectionIntensity lam n = (2 : ℝ) ^ n * Real.sqrt lam / Real.pi :=
  (rfl)

/-- Average distance $1/\mu_{\mathrm{s}, \mathrm{b}}(n) = \frac{\pi}{2^n\sqrt{\lambda}}$ between
two consecutive beam boundary crossings. -/
def avgBeamBoundaryDist (lam : ℝ) (n : ℕ) : ℝ :=
  Real.pi / ((2 : ℝ) ^ n * Real.sqrt lam)

/-- Defining equation for `avgBeamBoundaryDist`. -/
theorem avgBeamBoundaryDist_def (lam : ℝ) (n : ℕ) :
    avgBeamBoundaryDist lam n = Real.pi / ((2 : ℝ) ^ n * Real.sqrt lam) :=
  (rfl)

/-- The average distance between consecutive beam boundaries is the reciprocal of the linear beam
boundary crossing intensity. -/
theorem avgBeamBoundaryDist_eq_inv_linearBeamReselectionIntensity (lam : ℝ) (n : ℕ) :
    avgBeamBoundaryDist lam n = (linearBeamReselectionIntensity lam n)⁻¹ := by
  rw [avgBeamBoundaryDist_def, linearBeamReselectionIntensity_def, inv_div]

/-- For `0 < lam`, the linear beam boundary crossing intensity is strictly positive. -/
theorem linearBeamReselectionIntensity_pos {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    0 < linearBeamReselectionIntensity lam n := by
  rw [linearBeamReselectionIntensity_def]
  positivity

/-- For `0 < lam`, the average distance between consecutive beam boundaries is strictly positive. -/
theorem avgBeamBoundaryDist_pos {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    0 < avgBeamBoundaryDist lam n := by
  rw [avgBeamBoundaryDist_def]
  positivity

/-- Mobility-induced beam misalignment probability
$p_{\mathrm{bm}}(n) = 1 - \exp\!\left(-\frac{2^n\sqrt{\lambda}\,v\tau}{\pi}\right)$ at a node with
$2^n$ beams (either the serving BS with `n` or the typical MT with `k`), as a function of BS
intensity `lam`, MT speed `v`, and SSB burst periodicity `tau`. -/
def beamMisalignmentProb (lam v tau : ℝ) (n : ℕ) : ℝ :=
  1 - Real.exp (-((2 : ℝ) ^ n * Real.sqrt lam * v * tau / Real.pi))

/-- Defining equation for `beamMisalignmentProb`. -/
theorem beamMisalignmentProb_def (lam v tau : ℝ) (n : ℕ) :
    beamMisalignmentProb lam v tau n =
      1 - Real.exp (-((2 : ℝ) ^ n * Real.sqrt lam * v * tau / Real.pi)) :=
  (rfl)

/-- Equivalence between the explicit closed form of `beamMisalignmentProb` and the ratio form
$1 - \exp\!\left(-\frac{v\tau}{1/\mu_{\mathrm{s}, \mathrm{b}}}\right)$ in terms of
`avgBeamBoundaryDist`. -/
theorem beamMisalignmentProb_eq_one_sub_exp_div_avgBeamBoundaryDist (lam v tau : ℝ) (n : ℕ) :
    beamMisalignmentProb lam v tau n =
      1 - Real.exp (-(v * tau / avgBeamBoundaryDist lam n)) := by
  rw [beamMisalignmentProb_def, avgBeamBoundaryDist_def, div_div_eq_mul_div]
  congr 3
  ring

/-- A stationary mobile terminal (`v = 0`) has zero beam misalignment probability. -/
@[simp, grind =]
theorem beamMisalignmentProb_zero_speed (lam tau : ℝ) (n : ℕ) :
    beamMisalignmentProb lam 0 tau n = 0 := by
  simp [beamMisalignmentProb_def]

/-- With zero SSB period (`tau = 0`, continuous geometry-based beam reselection), the beam
misalignment probability vanishes. -/
@[simp, grind =]
theorem beamMisalignmentProb_zero_period (lam v : ℝ) (n : ℕ) :
    beamMisalignmentProb lam v 0 n = 0 := by
  simp [beamMisalignmentProb_def]

/-- At zero BS intensity (`lam = 0`), the beam misalignment probability formula evaluates to `0`. -/
@[simp, grind =]
theorem beamMisalignmentProb_zero_intensity (v tau : ℝ) (n : ℕ) :
    beamMisalignmentProb 0 v tau n = 0 := by
  simp [beamMisalignmentProb_def]

/-- For nonnegative parameters `0 ≤ lam`, `0 ≤ v`, and `0 ≤ tau`, the beam misalignment probability
is nonnegative. -/
theorem beamMisalignmentProb_nonneg {lam v tau : ℝ} (hlam : 0 ≤ lam) (hv : 0 ≤ v) (htau : 0 ≤ tau)
    (n : ℕ) : 0 ≤ beamMisalignmentProb lam v tau n := by
  rw [beamMisalignmentProb_def, sub_nonneg, Real.exp_le_one_iff]
  have hsqrt : 0 ≤ Real.sqrt lam := Real.sqrt_zero ▸ Real.sqrt_le_sqrt hlam
  have : 0 ≤ (2 : ℝ) ^ n * Real.sqrt lam * v * tau / Real.pi := by positivity
  linarith

/-- For strictly positive parameters `0 < lam`, `0 < v`, and `0 < tau`, the beam misalignment
probability is strictly positive. -/
theorem beamMisalignmentProb_pos {lam v tau : ℝ} (hlam : 0 < lam) (hv : 0 < v) (htau : 0 < tau)
    (n : ℕ) : 0 < beamMisalignmentProb lam v tau n := by
  rw [beamMisalignmentProb_def, sub_pos, Real.exp_lt_one_iff]
  have : 0 < (2 : ℝ) ^ n * Real.sqrt lam * v * tau / Real.pi := by positivity
  linarith

/-- The beam misalignment probability is strictly less than `1`. -/
theorem beamMisalignmentProb_lt_one (lam v tau : ℝ) (n : ℕ) :
    beamMisalignmentProb lam v tau n < 1 := by
  rw [beamMisalignmentProb_def, sub_lt_self_iff]
  exact Real.exp_pos _

/-- The complementary beam alignment probability `1 - beamMisalignmentProb lam v tau n` equals
$\exp(-2^n\sqrt{\lambda}\,v\tau / \pi)$. -/
theorem one_sub_beamMisalignmentProb (lam v tau : ℝ) (n : ℕ) :
    1 - beamMisalignmentProb lam v tau n =
      Real.exp (-((2 : ℝ) ^ n * Real.sqrt lam * v * tau / Real.pi)) := by
  rw [beamMisalignmentProb_def, sub_sub_cancel]

/-- The beam alignment probability `1 - beamMisalignmentProb lam v tau n` is strictly positive. -/
theorem one_sub_beamMisalignmentProb_pos (lam v tau : ℝ) (n : ℕ) :
    0 < 1 - beamMisalignmentProb lam v tau n := by
  rw [one_sub_beamMisalignmentProb]
  exact Real.exp_pos _

/-- Exponential waiting-time interpretation of beam alignment (Section II-D): for `0 < lam` and
`0 < v`, the survival probability $\mathbb{P}(T > \tau) = \int_\tau^\infty (v\mu_{\mathrm{s,b}})
e^{-(v\mu_{\mathrm{s,b}}) t}\,\mathrm{d}t$ of an exponential random variable $T$ with rate
$v\mu_{\mathrm{s}, \mathrm{b}}$ equals `1 - beamMisalignmentProb lam v tau n`. -/
theorem integral_beamReselectionWaiting_Ioi {lam v : ℝ} (tau : ℝ) (hlam : 0 < lam) (hv : 0 < v)
    (n : ℕ) :
    ∫ t in Ioi tau,
      (v * linearBeamReselectionIntensity lam n) *
        Real.exp (-(v * linearBeamReselectionIntensity lam n) * t) =
      1 - beamMisalignmentProb lam v tau n := by
  set rate : ℝ := v * linearBeamReselectionIntensity lam n
  have hrate : 0 < rate := mul_pos hv (linearBeamReselectionIntensity_pos hlam n)
  have hderiv : ∀ t ∈ Ici tau,
      HasDerivAt (fun x ↦ -Real.exp (-rate * x)) (rate * Real.exp (-rate * t)) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ ↦ -rate * x) (-rate) t := by
      simpa using (hasDerivAt_id t).const_mul (-rate)
    have h2 := h1.exp.neg
    convert h2 using 1
    ring
  have hnn : ∀ t ∈ Ioi tau, 0 ≤ rate * Real.exp (-rate * t) := fun t _ ↦ by positivity
  have htend : Tendsto (fun x ↦ -Real.exp (-rate * x)) atTop (𝓝 (0 : ℝ)) := by
    rw [← neg_zero]
    refine Tendsto.neg (Real.tendsto_exp_atBot.comp ?_)
    have hmul : Tendsto (fun x : ℝ ↦ rate * x) atTop atTop :=
      Tendsto.const_mul_atTop hrate tendsto_id
    exact (tendsto_neg_atTop_atBot.comp hmul).congr fun x ↦ by dsimp; ring
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnn htend, zero_sub, neg_neg,
    one_sub_beamMisalignmentProb]
  congr 1
  dsimp [rate, linearBeamReselectionIntensity]
  ring

/-- Probability $(1 - p_{\mathrm{bm}}^{\mathrm{BS}})(1 - p_{\mathrm{bm}}^{\mathrm{MT}})$ that both
the serving BS and the typical MT have their main lobes aligned on the serving link. -/
def servingGainProbMM (lam v tau : ℝ) (n k : ℕ) : ℝ :=
  (1 - beamMisalignmentProb lam v tau n) * (1 - beamMisalignmentProb lam v tau k)

/-- Defining equation for `servingGainProbMM`. -/
theorem servingGainProbMM_def (lam v tau : ℝ) (n k : ℕ) :
    servingGainProbMM lam v tau n k =
      (1 - beamMisalignmentProb lam v tau n) * (1 - beamMisalignmentProb lam v tau k) :=
  (rfl)

/-- Probability $(1 - p_{\mathrm{bm}}^{\mathrm{BS}})p_{\mathrm{bm}}^{\mathrm{MT}}$ that the serving
BS main lobe is aligned while the typical MT is misaligned (receiving via its side lobe). -/
def servingGainProbMS (lam v tau : ℝ) (n k : ℕ) : ℝ :=
  (1 - beamMisalignmentProb lam v tau n) * beamMisalignmentProb lam v tau k

/-- Defining equation for `servingGainProbMS`. -/
theorem servingGainProbMS_def (lam v tau : ℝ) (n k : ℕ) :
    servingGainProbMS lam v tau n k =
      (1 - beamMisalignmentProb lam v tau n) * beamMisalignmentProb lam v tau k :=
  (rfl)

/-- Probability $p_{\mathrm{bm}}^{\mathrm{BS}}(1 - p_{\mathrm{bm}}^{\mathrm{MT}})$ that the serving
BS is misaligned (transmitting via its side lobe) while the typical MT main lobe is aligned. -/
def servingGainProbSM (lam v tau : ℝ) (n k : ℕ) : ℝ :=
  beamMisalignmentProb lam v tau n * (1 - beamMisalignmentProb lam v tau k)

/-- Defining equation for `servingGainProbSM`. -/
theorem servingGainProbSM_def (lam v tau : ℝ) (n k : ℕ) :
    servingGainProbSM lam v tau n k =
      beamMisalignmentProb lam v tau n * (1 - beamMisalignmentProb lam v tau k) :=
  (rfl)

/-- Probability $p_{\mathrm{bm}}^{\mathrm{BS}} p_{\mathrm{bm}}^{\mathrm{MT}}$ that both the serving
BS and the typical MT are misaligned (side-lobe to side-lobe communication). -/
def servingGainProbSS (lam v tau : ℝ) (n k : ℕ) : ℝ :=
  beamMisalignmentProb lam v tau n * beamMisalignmentProb lam v tau k

/-- Defining equation for `servingGainProbSS`. -/
theorem servingGainProbSS_def (lam v tau : ℝ) (n k : ℕ) :
    servingGainProbSS lam v tau n k =
      beamMisalignmentProb lam v tau n * beamMisalignmentProb lam v tau k :=
  (rfl)

/-- The main-main serving gain probability is strictly positive for all real parameters. -/
theorem servingGainProbMM_pos (lam v tau : ℝ) (n k : ℕ) :
    0 < servingGainProbMM lam v tau n k :=
  mul_pos (one_sub_beamMisalignmentProb_pos lam v tau n)
    (one_sub_beamMisalignmentProb_pos lam v tau k)

/-- The main-side serving gain probability is nonnegative for `0 ≤ lam`, `0 ≤ v`, `0 ≤ tau`. -/
theorem servingGainProbMS_nonneg {lam v tau : ℝ} (hlam : 0 ≤ lam) (hv : 0 ≤ v) (htau : 0 ≤ tau)
    (n k : ℕ) : 0 ≤ servingGainProbMS lam v tau n k :=
  mul_nonneg (one_sub_beamMisalignmentProb_pos lam v tau n).le
    (beamMisalignmentProb_nonneg hlam hv htau k)

/-- The side-main serving gain probability is nonnegative for `0 ≤ lam`, `0 ≤ v`, `0 ≤ tau`. -/
theorem servingGainProbSM_nonneg {lam v tau : ℝ} (hlam : 0 ≤ lam) (hv : 0 ≤ v) (htau : 0 ≤ tau)
    (n k : ℕ) : 0 ≤ servingGainProbSM lam v tau n k :=
  mul_nonneg (beamMisalignmentProb_nonneg hlam hv htau n)
    (one_sub_beamMisalignmentProb_pos lam v tau k).le

/-- The side-side serving gain probability is nonnegative for `0 ≤ lam`, `0 ≤ v`, `0 ≤ tau`. -/
theorem servingGainProbSS_nonneg {lam v tau : ℝ} (hlam : 0 ≤ lam) (hv : 0 ≤ v) (htau : 0 ≤ tau)
    (n k : ℕ) : 0 ≤ servingGainProbSS lam v tau n k :=
  mul_nonneg (beamMisalignmentProb_nonneg hlam hv htau n)
    (beamMisalignmentProb_nonneg hlam hv htau k)

/-- The four serving-link antenna gain state probabilities sum to `1`. -/
@[simp, grind =]
theorem sum_servingGainProb (lam v tau : ℝ) (n k : ℕ) :
    servingGainProbMM lam v tau n k + servingGainProbMS lam v tau n k +
      servingGainProbSM lam v tau n k + servingGainProbSS lam v tau n k = 1 := by
  unfold servingGainProbMM servingGainProbMS servingGainProbSM servingGainProbSS
  ring

/-- The expected serving-link antenna gain $\mathbb{E}[G_0(n, k)]$ factors as the product of the
marginal expected BS and MT gains. -/
theorem expectedServingGain_eq (lam v tau gMainBS gSideBS gMainMT gSideMT : ℝ) (n k : ℕ) :
    servingGainProbMM lam v tau n k * (gMainBS * gMainMT) +
      servingGainProbMS lam v tau n k * (gMainBS * gSideMT) +
      servingGainProbSM lam v tau n k * (gSideBS * gMainMT) +
      servingGainProbSS lam v tau n k * (gSideBS * gSideMT) =
    ((1 - beamMisalignmentProb lam v tau n) * gMainBS +
        beamMisalignmentProb lam v tau n * gSideBS) *
      ((1 - beamMisalignmentProb lam v tau k) * gMainMT +
        beamMisalignmentProb lam v tau k * gSideMT) := by
  unfold servingGainProbMM servingGainProbMS servingGainProbSM servingGainProbSS
  ring

/-! ### Sections II-E and II-F: Blockage, Path-Loss, Rayleigh Fading, and Downlink SINR -/

/-- Free-space reference path-loss intercept $K = \left(\frac{c}{4\pi f_{\mathrm{c}}}\right)^2$
determined by the speed of light `c` and carrier frequency `fc`. -/
def pathLossIntercept (c fc : ℝ) : ℝ :=
  (c / (4 * Real.pi * fc)) ^ 2

/-- Defining equation for `pathLossIntercept`. -/
theorem pathLossIntercept_def (c fc : ℝ) :
    pathLossIntercept c fc = (c / (4 * Real.pi * fc)) ^ 2 :=
  (rfl)

/-- For nonzero speed of light `c ≠ 0` and carrier frequency `fc ≠ 0`, the path-loss intercept `K`
is strictly positive. -/
theorem pathLossIntercept_pos {c fc : ℝ} (hc : 0 < c) (hfc : 0 < fc) :
    0 < pathLossIntercept c fc := by
  rw [pathLossIntercept_def]
  positivity

/-- Two-slope LOS-ball path-loss law $l(r)$ equal to $K r^{-\alpha_{\mathrm{L}}}$ inside the LOS
ball ($r < R_{\mathrm{c}}$) and $K r^{-\alpha_{\mathrm{N}}}$ outside ($r \ge R_{\mathrm{c}}$). -/
def pathLoss (K Rc alphaL alphaN r : ℝ) : ℝ :=
  if r < Rc then K * r ^ (-alphaL) else K * r ^ (-alphaN)

/-- Defining equation for `pathLoss`. -/
theorem pathLoss_def (K Rc alphaL alphaN r : ℝ) :
    pathLoss K Rc alphaL alphaN r =
      if r < Rc then K * r ^ (-alphaL) else K * r ^ (-alphaN) :=
  (rfl)

/-- Pure NLOS power-law path-loss function $l_{\mathrm{NLOS}}(r) = K r^{-\alpha_{\mathrm{N}}}$
used for sub-6 GHz (FR1) deployments where blockages are modeled implicitly. -/
def nlosPathLoss (K alphaN r : ℝ) : ℝ :=
  K * r ^ (-alphaN)

/-- Defining equation for `nlosPathLoss`. -/
theorem nlosPathLoss_def (K alphaN r : ℝ) :
    nlosPathLoss K alphaN r = K * r ^ (-alphaN) :=
  (rfl)

/-- Inside the LOS ball ($r < R_{\mathrm{c}}$), `pathLoss` uses the LOS exponent `alphaL`. -/
theorem pathLoss_of_lt (K Rc alphaL alphaN : ℝ) {r : ℝ} (hr : r < Rc) :
    pathLoss K Rc alphaL alphaN r = K * r ^ (-alphaL) := by
  simp [pathLoss_def, hr]

/-- Outside the LOS ball ($R_{\mathrm{c}} \le r$), `pathLoss` uses the NLOS exponent `alphaN`. -/
theorem pathLoss_of_le (K Rc alphaL alphaN : ℝ) {r : ℝ} (hr : Rc ≤ r) :
    pathLoss K Rc alphaL alphaN r = K * r ^ (-alphaN) := by
  simp [pathLoss_def, not_lt.mpr hr]

/-- When the LOS ball radius is `Rc = 0`, any nonnegative distance `0 ≤ r` experiences pure NLOS
path loss. -/
theorem pathLoss_zero_radius (K alphaL alphaN : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    pathLoss K 0 alphaL alphaN r = nlosPathLoss K alphaN r :=
  pathLoss_of_le K 0 alphaL alphaN hr

/-- When the LOS and NLOS path-loss exponents coincide (`alphaL = alphaN`), the two-slope path-loss
model reduces identically to `nlosPathLoss`. -/
@[simp, grind =]
theorem pathLoss_same_exponent (K Rc alphaN r : ℝ) :
    pathLoss K Rc alphaN alphaN r = nlosPathLoss K alphaN r := by
  rw [pathLoss_def, nlosPathLoss_def, ite_self]

/-- For `0 < K` and `0 < r`, the path-loss gain `pathLoss K Rc alphaL alphaN r` is strictly
positive. -/
theorem pathLoss_pos {K r : ℝ} (Rc alphaL alphaN : ℝ) (hK : 0 < K) (hr : 0 < r) :
    0 < pathLoss K Rc alphaL alphaN r := by
  rw [pathLoss_def]
  split_ifs <;> positivity

/-- Tail probability $\mathbb{P}(h > t) = \int_t^\infty e^{-h}\,\mathrm{d}h = e^{-t}$ of the
unit-mean exponential Rayleigh fading power gain $h \sim \mathrm{Exp}(1)$ (Appendix A). -/
theorem integral_exp_neg_Ioi_fading (t : ℝ) :
    ∫ h in Ioi t, Real.exp (-h) = Real.exp (-t) :=
  integral_exp_neg_Ioi t

/-- Laplace transform $\mathbb{E}[e^{-s h}] = \int_0^\infty e^{-s h} e^{-h}\,\mathrm{d}h =
\frac{1}{1 + s}$ of a unit-mean exponential Rayleigh fading power gain $h \sim \mathrm{Exp}(1)$
for `0 ≤ s` (used in step (b) of Appendix A). -/
theorem integral_fading_laplace {s : ℝ} (hs : 0 ≤ s) :
    ∫ h in Ioi (0 : ℝ), Real.exp (-s * h) * Real.exp (-h) = 1 / (1 + s) := by
  have h1s : 0 < 1 + s := by linarith
  have hcongr : ∀ h : ℝ, Real.exp (-s * h) * Real.exp (-h) = Real.exp (-(1 + s) * h) := by
    intro h
    rw [← Real.exp_add]
    congr 1
    ring
  simp_rw [hcongr]
  have hderiv : ∀ h ∈ Ici (0 : ℝ),
      HasDerivAt (fun x ↦ -(1 / (1 + s)) * Real.exp (-(1 + s) * x))
        (Real.exp (-(1 + s) * h)) h := by
    intro h _
    have hlin : HasDerivAt (fun x : ℝ ↦ -(1 + s) * x) (-(1 + s)) h := by
      simpa using (hasDerivAt_id h).const_mul (-(1 + s))
    have hexp := hlin.exp.const_mul (-(1 / (1 + s)))
    convert hexp using 1
    have hne : 1 + s ≠ 0 := h1s.ne'
    field_simp [hne]
  have hnn : ∀ h ∈ Ioi (0 : ℝ), 0 ≤ Real.exp (-(1 + s) * h) := fun _ _ ↦ (Real.exp_pos _).le
  have htend : Tendsto (fun x ↦ -(1 / (1 + s)) * Real.exp (-(1 + s) * x)) atTop (𝓝 (0 : ℝ)) := by
    rw [show (0 : ℝ) = -(1 / (1 + s)) * 0 by ring]
    refine Tendsto.const_mul _ (Real.tendsto_exp_atBot.comp ?_)
    have hmul : Tendsto (fun x : ℝ ↦ (1 + s) * x) atTop atTop :=
      Tendsto.const_mul_atTop h1s tendsto_id
    exact (tendsto_neg_atTop_atBot.comp hmul).congr fun x ↦ by dsimp; ring
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnn htend]
  simp

/-- Thermal receiver noise power $\sigma^2 = W N_0$, where `W` is the carrier bandwidth and `N0` is
the noise spectral density. -/
def noisePower (W N0 : ℝ) : ℝ := W * N0

/-- Defining equation for `noisePower`. -/
theorem noisePower_def (W N0 : ℝ) : noisePower W N0 = W * N0 := (rfl)

/-- Downlink signal-to-interference-plus-noise ratio
$$\mathsf{SINR}_{n,k} = \frac{P G_0(n,k) h_{X_0} l(|X_0|)}{\sigma^2 + I_{n,k}}$$
at the typical mobile terminal. -/
def downlinkSINR (P G0 hX0 pathLossVal sigmaSq interference : ℝ) : ℝ :=
  P * G0 * hX0 * pathLossVal / (sigmaSq + interference)

/-- Defining equation for `downlinkSINR`. -/
theorem downlinkSINR_def (P G0 hX0 pathLossVal sigmaSq interference : ℝ) :
    downlinkSINR P G0 hX0 pathLossVal sigmaSq interference =
      P * G0 * hX0 * pathLossVal / (sigmaSq + interference) :=
  (rfl)

/-- For positive signal factors and positive total noise-plus-interference, `downlinkSINR` is
strictly positive. -/
theorem downlinkSINR_pos {P G0 hX0 pathLossVal sigmaSq interference : ℝ}
    (hP : 0 < P) (hG0 : 0 < G0) (hh : 0 < hX0) (hl : 0 < pathLossVal)
    (hdenom : 0 < sigmaSq + interference) :
    0 < downlinkSINR P G0 hX0 pathLossVal sigmaSq interference := by
  rw [downlinkSINR_def]
  positivity

/-- Probability $p_{\mathrm{mm}} = \frac{\varphi_n \varphi_k}{4\pi^2}$ that an interfering BS
(with $2^n$ beams) and the typical MT (with $2^k$ beams) are aligned main-lobe to main-lobe. -/
def interfGainProbMM (n k : ℕ) : ℝ :=
  beamwidth n * beamwidth k / (4 * Real.pi ^ 2)

/-- Defining equation for `interfGainProbMM`. -/
theorem interfGainProbMM_def (n k : ℕ) :
    interfGainProbMM n k = beamwidth n * beamwidth k / (4 * Real.pi ^ 2) :=
  (rfl)

/-- Probability $p_{\mathrm{ms}} = \frac{\varphi_n (2\pi - \varphi_k)}{4\pi^2}$ that an interfering
BS points its main lobe towards the typical MT's side lobe. -/
def interfGainProbMS (n k : ℕ) : ℝ :=
  beamwidth n * (2 * Real.pi - beamwidth k) / (4 * Real.pi ^ 2)

/-- Defining equation for `interfGainProbMS`. -/
theorem interfGainProbMS_def (n k : ℕ) :
    interfGainProbMS n k = beamwidth n * (2 * Real.pi - beamwidth k) / (4 * Real.pi ^ 2) :=
  (rfl)

/-- Probability $p_{\mathrm{sm}} = \frac{(2\pi - \varphi_n) \varphi_k}{4\pi^2}$ that an interfering
BS points its side lobe towards the typical MT's main lobe. -/
def interfGainProbSM (n k : ℕ) : ℝ :=
  (2 * Real.pi - beamwidth n) * beamwidth k / (4 * Real.pi ^ 2)

/-- Defining equation for `interfGainProbSM`. -/
theorem interfGainProbSM_def (n k : ℕ) :
    interfGainProbSM n k = (2 * Real.pi - beamwidth n) * beamwidth k / (4 * Real.pi ^ 2) :=
  (rfl)

/-- Probability $p_{\mathrm{ss}} = \frac{(2\pi - \varphi_n)(2\pi - \varphi_k)}{4\pi^2}$ that an
interfering BS and the typical MT interact side-lobe to side-lobe. -/
def interfGainProbSS (n k : ℕ) : ℝ :=
  (2 * Real.pi - beamwidth n) * (2 * Real.pi - beamwidth k) / (4 * Real.pi ^ 2)

/-- Defining equation for `interfGainProbSS`. -/
theorem interfGainProbSS_def (n k : ℕ) :
    interfGainProbSS n k =
      (2 * Real.pi - beamwidth n) * (2 * Real.pi - beamwidth k) / (4 * Real.pi ^ 2) :=
  (rfl)

/-- Exact closed form $p_{\mathrm{mm}} = \frac{1}{2^n 2^k}$ for the main-main interfering gain
probability. -/
theorem interfGainProbMM_eq (n k : ℕ) :
    interfGainProbMM n k = 1 / ((2 : ℝ) ^ n * (2 : ℝ) ^ k) := by
  rw [interfGainProbMM_def, beamwidth_def, beamwidth_def]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hpi]
  ring

/-- Exact closed form $p_{\mathrm{ms}} = \frac{1}{2^n}\left(1 - \frac{1}{2^k}\right)$ for the
main-side interfering gain probability. -/
theorem interfGainProbMS_eq (n k : ℕ) :
    interfGainProbMS n k = (1 / (2 : ℝ) ^ n) * (1 - 1 / (2 : ℝ) ^ k) := by
  rw [interfGainProbMS_def, beamwidth_def, beamwidth_def]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hpi]
  ring

/-- Exact closed form $p_{\mathrm{sm}} = \left(1 - \frac{1}{2^n}\right)\frac{1}{2^k}$ for the
side-main interfering gain probability. -/
theorem interfGainProbSM_eq (n k : ℕ) :
    interfGainProbSM n k = (1 - 1 / (2 : ℝ) ^ n) * (1 / (2 : ℝ) ^ k) := by
  rw [interfGainProbSM_def, beamwidth_def, beamwidth_def]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hpi]
  ring

/-- Exact closed form
$p_{\mathrm{ss}} = \left(1 - \frac{1}{2^n}\right)\left(1 - \frac{1}{2^k}\right)$ for the side-side
interfering gain probability. -/
theorem interfGainProbSS_eq (n k : ℕ) :
    interfGainProbSS n k = (1 - 1 / (2 : ℝ) ^ n) * (1 - 1 / (2 : ℝ) ^ k) := by
  rw [interfGainProbSS_def, beamwidth_def, beamwidth_def]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hpi]
  ring

/-- The main-main interfering gain probability $p_{\mathrm{mm}}$ is strictly positive. -/
theorem interfGainProbMM_pos (n k : ℕ) : 0 < interfGainProbMM n k := by
  rw [interfGainProbMM_def]
  have := beamwidth_pos n
  have := beamwidth_pos k
  positivity

/-- The main-side interfering gain probability $p_{\mathrm{ms}}$ is nonnegative. -/
theorem interfGainProbMS_nonneg (n k : ℕ) : 0 ≤ interfGainProbMS n k := by
  rw [interfGainProbMS_def]
  have := beamwidth_pos n
  have := sub_nonneg.mpr (beamwidth_le_two_pi k)
  positivity

/-- The side-main interfering gain probability $p_{\mathrm{sm}}$ is nonnegative. -/
theorem interfGainProbSM_nonneg (n k : ℕ) : 0 ≤ interfGainProbSM n k := by
  rw [interfGainProbSM_def]
  have := sub_nonneg.mpr (beamwidth_le_two_pi n)
  have := beamwidth_pos k
  positivity

/-- The side-side interfering gain probability $p_{\mathrm{ss}}$ is nonnegative. -/
theorem interfGainProbSS_nonneg (n k : ℕ) : 0 ≤ interfGainProbSS n k := by
  rw [interfGainProbSS_def]
  have := sub_nonneg.mpr (beamwidth_le_two_pi n)
  have := sub_nonneg.mpr (beamwidth_le_two_pi k)
  positivity

/-- The four interfering-link antenna gain probabilities sum to `1`. -/
@[simp, grind =]
theorem sum_interfGainProb (n k : ℕ) :
    interfGainProbMM n k + interfGainProbMS n k + interfGainProbSM n k +
      interfGainProbSS n k = 1 := by
  unfold interfGainProbMM interfGainProbMS interfGainProbSM interfGainProbSS
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hpi]
  ring

/-- Each interfering-link antenna gain probability is at most `1`. -/
theorem interfGainProbMM_le_one (n k : ℕ) : interfGainProbMM n k ≤ 1 := by
  linarith [interfGainProbMS_nonneg n k, interfGainProbSM_nonneg n k,
    interfGainProbSS_nonneg n k, sum_interfGainProb n k]

/-- The main-side interfering gain probability $p_{\mathrm{ms}}$ is at most `1`. -/
theorem interfGainProbMS_le_one (n k : ℕ) : interfGainProbMS n k ≤ 1 := by
  linarith [interfGainProbMM_pos n k, interfGainProbSM_nonneg n k,
    interfGainProbSS_nonneg n k, sum_interfGainProb n k]

/-- The side-main interfering gain probability $p_{\mathrm{sm}}$ is at most `1`. -/
theorem interfGainProbSM_le_one (n k : ℕ) : interfGainProbSM n k ≤ 1 := by
  linarith [interfGainProbMM_pos n k, interfGainProbMS_nonneg n k,
    interfGainProbSS_nonneg n k, sum_interfGainProb n k]

/-- The side-side interfering gain probability $p_{\mathrm{ss}}$ is at most `1`. -/
theorem interfGainProbSS_le_one (n k : ℕ) : interfGainProbSS n k ≤ 1 := by
  linarith [interfGainProbMM_pos n k, interfGainProbMS_nonneg n k,
    interfGainProbSM_nonneg n k, sum_interfGainProb n k]

/-! ### Section VI: Poisson–Voronoi Cell Area, Cell Radius, and Inter-Site Distance -/

/-- Average area $1/\lambda$ of a typical Poisson–Voronoi cell in a homogeneous planar BS point
process of intensity `lam`. -/
def avgCellArea (lam : ℝ) : ℝ := 1 / lam

/-- Defining equation for `avgCellArea`. -/
theorem avgCellArea_def (lam : ℝ) : avgCellArea lam = 1 / lam := (rfl)

/-- Equivalent circular cell radius $r_{\mathrm{cell}} = 1 / \sqrt{\pi\lambda}$ of a disk having
area equal to the average Poisson–Voronoi cell area $1/\lambda$. -/
def avgCellRadius (lam : ℝ) : ℝ := 1 / Real.sqrt (Real.pi * lam)

/-- Defining equation for `avgCellRadius`. -/
theorem avgCellRadius_def (lam : ℝ) :
    avgCellRadius lam = 1 / Real.sqrt (Real.pi * lam) :=
  (rfl)

/-- Average inter-site distance $\mathrm{ISD} = 2 r_{\mathrm{cell}} = 2 / \sqrt{\pi\lambda}$
between neighboring base stations as a function of the PPP intensity `lam` (Section VI). -/
def interSiteDistance (lam : ℝ) : ℝ := 2 / Real.sqrt (Real.pi * lam)

/-- Defining equation for `interSiteDistance`. -/
theorem interSiteDistance_def (lam : ℝ) :
    interSiteDistance lam = 2 / Real.sqrt (Real.pi * lam) :=
  (rfl)

/-- Inverse parameterization $\lambda(\mathrm{ISD}) = \frac{4}{\pi\,\mathrm{ISD}^2}$ expressing the
base-station PPP intensity as a function of the inter-site distance `isd`. -/
def intensityOfISD (isd : ℝ) : ℝ := 4 / (Real.pi * isd ^ 2)

/-- Defining equation for `intensityOfISD`. -/
theorem intensityOfISD_def (isd : ℝ) :
    intensityOfISD isd = 4 / (Real.pi * isd ^ 2) :=
  (rfl)

/-- The inter-site distance is twice the equivalent circular cell radius:
$\mathrm{ISD} = 2 r_{\mathrm{cell}}$. -/
theorem interSiteDistance_eq_two_mul_avgCellRadius (lam : ℝ) :
    interSiteDistance lam = 2 * avgCellRadius lam := by
  rw [interSiteDistance_def, avgCellRadius_def]
  ring

/-- For `0 < lam`, the disk of radius `avgCellRadius lam` has area $\pi r_{\mathrm{cell}}^2$ equal
to `avgCellArea lam = 1 / lam`. -/
theorem pi_mul_avgCellRadius_sq {lam : ℝ} (hlam : 0 < lam) :
    Real.pi * avgCellRadius lam ^ 2 = avgCellArea lam := by
  rw [avgCellRadius_def, avgCellArea_def, div_pow, one_pow,
    Real.sq_sqrt (mul_pos Real.pi_pos hlam).le]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hpi]

/-- For `0 < isd`, `interSiteDistance` is a left inverse to `intensityOfISD`. -/
@[simp, grind =]
theorem interSiteDistance_intensityOfISD {isd : ℝ} (hisd : 0 < isd) :
    interSiteDistance (intensityOfISD isd) = isd := by
  rw [interSiteDistance_def, intensityOfISD_def]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hisd_ne : isd ≠ 0 := hisd.ne'
  have hmul : Real.pi * (4 / (Real.pi * isd ^ 2)) = (2 / isd) ^ 2 := by
    field_simp [hpi, hisd_ne]
    ring
  rw [hmul, Real.sqrt_sq (by positivity)]
  field_simp [hisd_ne]

/-- For `0 < lam`, `intensityOfISD` is a left inverse to `interSiteDistance`. -/
@[simp, grind =]
theorem intensityOfISD_interSiteDistance {lam : ℝ} (hlam : 0 < lam) :
    intensityOfISD (interSiteDistance lam) = lam := by
  rw [intensityOfISD_def, interSiteDistance_def, div_pow,
    Real.sq_sqrt (mul_pos Real.pi_pos hlam).le]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hlam_ne : lam ≠ 0 := hlam.ne'
  field_simp [hpi, hlam_ne]
  ring

/-- The inter-site distance $\lambda \mapsto 2 / \sqrt{\pi\lambda}$ is strictly decreasing on
$(0, \infty)$. -/
theorem interSiteDistance_strictAntiOn : StrictAntiOn interSiteDistance (Ioi 0) := by
  intro a ha b hb hab
  rw [interSiteDistance_def, interSiteDistance_def]
  have hpi : 0 < Real.pi := Real.pi_pos
  have ha' : 0 < Real.sqrt (Real.pi * a) := Real.sqrt_pos.mpr (mul_pos hpi ha)
  have hlt : Real.sqrt (Real.pi * a) < Real.sqrt (Real.pi * b) :=
    Real.sqrt_lt_sqrt (mul_pos hpi ha).le (mul_lt_mul_of_pos_left hab hpi)
  exact div_lt_div_of_pos_left two_pos ha' hlt

/-- The intensity parameterization $\mathrm{ISD} \mapsto 4 / (\pi\,\mathrm{ISD}^2)$ is strictly
decreasing on $(0, \infty)$. -/
theorem intensityOfISD_strictAntiOn : StrictAntiOn intensityOfISD (Ioi 0) := by
  intro a ha b hb hab
  rw [intensityOfISD_def, intensityOfISD_def]
  have hpi : 0 < Real.pi := Real.pi_pos
  have ha_pos : 0 < a := ha
  have hsq : a ^ 2 < b ^ 2 := pow_lt_pow_left₀ hab ha_pos.le (by norm_num)
  exact div_lt_div_of_pos_left (by norm_num) (mul_pos hpi (sq_pos_of_pos ha_pos))
    (mul_lt_mul_of_pos_left hsq hpi)

/-- **Planar Poisson–Voronoi typical cell area bridge.** For a homogeneous Poisson random measure
`N` on the Euclidean plane `EuclideanSpace ℝ (Fin 2)` with positive intensity `rate • volume`
(`0 < rate`) and any point `x`, the expected area of the typical Poisson–Voronoi cell
`Metric.voronoiCell (N ω + Measure.dirac x).support x` equals `avgCellArea (rate : ℝ)`. -/
theorem integral_volumeReal_voronoiCell_eq_avgCellArea {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {rate : ℝ≥0}
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N
      ((rate : ℝ≥0∞) • (volume : Measure (EuclideanSpace ℝ (Fin 2)))))
    (hrate : 0 < rate) (x : EuclideanSpace ℝ (Fin 2)) :
    ∫ ω, volume.real (Metric.voronoiCell (N ω + Measure.dirac x).support x) ∂P =
      avgCellArea (rate : ℝ) := by
  rw [integral_volumeReal_voronoiCell_support_add_dirac_fin_two hN hrate x, avgCellArea_def,
    one_div]

end Papers.arxiv_2012_03181

end
