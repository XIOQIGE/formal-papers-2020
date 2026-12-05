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

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Beam (Re)Selection Intensities, Time-of-Stay, and 5G NR Measurement Overheads

This module formalizes Section IV and Appendix B
of Kalamkar, Baccelli, Abinader, Marcano Fani, and Uzeda Garcia,
*Beam Management in 5G: A Stochastic Geometry Analysis* (`arXiv:2012.03181v1`), under standard
Lean axioms.

## Mathematical Overview

1. **Beam Selection during BS Handovers (Section IV-A)**:
   For a homogeneous planar Poisson–Voronoi tessellation of base station (BS) intensity
   $\lambda > 0$, the linear spatial intensity of cell boundary crossings along a straight line is
   $\mu_{\mathrm{s,c}} = \frac{4\sqrt{\lambda}}{\pi}$, and the time intensity of BS handovers for a
   mobile terminal (MT) moving at speed $v$ is
   $$\mu_{\mathrm{c}} = \frac{4\sqrt{\lambda}}{\pi} v.$$

2. **Geometry-Based Beam Reselection Within the Cell (Section IV-B and Appendix B)**:
   We formalize the complete geometric-probabilistic derivation in Appendix B of the linear and time
   intensities of geometry-based beam reselections:
   - For a BS at $z = (x, y) \in \mathbb{R}^2$ whose beam boundary line makes angle
     $\theta \in (0, \pi)$ with the MT trajectory along the $x$-axis, the beam boundary crosses the
     $x$-axis at $\omega(z) = (x + y / \tan\theta, 0)$ at squared Euclidean distance
     $$\|z - \omega(z)\|^2 = \left(\frac{y}{\tan\theta}\right)^2 + y^2 = \frac{y^2}{\sin^2\theta}.$$
   - Under the Palm distribution at $z$, the crossing point $\omega(z)$ lies in the Voronoi cell
     $V_\Phi(z)$ if and only if the open disk $B(\omega(z), \|z - \omega(z)\|)$ contains no other BS
     of $\Phi$, which has Palm void probability
     $$\mathbb{P}_z(\omega(z) \in V_\Phi(z)) =
       \exp\!\left(-\frac{\lambda\pi y^2}{\sin^2\theta}\right),$$
     bridged directly to `Metric.voronoiCell (N ω + Measure.dirac z).support z` for a planar
     `TauCeti.Probability.IsPoissonRandomMeasure`.
   - The crossing occurs in $[0, \ell]$ if and only if $z = (x, y)$ belongs to the slanted strip
     $\mathcal{S} = \{(x, y) : -y / \tan\theta \le x \le \ell - y / \tan\theta\}$. Integrating over
     $\mathcal{S}$ via the Gaussian integral yields the conditional Campbell expectation
     $$\mathbb{E}[\Psi[0, \ell] \mid \theta] =
       \lambda \int_{-\infty}^\infty \int_{-y/\tan\theta}^{\ell - y/\tan\theta}
         \exp\!\left(-\frac{\lambda\pi y^2}{\sin^2\theta}\right)\mathrm{d}x\,\mathrm{d}y
       = \ell\sqrt{\lambda}\,|\sin\theta|.$$
   - Averaging over $\theta \sim \mathrm{Unif}[0, \pi]$ gives the two-beam linear crossing intensity
     $\frac{1}{\pi}\int_0^\pi \sqrt{\lambda}\,|\sin\theta|\,\mathrm{d}\theta =
     \frac{2\sqrt{\lambda}}{\pi}$, and superimposing over the $2^{n-1}$ diametral beam boundaries of
     a $2^n$-beam BS yields
     $$\mu_{\mathrm{s,b}}(n) = 2^{n-1}\frac{2\sqrt{\lambda}}{\pi} = \frac{2^n\sqrt{\lambda}}{\pi},
       \qquad \mu_{\mathrm{t,b}}(n) = \frac{2^n\sqrt{\lambda}}{\pi} v.$$

3. **Effective Beam Reselection Intensity and Time-of-Stay (Section IV-B)**:
   Accounting for synchronization signal block (SSB) burst periodicity $\tau$, we formalize the
   effective beam reselection intensity
   $$\mu_{\mathrm{b}}(n) = \frac{1}{\max(\tau, 1/\mu_{\mathrm{t,b}}(n))},$$
   the geometry-based time-of-stay
   $$T_{\mathrm{st}}(n) = \frac{1}{\mu_{\mathrm{t,b}}(n)} = \frac{\pi}{2^n\sqrt{\lambda}\,v},$$
   the effective time-of-stay
   $$T_{\mathrm{eff,st}}(n) = \frac{1}{\mu_{\mathrm{b}}(n)} =
     \max\!\left(\tau, \frac{1}{\mu_{\mathrm{t,b}}(n)}\right),$$
   and their regime reductions for small and large SSB periodicity $\tau$.

4. **Time Overheads due to Beam (Re)Selection (Section IV-C)**:
   Given intra-cell beam alignment delay $T_{\mathrm{b}}$ and BS handover delay $T_{\mathrm{c}}$ for
   an MT with $2^k$ directional beams (antenna panels), we formalize the three 3GPP multi-panel user
   equipment (MPUE) time-overhead regimes:
   - *Limited overhead* (MPUE-Assumption #3, dedicated baseband chain per panel):
     $T_{\mathrm{o}}^{\mathrm{lim}}(n) = \mu_{\mathrm{b}}(n) T_{\mathrm{b}} +
     \mu_{\mathrm{c}} T_{\mathrm{c}}$.
   - *Full overhead* (MPUE-Assumption #1, single shared baseband chain):
     $T_{\mathrm{o}}^{\mathrm{full}}(n, k) = 2^k(\mu_{\mathrm{b}}(n) T_{\mathrm{b}} +
     \mu_{\mathrm{c}} T_{\mathrm{c}})$.
   - *Probabilistic beam switch*:
     $T_{\mathrm{o}}^{\mathrm{prob}}(n, k) = 2^k \mu_{\mathrm{b}}(n) T_{\mathrm{b}} +
     (p_{\mathrm{sw}} 2^k + 1 - p_{\mathrm{sw}})\mu_{\mathrm{c}} T_{\mathrm{c}}$
     with Delaunay angular switch probability
     $p_{\mathrm{sw}}(k) = \frac{2^k}{\pi}\sin\frac{\pi}{2^k}$, establishing the sandwich ordering
     $T_{\mathrm{o}}^{\mathrm{lim}}(n) \le T_{\mathrm{o}}^{\mathrm{prob}}(n, k) \le
     T_{\mathrm{o}}^{\mathrm{full}}(n, k)$ (with strict inequality for $k \ge 1$).

## Main declarations

- Section IV-A (BS handover intensities):
  - `Papers.«arxiv-2012.03181».linearCellHandoverIntensity`,
    `Papers.«arxiv-2012.03181».cellHandoverIntensity`,
    `Papers.«arxiv-2012.03181».cellHandoverIntensity_eq_mul_speed`
- Section IV-B and Appendix B (Geometry-based beam reselection and Campbell strip integration):
  - `Papers.«arxiv-2012.03181».beamBoundaryCrossingX`,
    `Papers.«arxiv-2012.03181».beamBoundaryCrossingDistSq`,
    `Papers.«arxiv-2012.03181».beamBoundaryCrossingDistSq_eq_div_sin_sq`,
    `Papers.«arxiv-2012.03181».sqrt_beamBoundaryCrossingDistSq`
  - `Papers.«arxiv-2012.03181».palmVoronoiCrossingProb`,
    `Papers.«arxiv-2012.03181».palmVoronoiCrossingProb_eq_nearestBSDistSurvival`,
    `Papers.«arxiv-2012.03181».toReal_palmVoronoiCell_crossing_eq_palmVoronoiCrossingProb`
  - `Papers.«arxiv-2012.03181».inBeamCrossingStrip`,
    `Papers.«arxiv-2012.03181».inBeamCrossingStrip_iff_crossing_mem_Icc`,
    `Papers.«arxiv-2012.03181».integral_strip_palmVoronoiCrossingProb`,
    `Papers.«arxiv-2012.03181».campbellStripCrossingExpectation_eq`,
    `Papers.«arxiv-2012.03181».avgCampbellStripCrossingExpectation_eq`,
    `Papers.«arxiv-2012.03181».twoBeamLinearReselectionIntensity_eq`
  - `Papers.«arxiv-2012.03181».geomBeamReselectionIntensity`,
    `Papers.«arxiv-2012.03181».geomBeamReselectionIntensity_eq_linear_mul_speed`,
    `Papers.«arxiv-2012.03181».superposition_linearBeamReselectionIntensity`,
    `Papers.«arxiv-2012.03181».superposition_geomBeamReselectionIntensity`
- Section IV-B (Effective intensity and time-of-stay):
  - `Papers.«arxiv-2012.03181».effBeamReselectionIntensity`,
    `Papers.«arxiv-2012.03181».effBeamReselectionIntensity_eq_min`
  - `Papers.«arxiv-2012.03181».geomTimeOfStay`,
    `Papers.«arxiv-2012.03181».geomTimeOfStay_eq_inv_geomBeamReselectionIntensity`,
    `Papers.«arxiv-2012.03181».geomTimeOfStay_eq_avgBeamBoundaryDist_div_speed`
  - `Papers.«arxiv-2012.03181».effTimeOfStay`,
    `Papers.«arxiv-2012.03181».effTimeOfStay_eq_inv_effBeamReselectionIntensity`,
    `Papers.«arxiv-2012.03181».effTimeOfStay_eq_max_geomTimeOfStay`,
    `Papers.«arxiv-2012.03181».effTimeOfStay_eq_geomTimeOfStay_of_le`,
    `Papers.«arxiv-2012.03181».effBeamReselectionIntensity_eq_geom_of_le`,
    `Papers.«arxiv-2012.03181».effTimeOfStay_eq_tau_of_ge`
- Section IV-C (Time overheads and probabilistic beam switching):
  - `Papers.«arxiv-2012.03181».limitedTimeOverhead`,
    `Papers.«arxiv-2012.03181».fullTimeOverhead`,
    `Papers.«arxiv-2012.03181».fullTimeOverhead_eq_two_pow_mul_limitedTimeOverhead`
  - `Papers.«arxiv-2012.03181».beamSwitchProb`,
    `Papers.«arxiv-2012.03181».literalBeamSwitchProb`,
    `Papers.«arxiv-2012.03181».literalBeamSwitchProb_four_neg`
  - `Papers.«arxiv-2012.03181».genProbTimeOverhead`,
    `Papers.«arxiv-2012.03181».probTimeOverhead`,
    `Papers.«arxiv-2012.03181».fullTimeOverhead_sub_probTimeOverhead`,
    `Papers.«arxiv-2012.03181».limitedTimeOverhead_le_probTimeOverhead`,
    `Papers.«arxiv-2012.03181».probTimeOverhead_le_fullTimeOverhead`,
    `Papers.«arxiv-2012.03181».probTimeOverhead_lt_fullTimeOverhead`

## Source correspondence

- `beam_management.tex`:
  - Section IV-A (lines 359–364, linear and time intensity of BS handovers):
    `Papers.«arxiv-2012.03181».linearCellHandoverIntensity`,
    `Papers.«arxiv-2012.03181».cellHandoverIntensity`,
    `Papers.«arxiv-2012.03181».cellHandoverIntensity_eq_mul_speed`.
  - Section IV-B (Theorem 2, Equation (16), lines 372–385) and
    Appendix B (Equations (29)–(33), lines 778–855):
    `Papers.«arxiv-2012.03181».beamBoundaryCrossingX`,
    `Papers.«arxiv-2012.03181».beamBoundaryCrossingDistSq`,
    `Papers.«arxiv-2012.03181».beamBoundaryCrossingDistSq_eq_div_sin_sq`,
    `Papers.«arxiv-2012.03181».sqrt_beamBoundaryCrossingDistSq`,
    `Papers.«arxiv-2012.03181».palmVoronoiCrossingProb`,
    `Papers.«arxiv-2012.03181».palmVoronoiCrossingProb_eq_nearestBSDistSurvival`,
    `Papers.«arxiv-2012.03181».toReal_palmVoronoiCell_crossing_eq_palmVoronoiCrossingProb`,
    `Papers.«arxiv-2012.03181».inBeamCrossingStrip`,
    `Papers.«arxiv-2012.03181».inBeamCrossingStrip_iff_crossing_mem_Icc`,
    `Papers.«arxiv-2012.03181».integral_strip_palmVoronoiCrossingProb`,
    `Papers.«arxiv-2012.03181».campbellStripCrossingExpectation_eq`,
    `Papers.«arxiv-2012.03181».avgCampbellStripCrossingExpectation_eq`,
    `Papers.«arxiv-2012.03181».twoBeamLinearReselectionIntensity_eq`,
    `Papers.«arxiv-2012.03181».geomBeamReselectionIntensity`,
    `Papers.«arxiv-2012.03181».geomBeamReselectionIntensity_eq_linear_mul_speed`,
    `Papers.«arxiv-2012.03181».superposition_linearBeamReselectionIntensity`,
    `Papers.«arxiv-2012.03181».superposition_geomBeamReselectionIntensity`.
  - Section IV-B (Equations (17)–(19),
    lines 386–412, effective intensity and time-of-stay):
    `Papers.«arxiv-2012.03181».effBeamReselectionIntensity`,
    `Papers.«arxiv-2012.03181».effBeamReselectionIntensity_eq_min`,
    `Papers.«arxiv-2012.03181».geomTimeOfStay`,
    `Papers.«arxiv-2012.03181».geomTimeOfStay_eq_inv_geomBeamReselectionIntensity`,
    `Papers.«arxiv-2012.03181».geomTimeOfStay_eq_avgBeamBoundaryDist_div_speed`,
    `Papers.«arxiv-2012.03181».effTimeOfStay`,
    `Papers.«arxiv-2012.03181».effTimeOfStay_eq_inv_effBeamReselectionIntensity`,
    `Papers.«arxiv-2012.03181».effTimeOfStay_eq_max_geomTimeOfStay`,
    `Papers.«arxiv-2012.03181».effTimeOfStay_eq_geomTimeOfStay_of_le`,
    `Papers.«arxiv-2012.03181».effBeamReselectionIntensity_eq_geom_of_le`,
    `Papers.«arxiv-2012.03181».effTimeOfStay_eq_tau_of_ge`.
  - Section IV-C (Equations (20)–(23), lines 414–460):
    `Papers.«arxiv-2012.03181».limitedTimeOverhead`,
    `Papers.«arxiv-2012.03181».fullTimeOverhead`,
    `Papers.«arxiv-2012.03181».fullTimeOverhead_eq_two_pow_mul_limitedTimeOverhead`,
    `Papers.«arxiv-2012.03181».beamSwitchProb`,
    `Papers.«arxiv-2012.03181».literalBeamSwitchProb`,
    `Papers.«arxiv-2012.03181».literalBeamSwitchProb_four_neg`,
    `Papers.«arxiv-2012.03181».genProbTimeOverhead`,
    `Papers.«arxiv-2012.03181».probTimeOverhead`,
    `Papers.«arxiv-2012.03181».fullTimeOverhead_sub_probTimeOverhead`,
    `Papers.«arxiv-2012.03181».limitedTimeOverhead_le_probTimeOverhead`,
    `Papers.«arxiv-2012.03181».probTimeOverhead_le_fullTimeOverhead`,
    `Papers.«arxiv-2012.03181».probTimeOverhead_lt_fullTimeOverhead`.

## Formalization notes

- Section IV-C3 (Equation (22), line 453): the displayed formula for the probability of an MT
  beam switch during a BS handover is printed with inverted fraction factors as
  $p_{\mathrm{sw}} = \frac{\pi}{2^k}\sin\frac{2^k}{\pi}$ (`literalBeamSwitchProb`), whereas
  Corollary 3 of the cited reference [26] (F. Baccelli and S. S.
  Kalamkar, *On point processes defined by angular conditions on Delaunay neighbors in the
  Poisson-Voronoi tessellation*, `arXiv:2010.16116`) and the paper's immediately following
  numerical values $0.637, 0.9, 0.975$ for $2^k = 2, 4, 8$ (line 456) correspond to
  $p_{\mathrm{sw}} = \frac{2^k}{\pi}\sin\frac{\pi}{2^k}$ (`beamSwitchProb`, which evaluates to
  $\frac{2}{\pi} \approx 0.6366$, $\frac{2\sqrt{2}}{\pi} \approx 0.9003$, and
  $\frac{8}{\pi}\sin\frac{\pi}{8} \approx 0.9745$). Indeed, for $k = 4$ ($2^k = 16$ beams), the
  literal printed expression satisfies $\pi < \frac{16}{\pi} < 2\pi$ and is strictly negative
  (`literalBeamSwitchProb_four_neg`), violating $p_{\mathrm{sw}} \in [0, 1]$. We formalize both
  `beamSwitchProb` (proving $0 < p_{\mathrm{sw}}(k) < 1$ for all $k \ge 1$) and
  `literalBeamSwitchProb` (with its $k = 4$ negativity counterexample).
-/

public section

noncomputable section

namespace Papers.arxiv_2012_03181

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### Section IV-A: Beam Selection during BS Handovers -/

/-- Linear spatial intensity $\mu_{\mathrm{s,c}} = \frac{4\sqrt{\lambda}}{\pi}$ of Poisson–Voronoi
cell boundary crossings (BS handovers) per unit length along a straight line in a planar BS Poisson
point process of intensity `lam`. -/
def linearCellHandoverIntensity (lam : ℝ) : ℝ :=
  4 * Real.sqrt lam / Real.pi

/-- Defining equation for `linearCellHandoverIntensity`. -/
theorem linearCellHandoverIntensity_def (lam : ℝ) :
    linearCellHandoverIntensity lam = 4 * Real.sqrt lam / Real.pi :=
  (rfl)

/-- Time intensity $\mu_{\mathrm{c}} = \frac{4\sqrt{\lambda}}{\pi} v$ of BS handovers (cell
boundary crossings per unit time) for a mobile terminal moving at speed `v` through a planar BS
Poisson point process of intensity `lam`. -/
def cellHandoverIntensity (lam v : ℝ) : ℝ :=
  4 * Real.sqrt lam * v / Real.pi

/-- Defining equation for `cellHandoverIntensity`. -/
theorem cellHandoverIntensity_def (lam v : ℝ) :
    cellHandoverIntensity lam v = 4 * Real.sqrt lam * v / Real.pi :=
  (rfl)

/-- The time intensity of BS handovers equals the linear cell boundary crossing intensity multiplied
by the MT speed `v`. -/
theorem cellHandoverIntensity_eq_mul_speed (lam v : ℝ) :
    cellHandoverIntensity lam v = linearCellHandoverIntensity lam * v := by
  rw [cellHandoverIntensity_def, linearCellHandoverIntensity_def]
  ring

/-- The linear cell handover intensity coincides with the linear beam boundary crossing intensity
for `n = 2` ($2^2 = 4$ beams). -/
theorem linearCellHandoverIntensity_eq_linearBeamReselectionIntensity_two (lam : ℝ) :
    linearCellHandoverIntensity lam = linearBeamReselectionIntensity lam 2 := by
  rw [linearCellHandoverIntensity_def, linearBeamReselectionIntensity_def]
  ring

/-- At zero BS intensity (`lam = 0`), the linear cell handover intensity vanishes. -/
@[simp, grind =]
theorem linearCellHandoverIntensity_zero : linearCellHandoverIntensity 0 = 0 := by
  simp [linearCellHandoverIntensity_def]

/-- At zero BS intensity (`lam = 0`), the time intensity of BS handovers vanishes. -/
@[simp, grind =]
theorem cellHandoverIntensity_zero_intensity (v : ℝ) : cellHandoverIntensity 0 v = 0 := by
  simp [cellHandoverIntensity_def]

/-- For a stationary MT (`v = 0`), the time intensity of BS handovers vanishes. -/
@[simp, grind =]
theorem cellHandoverIntensity_zero_speed (lam : ℝ) : cellHandoverIntensity lam 0 = 0 := by
  simp [cellHandoverIntensity_def]

/-- The linear cell handover intensity is always nonnegative. -/
theorem linearCellHandoverIntensity_nonneg (lam : ℝ) :
    0 ≤ linearCellHandoverIntensity lam := by
  rw [linearCellHandoverIntensity_def]
  positivity

/-- For `0 < lam`, the linear cell handover intensity is strictly positive. -/
theorem linearCellHandoverIntensity_pos {lam : ℝ} (hlam : 0 < lam) :
    0 < linearCellHandoverIntensity lam := by
  rw [linearCellHandoverIntensity_def]
  positivity

/-- For nonnegative speed `0 ≤ v`, the time intensity of BS handovers is nonnegative. -/
theorem cellHandoverIntensity_nonneg (lam : ℝ) {v : ℝ} (hv : 0 ≤ v) :
    0 ≤ cellHandoverIntensity lam v := by
  rw [cellHandoverIntensity_def]
  positivity

/-- For `0 < lam` and `0 < v`, the time intensity of BS handovers is strictly positive. -/
theorem cellHandoverIntensity_pos {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v) :
    0 < cellHandoverIntensity lam v := by
  rw [cellHandoverIntensity_def]
  positivity

/-! ### Section IV-B and Appendix B: Geometry-Based Beam Reselection Intensity -/

/-- Horizontal coordinate $\omega(z)_x = x + \frac{y}{\tan\theta}$ at which the beam boundary line
passing through a BS at $z = (x, y)$ at angle `theta` intersects the MT trajectory along the
$x$-axis (Appendix B). -/
def beamBoundaryCrossingX (x y theta : ℝ) : ℝ :=
  x + y / Real.tan theta

/-- Defining equation for `beamBoundaryCrossingX`. -/
theorem beamBoundaryCrossingX_def (x y theta : ℝ) :
    beamBoundaryCrossingX x y theta = x + y / Real.tan theta :=
  (rfl)

/-- When the BS lies on the $x$-axis (`y = 0`), the beam boundary crossing coordinate is `x`. -/
@[simp, grind =]
theorem beamBoundaryCrossingX_zero_y (x theta : ℝ) :
    beamBoundaryCrossingX x 0 theta = x := by
  simp [beamBoundaryCrossingX_def]

/-- Squared Euclidean distance $\|z - \omega(z)\|^2 = (y / \tan\theta)^2 + y^2$ between a BS at
$z = (x, y)$ and its beam boundary crossing point $\omega(z) = (x + y / \tan\theta, 0)$ on the
$x$-axis. -/
def beamBoundaryCrossingDistSq (y theta : ℝ) : ℝ :=
  (y / Real.tan theta) ^ 2 + y ^ 2

/-- Defining equation for `beamBoundaryCrossingDistSq`. -/
theorem beamBoundaryCrossingDistSq_def (y theta : ℝ) :
    beamBoundaryCrossingDistSq y theta = (y / Real.tan theta) ^ 2 + y ^ 2 :=
  (rfl)

/-- When `y = 0`, the squared distance to the beam boundary crossing point vanishes. -/
@[simp, grind =]
theorem beamBoundaryCrossingDistSq_zero_y (theta : ℝ) :
    beamBoundaryCrossingDistSq 0 theta = 0 := by
  simp [beamBoundaryCrossingDistSq_def]

/-- The squared distance between $z = (x, y)$ and $(\omega(z)_x, 0)$ equals
`beamBoundaryCrossingDistSq y theta`. -/
theorem beamBoundaryCrossingDistSq_eq_sub_sq_add_sq (x y theta : ℝ) :
    (beamBoundaryCrossingX x y theta - x) ^ 2 + y ^ 2 = beamBoundaryCrossingDistSq y theta := by
  rw [beamBoundaryCrossingX_def, beamBoundaryCrossingDistSq_def, add_sub_cancel_left]

/-- The squared distance `beamBoundaryCrossingDistSq y theta` is always nonnegative. -/
theorem beamBoundaryCrossingDistSq_nonneg (y theta : ℝ) :
    0 ≤ beamBoundaryCrossingDistSq y theta := by
  rw [beamBoundaryCrossingDistSq_def]
  positivity

/-- Trigonometric simplification $\|z - \omega(z)\|^2 = (y / \tan\theta)^2 + y^2 =
y^2 / \sin^2\theta$ for any angle `theta` with $\sin\theta \ne 0$ (Appendix B). -/
theorem beamBoundaryCrossingDistSq_eq_div_sin_sq (y : ℝ) {theta : ℝ}
    (hsin : Real.sin theta ≠ 0) :
    beamBoundaryCrossingDistSq y theta = y ^ 2 / Real.sin theta ^ 2 := by
  rw [beamBoundaryCrossingDistSq_def, Real.tan_eq_sin_div_cos, div_div_eq_mul_div]
  have hpyth : Real.cos theta ^ 2 + Real.sin theta ^ 2 = 1 := Real.cos_sq_add_sin_sq theta
  calc
    (y * Real.cos theta / Real.sin theta) ^ 2 + y ^ 2 =
        y ^ 2 * (Real.cos theta ^ 2 + Real.sin theta ^ 2) / Real.sin theta ^ 2 := by
      field_simp [hsin]
    _ = y ^ 2 / Real.sin theta ^ 2 := by rw [hpyth, mul_one]

/-- For $\theta \in (0, \pi)$, the Euclidean distance $\sqrt{\|z - \omega(z)\|^2}$ from $z = (x, y)$
to the beam boundary crossing point $\omega(z)$ equals $|y| / \sin\theta$. -/
theorem sqrt_beamBoundaryCrossingDistSq (y : ℝ) {theta : ℝ} (htheta : theta ∈ Ioo 0 Real.pi) :
    Real.sqrt (beamBoundaryCrossingDistSq y theta) = |y| / Real.sin theta := by
  have hsin : 0 < Real.sin theta := Real.sin_pos_of_mem_Ioo htheta
  rw [beamBoundaryCrossingDistSq_eq_div_sin_sq y hsin.ne', Real.sqrt_div (sq_nonneg y),
    Real.sqrt_sq_eq_abs, Real.sqrt_sq hsin.le]

/-- Palm void probability
$$\mathbb{P}_z(\omega(z) \in V_\Phi(z)) = \exp\!\left(-\frac{\lambda\pi y^2}{\sin^2\theta}\right)$$
that the beam boundary crossing point $\omega(z)$ lies in the Poisson–Voronoi cell $V_\Phi(z)$ of a
BS at $z = (x, y)$ (Appendix B). -/
def palmVoronoiCrossingProb (lam y theta : ℝ) : ℝ :=
  Real.exp (-(lam * Real.pi * y ^ 2 / Real.sin theta ^ 2))

/-- Defining equation for `palmVoronoiCrossingProb`. -/
theorem palmVoronoiCrossingProb_def (lam y theta : ℝ) :
    palmVoronoiCrossingProb lam y theta =
      Real.exp (-(lam * Real.pi * y ^ 2 / Real.sin theta ^ 2)) :=
  (rfl)

/-- When `y = 0`, the Palm Voronoi crossing probability equals `1`. -/
@[simp, grind =]
theorem palmVoronoiCrossingProb_zero_y (lam theta : ℝ) :
    palmVoronoiCrossingProb lam 0 theta = 1 := by
  simp [palmVoronoiCrossingProb_def]

/-- At zero BS intensity (`lam = 0`), the Palm Voronoi crossing probability equals `1`. -/
@[simp, grind =]
theorem palmVoronoiCrossingProb_zero_intensity (y theta : ℝ) :
    palmVoronoiCrossingProb 0 y theta = 1 := by
  simp [palmVoronoiCrossingProb_def]

/-- The Palm Voronoi crossing probability is strictly positive for all real parameters. -/
theorem palmVoronoiCrossingProb_pos (lam y theta : ℝ) :
    0 < palmVoronoiCrossingProb lam y theta :=
  Real.exp_pos _

/-- For `0 ≤ lam`, the Palm Voronoi crossing probability never exceeds `1`. -/
theorem palmVoronoiCrossingProb_le_one {lam : ℝ} (hlam : 0 ≤ lam) (y theta : ℝ) :
    palmVoronoiCrossingProb lam y theta ≤ 1 := by
  rw [palmVoronoiCrossingProb_def, Real.exp_le_one_iff]
  have : 0 ≤ lam * Real.pi * y ^ 2 / Real.sin theta ^ 2 := by positivity
  linarith

/-- The Palm Voronoi crossing probability equals the nearest-BS distance survival probability
`nearestBSDistSurvival lam (|y| / Real.sin theta)` at radius $|y| / \sin\theta$. -/
theorem palmVoronoiCrossingProb_eq_nearestBSDistSurvival (lam y theta : ℝ) :
    palmVoronoiCrossingProb lam y theta =
      nearestBSDistSurvival lam (|y| / Real.sin theta) := by
  rw [palmVoronoiCrossingProb_def, nearestBSDistSurvival_def, div_pow, sq_abs]
  congr 1
  ring

/-- **Palm Poisson–Voronoi crossing event bridge.** For a homogeneous Poisson random measure `N` on
`EuclideanSpace ℝ (Fin 2)` with intensity `rate • volume`, a BS location `z`, and a crossing point
`w` at distance `dist w z = |y| / Real.sin theta`, the Palm probability that `w` belongs to the
Voronoi cell `Metric.voronoiCell (N ω + Measure.dirac z).support z` equals
`palmVoronoiCrossingProb (rate : ℝ) y theta`. -/
theorem toReal_palmVoronoiCell_crossing_eq_palmVoronoiCrossingProb {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {rate : ℝ≥0}
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N
      ((rate : ℝ≥0∞) • (volume : Measure (EuclideanSpace ℝ (Fin 2)))))
    (z w : EuclideanSpace ℝ (Fin 2)) (y theta : ℝ)
    (hdist : dist w z = |y| / Real.sin theta) :
    (P {ω | w ∈ Metric.voronoiCell (N ω + Measure.dirac z).support z}).toReal =
      palmVoronoiCrossingProb (rate : ℝ) y theta := by
  have hset : {ω | w ∈ Metric.voronoiCell (N ω + Measure.dirac z).support z} =
      {ω | N ω (Metric.ball w (dist w z)) = 0} := by
    ext ω
    exact mem_voronoiCell_support_add_dirac_self_iff (N ω) z w
  rw [hset, toReal_voidProb_ball_eq_nearestBSDistSurvival hN w dist_nonneg, hdist,
    palmVoronoiCrossingProb_eq_nearestBSDistSurvival]

/-- Slanted strip membership condition
$-\frac{y}{\tan\theta} \le x \le \ell - \frac{y}{\tan\theta}$ characterizing when a BS at
$z = (x, y)$ has its beam boundary crossing point $\omega(z)$ inside the trajectory segment
$[0, \ell]$ (Appendix B). -/
def inBeamCrossingStrip (ell theta x y : ℝ) : Prop :=
  -y / Real.tan theta ≤ x ∧ x ≤ ell - y / Real.tan theta

/-- Defining equivalence for `inBeamCrossingStrip`. -/
theorem inBeamCrossingStrip_def (ell theta x y : ℝ) :
    inBeamCrossingStrip ell theta x y ↔
      -y / Real.tan theta ≤ x ∧ x ≤ ell - y / Real.tan theta :=
  (Iff.rfl)

/-- A BS at $z = (x, y)$ satisfies `inBeamCrossingStrip ell theta x y` if and only if its beam
boundary crossing coordinate `beamBoundaryCrossingX x y theta` lies in $[0, \ell]$. -/
@[simp, grind =]
theorem inBeamCrossingStrip_iff_crossing_mem_Icc (ell theta x y : ℝ) :
    inBeamCrossingStrip ell theta x y ↔ beamBoundaryCrossingX x y theta ∈ Icc 0 ell := by
  rw [inBeamCrossingStrip_def, beamBoundaryCrossingX_def, mem_Icc, neg_div]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Integrating the $x$-independent Palm Voronoi crossing probability across the horizontal strip
slice $[-y / \tan\theta, \ell - y / \tan\theta]$ multiplies it by the segment length `ell`. -/
theorem integral_strip_palmVoronoiCrossingProb (lam ell y theta : ℝ) :
    (∫ _ in (-y / Real.tan theta)..(ell - y / Real.tan theta),
      palmVoronoiCrossingProb lam y theta) =
    ell * palmVoronoiCrossingProb lam y theta := by
  rw [intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- Gaussian integral of `palmVoronoiCrossingProb lam y theta` over $y \in \mathbb{R}$: for
`0 < lam` and $\sin\theta \ne 0$,
$$\int_{-\infty}^\infty \exp\!\left(-\frac{\lambda\pi y^2}{\sin^2\theta}\right)\mathrm{d}y =
  \frac{|\sin\theta|}{\sqrt{\lambda}}.$$ -/
theorem integral_palmVoronoiCrossingProb_univ {lam theta : ℝ} (hlam : 0 < lam)
    (hsin : Real.sin theta ≠ 0) :
    (∫ y : ℝ, palmVoronoiCrossingProb lam y theta) = |Real.sin theta| / Real.sqrt lam := by
  have hcongr : (fun y : ℝ ↦ palmVoronoiCrossingProb lam y theta) =
      fun y : ℝ ↦ Real.exp (-(lam * Real.pi / Real.sin theta ^ 2) * y ^ 2) := by
    ext y
    rw [palmVoronoiCrossingProb_def]
    congr 1
    ring
  rw [hcongr, integral_gaussian (lam * Real.pi / Real.sin theta ^ 2)]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hdiv : Real.pi / (lam * Real.pi / Real.sin theta ^ 2) = Real.sin theta ^ 2 / lam := by
    field_simp [hpi, hsin]
  rw [hdiv, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq_eq_abs]

/-- **Campbell strip integral given beam boundary angle $\theta$ (Appendix B).** For `0 < lam` and
$\sin\theta \ne 0$, the expected number of beam boundary crossings in $[0, \ell]$ conditioned on the
boundary angle $\theta$ evaluates to
$$\lambda \int_{-\infty}^\infty \left(\int_{-y/\tan\theta}^{\ell - y/\tan\theta}
  \exp\!\left(-\frac{\lambda\pi y^2}{\sin^2\theta}\right)\mathrm{d}x\right)\mathrm{d}y =
  \ell\sqrt{\lambda}\,|\sin\theta|.$$ -/
theorem campbellStripCrossingExpectation_eq {lam theta : ℝ} (ell : ℝ) (hlam : 0 < lam)
    (hsin : Real.sin theta ≠ 0) :
    lam * (∫ y : ℝ, ∫ _ in (-y / Real.tan theta)..(ell - y / Real.tan theta),
      palmVoronoiCrossingProb lam y theta) =
    ell * (Real.sqrt lam * |Real.sin theta|) := by
  simp_rw [integral_strip_palmVoronoiCrossingProb, integral_const_mul,
    integral_palmVoronoiCrossingProb_univ hlam hsin]
  have hsqrt : Real.sqrt lam ≠ 0 := (Real.sqrt_pos.mpr hlam).ne'
  have hsq : Real.sqrt lam * Real.sqrt lam = lam := Real.mul_self_sqrt hlam.le
  calc
    lam * (ell * (|Real.sin theta| / Real.sqrt lam)) =
        (Real.sqrt lam * Real.sqrt lam) * (ell * (|Real.sin theta| / Real.sqrt lam)) := by
      rw [hsq]
    _ = ell * (Real.sqrt lam * |Real.sin theta|) := by
      field_simp [hsqrt]

/-- The integral of $|\sin\theta|$ over $[0, \pi]$ equals `2`. -/
theorem integral_abs_sin_zero_pi :
    (∫ theta in (0 : ℝ)..Real.pi, |Real.sin theta|) = 2 := by
  have hcongr : EqOn (fun theta : ℝ ↦ |Real.sin theta|) Real.sin (uIcc 0 Real.pi) := by
    intro theta htheta
    rw [uIcc_of_le Real.pi_pos.le] at htheta
    exact abs_of_nonneg (Real.sin_nonneg_of_mem_Icc htheta)
  rw [intervalIntegral.integral_congr hcongr, integral_sin, Real.cos_zero, Real.cos_pi]
  norm_num

/-- **Unconditional Campbell expectation for a single beam boundary line (Appendix B).** Averaging
the conditional expectation $\ell\sqrt{\lambda}\,|\sin\theta|$ over a uniformly distributed angle
$\theta \in [0, \pi]$ yields $\frac{2\sqrt{\lambda}}{\pi}\ell$. -/
theorem avgCampbellStripCrossingExpectation_eq (lam ell : ℝ) :
    (1 / Real.pi) * (∫ theta in (0 : ℝ)..Real.pi, ell * (Real.sqrt lam * |Real.sin theta|)) =
      (2 * Real.sqrt lam / Real.pi) * ell := by
  simp_rw [← mul_assoc]
  rw [intervalIntegral.integral_const_mul, integral_abs_sin_zero_pi]
  ring

/-- For two beams (`n = 1`, a single diametral beam boundary line), the linear beam reselection
intensity equals $\frac{2\sqrt{\lambda}}{\pi}$. -/
theorem twoBeamLinearReselectionIntensity_eq (lam : ℝ) :
    linearBeamReselectionIntensity lam 1 = 2 * Real.sqrt lam / Real.pi := by
  rw [linearBeamReselectionIntensity_def, pow_one]

/-- Time intensity $\mu_{\mathrm{t,b}}(n) = \frac{2^n\sqrt{\lambda}}{\pi} v$ of geometry-based beam
reselections for a typical MT moving at speed `v` through a planar BS Poisson point process of
intensity `lam` with $2^n$ directional beams. -/
def geomBeamReselectionIntensity (lam v : ℝ) (n : ℕ) : ℝ :=
  (2 : ℝ) ^ n * Real.sqrt lam * v / Real.pi

/-- Defining equation for `geomBeamReselectionIntensity`. -/
theorem geomBeamReselectionIntensity_def (lam v : ℝ) (n : ℕ) :
    geomBeamReselectionIntensity lam v n = (2 : ℝ) ^ n * Real.sqrt lam * v / Real.pi :=
  (rfl)

/-- The time intensity of geometry-based beam reselections equals the linear beam reselection
intensity multiplied by the MT speed `v`. -/
theorem geomBeamReselectionIntensity_eq_linear_mul_speed (lam v : ℝ) (n : ℕ) :
    geomBeamReselectionIntensity lam v n = linearBeamReselectionIntensity lam n * v := by
  rw [geomBeamReselectionIntensity_def, linearBeamReselectionIntensity_def]
  ring

/-- **Superposition of linear beam boundary crossing intensities (Appendix B).** For $2^n$ beams
with `1 ≤ n`, superimposing the two-beam linear crossing intensity $\frac{2\sqrt{\lambda}}{\pi}$
over the `numBeamBoundaries n = 2 ^ (n - 1)` diametral beam boundary lines yields
`linearBeamReselectionIntensity lam n`. -/
theorem superposition_linearBeamReselectionIntensity (lam : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (numBeamBoundaries n : ℝ) * (2 * Real.sqrt lam / Real.pi) =
      linearBeamReselectionIntensity lam n := by
  have hcast : (2 : ℝ) * (numBeamBoundaries n : ℝ) = (2 : ℝ) ^ n := by
    have hnat := two_mul_numBeamBoundaries hn
    rw [numBeams_def] at hnat
    exact_mod_cast hnat
  rw [linearBeamReselectionIntensity_def, ← hcast]
  ring

/-- **Superposition of geometry-based beam reselection time intensities (Section IV-B and
Appendix B).** For `1 ≤ n`, superimposing the per-boundary crossing rate over all $2^{n-1}$ beam
boundaries at speed `v` yields `geomBeamReselectionIntensity lam v n`. -/
theorem superposition_geomBeamReselectionIntensity (lam v : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (numBeamBoundaries n : ℝ) * (2 * Real.sqrt lam / Real.pi) * v =
      geomBeamReselectionIntensity lam v n := by
  rw [superposition_linearBeamReselectionIntensity lam hn,
    geomBeamReselectionIntensity_eq_linear_mul_speed]

/-- At zero BS intensity (`lam = 0`), the geometry-based beam reselection time intensity vanishes.
-/
@[simp, grind =]
theorem geomBeamReselectionIntensity_zero_intensity (v : ℝ) (n : ℕ) :
    geomBeamReselectionIntensity 0 v n = 0 := by
  simp [geomBeamReselectionIntensity_def]

/-- For a stationary MT (`v = 0`), the geometry-based beam reselection time intensity vanishes. -/
@[simp, grind =]
theorem geomBeamReselectionIntensity_zero_speed (lam : ℝ) (n : ℕ) :
    geomBeamReselectionIntensity lam 0 n = 0 := by
  simp [geomBeamReselectionIntensity_def]

/-- For nonnegative speed `0 ≤ v`, the geometry-based beam reselection time intensity is
nonnegative. -/
theorem geomBeamReselectionIntensity_nonneg (lam : ℝ) {v : ℝ} (hv : 0 ≤ v) (n : ℕ) :
    0 ≤ geomBeamReselectionIntensity lam v n := by
  rw [geomBeamReselectionIntensity_def]
  positivity

/-- For `0 < lam` and `0 < v`, the geometry-based beam reselection time intensity is strictly
positive. -/
theorem geomBeamReselectionIntensity_pos {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v) (n : ℕ) :
    0 < geomBeamReselectionIntensity lam v n := by
  rw [geomBeamReselectionIntensity_def]
  positivity

/-- For `n = 2` ($2^2 = 4$ beams), the geometry-based beam reselection time intensity equals the BS
cell handover time intensity $\mu_{\mathrm{c}}$. -/
theorem geomBeamReselectionIntensity_two_eq_cellHandoverIntensity (lam v : ℝ) :
    geomBeamReselectionIntensity lam v 2 = cellHandoverIntensity lam v := by
  rw [geomBeamReselectionIntensity_def, cellHandoverIntensity_def]
  ring

/-! ### Section IV-B: Effective Beam Reselection Intensity and Time-of-Stay -/

/-- Effective time intensity of beam reselection
$$\mu_{\mathrm{b}}(n) = \frac{1}{\max\!\left(\tau, \frac{1}{\mu_{\mathrm{t,b}}(n)}\right)}$$
accounting for geometry-based beam reselections skipped between consecutive SSB bursts of
periodicity `tau`. -/
def effBeamReselectionIntensity (lam v tau : ℝ) (n : ℕ) : ℝ :=
  1 / max tau (1 / geomBeamReselectionIntensity lam v n)

/-- Defining equation for `effBeamReselectionIntensity`. -/
theorem effBeamReselectionIntensity_def (lam v tau : ℝ) (n : ℕ) :
    effBeamReselectionIntensity lam v tau n =
      1 / max tau (1 / geomBeamReselectionIntensity lam v n) :=
  (rfl)

/-- For nonnegative speed `0 ≤ v`, the effective beam reselection intensity is nonnegative. -/
theorem effBeamReselectionIntensity_nonneg (lam : ℝ) {v : ℝ} (tau : ℝ) (hv : 0 ≤ v) (n : ℕ) :
    0 ≤ effBeamReselectionIntensity lam v tau n := by
  rw [effBeamReselectionIntensity_def]
  have h0 : 0 ≤ 1 / geomBeamReselectionIntensity lam v n :=
    one_div_nonneg.mpr (geomBeamReselectionIntensity_nonneg lam hv n)
  have hmax : 0 ≤ max tau (1 / geomBeamReselectionIntensity lam v n) :=
    h0.trans (le_max_right _ _)
  exact one_div_nonneg.mpr hmax

/-- For `0 < lam` and `0 < v`, the effective beam reselection intensity is strictly positive. -/
theorem effBeamReselectionIntensity_pos {lam v : ℝ} (tau : ℝ) (hlam : 0 < lam) (hv : 0 < v)
    (n : ℕ) : 0 < effBeamReselectionIntensity lam v tau n := by
  rw [effBeamReselectionIntensity_def]
  have h0 : 0 < 1 / geomBeamReselectionIntensity lam v n :=
    one_div_pos.mpr (geomBeamReselectionIntensity_pos hlam hv n)
  exact one_div_pos.mpr (h0.trans_le (le_max_right _ _))

/-- For `0 < tau`, the effective beam reselection intensity never exceeds the SSB measurement rate
`1 / tau`. -/
theorem effBeamReselectionIntensity_le_inv_tau (lam v : ℝ) {tau : ℝ} (htau : 0 < tau) (n : ℕ) :
    effBeamReselectionIntensity lam v tau n ≤ 1 / tau := by
  rw [effBeamReselectionIntensity_def]
  exact one_div_le_one_div_of_le htau (le_max_left _ _)

/-- For `0 < lam` and `0 < v`, the effective beam reselection intensity never exceeds the
geometry-based beam reselection intensity. -/
theorem effBeamReselectionIntensity_le_geom {lam v : ℝ} (tau : ℝ) (hlam : 0 < lam) (hv : 0 < v)
    (n : ℕ) :
    effBeamReselectionIntensity lam v tau n ≤ geomBeamReselectionIntensity lam v n := by
  rw [effBeamReselectionIntensity_def]
  have hgeom : 0 < geomBeamReselectionIntensity lam v n :=
    geomBeamReselectionIntensity_pos hlam hv n
  simpa only [one_div_one_div] using
    one_div_le_one_div_of_le (one_div_pos.mpr hgeom) (le_max_right tau _)

/-- For `0 < lam`, `0 < v`, and `0 < tau`, the effective beam reselection intensity equals
$\min(1/\tau, \mu_{\mathrm{t,b}}(n))$. -/
theorem effBeamReselectionIntensity_eq_min {lam v tau : ℝ} (hlam : 0 < lam) (hv : 0 < v)
    (htau : 0 < tau) (n : ℕ) :
    effBeamReselectionIntensity lam v tau n =
      min (1 / tau) (geomBeamReselectionIntensity lam v n) := by
  rw [effBeamReselectionIntensity_def]
  have hgeom : 0 < geomBeamReselectionIntensity lam v n :=
    geomBeamReselectionIntensity_pos hlam hv n
  rcases le_total tau (1 / geomBeamReselectionIntensity lam v n) with hle | hge
  · rw [max_eq_right hle, one_div_one_div, eq_comm, min_eq_right_iff]
    simpa only [one_div_one_div] using one_div_le_one_div_of_le htau hle
  · rw [max_eq_left hge, eq_comm, min_eq_left_iff]
    simpa only [one_div_one_div] using one_div_le_one_div_of_le (one_div_pos.mpr hgeom) hge

/-- Geometry-based time-of-stay
$$T_{\mathrm{st}}(n) = \frac{\pi}{2^n\sqrt{\lambda}\,v},$$
defined as the average time spent by the typical MT within the main lobe of a serving BS beam
(Section IV-B). -/
def geomTimeOfStay (lam v : ℝ) (n : ℕ) : ℝ :=
  Real.pi / ((2 : ℝ) ^ n * Real.sqrt lam * v)

/-- Defining equation for `geomTimeOfStay`. -/
theorem geomTimeOfStay_def (lam v : ℝ) (n : ℕ) :
    geomTimeOfStay lam v n = Real.pi / ((2 : ℝ) ^ n * Real.sqrt lam * v) :=
  (rfl)

/-- The geometry-based time-of-stay is the reciprocal of the geometry-based beam reselection time
intensity: $T_{\mathrm{st}} = 1 / \mu_{\mathrm{t,b}}$. -/
theorem geomTimeOfStay_eq_inv_geomBeamReselectionIntensity (lam v : ℝ) (n : ℕ) :
    geomTimeOfStay lam v n = 1 / geomBeamReselectionIntensity lam v n := by
  rw [geomTimeOfStay_def, geomBeamReselectionIntensity_def, one_div_div]

/-- The geometry-based time-of-stay equals the average inter-boundary distance
`avgBeamBoundaryDist lam n` divided by the MT speed `v`. -/
theorem geomTimeOfStay_eq_avgBeamBoundaryDist_div_speed (lam v : ℝ) (n : ℕ) :
    geomTimeOfStay lam v n = avgBeamBoundaryDist lam n / v := by
  rw [geomTimeOfStay_def, avgBeamBoundaryDist_def, div_div]

/-- For nonnegative speed `0 ≤ v`, the geometry-based time-of-stay is nonnegative. -/
theorem geomTimeOfStay_nonneg (lam : ℝ) {v : ℝ} (hv : 0 ≤ v) (n : ℕ) :
    0 ≤ geomTimeOfStay lam v n := by
  rw [geomTimeOfStay_def]
  positivity

/-- For `0 < lam` and `0 < v`, the geometry-based time-of-stay is strictly positive. -/
theorem geomTimeOfStay_pos {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v) (n : ℕ) :
    0 < geomTimeOfStay lam v n := by
  rw [geomTimeOfStay_def]
  positivity

/-- Effective time-of-stay
$$T_{\mathrm{eff,st}}(n) = \max\!\left(\tau, \frac{1}{\mu_{\mathrm{t,b}}(n)}\right),$$
defined as the average time for which the typical MT remains connected to a single beam of the
serving BS under SSB periodicity `tau` (Section IV-B). -/
def effTimeOfStay (lam v tau : ℝ) (n : ℕ) : ℝ :=
  max tau (1 / geomBeamReselectionIntensity lam v n)

/-- Defining equation for `effTimeOfStay`. -/
theorem effTimeOfStay_def (lam v tau : ℝ) (n : ℕ) :
    effTimeOfStay lam v tau n = max tau (1 / geomBeamReselectionIntensity lam v n) :=
  (rfl)

/-- The effective time-of-stay is the reciprocal of the effective beam reselection intensity:
$T_{\mathrm{eff,st}} = 1 / \mu_{\mathrm{b}}(n)$. -/
theorem effTimeOfStay_eq_inv_effBeamReselectionIntensity (lam v tau : ℝ) (n : ℕ) :
    effTimeOfStay lam v tau n = 1 / effBeamReselectionIntensity lam v tau n := by
  rw [effTimeOfStay_def, effBeamReselectionIntensity_def, one_div_one_div]

/-- The effective beam reselection intensity is the reciprocal of the effective time-of-stay:
$\mu_{\mathrm{b}}(n) = 1 / T_{\mathrm{eff,st}}$. -/
theorem effBeamReselectionIntensity_eq_inv_effTimeOfStay (lam v tau : ℝ) (n : ℕ) :
    effBeamReselectionIntensity lam v tau n = 1 / effTimeOfStay lam v tau n :=
  (rfl)

/-- The effective time-of-stay equals $\max(\tau, T_{\mathrm{st}}(n))$. -/
theorem effTimeOfStay_eq_max_geomTimeOfStay (lam v tau : ℝ) (n : ℕ) :
    effTimeOfStay lam v tau n = max tau (geomTimeOfStay lam v n) := by
  rw [effTimeOfStay_def, geomTimeOfStay_eq_inv_geomBeamReselectionIntensity]

/-- The effective time-of-stay is at least the SSB periodicity `tau`. -/
theorem tau_le_effTimeOfStay (lam v tau : ℝ) (n : ℕ) :
    tau ≤ effTimeOfStay lam v tau n :=
  le_max_left _ _

/-- The effective time-of-stay is at least the geometry-based time-of-stay `geomTimeOfStay lam v n`.
-/
theorem geomTimeOfStay_le_effTimeOfStay (lam v tau : ℝ) (n : ℕ) :
    geomTimeOfStay lam v n ≤ effTimeOfStay lam v tau n := by
  rw [effTimeOfStay_eq_max_geomTimeOfStay]
  exact le_max_right _ _

/-- For `0 < lam` and `0 < v`, the effective time-of-stay is strictly positive. -/
theorem effTimeOfStay_pos {lam v : ℝ} (tau : ℝ) (hlam : 0 < lam) (hv : 0 < v) (n : ℕ) :
    0 < effTimeOfStay lam v tau n :=
  (geomTimeOfStay_pos hlam hv n).trans_le (geomTimeOfStay_le_effTimeOfStay lam v tau n)

/-- For a small SSB periodicity $\tau \le T_{\mathrm{st}}(n)$, the effective time-of-stay coincides
with the geometry-based time-of-stay (Section IV-B). -/
theorem effTimeOfStay_eq_geomTimeOfStay_of_le {lam v tau : ℝ} {n : ℕ}
    (h : tau ≤ geomTimeOfStay lam v n) :
    effTimeOfStay lam v tau n = geomTimeOfStay lam v n := by
  rw [effTimeOfStay_eq_max_geomTimeOfStay, max_eq_right h]

/-- For a small SSB periodicity $\tau \le T_{\mathrm{st}}(n)$, the effective beam reselection
intensity coincides with the geometry-based beam reselection intensity. -/
theorem effBeamReselectionIntensity_eq_geom_of_le {lam v tau : ℝ} {n : ℕ}
    (h : tau ≤ geomTimeOfStay lam v n) :
    effBeamReselectionIntensity lam v tau n = geomBeamReselectionIntensity lam v n := by
  rw [effBeamReselectionIntensity_eq_inv_effTimeOfStay,
    effTimeOfStay_eq_geomTimeOfStay_of_le h,
    geomTimeOfStay_eq_inv_geomBeamReselectionIntensity, one_div_one_div]

/-- When the SSB periodicity satisfies $T_{\mathrm{st}}(n) \le \tau$, the effective time-of-stay
equals `tau`. -/
theorem effTimeOfStay_eq_tau_of_ge {lam v tau : ℝ} {n : ℕ}
    (h : geomTimeOfStay lam v n ≤ tau) :
    effTimeOfStay lam v tau n = tau := by
  rw [effTimeOfStay_eq_max_geomTimeOfStay, max_eq_left h]

/-- When the SSB periodicity satisfies $T_{\mathrm{st}}(n) \le \tau$, the effective beam
reselection intensity equals `1 / tau`. -/
theorem effBeamReselectionIntensity_eq_inv_tau_of_ge {lam v tau : ℝ} {n : ℕ}
    (h : geomTimeOfStay lam v n ≤ tau) :
    effBeamReselectionIntensity lam v tau n = 1 / tau := by
  rw [effBeamReselectionIntensity_eq_inv_effTimeOfStay, effTimeOfStay_eq_tau_of_ge h]

/-! ### Section IV-C: Time Overheads due to Beam (Re)Selection -/

/-- Total average time overhead per unit time in the **limited overhead case** (3GPP
MPUE-Assumption #3, dedicated baseband processing chain per MT panel, Section IV-C1):
$$T_{\mathrm{o}}^{\mathrm{lim}}(n) = \mu_{\mathrm{b}}(n) T_{\mathrm{b}} +
  \mu_{\mathrm{c}} T_{\mathrm{c}}.$$ -/
def limitedTimeOverhead (lam v tau Tb Tc : ℝ) (n : ℕ) : ℝ :=
  effBeamReselectionIntensity lam v tau n * Tb + cellHandoverIntensity lam v * Tc

/-- Defining equation for `limitedTimeOverhead`. -/
theorem limitedTimeOverhead_def (lam v tau Tb Tc : ℝ) (n : ℕ) :
    limitedTimeOverhead lam v tau Tb Tc n =
      effBeamReselectionIntensity lam v tau n * Tb + cellHandoverIntensity lam v * Tc :=
  (rfl)

/-- With zero beam alignment and handover delays (`Tb = 0`, `Tc = 0`), the limited time overhead
vanishes. -/
@[simp, grind =]
theorem limitedTimeOverhead_zero_delays (lam v tau : ℝ) (n : ℕ) :
    limitedTimeOverhead lam v tau 0 0 n = 0 := by
  simp [limitedTimeOverhead_def]

/-- For nonnegative speed `0 ≤ v` and nonnegative delays `0 ≤ Tb` and `0 ≤ Tc`, the limited time
overhead is nonnegative. -/
theorem limitedTimeOverhead_nonneg (lam : ℝ) {v Tb Tc : ℝ} (tau : ℝ)
    (hv : 0 ≤ v) (hTb : 0 ≤ Tb) (hTc : 0 ≤ Tc) (n : ℕ) :
    0 ≤ limitedTimeOverhead lam v tau Tb Tc n := by
  rw [limitedTimeOverhead_def]
  have h1 := effBeamReselectionIntensity_nonneg lam tau hv n
  have h2 := cellHandoverIntensity_nonneg lam hv
  positivity

/-- Total average time overhead per unit time in the **full overhead case** (3GPP
MPUE-Assumption #1, single shared baseband processing chain across $2^k$ MT beams, Section IV-C2):
$$T_{\mathrm{o}}^{\mathrm{full}}(n, k) = 2^k\left(\mu_{\mathrm{b}}(n) T_{\mathrm{b}} +
  \mu_{\mathrm{c}} T_{\mathrm{c}}\right).$$ -/
def fullTimeOverhead (lam v tau Tb Tc : ℝ) (n k : ℕ) : ℝ :=
  (2 : ℝ) ^ k * (effBeamReselectionIntensity lam v tau n * Tb + cellHandoverIntensity lam v * Tc)

/-- Defining equation for `fullTimeOverhead`. -/
theorem fullTimeOverhead_def (lam v tau Tb Tc : ℝ) (n k : ℕ) :
    fullTimeOverhead lam v tau Tb Tc n k =
      (2 : ℝ) ^ k *
        (effBeamReselectionIntensity lam v tau n * Tb + cellHandoverIntensity lam v * Tc) :=
  (rfl)

/-- The full time overhead equals $2^k$ times the limited time overhead. -/
theorem fullTimeOverhead_eq_two_pow_mul_limitedTimeOverhead (lam v tau Tb Tc : ℝ) (n k : ℕ) :
    fullTimeOverhead lam v tau Tb Tc n k =
      (2 : ℝ) ^ k * limitedTimeOverhead lam v tau Tb Tc n :=
  (rfl)

/-- For an omnidirectional MT (`k = 0`, $2^0 = 1$ beam), the full time overhead equals the limited
time overhead (Section IV-C1). -/
@[simp, grind =]
theorem fullTimeOverhead_zero_mtBeams (lam v tau Tb Tc : ℝ) (n : ℕ) :
    fullTimeOverhead lam v tau Tb Tc n 0 = limitedTimeOverhead lam v tau Tb Tc n := by
  simp [fullTimeOverhead_eq_two_pow_mul_limitedTimeOverhead]

/-- With zero beam alignment and handover delays (`Tb = 0`, `Tc = 0`), the full time overhead
vanishes. -/
@[simp, grind =]
theorem fullTimeOverhead_zero_delays (lam v tau : ℝ) (n k : ℕ) :
    fullTimeOverhead lam v tau 0 0 n k = 0 := by
  simp [fullTimeOverhead_def]

/-- For nonnegative speed `0 ≤ v` and nonnegative delays `0 ≤ Tb` and `0 ≤ Tc`, the full time
overhead is nonnegative. -/
theorem fullTimeOverhead_nonneg (lam : ℝ) {v Tb Tc : ℝ} (tau : ℝ)
    (hv : 0 ≤ v) (hTb : 0 ≤ Tb) (hTc : 0 ≤ Tc) (n k : ℕ) :
    0 ≤ fullTimeOverhead lam v tau Tb Tc n k := by
  rw [fullTimeOverhead_eq_two_pow_mul_limitedTimeOverhead]
  have := limitedTimeOverhead_nonneg lam tau hv hTb hTc n
  positivity

/-- The limited time overhead never exceeds the full time overhead. -/
theorem limitedTimeOverhead_le_fullTimeOverhead (lam : ℝ) {v Tb Tc : ℝ} (tau : ℝ)
    (hv : 0 ≤ v) (hTb : 0 ≤ Tb) (hTc : 0 ≤ Tc) (n k : ℕ) :
    limitedTimeOverhead lam v tau Tb Tc n ≤ fullTimeOverhead lam v tau Tb Tc n k := by
  rw [fullTimeOverhead_eq_two_pow_mul_limitedTimeOverhead]
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  exact le_mul_of_one_le_left (limitedTimeOverhead_nonneg lam tau hv hTb hTc n) h1

/-- Probability
$$p_{\mathrm{sw}}(k) = \frac{2^k}{\pi}\sin\frac{\pi}{2^k}$$
that the current and next serving BSs lie in the coverage of different MT beams during a BS handover
when the typical MT has $2^k$ uniformly oriented directional beams (Corollary 3 of Baccelli and
Kalamkar, *On point processes defined by angular conditions on Delaunay neighbors in the
Poisson-Voronoi tessellation*, `arXiv:2010.16116`, matching the numerical values
$0.637, 0.9, 0.975$ for $2^k = 2, 4, 8$ in Section IV-C3). -/
def beamSwitchProb (k : ℕ) : ℝ :=
  ((2 : ℝ) ^ k / Real.pi) * Real.sin (Real.pi / (2 : ℝ) ^ k)

/-- Defining equation for `beamSwitchProb`. -/
theorem beamSwitchProb_def (k : ℕ) :
    beamSwitchProb k = ((2 : ℝ) ^ k / Real.pi) * Real.sin (Real.pi / (2 : ℝ) ^ k) :=
  (rfl)

/-- For an omnidirectional MT (`k = 0`, single beam covering all directions), the beam switch
probability during a BS handover is `0`. -/
@[simp, grind =]
theorem beamSwitchProb_zero : beamSwitchProb 0 = 0 := by
  simp [beamSwitchProb_def]

/-- For `k = 1` ($2^1 = 2$ beams at the MT), the beam switch probability equals
$\frac{2}{\pi} \approx 0.6366$ (reported as `0.637` in Section IV-C3). -/
theorem beamSwitchProb_one : beamSwitchProb 1 = 2 / Real.pi := by
  rw [beamSwitchProb_def, pow_one, Real.sin_pi_div_two, mul_one]

/-- For `k = 2` ($2^2 = 4$ beams at the MT), the beam switch probability equals
$\frac{2\sqrt{2}}{\pi} \approx 0.9003$ (reported as `0.9` in Section IV-C3). -/
theorem beamSwitchProb_two : beamSwitchProb 2 = 2 * Real.sqrt 2 / Real.pi := by
  rw [beamSwitchProb_def, show (2 : ℝ) ^ (2 : ℕ) = 4 by norm_num, Real.sin_pi_div_four]
  ring

/-- The beam switch probability `beamSwitchProb k` is nonnegative for every `k : ℕ`. -/
theorem beamSwitchProb_nonneg (k : ℕ) : 0 ≤ beamSwitchProb k := by
  rw [beamSwitchProb_def]
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  have h0 : 0 ≤ Real.pi / (2 : ℝ) ^ k := by positivity
  have hle : Real.pi / (2 : ℝ) ^ k ≤ Real.pi := div_le_self Real.pi_pos.le h1
  have hsin : 0 ≤ Real.sin (Real.pi / (2 : ℝ) ^ k) :=
    Real.sin_nonneg_of_nonneg_of_le_pi h0 hle
  positivity

/-- For `1 ≤ k` (at least $2$ beams at the MT), the beam switch probability `beamSwitchProb k` is
strictly positive. -/
theorem beamSwitchProb_pos {k : ℕ} (hk : 1 ≤ k) : 0 < beamSwitchProb k := by
  rw [beamSwitchProb_def]
  have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ k := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk
  have h0 : 0 < Real.pi / (2 : ℝ) ^ k := by positivity
  have hlt : Real.pi / (2 : ℝ) ^ k < Real.pi := by
    refine div_lt_self Real.pi_pos ?_
    linarith
  have hsin : 0 < Real.sin (Real.pi / (2 : ℝ) ^ k) :=
    Real.sin_pos_of_pos_of_lt_pi h0 hlt
  positivity

/-- For every `k : ℕ`, the beam switch probability `beamSwitchProb k` is strictly less than `1`. -/
theorem beamSwitchProb_lt_one (k : ℕ) : beamSwitchProb k < 1 := by
  rw [beamSwitchProb_def]
  have hpos : 0 < Real.pi / (2 : ℝ) ^ k := by positivity
  have hcoef : 0 < (2 : ℝ) ^ k / Real.pi := by positivity
  have hsin : Real.sin (Real.pi / (2 : ℝ) ^ k) < Real.pi / (2 : ℝ) ^ k := Real.sin_lt hpos
  calc
    ((2 : ℝ) ^ k / Real.pi) * Real.sin (Real.pi / (2 : ℝ) ^ k) <
        ((2 : ℝ) ^ k / Real.pi) * (Real.pi / (2 : ℝ) ^ k) :=
      mul_lt_mul_of_pos_left hsin hcoef
    _ = 1 := by
      have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
      have hpow : (2 : ℝ) ^ k ≠ 0 := by positivity
      field_simp [hpi, hpow]

/-- For every `k : ℕ`, the beam switch probability `beamSwitchProb k` never exceeds `1`. -/
theorem beamSwitchProb_le_one (k : ℕ) : beamSwitchProb k ≤ 1 :=
  (beamSwitchProb_lt_one k).le

/-- Literal printed expression $\frac{\pi}{2^k}\sin\frac{2^k}{\pi}$ from Equation (22) of the source
paper, which inverts both occurrences of $\frac{2^k}{\pi}$. -/
def literalBeamSwitchProb (k : ℕ) : ℝ :=
  (Real.pi / (2 : ℝ) ^ k) * Real.sin ((2 : ℝ) ^ k / Real.pi)

/-- Defining equation for `literalBeamSwitchProb`. -/
theorem literalBeamSwitchProb_def (k : ℕ) :
    literalBeamSwitchProb k = (Real.pi / (2 : ℝ) ^ k) * Real.sin ((2 : ℝ) ^ k / Real.pi) :=
  (rfl)

/-- **Counterexample to the literal printed formula in Equation (22).** For `k = 4` ($2^4 = 16$ MT
beams), `literalBeamSwitchProb 4` is strictly negative because $\pi < \frac{16}{\pi} < 2\pi$, so it
cannot represent a valid probability in $[0, 1]$. -/
theorem literalBeamSwitchProb_four_neg : literalBeamSwitchProb 4 < 0 := by
  rw [literalBeamSwitchProb_def, show (2 : ℝ) ^ (4 : ℕ) = 16 by norm_num]
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have h1 : 0 < 16 / Real.pi - Real.pi := by
    rw [sub_pos, lt_div_iff₀ hpi_pos]
    nlinarith
  have h2 : 16 / Real.pi - Real.pi < Real.pi := by
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hpi_pos]
    nlinarith
  have hsin_pos : 0 < Real.sin (16 / Real.pi - Real.pi) :=
    Real.sin_pos_of_pos_of_lt_pi h1 h2
  have hsin_neg : Real.sin (16 / Real.pi) < 0 := by
    have hsub := Real.sin_sub_pi (16 / Real.pi)
    linarith
  exact mul_neg_of_pos_of_neg (by positivity) hsin_neg

/-- Parameterized time overhead per unit time in the **probabilistic beam switch case** for an
arbitrary beam switch probability `psw` (Section IV-C3):
$$T_{\mathrm{o}}^{\mathrm{prob}}(p_{\mathrm{sw}}, n, k) =
  2^k \mu_{\mathrm{b}}(n) T_{\mathrm{b}} +
  (p_{\mathrm{sw}} 2^k + 1 - p_{\mathrm{sw}})\mu_{\mathrm{c}} T_{\mathrm{c}}.$$ -/
def genProbTimeOverhead (psw lam v tau Tb Tc : ℝ) (n k : ℕ) : ℝ :=
  (2 : ℝ) ^ k * effBeamReselectionIntensity lam v tau n * Tb +
    (psw * (2 : ℝ) ^ k + 1 - psw) * cellHandoverIntensity lam v * Tc

/-- Defining equation for `genProbTimeOverhead`. -/
theorem genProbTimeOverhead_def (psw lam v tau Tb Tc : ℝ) (n k : ℕ) :
    genProbTimeOverhead psw lam v tau Tb Tc n k =
      (2 : ℝ) ^ k * effBeamReselectionIntensity lam v tau n * Tb +
        (psw * (2 : ℝ) ^ k + 1 - psw) * cellHandoverIntensity lam v * Tc :=
  (rfl)

/-- Total average time overhead per unit time in the **probabilistic beam switch case** (Section
IV-C3) using `beamSwitchProb k`:
$$T_{\mathrm{o}}^{\mathrm{prob}}(n, k) =
  2^k \mu_{\mathrm{b}}(n) T_{\mathrm{b}} +
  (p_{\mathrm{sw}}(k)\, 2^k + 1 - p_{\mathrm{sw}}(k))\mu_{\mathrm{c}} T_{\mathrm{c}}.$$ -/
def probTimeOverhead (lam v tau Tb Tc : ℝ) (n k : ℕ) : ℝ :=
  (2 : ℝ) ^ k * effBeamReselectionIntensity lam v tau n * Tb +
    (beamSwitchProb k * (2 : ℝ) ^ k + 1 - beamSwitchProb k) * cellHandoverIntensity lam v * Tc

/-- Defining equation for `probTimeOverhead`. -/
theorem probTimeOverhead_def (lam v tau Tb Tc : ℝ) (n k : ℕ) :
    probTimeOverhead lam v tau Tb Tc n k =
      (2 : ℝ) ^ k * effBeamReselectionIntensity lam v tau n * Tb +
        (beamSwitchProb k * (2 : ℝ) ^ k + 1 - beamSwitchProb k) *
          cellHandoverIntensity lam v * Tc :=
  (rfl)

/-- `probTimeOverhead` is `genProbTimeOverhead` specialized to `psw = beamSwitchProb k`. -/
theorem probTimeOverhead_eq_genProbTimeOverhead (lam v tau Tb Tc : ℝ) (n k : ℕ) :
    probTimeOverhead lam v tau Tb Tc n k =
      genProbTimeOverhead (beamSwitchProb k) lam v tau Tb Tc n k :=
  (rfl)

/-- When `psw = 1` (a beam switch occurs at every BS handover), `genProbTimeOverhead` reduces to
`fullTimeOverhead`. -/
@[simp, grind =]
theorem genProbTimeOverhead_one (lam v tau Tb Tc : ℝ) (n k : ℕ) :
    genProbTimeOverhead 1 lam v tau Tb Tc n k = fullTimeOverhead lam v tau Tb Tc n k := by
  rw [genProbTimeOverhead_def, fullTimeOverhead_def]
  ring

/-- For an omnidirectional MT (`k = 0`), `genProbTimeOverhead` reduces to `limitedTimeOverhead` for
any `psw`. -/
@[simp, grind =]
theorem genProbTimeOverhead_zero_mtBeams (psw lam v tau Tb Tc : ℝ) (n : ℕ) :
    genProbTimeOverhead psw lam v tau Tb Tc n 0 = limitedTimeOverhead lam v tau Tb Tc n := by
  rw [genProbTimeOverhead_def, limitedTimeOverhead_def]
  ring

/-- For an omnidirectional MT (`k = 0`), `probTimeOverhead` reduces to `limitedTimeOverhead`. -/
@[simp, grind =]
theorem probTimeOverhead_zero_mtBeams (lam v tau Tb Tc : ℝ) (n : ℕ) :
    probTimeOverhead lam v tau Tb Tc n 0 = limitedTimeOverhead lam v tau Tb Tc n :=
  genProbTimeOverhead_zero_mtBeams (beamSwitchProb 0) lam v tau Tb Tc n

/-- With zero beam alignment and handover delays (`Tb = 0`, `Tc = 0`), `probTimeOverhead` vanishes.
-/
@[simp, grind =]
theorem probTimeOverhead_zero_delays (lam v tau : ℝ) (n k : ℕ) :
    probTimeOverhead lam v tau 0 0 n k = 0 := by
  simp [probTimeOverhead_def]

/-- Exact time-overhead reduction of `genProbTimeOverhead` relative to `fullTimeOverhead`:
$$T_{\mathrm{o}}^{\mathrm{full}}(n, k) - T_{\mathrm{o}}^{\mathrm{prob}}(p_{\mathrm{sw}}, n, k) =
  (2^k - 1)(1 - p_{\mathrm{sw}})\mu_{\mathrm{c}} T_{\mathrm{c}}.$$ -/
theorem fullTimeOverhead_sub_genProbTimeOverhead (psw lam v tau Tb Tc : ℝ) (n k : ℕ) :
    fullTimeOverhead lam v tau Tb Tc n k - genProbTimeOverhead psw lam v tau Tb Tc n k =
      ((2 : ℝ) ^ k - 1) * (1 - psw) * cellHandoverIntensity lam v * Tc := by
  rw [fullTimeOverhead_def, genProbTimeOverhead_def]
  ring

/-- Exact time-overhead reduction of `probTimeOverhead` relative to `fullTimeOverhead`:
$$T_{\mathrm{o}}^{\mathrm{full}}(n, k) - T_{\mathrm{o}}^{\mathrm{prob}}(n, k) =
  (2^k - 1)(1 - p_{\mathrm{sw}}(k))\mu_{\mathrm{c}} T_{\mathrm{c}}.$$ -/
theorem fullTimeOverhead_sub_probTimeOverhead (lam v tau Tb Tc : ℝ) (n k : ℕ) :
    fullTimeOverhead lam v tau Tb Tc n k - probTimeOverhead lam v tau Tb Tc n k =
      ((2 : ℝ) ^ k - 1) * (1 - beamSwitchProb k) * cellHandoverIntensity lam v * Tc :=
  fullTimeOverhead_sub_genProbTimeOverhead (beamSwitchProb k) lam v tau Tb Tc n k

/-- Exact excess time overhead of `genProbTimeOverhead` above `limitedTimeOverhead`:
$$T_{\mathrm{o}}^{\mathrm{prob}}(p_{\mathrm{sw}}, n, k) - T_{\mathrm{o}}^{\mathrm{lim}}(n) =
  (2^k - 1)\left(\mu_{\mathrm{b}}(n) T_{\mathrm{b}} +
  p_{\mathrm{sw}}\mu_{\mathrm{c}} T_{\mathrm{c}}\right).$$ -/
theorem genProbTimeOverhead_sub_limitedTimeOverhead (psw lam v tau Tb Tc : ℝ) (n k : ℕ) :
    genProbTimeOverhead psw lam v tau Tb Tc n k - limitedTimeOverhead lam v tau Tb Tc n =
      ((2 : ℝ) ^ k - 1) *
        (effBeamReselectionIntensity lam v tau n * Tb +
          psw * cellHandoverIntensity lam v * Tc) := by
  rw [genProbTimeOverhead_def, limitedTimeOverhead_def]
  ring

/-- Exact excess time overhead of `probTimeOverhead` above `limitedTimeOverhead`. -/
theorem probTimeOverhead_sub_limitedTimeOverhead (lam v tau Tb Tc : ℝ) (n k : ℕ) :
    probTimeOverhead lam v tau Tb Tc n k - limitedTimeOverhead lam v tau Tb Tc n =
      ((2 : ℝ) ^ k - 1) *
        (effBeamReselectionIntensity lam v tau n * Tb +
          beamSwitchProb k * cellHandoverIntensity lam v * Tc) :=
  genProbTimeOverhead_sub_limitedTimeOverhead (beamSwitchProb k) lam v tau Tb Tc n k

/-- For nonnegative speed `0 ≤ v` and nonnegative delays `0 ≤ Tb` and `0 ≤ Tc`, the limited time
overhead is at most the probabilistic beam switch time overhead. -/
theorem limitedTimeOverhead_le_probTimeOverhead (lam : ℝ) {v Tb Tc : ℝ} (tau : ℝ)
    (hv : 0 ≤ v) (hTb : 0 ≤ Tb) (hTc : 0 ≤ Tc) (n k : ℕ) :
    limitedTimeOverhead lam v tau Tb Tc n ≤ probTimeOverhead lam v tau Tb Tc n k := by
  rw [← sub_nonneg, probTimeOverhead_sub_limitedTimeOverhead]
  have hpow : 0 ≤ (2 : ℝ) ^ k - 1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  have heff := effBeamReselectionIntensity_nonneg lam tau hv n
  have hcell := cellHandoverIntensity_nonneg lam hv
  have hsw := beamSwitchProb_nonneg k
  positivity

/-- For nonnegative speed `0 ≤ v` and nonnegative handover delay `0 ≤ Tc`, the probabilistic beam
switch time overhead is at most the full time overhead. -/
theorem probTimeOverhead_le_fullTimeOverhead (lam : ℝ) {v Tc : ℝ} (tau Tb : ℝ)
    (hv : 0 ≤ v) (hTc : 0 ≤ Tc) (n k : ℕ) :
    probTimeOverhead lam v tau Tb Tc n k ≤ fullTimeOverhead lam v tau Tb Tc n k := by
  rw [← sub_nonneg, fullTimeOverhead_sub_probTimeOverhead]
  have hpow : 0 ≤ (2 : ℝ) ^ k - 1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  have hsw : 0 ≤ 1 - beamSwitchProb k := sub_nonneg.mpr (beamSwitchProb_le_one k)
  have hcell := cellHandoverIntensity_nonneg lam hv
  positivity

/-- For `0 < lam`, `0 < v`, `0 < Tc`, and `1 ≤ k` (directional MT with at least $2$ beams), the
probabilistic beam switch time overhead is strictly smaller than the full time overhead. -/
theorem probTimeOverhead_lt_fullTimeOverhead {lam v Tc : ℝ} (tau Tb : ℝ)
    (hlam : 0 < lam) (hv : 0 < v) (hTc : 0 < Tc) (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    probTimeOverhead lam v tau Tb Tc n k < fullTimeOverhead lam v tau Tb Tc n k := by
  rw [← sub_pos, fullTimeOverhead_sub_probTimeOverhead]
  have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ k := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk
  have hpow : 0 < (2 : ℝ) ^ k - 1 := by linarith
  have hsw : 0 < 1 - beamSwitchProb k := sub_pos.mpr (beamSwitchProb_lt_one k)
  have hcell := cellHandoverIntensity_pos hlam hv
  positivity

/-- For nonnegative speed `0 ≤ v` and nonnegative delays `0 ≤ Tb` and `0 ≤ Tc`, the probabilistic
beam switch time overhead is nonnegative. -/
theorem probTimeOverhead_nonneg (lam : ℝ) {v Tb Tc : ℝ} (tau : ℝ)
    (hv : 0 ≤ v) (hTb : 0 ≤ Tb) (hTc : 0 ≤ Tc) (n k : ℕ) :
    0 ≤ probTimeOverhead lam v tau Tb Tc n k :=
  (limitedTimeOverhead_nonneg lam tau hv hTb hTc n).trans
    (limitedTimeOverhead_le_probTimeOverhead lam tau hv hTb hTc n k)

end Papers.arxiv_2012_03181

end
