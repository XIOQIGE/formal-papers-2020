module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sanket S. Kalamkar, François Baccelli, Fuad M. Abinader Jr., Andrea S. Marcano Fani, and
Luis G. Uzeda Garcia, "Beam Management in 5G: A Stochastic Geometry Analysis",
arXiv:2012.03181 (v1), https://arxiv.org/abs/2012.03181. Original paper copyright (c) 2020 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2012_03181.BeamReselection
public import Papers.arxiv_2012_03181.ErgodicRate

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Effective Area Spectral Efficiency, Beam Optimization, and Metric Tradeoffs

This module formalizes Section V, the dB/dBm network setup
conversions of Section VI, the heterogeneous mobile terminal (MT)
mixture analysis of Section VII-B, and the analytical scaling and
monotonicity properties of the new beam-management performance metrics in Section VIII
of Kalamkar, Baccelli, Abinader, Marcano Fani, and Uzeda Garcia,
*Beam Management in 5G: A Stochastic Geometry Analysis* (`arXiv:2012.03181v1`), under standard
Lean axioms.

## Mathematical Overview

1. **Effective Area Spectral Efficiency and Optimal BS Beam Count (Section V)**:
   For base station (BS) spatial intensity $\lambda > 0$, average time overhead per unit time
   $T_{\mathrm{o}}(n)$, and downlink ergodic Shannon rate $\mathcal{R}(n, k)$, the effective area
   spectral efficiency (ASE) per unit time is
   $$\mathcal{R}_{\mathrm{eff}}(n, k) = \lambda (1 - T_{\mathrm{o}}(n))^{+} \mathcal{R}(n, k),$$
   where $(A)^{+} = \max(0, A)$ across the three 3GPP multi-panel UE overhead regimes (limited,
   full, and probabilistic beam switch). We prove the regime ordering
   $\mathcal{R}_{\mathrm{eff}}^{\mathrm{full}}(n, k) \le
   \mathcal{R}_{\mathrm{eff}}^{\mathrm{prob}}(n, k) \le
   \mathcal{R}_{\mathrm{eff}}^{\mathrm{lim}}(n, k)$, finite-range and global existence of the
   maximizer $n_{*} = \arg\max_{n \in \mathbb{N}} \mathcal{R}_{\mathrm{eff}}(n, k)$ when
   overhead saturates, and exact boundary reductions.

2. **5G NR Network Setup Unit Conversions (Section VI)**:
   We formalize decibel-to-linear and $\mathrm{dBm}$-to-Watt conversions
   $10^{x/10}$ and $10^{(x - 30)/10}$ used to instantiate the FR1 and FR2 parameter regimes of
   Table III.

3. **Heterogeneous Mix of Mobile Terminals (Section VII-B)**:
   For a finite mixture of MT beam and velocity classes with convex weights $p_i \ge 0$,
   $\sum_i p_i = 1$, we prove the mixture effective ASE bounds and the Section VII-B dominance
   result that under limited overhead (where $T_{\mathrm{o}}^{\mathrm{lim}}(n)$ is independent of
   the MT beam index $k$), a homogeneous network of highest-gain MTs dominates (weakly, and
   strictly whenever a positive-weight class has strictly lower rate) any heterogeneous mixture.

4. **Monotonicity and Scaling Laws for New Performance Metrics (Section VIII)**:
   We formalize the monotonicity of beam misalignment probability $p_{\mathrm{bm}}^{\mathrm{BS}}$
   with respect to beam count $2^n$, MT speed $v$, SSB periodicity $\tau$, and inter-site distance
   $\mathrm{ISD}$; the decrease of geometry-based and effective time-of-stay with $n$ and $v$;
   and the increase of time overheads and probabilistic switching savings in denser networks
   (smaller $\mathrm{ISD}$).

## Main declarations

- Section V (Effective area spectral efficiency and BS beam optimization):
  - `Papers.«arxiv-2012.03181».effectiveASE`
  - `Papers.«arxiv-2012.03181».effectiveASELimited`
  - `Papers.«arxiv-2012.03181».effectiveASEFull`
  - `Papers.«arxiv-2012.03181».effectiveASEProb`
  - `Papers.«arxiv-2012.03181».effectiveASE_nonneg`
  - `Papers.«arxiv-2012.03181».effectiveASE_eq_zero_of_one_le_overhead`
  - `Papers.«arxiv-2012.03181».effectiveASEFull_le_effectiveASEProb`
  - `Papers.«arxiv-2012.03181».effectiveASEProb_le_effectiveASELimited`
  - `Papers.«arxiv-2012.03181».exists_max_on_Icc`
  - `Papers.«arxiv-2012.03181».exists_global_max_of_eventually_le_zero`
  - `Papers.«arxiv-2012.03181».exists_optimalBSBeamIndex_limited`
  - `Papers.«arxiv-2012.03181».exists_optimalBSBeamIndex_full`
  - `Papers.«arxiv-2012.03181».exists_optimalBSBeamIndex_prob`
- Section VI (Decibel and dBm unit conversions):
  - `Papers.«arxiv-2012.03181».dbToLinear`
  - `Papers.«arxiv-2012.03181».dbmToWatts`
- Section VII-B (Heterogeneous MT mixture performance):
  - `Papers.«arxiv-2012.03181».mixedMTPerformance`
  - `Papers.«arxiv-2012.03181».mixedMTPerformance_le_max`
  - `Papers.«arxiv-2012.03181».mixedMTPerformance_lt_max_of_pos`
  - `Papers.«arxiv-2012.03181».mixedMTLimitedASE_le_homogeneous`
- Section VIII (Monotonicity and scaling laws for new performance metrics):
  - `Papers.«arxiv-2012.03181».beamMisalignmentProb_strictMono_beams`
  - `Papers.«arxiv-2012.03181».beamMisalignmentProb_strictMono_speed`
  - `Papers.«arxiv-2012.03181».beamMisalignmentProb_strictMono_period`
  - `Papers.«arxiv-2012.03181».beamMisalignmentProb_strictAnti_isd`
  - `Papers.«arxiv-2012.03181».geomTimeOfStay_strictAnti_beams`
  - `Papers.«arxiv-2012.03181».geomTimeOfStay_strictAnti_speed`
  - `Papers.«arxiv-2012.03181».effBeamReselectionIntensity_mono_beams`
  - `Papers.«arxiv-2012.03181».effTimeOfStay_anti_beams`
  - `Papers.«arxiv-2012.03181».limitedTimeOverhead_mono_beams`
  - `Papers.«arxiv-2012.03181».fullTimeOverhead_mono_beams`
  - `Papers.«arxiv-2012.03181».probTimeOverhead_mono_beams`
  - `Papers.«arxiv-2012.03181».fullTimeOverhead_sub_probTimeOverhead_strictMono_intensity`
  - `Papers.«arxiv-2012.03181».fullTimeOverhead_sub_probTimeOverhead_strictAnti_isd`

## Source correspondence

- `beam_management.tex`:
  - Section V (lines 470–483, effective ASE and $n_*$ optimization):
    `Papers.«arxiv-2012.03181».effectiveASE`,
    `Papers.«arxiv-2012.03181».effectiveASELimited`,
    `Papers.«arxiv-2012.03181».effectiveASEFull`,
    `Papers.«arxiv-2012.03181».effectiveASEProb`,
    `Papers.«arxiv-2012.03181».effectiveASE_nonneg`,
    `Papers.«arxiv-2012.03181».effectiveASE_eq_zero_of_one_le_overhead`,
    `Papers.«arxiv-2012.03181».effectiveASEFull_le_effectiveASEProb`,
    `Papers.«arxiv-2012.03181».effectiveASEProb_le_effectiveASELimited`,
    `Papers.«arxiv-2012.03181».exists_max_on_Icc`,
    `Papers.«arxiv-2012.03181».exists_global_max_of_eventually_le_zero`,
    `Papers.«arxiv-2012.03181».exists_optimalBSBeamIndex_limited`,
    `Papers.«arxiv-2012.03181».exists_optimalBSBeamIndex_full`,
    `Papers.«arxiv-2012.03181».exists_optimalBSBeamIndex_prob`.
  - Section VI (Table III, lines 487–520):
    `Papers.«arxiv-2012.03181».dbToLinear`,
    `Papers.«arxiv-2012.03181».dbmToWatts`.
  - Section VII-B (lines 658–676, heterogeneous vs. homogeneous MT mix):
    `Papers.«arxiv-2012.03181».mixedMTPerformance`,
    `Papers.«arxiv-2012.03181».mixedMTPerformance_le_max`,
    `Papers.«arxiv-2012.03181».mixedMTPerformance_lt_max_of_pos`,
    `Papers.«arxiv-2012.03181».mixedMTLimitedASE_le_homogeneous`.
  - Section VIII (lines 677–715, misalignment and overhead trends):
    `Papers.«arxiv-2012.03181».beamMisalignmentProb_strictMono_beams`,
    `Papers.«arxiv-2012.03181».beamMisalignmentProb_strictMono_speed`,
    `Papers.«arxiv-2012.03181».beamMisalignmentProb_strictMono_period`,
    `Papers.«arxiv-2012.03181».beamMisalignmentProb_strictAnti_isd`,
    `Papers.«arxiv-2012.03181».geomTimeOfStay_strictAnti_beams`,
    `Papers.«arxiv-2012.03181».geomTimeOfStay_strictAnti_speed`,
    `Papers.«arxiv-2012.03181».effBeamReselectionIntensity_mono_beams`,
    `Papers.«arxiv-2012.03181».effTimeOfStay_anti_beams`,
    `Papers.«arxiv-2012.03181».limitedTimeOverhead_mono_beams`,
    `Papers.«arxiv-2012.03181».fullTimeOverhead_mono_beams`,
    `Papers.«arxiv-2012.03181».probTimeOverhead_mono_beams`,
    `Papers.«arxiv-2012.03181».fullTimeOverhead_sub_probTimeOverhead_strictMono_intensity`,
    `Papers.«arxiv-2012.03181».fullTimeOverhead_sub_probTimeOverhead_strictAnti_isd`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2012_03181

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### Section V: Effective Area Spectral Efficiency and Optimal BS Beam Count -/

/-- Effective area spectral efficiency (ASE) per unit time
$$\mathcal{R}_{\mathrm{eff}} = \lambda (1 - T_{\mathrm{o}})^{+} \mathcal{R},$$
where $(A)^{+} = \max(0, A)$ is the positive-part airtime fraction remaining after beam
management time overhead `T_o`, `lam` is the BS spatial intensity, and `R` is the downlink ergodic
Shannon rate (Section V, lines 473–476). -/
def effectiveASE (lam T_o R : ℝ) : ℝ :=
  lam * max 0 (1 - T_o) * R

/-- Defining equation for `effectiveASE`. -/
theorem effectiveASE_def (lam T_o R : ℝ) :
    effectiveASE lam T_o R = lam * max 0 (1 - T_o) * R :=
  (rfl)

/-- Effective ASE per unit time in the **limited overhead case** (3GPP MPUE-Assumption #3,
Section V combined with Section IV-C1). -/
def effectiveASELimited (W Qmax lam v tau Tb Tc Rc alphaL alphaN P K sigmaSq : ℝ)
    (n k : ℕ) (gMainBS gSideBS gMainMT gSideMT : ℝ) : ℝ :=
  effectiveASE lam (limitedTimeOverhead lam v tau Tb Tc n)
    (modelErgodicShannonRate W Qmax lam v tau Rc alphaL alphaN P K sigmaSq n k
      gMainBS gSideBS gMainMT gSideMT)

/-- Defining equation for `effectiveASELimited`. -/
theorem effectiveASELimited_def (W Qmax lam v tau Tb Tc Rc alphaL alphaN P K sigmaSq : ℝ)
    (n k : ℕ) (gMainBS gSideBS gMainMT gSideMT : ℝ) :
    effectiveASELimited W Qmax lam v tau Tb Tc Rc alphaL alphaN P K sigmaSq n k
        gMainBS gSideBS gMainMT gSideMT =
      effectiveASE lam (limitedTimeOverhead lam v tau Tb Tc n)
        (modelErgodicShannonRate W Qmax lam v tau Rc alphaL alphaN P K sigmaSq n k
          gMainBS gSideBS gMainMT gSideMT) :=
  (rfl)

/-- Effective ASE per unit time in the **full overhead case** (3GPP MPUE-Assumption #1,
Section V combined with Section IV-C2). -/
def effectiveASEFull (W Qmax lam v tau Tb Tc Rc alphaL alphaN P K sigmaSq : ℝ)
    (n k : ℕ) (gMainBS gSideBS gMainMT gSideMT : ℝ) : ℝ :=
  effectiveASE lam (fullTimeOverhead lam v tau Tb Tc n k)
    (modelErgodicShannonRate W Qmax lam v tau Rc alphaL alphaN P K sigmaSq n k
      gMainBS gSideBS gMainMT gSideMT)

/-- Defining equation for `effectiveASEFull`. -/
theorem effectiveASEFull_def (W Qmax lam v tau Tb Tc Rc alphaL alphaN P K sigmaSq : ℝ)
    (n k : ℕ) (gMainBS gSideBS gMainMT gSideMT : ℝ) :
    effectiveASEFull W Qmax lam v tau Tb Tc Rc alphaL alphaN P K sigmaSq n k
        gMainBS gSideBS gMainMT gSideMT =
      effectiveASE lam (fullTimeOverhead lam v tau Tb Tc n k)
        (modelErgodicShannonRate W Qmax lam v tau Rc alphaL alphaN P K sigmaSq n k
          gMainBS gSideBS gMainMT gSideMT) :=
  (rfl)

/-- Effective ASE per unit time in the **probabilistic beam switch case** (Section V combined with
Section IV-C3). -/
def effectiveASEProb (W Qmax lam v tau Tb Tc Rc alphaL alphaN P K sigmaSq : ℝ)
    (n k : ℕ) (gMainBS gSideBS gMainMT gSideMT : ℝ) : ℝ :=
  effectiveASE lam (probTimeOverhead lam v tau Tb Tc n k)
    (modelErgodicShannonRate W Qmax lam v tau Rc alphaL alphaN P K sigmaSq n k
      gMainBS gSideBS gMainMT gSideMT)

/-- Defining equation for `effectiveASEProb`. -/
theorem effectiveASEProb_def (W Qmax lam v tau Tb Tc Rc alphaL alphaN P K sigmaSq : ℝ)
    (n k : ℕ) (gMainBS gSideBS gMainMT gSideMT : ℝ) :
    effectiveASEProb W Qmax lam v tau Tb Tc Rc alphaL alphaN P K sigmaSq n k
        gMainBS gSideBS gMainMT gSideMT =
      effectiveASE lam (probTimeOverhead lam v tau Tb Tc n k)
        (modelErgodicShannonRate W Qmax lam v tau Rc alphaL alphaN P K sigmaSq n k
          gMainBS gSideBS gMainMT gSideMT) :=
  (rfl)

/-- At zero BS intensity `lam = 0`, `effectiveASE` vanishes. -/
@[simp, grind =]
theorem effectiveASE_zero_intensity (T_o R : ℝ) : effectiveASE 0 T_o R = 0 := by
  simp [effectiveASE_def]

/-- At zero ergodic Shannon rate `R = 0`, `effectiveASE` vanishes. -/
@[simp, grind =]
theorem effectiveASE_zero_rate (lam T_o : ℝ) : effectiveASE lam T_o 0 = 0 := by
  simp [effectiveASE_def]

/-- When the time overhead satisfies `1 ≤ T_o` (100% or more of unit time spent on beam
management), `(1 - T_o)⁺ = 0` and `effectiveASE` vanishes. -/
theorem effectiveASE_eq_zero_of_one_le_overhead (lam : ℝ) {T_o : ℝ} (hTo : 1 ≤ T_o) (R : ℝ) :
    effectiveASE lam T_o R = 0 := by
  rw [effectiveASE_def, max_eq_left (sub_nonpos.mpr hTo), mul_zero, zero_mul]

/-- When `T_o ≤ 1`, `effectiveASE` simplifies to `lam * (1 - T_o) * R`. -/
theorem effectiveASE_eq_mul_one_sub_of_overhead_le_one (lam : ℝ) {T_o : ℝ} (hTo : T_o ≤ 1)
    (R : ℝ) :
    effectiveASE lam T_o R = lam * (1 - T_o) * R := by
  rw [effectiveASE_def, max_eq_right (sub_nonneg.mpr hTo)]

/-- For nonnegative BS intensity `0 ≤ lam` and nonnegative rate `0 ≤ R`, `effectiveASE` is
nonnegative. -/
theorem effectiveASE_nonneg {lam R : ℝ} (T_o : ℝ) (hlam : 0 ≤ lam) (hR : 0 ≤ R) :
    0 ≤ effectiveASE lam T_o R := by
  rw [effectiveASE_def]
  have hmax : 0 ≤ max (0 : ℝ) (1 - T_o) := le_max_left 0 (1 - T_o)
  positivity

/-- For `0 ≤ lam` and `0 ≤ R`, `effectiveASE` is antitone (nonincreasing) in the time overhead
`T_o`. -/
theorem effectiveASE_anti_overhead {lam T_o₁ T_o₂ R : ℝ} (hlam : 0 ≤ lam) (hR : 0 ≤ R)
    (hTo : T_o₁ ≤ T_o₂) :
    effectiveASE lam T_o₂ R ≤ effectiveASE lam T_o₁ R := by
  rw [effectiveASE_def, effectiveASE_def]
  have hmax : max (0 : ℝ) (1 - T_o₂) ≤ max (0 : ℝ) (1 - T_o₁) :=
    max_le_max_left 0 (sub_le_sub_left hTo 1)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmax hlam) hR

/-- For an omnidirectional MT (`k = 0`), `effectiveASEFull` equals `effectiveASELimited`. -/
@[simp, grind =]
theorem effectiveASEFull_zero_mtBeams
    (W Qmax lam v tau Tb Tc Rc alphaL alphaN P K sigmaSq : ℝ) (n : ℕ)
    (gMainBS gSideBS gMainMT gSideMT : ℝ) :
    effectiveASEFull W Qmax lam v tau Tb Tc Rc alphaL alphaN P K sigmaSq n 0
        gMainBS gSideBS gMainMT gSideMT =
      effectiveASELimited W Qmax lam v tau Tb Tc Rc alphaL alphaN P K sigmaSq n 0
        gMainBS gSideBS gMainMT gSideMT := by
  simp [effectiveASEFull_def, effectiveASELimited_def]

/-- For an omnidirectional MT (`k = 0`), `effectiveASEProb` equals `effectiveASELimited`. -/
@[simp, grind =]
theorem effectiveASEProb_zero_mtBeams
    (W Qmax lam v tau Tb Tc Rc alphaL alphaN P K sigmaSq : ℝ) (n : ℕ)
    (gMainBS gSideBS gMainMT gSideMT : ℝ) :
    effectiveASEProb W Qmax lam v tau Tb Tc Rc alphaL alphaN P K sigmaSq n 0
        gMainBS gSideBS gMainMT gSideMT =
      effectiveASELimited W Qmax lam v tau Tb Tc Rc alphaL alphaN P K sigmaSq n 0
        gMainBS gSideBS gMainMT gSideMT := by
  simp [effectiveASEProb_def, effectiveASELimited_def]

/-- Full-overhead effective ASE never exceeds probabilistic-switch effective ASE. -/
theorem effectiveASEFull_le_effectiveASEProb
    {W Qmax lam v tau Tb Tc Rc : ℝ} (alphaL alphaN P K sigmaSq : ℝ) (n k : ℕ)
    (gMainBS gSideBS gMainMT gSideMT : ℝ)
    (hW : 0 ≤ W) (hQ : 0 ≤ Qmax) (hlam : 0 ≤ lam) (hv : 0 ≤ v) (htau : 0 ≤ tau)
    (hTc : 0 ≤ Tc) (hRc : 0 ≤ Rc) :
    effectiveASEFull W Qmax lam v tau Tb Tc Rc alphaL alphaN P K sigmaSq n k
        gMainBS gSideBS gMainMT gSideMT ≤
      effectiveASEProb W Qmax lam v tau Tb Tc Rc alphaL alphaN P K sigmaSq n k
        gMainBS gSideBS gMainMT gSideMT :=
  effectiveASE_anti_overhead hlam
    (modelErgodicShannonRate_nonneg alphaL alphaN P K sigmaSq n k gMainBS gSideBS gMainMT gSideMT
      hW hQ hlam hv htau hRc)
    (probTimeOverhead_le_fullTimeOverhead lam tau Tb hv hTc n k)

/-- Probabilistic-switch effective ASE never exceeds limited-overhead effective ASE. -/
theorem effectiveASEProb_le_effectiveASELimited
    {W Qmax lam v tau Tb Tc Rc : ℝ} (alphaL alphaN P K sigmaSq : ℝ) (n k : ℕ)
    (gMainBS gSideBS gMainMT gSideMT : ℝ)
    (hW : 0 ≤ W) (hQ : 0 ≤ Qmax) (hlam : 0 ≤ lam) (hv : 0 ≤ v) (htau : 0 ≤ tau)
    (hTb : 0 ≤ Tb) (hTc : 0 ≤ Tc) (hRc : 0 ≤ Rc) :
    effectiveASEProb W Qmax lam v tau Tb Tc Rc alphaL alphaN P K sigmaSq n k
        gMainBS gSideBS gMainMT gSideMT ≤
      effectiveASELimited W Qmax lam v tau Tb Tc Rc alphaL alphaN P K sigmaSq n k
        gMainBS gSideBS gMainMT gSideMT :=
  effectiveASE_anti_overhead hlam
    (modelErgodicShannonRate_nonneg alphaL alphaN P K sigmaSq n k gMainBS gSideBS gMainMT gSideMT
      hW hQ hlam hv htau hRc)
    (limitedTimeOverhead_le_probTimeOverhead lam tau hv hTb hTc n k)

/-- Linear search attainment on `{0, ..., N}` (Section V, line 482): any real-valued objective
`f : ℕ → ℝ` attains a maximum at some `nStar ∈ Finset.Icc 0 N`. -/
theorem exists_max_on_Icc (f : ℕ → ℝ) (N : ℕ) :
    ∃ nStar ∈ Finset.Icc 0 N, ∀ n ∈ Finset.Icc 0 N, f n ≤ f nStar := by
  obtain ⟨nStar, hnStar, hmax⟩ :=
    Finset.exists_max_image (Finset.Icc 0 N) f ⟨0, Finset.left_mem_Icc.mpr (Nat.zero_le N)⟩
  exact ⟨nStar, hnStar, fun n hn ↦ hmax n hn⟩

/-- If an objective `f : ℕ → ℝ` satisfies `f n ≤ f 0` for all `n ≥ N`, then `f` attains a global
maximum `nStar = argmax_{n ∈ ℕ} f(n)` over all natural numbers `ℕ`. -/
theorem exists_global_max_of_eventually_le_zero (f : ℕ → ℝ) (N : ℕ)
    (hevent : ∀ n : ℕ, N ≤ n → f n ≤ f 0) :
    ∃ nStar : ℕ, ∀ n : ℕ, f n ≤ f nStar := by
  obtain ⟨nStar, _, hmax⟩ := exists_max_on_Icc f N
  refine ⟨nStar, fun n ↦ ?_⟩
  by_cases hn : n ≤ N
  · exact hmax n (Finset.mem_Icc.mpr ⟨Nat.zero_le n, hn⟩)
  · exact (hevent n (Nat.le_of_not_ge hn)).trans
      (hmax 0 (Finset.left_mem_Icc.mpr (Nat.zero_le N)))

private lemma exists_geomTimeOfStay_le_tau {lam v tau : ℝ}
    (hlam : 0 < lam) (hv : 0 < v) (htau : 0 < tau) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → geomTimeOfStay lam v n ≤ tau := by
  have ht : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (ht.eventually_ge_atTop (Real.pi / (Real.sqrt lam * v * tau)))
  refine ⟨N, fun n hNn ↦ ?_⟩
  have hpowN : (2 : ℝ) ^ N ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hNn
  have hbound : Real.pi / (Real.sqrt lam * v * tau) ≤ (2 : ℝ) ^ n := (hN N le_rfl).trans hpowN
  have hden1 : 0 < Real.sqrt lam * v * tau := by positivity
  have hden2 : 0 < (2 : ℝ) ^ n * Real.sqrt lam * v := by positivity
  rw [geomTimeOfStay_def, div_le_iff₀ hden2]
  have hmul : Real.pi ≤ (2 : ℝ) ^ n * (Real.sqrt lam * v * tau) :=
    (div_le_iff₀ hden1).mp hbound
  linarith

/-- **Existence of optimal BS beam index $n_* \in \mathbb{N}$ under limited overhead (Section V,
line 480).** When the SSB saturation overhead
$T_{\mathrm{b}} / \tau + \mu_{\mathrm{c}} T_{\mathrm{c}}$ is at least `1` (so that as
$2^n \to \infty$ and $\mu_{\mathrm{b}}(n) \to 1/\tau$, the time overhead eventually reaches
`1` and $\mathcal{R}_{\mathrm{eff}}^{\mathrm{lim}}(n, k)$ vanishes), there exists an optimal
BS beam index $n_* \in \mathbb{N}$ maximizing `effectiveASELimited` over all `n : ℕ`. -/
theorem exists_optimalBSBeamIndex_limited
    {W Qmax lam v tau Tb Tc Rc : ℝ} (alphaL alphaN P K sigmaSq : ℝ) (k : ℕ)
    (gMainBS gSideBS : ℕ → ℝ) (gMainMT gSideMT : ℝ)
    (hW : 0 ≤ W) (hQ : 0 ≤ Qmax) (hlam : 0 < lam) (hv : 0 < v) (htau : 0 < tau)
    (hRc : 0 ≤ Rc) (hsat : 1 ≤ Tb / tau + cellHandoverIntensity lam v * Tc) :
    ∃ nStar : ℕ, ∀ n : ℕ,
      effectiveASELimited W Qmax lam v tau Tb Tc Rc alphaL alphaN P K sigmaSq n k
          (gMainBS n) (gSideBS n) gMainMT gSideMT ≤
        effectiveASELimited W Qmax lam v tau Tb Tc Rc alphaL alphaN P K sigmaSq nStar k
          (gMainBS nStar) (gSideBS nStar) gMainMT gSideMT := by
  obtain ⟨N, hN⟩ := exists_geomTimeOfStay_le_tau hlam hv htau
  refine exists_global_max_of_eventually_le_zero _ N fun n hNn ↦ ?_
  have hTo : 1 ≤ limitedTimeOverhead lam v tau Tb Tc n := by
    rw [limitedTimeOverhead_def, effBeamReselectionIntensity_eq_inv_tau_of_ge (hN n hNn)]
    have heq : 1 / tau * Tb + cellHandoverIntensity lam v * Tc =
        Tb / tau + cellHandoverIntensity lam v * Tc := by ring
    linarith
  rw [effectiveASELimited_def, effectiveASE_eq_zero_of_one_le_overhead lam hTo]
  exact effectiveASE_nonneg _ hlam.le
    (modelErgodicShannonRate_nonneg alphaL alphaN P K sigmaSq 0 k
      (gMainBS 0) (gSideBS 0) gMainMT gSideMT hW hQ hlam.le hv.le htau.le hRc)

/-- **Existence of optimal BS beam index $n_* \in \mathbb{N}$ under full overhead (Section V,
line 480).** Whenever the SSB saturation overhead $2^k (T_{\mathrm{b}} / \tau + \mu_{\mathrm{c}}
T_{\mathrm{c}})$ is at least `1`, there exists an optimal BS beam index $n_* \in \mathbb{N}$
maximizing `effectiveASEFull` over all `n : ℕ`. -/
theorem exists_optimalBSBeamIndex_full
    {W Qmax lam v tau Tb Tc Rc : ℝ} (alphaL alphaN P K sigmaSq : ℝ) (k : ℕ)
    (gMainBS gSideBS : ℕ → ℝ) (gMainMT gSideMT : ℝ)
    (hW : 0 ≤ W) (hQ : 0 ≤ Qmax) (hlam : 0 < lam) (hv : 0 < v) (htau : 0 < tau)
    (hRc : 0 ≤ Rc) (hsat : 1 ≤ (2 : ℝ) ^ k * (Tb / tau + cellHandoverIntensity lam v * Tc)) :
    ∃ nStar : ℕ, ∀ n : ℕ,
      effectiveASEFull W Qmax lam v tau Tb Tc Rc alphaL alphaN P K sigmaSq n k
          (gMainBS n) (gSideBS n) gMainMT gSideMT ≤
        effectiveASEFull W Qmax lam v tau Tb Tc Rc alphaL alphaN P K sigmaSq nStar k
          (gMainBS nStar) (gSideBS nStar) gMainMT gSideMT := by
  obtain ⟨N, hN⟩ := exists_geomTimeOfStay_le_tau hlam hv htau
  refine exists_global_max_of_eventually_le_zero _ N fun n hNn ↦ ?_
  have hTo : 1 ≤ fullTimeOverhead lam v tau Tb Tc n k := by
    rw [fullTimeOverhead_eq_two_pow_mul_limitedTimeOverhead, limitedTimeOverhead_def,
      effBeamReselectionIntensity_eq_inv_tau_of_ge (hN n hNn)]
    have heq : (2 : ℝ) ^ k * (1 / tau * Tb + cellHandoverIntensity lam v * Tc) =
        (2 : ℝ) ^ k * (Tb / tau + cellHandoverIntensity lam v * Tc) := by ring
    linarith
  rw [effectiveASEFull_def, effectiveASE_eq_zero_of_one_le_overhead lam hTo]
  exact effectiveASE_nonneg _ hlam.le
    (modelErgodicShannonRate_nonneg alphaL alphaN P K sigmaSq 0 k
      (gMainBS 0) (gSideBS 0) gMainMT gSideMT hW hQ hlam.le hv.le htau.le hRc)

/-- **Existence of optimal BS beam index $n_* \in \mathbb{N}$ under probabilistic beam switch
overhead.** Whenever the SSB saturation overhead
$2^k (T_{\mathrm{b}} / \tau) + (p_{\mathrm{sw}}(k) 2^k + 1 - p_{\mathrm{sw}}(k))
\mu_{\mathrm{c}} T_{\mathrm{c}}$ is at least `1`, there exists an optimal BS beam index
$n_* \in \mathbb{N}$ maximizing `effectiveASEProb` over all `n : ℕ`. -/
theorem exists_optimalBSBeamIndex_prob
    {W Qmax lam v tau Tb Tc Rc : ℝ} (alphaL alphaN P K sigmaSq : ℝ) (k : ℕ)
    (gMainBS gSideBS : ℕ → ℝ) (gMainMT gSideMT : ℝ)
    (hW : 0 ≤ W) (hQ : 0 ≤ Qmax) (hlam : 0 < lam) (hv : 0 < v) (htau : 0 < tau)
    (hRc : 0 ≤ Rc)
    (hsat : 1 ≤ (2 : ℝ) ^ k * (Tb / tau) +
      (beamSwitchProb k * (2 : ℝ) ^ k + 1 - beamSwitchProb k) *
        cellHandoverIntensity lam v * Tc) :
    ∃ nStar : ℕ, ∀ n : ℕ,
      effectiveASEProb W Qmax lam v tau Tb Tc Rc alphaL alphaN P K sigmaSq n k
          (gMainBS n) (gSideBS n) gMainMT gSideMT ≤
        effectiveASEProb W Qmax lam v tau Tb Tc Rc alphaL alphaN P K sigmaSq nStar k
          (gMainBS nStar) (gSideBS nStar) gMainMT gSideMT := by
  obtain ⟨N, hN⟩ := exists_geomTimeOfStay_le_tau hlam hv htau
  refine exists_global_max_of_eventually_le_zero _ N fun n hNn ↦ ?_
  have hTo : 1 ≤ probTimeOverhead lam v tau Tb Tc n k := by
    rw [probTimeOverhead_def, effBeamReselectionIntensity_eq_inv_tau_of_ge (hN n hNn)]
    have heq : (2 : ℝ) ^ k * (1 / tau) * Tb +
        (beamSwitchProb k * (2 : ℝ) ^ k + 1 - beamSwitchProb k) *
          cellHandoverIntensity lam v * Tc =
        (2 : ℝ) ^ k * (Tb / tau) +
          (beamSwitchProb k * (2 : ℝ) ^ k + 1 - beamSwitchProb k) *
            cellHandoverIntensity lam v * Tc := by ring
    linarith
  rw [effectiveASEProb_def, effectiveASE_eq_zero_of_one_le_overhead lam hTo]
  exact effectiveASE_nonneg _ hlam.le
    (modelErgodicShannonRate_nonneg alphaL alphaN P K sigmaSq 0 k
      (gMainBS 0) (gSideBS 0) gMainMT gSideMT hW hQ hlam.le hv.le htau.le hRc)

/-! ### Section VI: Decibel and dBm Network Setup Conversions -/

/-- Conversion from decibels (`xDb` in $\mathrm{dB}$) to linear scale $10^{x_{\mathrm{dB}}/10}$
(used for maximum SINR $Q_{\mathrm{max}} = 30\,\mathrm{dB}$ in Section VI, Table III). -/
def dbToLinear (xDb : ℝ) : ℝ :=
  (10 : ℝ) ^ (xDb / 10)

/-- Defining equation for `dbToLinear`. -/
theorem dbToLinear_def (xDb : ℝ) : dbToLinear xDb = (10 : ℝ) ^ (xDb / 10) := (rfl)

/-- Conversion from decibel-milliwatts (`xDbm` in $\mathrm{dBm}$) to Watts
$10^{(x_{\mathrm{dBm}} - 30)/10}$ (used for transmit power $P \in \{36, 43\}\,\mathrm{dBm}$ and
noise spectral density $N_0 = -174\,\mathrm{dBm/Hz}$ in Section VI, Table III). -/
def dbmToWatts (xDbm : ℝ) : ℝ :=
  (10 : ℝ) ^ ((xDbm - 30) / 10)

/-- Defining equation for `dbmToWatts`. -/
theorem dbmToWatts_def (xDbm : ℝ) : dbmToWatts xDbm = (10 : ℝ) ^ ((xDbm - 30) / 10) := (rfl)

/-- `dbmToWatts` equals `dbToLinear` shifted by `30` dB ($1\,\mathrm{W} = 30\,\mathrm{dBm}$). -/
theorem dbmToWatts_eq_dbToLinear_sub (xDbm : ℝ) : dbmToWatts xDbm = dbToLinear (xDbm - 30) :=
  (rfl)

/-- `dbToLinear` is strictly positive for all real dB values. -/
theorem dbToLinear_pos (xDb : ℝ) : 0 < dbToLinear xDb :=
  Real.rpow_pos_of_pos (by norm_num) _

/-- `dbmToWatts` is strictly positive for all real dBm values. -/
theorem dbmToWatts_pos (xDbm : ℝ) : 0 < dbmToWatts xDbm :=
  Real.rpow_pos_of_pos (by norm_num) _

/-! ### Section VII-B: Heterogeneous Mix of Mobile Terminals -/

/-- Weighted mixture performance $\sum_{i \in S} p_i V_i$ across a finite set `S` of mobile
terminal classes (Section VII-B, lines 661 and 675). -/
def mixedMTPerformance {ι : Type*} (s : Finset ι) (weights values : ι → ℝ) : ℝ :=
  ∑ i ∈ s, weights i * values i

/-- Defining equation for `mixedMTPerformance`. -/
theorem mixedMTPerformance_def {ι : Type*} (s : Finset ι) (weights values : ι → ℝ) :
    mixedMTPerformance s weights values = ∑ i ∈ s, weights i * values i :=
  (rfl)

/-- If all class weights and class performance values are nonnegative, the mixture performance is
nonnegative. -/
theorem mixedMTPerformance_nonneg {ι : Type*} (s : Finset ι) {weights values : ι → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ weights i) (hv : ∀ i ∈ s, 0 ≤ values i) :
    0 ≤ mixedMTPerformance s weights values :=
  Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw i hi) (hv i hi)

/-- For any probability distribution `weights` on `s` (`0 ≤ weights i` and
`∑ i ∈ s, weights i = 1`), the heterogeneous mixture performance cannot exceed an upper bound `M`
satisfied by every class. -/
theorem mixedMTPerformance_le_max {ι : Type*} (s : Finset ι) {weights values : ι → ℝ} {M : ℝ}
    (hw : ∀ i ∈ s, 0 ≤ weights i) (hsum : ∑ i ∈ s, weights i = 1)
    (hle : ∀ i ∈ s, values i ≤ M) :
    mixedMTPerformance s weights values ≤ M := by
  calc
    mixedMTPerformance s weights values = ∑ i ∈ s, weights i * values i := rfl
    _ ≤ ∑ i ∈ s, weights i * M :=
      Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (hle i hi) (hw i hi)
    _ = (∑ i ∈ s, weights i) * M := (Finset.sum_mul s weights M).symm
    _ = M := by rw [hsum, one_mul]

/-- If additionally at least one class `i₀ ∈ s` has strictly positive weight `0 < weights i₀` and
strictly smaller value `values i₀ < M`, the mixture performance is strictly less than `M`. -/
theorem mixedMTPerformance_lt_max_of_pos {ι : Type*} (s : Finset ι) {weights values : ι → ℝ}
    {M : ℝ} (hw : ∀ i ∈ s, 0 ≤ weights i) (hsum : ∑ i ∈ s, weights i = 1)
    (hle : ∀ i ∈ s, values i ≤ M) {i₀ : ι} (hi₀ : i₀ ∈ s) (hw₀ : 0 < weights i₀)
    (hlt₀ : values i₀ < M) :
    mixedMTPerformance s weights values < M := by
  have hsum_lt : ∑ i ∈ s, weights i * values i < ∑ i ∈ s, weights i * M :=
    Finset.sum_lt_sum (fun i hi ↦ mul_le_mul_of_nonneg_left (hle i hi) (hw i hi))
      ⟨i₀, hi₀, mul_lt_mul_of_pos_left hlt₀ hw₀⟩
  calc
    mixedMTPerformance s weights values = ∑ i ∈ s, weights i * values i := rfl
    _ < ∑ i ∈ s, weights i * M := hsum_lt
    _ = (∑ i ∈ s, weights i) * M := (Finset.sum_mul s weights M).symm
    _ = M := by rw [hsum, one_mul]

/-- **Section VII-B Dominance of Homogeneous High-Gain MTs under Limited Overhead (line 663).**
In the limited-overhead regime (where $T_{\mathrm{o}}^{\mathrm{lim}}(n)$ does not depend on the
MT beam index $k$), any convex mixture of MT beam classes $k \in S$ achieves effective ASE at
most that of a homogeneous network of class $k_{\max}$ whenever
$\mathcal{R}(n, k) \le \mathcal{R}(n, k_{\max})$ for all $k \in S$. -/
theorem mixedMTLimitedASE_le_homogeneous
    {W Qmax lam v tau Tb Tc Rc : ℝ} (alphaL alphaN P K sigmaSq : ℝ) (n : ℕ)
    (gMainBS gSideBS : ℝ) (gMainMT gSideMT : ℕ → ℝ)
    (s : Finset ℕ) (weights : ℕ → ℝ) (kMax : ℕ)
    (hlam : 0 ≤ lam) (hw : ∀ k ∈ s, 0 ≤ weights k) (hsum : ∑ k ∈ s, weights k = 1)
    (hR : ∀ k ∈ s,
      modelErgodicShannonRate W Qmax lam v tau Rc alphaL alphaN P K sigmaSq n k
          gMainBS gSideBS (gMainMT k) (gSideMT k) ≤
        modelErgodicShannonRate W Qmax lam v tau Rc alphaL alphaN P K sigmaSq n kMax
          gMainBS gSideBS (gMainMT kMax) (gSideMT kMax)) :
    mixedMTPerformance s weights (fun k ↦
      effectiveASELimited W Qmax lam v tau Tb Tc Rc alphaL alphaN P K sigmaSq n k
        gMainBS gSideBS (gMainMT k) (gSideMT k)) ≤
      effectiveASELimited W Qmax lam v tau Tb Tc Rc alphaL alphaN P K sigmaSq n kMax
        gMainBS gSideBS (gMainMT kMax) (gSideMT kMax) := by
  refine mixedMTPerformance_le_max s hw hsum fun k hk ↦ ?_
  rw [effectiveASELimited_def, effectiveASELimited_def, effectiveASE_def, effectiveASE_def]
  have hfac : 0 ≤ lam * max (0 : ℝ) (1 - limitedTimeOverhead lam v tau Tb Tc n) :=
    mul_nonneg hlam (le_max_left 0 _)
  exact mul_le_mul_of_nonneg_left (hR k hk) hfac

/-! ### Section VIII: Monotonicity and Scaling Laws for New Performance Metrics -/

/-- For `0 < lam`, `0 < v`, and `0 < tau`, the beam misalignment probability $p_{\mathrm{bm}}(n)$
strictly increases with the beam index `n` (Section VIII-A, line 683). -/
theorem beamMisalignmentProb_strictMono_beams {lam v tau : ℝ}
    (hlam : 0 < lam) (hv : 0 < v) (htau : 0 < tau) :
    StrictMono (beamMisalignmentProb lam v tau) := by
  intro m n hmn
  rw [beamMisalignmentProb_def, beamMisalignmentProb_def, sub_lt_sub_iff_left, Real.exp_lt_exp]
  have hpow : (2 : ℝ) ^ m < (2 : ℝ) ^ n := pow_lt_pow_right₀ (by norm_num) hmn
  have hpos : 0 < Real.sqrt lam * v * tau / Real.pi := by positivity
  have hmul : (2 : ℝ) ^ m * (Real.sqrt lam * v * tau / Real.pi) <
      (2 : ℝ) ^ n * (Real.sqrt lam * v * tau / Real.pi) :=
    mul_lt_mul_of_pos_right hpow hpos
  have heq₁ : (2 : ℝ) ^ m * Real.sqrt lam * v * tau / Real.pi =
      (2 : ℝ) ^ m * (Real.sqrt lam * v * tau / Real.pi) := by ring
  have heq₂ : (2 : ℝ) ^ n * Real.sqrt lam * v * tau / Real.pi =
      (2 : ℝ) ^ n * (Real.sqrt lam * v * tau / Real.pi) := by ring
  linarith

/-- For `0 < lam` and `0 < tau`, the beam misalignment probability $p_{\mathrm{bm}}(n)$ strictly
increases with MT speed `v` (Section VIII-A, line 683, Fig. 11b). -/
theorem beamMisalignmentProb_strictMono_speed {lam tau v₁ v₂ : ℝ}
    (hlam : 0 < lam) (htau : 0 < tau) (n : ℕ) (hv : v₁ < v₂) :
    beamMisalignmentProb lam v₁ tau n < beamMisalignmentProb lam v₂ tau n := by
  rw [beamMisalignmentProb_def, beamMisalignmentProb_def, sub_lt_sub_iff_left, Real.exp_lt_exp]
  have hpos : 0 < (2 : ℝ) ^ n * Real.sqrt lam * tau / Real.pi := by positivity
  have hmul : v₁ * ((2 : ℝ) ^ n * Real.sqrt lam * tau / Real.pi) <
      v₂ * ((2 : ℝ) ^ n * Real.sqrt lam * tau / Real.pi) :=
    mul_lt_mul_of_pos_right hv hpos
  have heq₁ : (2 : ℝ) ^ n * Real.sqrt lam * v₁ * tau / Real.pi =
      v₁ * ((2 : ℝ) ^ n * Real.sqrt lam * tau / Real.pi) := by ring
  have heq₂ : (2 : ℝ) ^ n * Real.sqrt lam * v₂ * tau / Real.pi =
      v₂ * ((2 : ℝ) ^ n * Real.sqrt lam * tau / Real.pi) := by ring
  linarith

/-- For `0 < lam` and `0 < v`, the beam misalignment probability $p_{\mathrm{bm}}(n)$ strictly
increases with SSB periodicity `tau` (Section VIII-A, line 683, Fig. 11c). -/
theorem beamMisalignmentProb_strictMono_period {lam v tau₁ tau₂ : ℝ}
    (hlam : 0 < lam) (hv : 0 < v) (n : ℕ) (htau : tau₁ < tau₂) :
    beamMisalignmentProb lam v tau₁ n < beamMisalignmentProb lam v tau₂ n := by
  rw [beamMisalignmentProb_def, beamMisalignmentProb_def, sub_lt_sub_iff_left, Real.exp_lt_exp]
  have hpos : 0 < (2 : ℝ) ^ n * Real.sqrt lam * v / Real.pi := by positivity
  have hmul : tau₁ * ((2 : ℝ) ^ n * Real.sqrt lam * v / Real.pi) <
      tau₂ * ((2 : ℝ) ^ n * Real.sqrt lam * v / Real.pi) :=
    mul_lt_mul_of_pos_right htau hpos
  have heq₁ : (2 : ℝ) ^ n * Real.sqrt lam * v * tau₁ / Real.pi =
      tau₁ * ((2 : ℝ) ^ n * Real.sqrt lam * v / Real.pi) := by ring
  have heq₂ : (2 : ℝ) ^ n * Real.sqrt lam * v * tau₂ / Real.pi =
      tau₂ * ((2 : ℝ) ^ n * Real.sqrt lam * v / Real.pi) := by ring
  linarith

/-- For `0 < v`, `0 < tau`, and `0 < isd₁ < isd₂`, increasing the inter-site distance
$\mathrm{ISD}$ strictly decreases the beam misalignment probability
$p_{\mathrm{bm}}(\lambda(\mathrm{ISD}), v, \tau, n)$ (Section VIII-A, line 683, Fig. 11a). -/
theorem beamMisalignmentProb_strictAnti_isd {v tau isd₁ isd₂ : ℝ}
    (hv : 0 < v) (htau : 0 < tau) (hisd₁ : 0 < isd₁) (hisd : isd₁ < isd₂) (n : ℕ) :
    beamMisalignmentProb (intensityOfISD isd₂) v tau n <
      beamMisalignmentProb (intensityOfISD isd₁) v tau n := by
  have hlam₂ : 0 < intensityOfISD isd₂ := by
    rw [intensityOfISD_def]
    have : 0 < isd₂ := hisd₁.trans hisd
    positivity
  have hlam_lt : intensityOfISD isd₂ < intensityOfISD isd₁ :=
    intensityOfISD_strictAntiOn hisd₁ (hisd₁.trans hisd) hisd
  rw [beamMisalignmentProb_def, beamMisalignmentProb_def, sub_lt_sub_iff_left, Real.exp_lt_exp]
  have hsqrt : Real.sqrt (intensityOfISD isd₂) < Real.sqrt (intensityOfISD isd₁) :=
    Real.sqrt_lt_sqrt hlam₂.le hlam_lt
  have hpos : 0 < (2 : ℝ) ^ n * v * tau / Real.pi := by positivity
  have hmul : Real.sqrt (intensityOfISD isd₂) * ((2 : ℝ) ^ n * v * tau / Real.pi) <
      Real.sqrt (intensityOfISD isd₁) * ((2 : ℝ) ^ n * v * tau / Real.pi) :=
    mul_lt_mul_of_pos_right hsqrt hpos
  have heq₁ : (2 : ℝ) ^ n * Real.sqrt (intensityOfISD isd₂) * v * tau / Real.pi =
      Real.sqrt (intensityOfISD isd₂) * ((2 : ℝ) ^ n * v * tau / Real.pi) := by ring
  have heq₂ : (2 : ℝ) ^ n * Real.sqrt (intensityOfISD isd₁) * v * tau / Real.pi =
      Real.sqrt (intensityOfISD isd₁) * ((2 : ℝ) ^ n * v * tau / Real.pi) := by ring
  linarith

/-- For `0 < lam` and `0 < v`, the geometry-based time-of-stay $T_{\mathrm{st}}(n)$ strictly
decreases with the BS beam index `n` (Section IX, line 722). -/
theorem geomTimeOfStay_strictAnti_beams {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v) :
    StrictAnti (geomTimeOfStay lam v) := by
  intro m n hmn
  rw [geomTimeOfStay_def, geomTimeOfStay_def]
  have hpow : (2 : ℝ) ^ m < (2 : ℝ) ^ n := pow_lt_pow_right₀ (by norm_num) hmn
  have hpos : 0 < Real.sqrt lam * v := by positivity
  have hden : (2 : ℝ) ^ m * Real.sqrt lam * v < (2 : ℝ) ^ n * Real.sqrt lam * v := by
    have := mul_lt_mul_of_pos_right hpow hpos
    linarith
  exact div_lt_div_of_pos_left Real.pi_pos (by positivity) hden

/-- For `0 < lam` and `0 < v₁ < v₂`, the geometry-based time-of-stay $T_{\mathrm{st}}(n)$ strictly
decreases with MT speed `v`. -/
theorem geomTimeOfStay_strictAnti_speed {lam v₁ v₂ : ℝ} (hlam : 0 < lam) (hv₁ : 0 < v₁)
    (hv : v₁ < v₂) (n : ℕ) :
    geomTimeOfStay lam v₂ n < geomTimeOfStay lam v₁ n := by
  rw [geomTimeOfStay_def, geomTimeOfStay_def]
  have hpos : 0 < (2 : ℝ) ^ n * Real.sqrt lam := by positivity
  have hden : (2 : ℝ) ^ n * Real.sqrt lam * v₁ < (2 : ℝ) ^ n * Real.sqrt lam * v₂ :=
    mul_lt_mul_of_pos_left hv hpos
  exact div_lt_div_of_pos_left Real.pi_pos (by positivity) hden

/-- For `0 < lam` and `0 < v`, the effective beam reselection intensity $\mu_{\mathrm{b}}(n)$ is
monotone (nondecreasing) in the BS beam index `n`. -/
theorem effBeamReselectionIntensity_mono_beams {lam v : ℝ} (tau : ℝ) (hlam : 0 < lam) (hv : 0 < v) :
    Monotone (effBeamReselectionIntensity lam v tau) := by
  intro m n hmn
  rw [effBeamReselectionIntensity_def, effBeamReselectionIntensity_def]
  have hpos : 0 < 1 / geomBeamReselectionIntensity lam v n :=
    one_div_pos.mpr (geomBeamReselectionIntensity_pos hlam hv n)
  have hle_geom : geomBeamReselectionIntensity lam v m ≤ geomBeamReselectionIntensity lam v n := by
    rw [geomBeamReselectionIntensity_def, geomBeamReselectionIntensity_def]
    have hpow : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hmn
    have hfac : 0 ≤ Real.sqrt lam * v / Real.pi := by positivity
    simpa only [mul_assoc, mul_div_assoc] using mul_le_mul_of_nonneg_right hpow hfac
  have hinv : 1 / geomBeamReselectionIntensity lam v n ≤ 1 / geomBeamReselectionIntensity lam v m :=
    one_div_le_one_div_of_le (geomBeamReselectionIntensity_pos hlam hv m) hle_geom
  exact one_div_le_one_div_of_le (hpos.trans_le (le_max_right _ _)) (max_le_max_left tau hinv)

/-- For `0 < lam` and `0 < v`, the effective time-of-stay $T_{\mathrm{eff,st}}(n)$ is antitone
(nonincreasing) in the BS beam index `n`. -/
theorem effTimeOfStay_anti_beams {lam v : ℝ} (tau : ℝ) (hlam : 0 < lam) (hv : 0 < v) :
    Antitone (effTimeOfStay lam v tau) := by
  intro m n hmn
  rw [effTimeOfStay_eq_inv_effBeamReselectionIntensity,
    effTimeOfStay_eq_inv_effBeamReselectionIntensity]
  exact one_div_le_one_div_of_le (effBeamReselectionIntensity_pos tau hlam hv m)
    (effBeamReselectionIntensity_mono_beams tau hlam hv hmn)

/-- For `0 < lam`, `0 < v`, and `0 ≤ Tb`, the limited time overhead
$T_{\mathrm{o}}^{\mathrm{lim}}(n)$ is monotone (nondecreasing) in the BS beam index `n`
(Section VIII-B, line 711). -/
theorem limitedTimeOverhead_mono_beams {lam v Tb : ℝ} (tau Tc : ℝ)
    (hlam : 0 < lam) (hv : 0 < v) (hTb : 0 ≤ Tb) :
    Monotone (fun n ↦ limitedTimeOverhead lam v tau Tb Tc n) := by
  intro m n hmn
  dsimp only
  rw [limitedTimeOverhead_def, limitedTimeOverhead_def]
  exact add_le_add_left
    (mul_le_mul_of_nonneg_right (effBeamReselectionIntensity_mono_beams tau hlam hv hmn) hTb) _

/-- For `0 < lam`, `0 < v`, and `0 ≤ Tb`, the full time overhead
$T_{\mathrm{o}}^{\mathrm{full}}(n, k)$ is monotone (nondecreasing) in the BS beam index `n`
(Section VIII-B, line 711). -/
theorem fullTimeOverhead_mono_beams {lam v Tb : ℝ} (tau Tc : ℝ)
    (hlam : 0 < lam) (hv : 0 < v) (hTb : 0 ≤ Tb) (k : ℕ) :
    Monotone (fun n ↦ fullTimeOverhead lam v tau Tb Tc n k) := by
  intro m n hmn
  dsimp only
  rw [fullTimeOverhead_eq_two_pow_mul_limitedTimeOverhead,
    fullTimeOverhead_eq_two_pow_mul_limitedTimeOverhead]
  exact mul_le_mul_of_nonneg_left (limitedTimeOverhead_mono_beams tau Tc hlam hv hTb hmn)
    (by positivity)

/-- For `0 < lam`, `0 < v`, and `0 ≤ Tb`, the probabilistic beam switch time overhead
$T_{\mathrm{o}}^{\mathrm{prob}}(n, k)$ is monotone (nondecreasing) in the BS beam index `n`
(Section VIII-B, line 711). -/
theorem probTimeOverhead_mono_beams {lam v Tb : ℝ} (tau Tc : ℝ)
    (hlam : 0 < lam) (hv : 0 < v) (hTb : 0 ≤ Tb) (k : ℕ) :
    Monotone (fun n ↦ probTimeOverhead lam v tau Tb Tc n k) := by
  intro m n hmn
  dsimp only
  rw [probTimeOverhead_def, probTimeOverhead_def]
  exact add_le_add_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (effBeamReselectionIntensity_mono_beams tau hlam hv hmn)
      (by positivity)) hTb) _

/-- For `0 ≤ lam₁ < lam₂`, `0 < v`, `0 < Tc`, and `1 ≤ k`, the overhead reduction
$T_{\mathrm{o}}^{\mathrm{full}}(n, k) - T_{\mathrm{o}}^{\mathrm{prob}}(n, k)$ achieved by
probabilistic beam switching strictly increases with BS density `lam` (Section VIII-B, line 711). -/
theorem fullTimeOverhead_sub_probTimeOverhead_strictMono_intensity
    {lam₁ lam₂ v Tc : ℝ} (tau Tb : ℝ) (hlam₁ : 0 ≤ lam₁) (hlam : lam₁ < lam₂)
    (hv : 0 < v) (hTc : 0 < Tc) (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    fullTimeOverhead lam₁ v tau Tb Tc n k - probTimeOverhead lam₁ v tau Tb Tc n k <
      fullTimeOverhead lam₂ v tau Tb Tc n k - probTimeOverhead lam₂ v tau Tb Tc n k := by
  rw [fullTimeOverhead_sub_probTimeOverhead, fullTimeOverhead_sub_probTimeOverhead,
    cellHandoverIntensity_def, cellHandoverIntensity_def]
  have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ k := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk
  have hpow : 0 < (2 : ℝ) ^ k - 1 := by linarith
  have hsw : 0 < 1 - beamSwitchProb k := sub_pos.mpr (beamSwitchProb_lt_one k)
  have hsqrt : Real.sqrt lam₁ < Real.sqrt lam₂ := Real.sqrt_lt_sqrt hlam₁ hlam
  have hcell : 4 * Real.sqrt lam₁ * v / Real.pi < 4 * Real.sqrt lam₂ * v / Real.pi := by
    have : 4 * Real.sqrt lam₁ * v < 4 * Real.sqrt lam₂ * v := by nlinarith
    exact div_lt_div_of_pos_right this Real.pi_pos
  have hcoef : 0 < ((2 : ℝ) ^ k - 1) * (1 - beamSwitchProb k) := mul_pos hpow hsw
  have hmul := mul_lt_mul_of_pos_left hcell hcoef
  exact mul_lt_mul_of_pos_right hmul hTc

/-- For `0 < v`, `0 < Tc`, `1 ≤ k`, and `0 < isd₁ < isd₂`, smaller inter-site distance
$\mathrm{ISD}$ (denser network) yields a strictly larger overhead reduction
$T_{\mathrm{o}}^{\mathrm{full}}(n, k) - T_{\mathrm{o}}^{\mathrm{prob}}(n, k)$ from probabilistic
beam switching (Section VIII-B, line 711). -/
theorem fullTimeOverhead_sub_probTimeOverhead_strictAnti_isd
    {v Tc isd₁ isd₂ : ℝ} (tau Tb : ℝ) (hv : 0 < v) (hTc : 0 < Tc)
    (hisd₁ : 0 < isd₁) (hisd : isd₁ < isd₂) (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    fullTimeOverhead (intensityOfISD isd₂) v tau Tb Tc n k -
        probTimeOverhead (intensityOfISD isd₂) v tau Tb Tc n k <
      fullTimeOverhead (intensityOfISD isd₁) v tau Tb Tc n k -
        probTimeOverhead (intensityOfISD isd₁) v tau Tb Tc n k := by
  have hlam₂ : 0 ≤ intensityOfISD isd₂ := by
    rw [intensityOfISD_def]
    have : 0 < isd₂ := hisd₁.trans hisd
    positivity
  exact fullTimeOverhead_sub_probTimeOverhead_strictMono_intensity tau Tb hlam₂
    (intensityOfISD_strictAntiOn hisd₁ (hisd₁.trans hisd) hisd) hv hTc n hk

end Papers.arxiv_2012_03181

end
