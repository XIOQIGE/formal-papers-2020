module

public import PaperLib.Probability.PointProcess.PoissonConfigMeasure
public import PaperLib.Probability.StochasticGeometry.BooleanModel
public import Papers.arxiv_2004_13114.SpatialProfile

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# $\tau$-Tolerance Sensed Area Fractions and Coverage Improvement Factor

Formalizes Section III.A–B of Kaushlendra Pandey and Abhishek Gupta, *"Coverage Improvement of
Wireless Sensor Networks via Spatial Profile Information"* (`arXiv:2004.13114v1`,
`CovImpCorrelationv12.2.tex`, lines 236–300):

- **Joint measurability of sensor coverage counts**: `measurable_coveringSensorCount` and
  `measurableSet_isExactKCovered`.
- **Exact $k$-coverage probability (Lemma 3)**: `prob_isExactKCovered` and
  `prob_isExactKCovered_real`.
- **$\tau$-tolerance at-most-$m$-sensed area fraction $\nu_m(\tau)$ (Theorem 1)**:
  `atMostMSensedAreaFraction`, `atMostMSensedAreaFraction_eq_bochner_integral`, and
  `atMostMSensedAreaFraction_eq`.
- **$\tau$-tolerance sensed area fraction $\nu(\tau)$, vacant area fraction
  $\nu_{\mathrm{o}}(\tau)$, and coverage improvement factor $\eta(\tau)$ (Eq. (6) and
  Corollaries 1–2)**:
  `sensedAreaFraction`, `sensedAreaFraction_eq`, `tendsto_atMostMSensedAreaFraction_atTop`,
  `vacantAreaFraction`, `vacantAreaFraction_eq`, `vacantAreaFraction_eq_uncovered`,
  `coverageImprovementFactor`, and `coverageImprovementFactor_eq`.

## Main declarations

- `Papers.arxiv_2004_13114.measurable_coveringSensorCount`,
  `Papers.arxiv_2004_13114.measurableSet_isExactKCovered`.
- `Papers.arxiv_2004_13114.prob_isExactKCovered`,
  `Papers.arxiv_2004_13114.prob_isExactKCovered_real`.
- `Papers.arxiv_2004_13114.atMostMSensedAreaFraction`,
  `Papers.arxiv_2004_13114.atMostMSensedAreaFraction_eq_bochner_integral`,
  `Papers.arxiv_2004_13114.atMostMSensedAreaFraction_eq`.
- `Papers.arxiv_2004_13114.sensedAreaFraction`,
  `Papers.arxiv_2004_13114.sensedAreaFraction_eq`,
  `Papers.arxiv_2004_13114.tendsto_atMostMSensedAreaFraction_atTop`.
- `Papers.arxiv_2004_13114.vacantAreaFraction`,
  `Papers.arxiv_2004_13114.vacantAreaFraction_eq`,
  `Papers.arxiv_2004_13114.vacantAreaFraction_eq_uncovered`.
- `Papers.arxiv_2004_13114.coverageImprovementFactor`,
  `Papers.arxiv_2004_13114.coverageImprovementFactor_eq`.

## Source correspondence

- `CovImpCorrelationv12.2.tex` (`arXiv:2004.13114v1`):
  - Section III.A, Eq. (5) (lines 240–248):
    `atMostMSensedAreaFraction`, `atMostMSensedAreaFraction_eq_bochner_integral`.
  - Section III.A, Lemma 3 (lines 249–258):
    `prob_isExactKCovered`, `prob_isExactKCovered_real`.
  - Section III.A, Theorem 1 (lines 260–266):
    `atMostMSensedAreaFraction_eq`.
  - Section III.B, $\tau$-SAF & Eq. (6) (lines 268–275):
    `sensedAreaFraction`, `tendsto_atMostMSensedAreaFraction_atTop`.
  - Section III.B, Corollary 1 (lines 276–284): `sensedAreaFraction_eq`.
  - Section III.B, Corollary 2 (lines 285–287):
    `vacantAreaFraction`, `vacantAreaFraction_eq`, `vacantAreaFraction_eq_uncovered`.
  - Section III.B, Coverage Improvement Factor (lines 288–299):
    `coverageImprovementFactor`, `coverageImprovementFactor_eq`.

## Formalization notes

- In Lemma 3 (`CovImpCorrelationv12.2.tex:252`), the display equation prints
  `exp(-λ π R_S(τ)^2) (-λ π R_S(τ)^2)^k / k!` with a stray minus sign in the numerator, which
  would make the expression negative for odd `k` whenever `λ R_S(τ) > 0`. Theorem 1 at line 263
  uses the intended positive sign `(λ π R_S(τ)^2)^k`. See `README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal Pointwise Topology

namespace Papers.arxiv_2004_13114

/-! ### 1. Joint Measurability of Sensor Coverage Counts -/

section CoverageMeasurability

private lemma toMeasure_closedBall_eq_coveringSensorCount (R_eff : ℝ) (ω : PointConfig Plane)
    (z : Plane) :
    ω.toMeasure (Metric.closedBall z R_eff) = (coveringSensorCount R_eff ω z : ℝ≥0∞) := by
  rw [coveringSensorCount_def,
    ← windowCountENN_eq_coe_windowCount_of_isBounded Metric.isBounded_closedBall,
    windowCountENN_eq_toMeasure measurableSet_closedBall]

private lemma measurable_toMeasure_ball (r : ℝ) :
    Measurable fun p : PointConfig Plane × Plane ↦ p.1.toMeasure (Metric.ball p.2 r) := by
  classical
  let D : ℕ → Plane := TopologicalSpace.denseSeq Plane
  have hD : DenseRange D := TopologicalSpace.denseRange_denseSeq Plane
  let U : ℕ × ℕ → Set Plane := fun q ↦ Metric.ball (D q.1) (r - 1 / ((q.2 : ℝ) + 1))
  let B : ℕ × ℕ → Set Plane := fun q ↦ Metric.ball (D q.1) (1 / ((q.2 : ℝ) + 1))
  have hball_eq (z : Plane) :
      Metric.ball z r = ⋃ q : ℕ × ℕ, if z ∈ U q then B q else ∅ := by
    ext x
    simp only [mem_iUnion]
    constructor
    · intro hx
      rw [Metric.mem_ball] at hx
      let ε : ℝ := (r - dist x z) / 3
      have hε : 0 < ε := by dsimp only [ε]; linarith
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
      dsimp only [ε] at hm
      have hm_pos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      obtain ⟨n, hn⟩ := Metric.denseRange_iff.mp hD x (1 / ((m : ℝ) + 1)) hm_pos
      refine ⟨⟨n, m⟩, ?_⟩
      have h1 : dist (D n) x = dist x (D n) := dist_comm _ _
      have h2 : dist (D n) z ≤ dist (D n) x + dist x z := dist_triangle _ _ _
      have h3 : dist z (D n) = dist (D n) z := dist_comm _ _
      have hzU : z ∈ U ⟨n, m⟩ := by
        dsimp only [U]
        rw [Metric.mem_ball]
        linarith
      rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hzU hnot]
      dsimp only [B]
      rw [Metric.mem_ball]
      linarith
    · rintro ⟨⟨n, m⟩, h⟩
      split_ifs at h with hzU
      · dsimp only [U] at hzU
        dsimp only [B] at h
        rw [Metric.mem_ball] at hzU h ⊢
        have hcomm : dist (D n) z = dist z (D n) := dist_comm _ _
        have htri : dist x z ≤ dist x (D n) + dist (D n) z := dist_triangle _ _ _
        linarith
      · exact False.elim h
  let e : ℕ ≃ ℕ × ℕ := Nat.pairEquiv.symm
  let S : ℕ → Plane → Set Plane :=
    fun N z ↦ ⋃ k ∈ Finset.range N, if z ∈ U (e k) then B (e k) else ∅
  have hS_meas (N : ℕ) :
      Measurable fun p : PointConfig Plane × Plane ↦ p.1.toMeasure (S N p.2) := by
    let I : Plane → Finset ℕ := fun z ↦ (Finset.range N).filter (fun k ↦ z ∈ U (e k))
    have hSI (z : Plane) : S N z = ⋃ k ∈ I z, B (e k) := by
      ext x
      simp only [S, I, mem_iUnion]
      constructor
      · rintro ⟨k, hk, h⟩
        split_ifs at h with hz
        · exact ⟨k, Finset.mem_filter.mpr ⟨hk, hz⟩, h⟩
        · exact False.elim h
      · rintro ⟨k, hk, h⟩
        obtain ⟨hkR, hz⟩ := Finset.mem_filter.mp hk
        exact ⟨k, hkR, by rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hz hnot]; exact h⟩
    have hI_meas (s : Finset ℕ) : MeasurableSet {z : Plane | I z = s} := by
      by_cases hs : s ⊆ Finset.range N
      · have heq : {z : Plane | I z = s} =
            (⋂ k ∈ s, U (e k)) ∩ (⋂ k ∈ Finset.range N \ s, (U (e k))ᶜ) := by
          ext z
          simp only [I, Finset.ext_iff, Finset.mem_filter, mem_ofPred_eq, mem_inter_iff,
            mem_iInter, mem_compl_iff, Finset.mem_sdiff]
          constructor
          · intro h
            exact ⟨fun k hk ↦ ((h k).mpr hk).2, fun k ⟨hk1, hk2⟩ hzk ↦ hk2 ((h k).mp ⟨hk1, hzk⟩)⟩
          · rintro ⟨h1, h2⟩ k
            refine ⟨fun ⟨hk1, hzk⟩ ↦ by_contra fun hks ↦ h2 k ⟨hk1, hks⟩ hzk, ?_⟩
            intro hks
            exact ⟨hs hks, h1 k hks⟩
        rw [heq]
        exact (MeasurableSet.biInter (Finset.countable_toSet s) fun _ _ ↦
          isOpen_ball.measurableSet).inter
          (MeasurableSet.biInter (Finset.countable_toSet _) fun _ _ ↦
            isOpen_ball.measurableSet.compl)
      · have hemp : {z : Plane | I z = s} = ∅ := by
          ext z
          simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
          intro hIz
          apply hs
          rw [← hIz]
          exact Finset.filter_subset _ _
        rw [hemp]
        exact MeasurableSet.empty
    intro A hA
    have hpre : (fun p : PointConfig Plane × Plane ↦ p.1.toMeasure (S N p.2)) ⁻¹' A =
        ⋃ s : Finset ℕ,
          ((fun ω : PointConfig Plane ↦ ω.toMeasure (⋃ k ∈ s, B (e k))) ⁻¹' A) ×ˢ
            {z : Plane | I z = s} := by
      ext ⟨ω, z⟩
      simp [hSI]
    rw [hpre]
    refine MeasurableSet.iUnion fun s ↦ ?_
    have hBm : MeasurableSet (⋃ k ∈ s, B (e k)) :=
      MeasurableSet.biUnion (Finset.countable_toSet s) fun _ _ ↦ isOpen_ball.measurableSet
    have hωm : Measurable fun ω : PointConfig Plane ↦ ω.toMeasure (⋃ k ∈ s, B (e k)) :=
      (Measure.measurable_coe hBm).comp PointConfig.measurable_toMeasure
    exact (hωm hA).prod (hI_meas s)
  have hsup : (fun p : PointConfig Plane × Plane ↦ p.1.toMeasure (Metric.ball p.2 r)) =
      fun p ↦ ⨆ N : ℕ, p.1.toMeasure (S N p.2) := by
    ext ⟨ω, z⟩
    have hmono : Monotone fun N : ℕ ↦ S N z := by
      intro N M hNM x
      simp only [S, mem_iUnion]
      rintro ⟨k, hk, hx⟩
      exact ⟨k, Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hk) hNM), hx⟩
    have hunion : (⋃ N : ℕ, S N z) = Metric.ball z r := by
      rw [hball_eq]
      ext x
      simp only [S, mem_iUnion]
      constructor
      · rintro ⟨N, k, _, hx⟩
        exact ⟨e k, hx⟩
      · rintro ⟨q, hq⟩
        refine ⟨e.symm q + 1, e.symm q, Finset.mem_range.mpr (Nat.lt_succ_self _), ?_⟩
        simpa only [Equiv.apply_symm_apply] using hq
    rw [← hunion]
    exact tendsto_nhds_unique (tendsto_measure_iUnion_atTop hmono)
      (tendsto_atTop_iSup fun N M hNM ↦ measure_mono (hmono hNM))
  rw [hsup]
  exact Measurable.iSup hS_meas

private lemma measurable_toMeasure_closedBall (R_eff : ℝ) :
    Measurable fun p : PointConfig Plane × Plane ↦ p.1.toMeasure (Metric.closedBall p.2 R_eff) := by
  have hinf : (fun p : PointConfig Plane × Plane ↦ p.1.toMeasure (Metric.closedBall p.2 R_eff)) =
      fun p ↦ ⨅ n : ℕ, p.1.toMeasure (Metric.ball p.2 (R_eff + 1 / ((n : ℝ) + 1))) := by
    ext ⟨ω, z⟩
    let C : ℕ → Set Plane := fun n ↦ Metric.ball z (R_eff + 1 / ((n : ℝ) + 1))
    have hanti : Antitone C := by
      intro n m hnm
      refine Metric.ball_subset_ball ?_
      have hle : 1 / ((m : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hnm)
      linarith
    have hinter : (⋂ n : ℕ, C n) = Metric.closedBall z R_eff := by
      ext x
      simp only [C, mem_iInter, Metric.mem_ball, Metric.mem_closedBall]
      constructor
      · intro hx
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
        linarith [hx n]
      · intro hx n
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
    have hfin : ω.toMeasure (C 0) ≠ ∞ := by
      rw [ω.toMeasure_apply isOpen_ball.measurableSet]
      exact (ENat.toENNReal_lt_top.mpr (encard_lt_top_iff.mpr
        (ω.finite_inter Metric.isBounded_ball))).ne
    rw [← hinter]
    exact tendsto_nhds_unique
      (tendsto_measure_iInter_atTop (fun _ ↦ isOpen_ball.nullMeasurableSet) hanti ⟨0, hfin⟩)
      (tendsto_atTop_iInf fun n m hnm ↦ measure_mono (hanti hnm))
  rw [hinf]
  exact Measurable.iInf fun n ↦ measurable_toMeasure_ball (R_eff + 1 / ((n : ℝ) + 1))

/-- Joint measurability of `(ω, z) ↦ coveringSensorCount R_eff ω z` on `PointConfig Plane × Plane`.
-/
theorem measurable_coveringSensorCount (R_eff : ℝ) :
    Measurable fun p : PointConfig Plane × Plane ↦ coveringSensorCount R_eff p.1 p.2 := by
  have hm_enn : Measurable fun p : PointConfig Plane × Plane ↦
      (coveringSensorCount R_eff p.1 p.2 : ℝ≥0∞) := by
    simpa only [toMeasure_closedBall_eq_coveringSensorCount] using
      measurable_toMeasure_closedBall R_eff
  intro S _
  have hS : S = ⋃ k ∈ S, ({k} : Set ℕ) := (biUnion_of_singleton S).symm
  rw [hS, preimage_iUnion₂]
  refine MeasurableSet.biUnion (to_countable S) fun k _ ↦ ?_
  have heq : (fun p : PointConfig Plane × Plane ↦ coveringSensorCount R_eff p.1 p.2) ⁻¹' {k} =
      (fun p : PointConfig Plane × Plane ↦ (coveringSensorCount R_eff p.1 p.2 : ℝ≥0∞)) ⁻¹'
        {(k : ℝ≥0∞)} := by
    ext p
    simp
  rw [heq]
  exact hm_enn (measurableSet_singleton (k : ℝ≥0∞))

/-- Joint measurability of `{(ω, z) | IsExactKCovered R_eff k ω z}` in
`PointConfig Plane × Plane`. -/
theorem measurableSet_isExactKCovered (R_eff : ℝ) (k : ℕ) :
    MeasurableSet {p : PointConfig Plane × Plane | IsExactKCovered R_eff k p.1 p.2} := by
  have heq : {p : PointConfig Plane × Plane | IsExactKCovered R_eff k p.1 p.2} =
      (fun p : PointConfig Plane × Plane ↦ coveringSensorCount R_eff p.1 p.2) ⁻¹' {k} := by
    ext p
    exact isExactKCovered_def R_eff k p.1 p.2
  rw [heq]
  exact (measurable_coveringSensorCount R_eff) (measurableSet_singleton k)

end CoverageMeasurability

/-! ### 2. Exact $k$-Coverage Probability (Lemma 3) -/

section ExactKCoverage

private theorem poissonConfigMeasure_real_windowCount_eq (lam : ℝ≥0) {Λ : Set Plane}
    (hΛm : MeasurableSet Λ) (hΛb : Bornology.IsBounded Λ) (m : ℕ) :
    (poissonConfigMeasure lam volume).real {ω | windowCount Λ ω = m} =
      Real.exp (-((lam : ℝ) * volume.real Λ)) *
        ((lam : ℝ) * volume.real Λ) ^ m / (Nat.factorial m : ℝ) := by
  have hfin : ((lam : ℝ≥0∞) • (volume : Measure Plane)) Λ < ∞ := by
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top hΛb.measure_lt_top
  let μ : ℝ≥0 := (((lam : ℝ≥0∞) • (volume : Measure Plane)) Λ).toNNReal
  have hμ_coe : (μ : ℝ) = (lam : ℝ) * volume.real Λ := by
    have h1 : ((μ : ℝ≥0) : ℝ≥0∞) = ((lam : ℝ≥0∞) • (volume : Measure Plane)) Λ :=
      ENNReal.coe_toNNReal hfin.ne
    have h2 : (μ : ℝ) = (((lam : ℝ≥0∞) • (volume : Measure Plane)) Λ).toReal := by
      simpa using congrArg ENNReal.toReal h1
    rw [h2, smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, measureReal_def]
  have hprm := isPoissonRandomMeasure_toMeasure_poissonConfigMeasure lam (volume : Measure Plane)
  have hlaw :
      HasLaw (fun ω : PointConfig Plane ↦ ω.toMeasure Λ)
        ((poissonMeasure μ).map (Nat.cast : ℕ → ℝ≥0∞))
        (poissonConfigMeasure lam volume) :=
    hprm.hasLaw hΛm hfin
  have hfun : (fun ω : PointConfig Plane ↦ ω.toMeasure Λ) =
      (fun ω : PointConfig Plane ↦ (windowCount Λ ω : ℝ≥0∞)) := by
    funext ω
    rw [← windowCountENN_eq_toMeasure hΛm ω, windowCountENN_eq_coe_windowCount_of_isBounded hΛb ω]
  rw [hfun] at hlaw
  have hmeas_lhs :
      Measurable (fun ω : PointConfig Plane ↦ (windowCount Λ ω : ℝ≥0∞)) :=
    (measurable_of_countable (Nat.cast : ℕ → ℝ≥0∞)).comp (measurable_windowCount hΛm)
  have hpre_lhs :
      (fun ω : PointConfig Plane ↦ (windowCount Λ ω : ℝ≥0∞)) ⁻¹' {(m : ℝ≥0∞)} =
        {ω | windowCount Λ ω = m} := by
    ext ω
    simp
  have hpre_rhs : (Nat.cast : ℕ → ℝ≥0∞) ⁻¹' {(m : ℝ≥0∞)} = {m} := by
    ext n
    simp
  have hmeas_eq :
      (poissonConfigMeasure lam volume) {ω | windowCount Λ ω = m} = poissonMeasure μ {m} := by
    have hmap := congrArg (fun ν : Measure ℝ≥0∞ ↦ ν {(m : ℝ≥0∞)}) hlaw.map_eq
    rw [Measure.map_apply hmeas_lhs (measurableSet_singleton _), hpre_lhs,
      Measure.map_apply (measurable_of_countable (Nat.cast : ℕ → ℝ≥0∞))
        (measurableSet_singleton _), hpre_rhs] at hmap
    exact hmap
  rw [measureReal_def, hmeas_eq, ← measureReal_def, poissonMeasure_real_singleton μ m, hμ_coe]

/-- **Lemma 3 (real probability).** Real-valued probability that a point `z`
is $\tau$-tolerance covered by exactly `k` sensors under a homogeneous PPP of intensity `lam`. -/
theorem prob_isExactKCovered_real (lam : ℝ≥0) {R_eff : ℝ} (hR : 0 ≤ R_eff) (k : ℕ) (z : Plane) :
    (poissonConfigMeasure lam volume).real {ω | IsExactKCovered R_eff k ω z} =
      Real.exp (-((lam : ℝ) * Real.pi * R_eff ^ 2)) *
        ((lam : ℝ) * Real.pi * R_eff ^ 2) ^ k / (Nat.factorial k : ℝ) := by
  have heq : {ω : PointConfig Plane | IsExactKCovered R_eff k ω z} =
      {ω : PointConfig Plane | windowCount (Metric.closedBall z R_eff) ω = k} := by
    ext ω
    simp [isExactKCovered_def, coveringSensorCount_def]
  have hvol : volume.real (Metric.closedBall z R_eff) = Real.pi * R_eff ^ 2 := by
    rw [measureReal_def, volume_closedBall_plane z hR, ENNReal.toReal_ofReal (by positivity)]
  rw [heq, poissonConfigMeasure_real_windowCount_eq lam measurableSet_closedBall
    Metric.isBounded_closedBall k, hvol, mul_assoc]

/-- **Lemma 3 (extended probability).** Under a homogeneous Poisson point
process of intensity `lam : ℝ≥0` on `Plane`, the probability that `z` is $\tau$-tolerance covered
by exactly `k` sensors equals `exp(-lam * π * R_eff ^ 2) * (lam * π * R_eff ^ 2) ^ k / k!`. -/
theorem prob_isExactKCovered (lam : ℝ≥0) {R_eff : ℝ} (hR : 0 ≤ R_eff) (k : ℕ) (z : Plane) :
    poissonConfigMeasure lam volume {ω | IsExactKCovered R_eff k ω z} =
      ENNReal.ofReal (Real.exp (-((lam : ℝ) * Real.pi * R_eff ^ 2)) *
        ((lam : ℝ) * Real.pi * R_eff ^ 2) ^ k / (Nat.factorial k : ℝ)) := by
  rw [← prob_isExactKCovered_real lam hR k z, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top (poissonConfigMeasure lam volume) _)]

end ExactKCoverage

/-! ### 3. $\tau$-Tolerance At-Most-$m$-Sensed Area Fraction and Theorem 1 -/

section AtMostMSensed

/-- The $\tau$-tolerance at-most-$m$-sensed area fraction `\nu_m(\tau)` of a region `C` under a
homogeneous Poisson sensor network of intensity `lam` and effective sensing radius `R_eff`. -/
@[expose] def atMostMSensedAreaFraction (lam : ℝ≥0) (R_eff : ℝ) (m : ℕ) (C : Set Plane) : ℝ :=
  (∫⁻ ω, (∑ k ∈ Finset.Icc 1 m, volume (C ∩ {z | IsExactKCovered R_eff k ω z}))
    ∂poissonConfigMeasure lam volume).toReal / volume.real C

/-- Defining equation for `atMostMSensedAreaFraction`. -/
theorem atMostMSensedAreaFraction_def (lam : ℝ≥0) (R_eff : ℝ) (m : ℕ) (C : Set Plane) :
    atMostMSensedAreaFraction lam R_eff m C =
      (∫⁻ ω, (∑ k ∈ Finset.Icc 1 m, volume (C ∩ {z | IsExactKCovered R_eff k ω z}))
        ∂poissonConfigMeasure lam volume).toReal / volume.real C :=
  rfl

private lemma measurableSet_isExactKCovered_left (R_eff : ℝ) (k : ℕ) (ω : PointConfig Plane) :
    MeasurableSet {z : Plane | IsExactKCovered R_eff k ω z} :=
  measurable_prodMk_left (measurableSet_isExactKCovered R_eff k)

private lemma measurable_volume_inter_isExactKCovered (R_eff : ℝ) (k : ℕ)
    {C : Set Plane} (hC_meas : MeasurableSet C) :
    Measurable fun ω : PointConfig Plane ↦ volume (C ∩ {z | IsExactKCovered R_eff k ω z}) := by
  let S : Set (PointConfig Plane × Plane) :=
    (univ ×ˢ C) ∩ {p | IsExactKCovered R_eff k p.1 p.2}
  have hS : MeasurableSet S :=
    (MeasurableSet.univ.prod hC_meas).inter (measurableSet_isExactKCovered R_eff k)
  have heq : (fun ω : PointConfig Plane ↦ volume (C ∩ {z | IsExactKCovered R_eff k ω z})) =
      fun ω ↦ ∫⁻ z, S.indicator (1 : PointConfig Plane × Plane → ℝ≥0∞) (ω, z) ∂volume := by
    ext ω
    have hsec : {z : Plane | (ω, z) ∈ S} = C ∩ {z | IsExactKCovered R_eff k ω z} := by
      ext z
      simp [S]
    rw [← hsec]
    exact (lintegral_indicator_one (measurable_prodMk_left hS)).symm
  rw [heq]
  exact (measurable_one.indicator hS).lintegral_prod_right'

/-- **Eq. (5).** Bochner-expectation representation of `\nu_m(\tau)`
as `(1 / |C|) * 𝔼[∑_{k=1}^m ∫_C 𝟙_{γ_k(z)} dz]`. -/
theorem atMostMSensedAreaFraction_eq_bochner_integral (lam : ℝ≥0) (R_eff : ℝ) (m : ℕ)
    {C : Set Plane} (hC_meas : MeasurableSet C) (hC_lt_top : volume C < ∞) :
    atMostMSensedAreaFraction lam R_eff m C =
      (∫ ω, ∑ k ∈ Finset.Icc 1 m,
        ∫ z in C, ({z | IsExactKCovered R_eff k ω z}.indicator (1 : Plane → ℝ) z) ∂volume
          ∂poissonConfigMeasure lam volume) / volume.real C := by
  rw [atMostMSensedAreaFraction_def]
  let P : Measure (PointConfig Plane) := poissonConfigMeasure lam volume
  let F : PointConfig Plane → ℝ := fun ω ↦ ∑ k ∈ Finset.Icc 1 m,
    ∫ z in C, ({z | IsExactKCovered R_eff k ω z}.indicator (1 : Plane → ℝ) z) ∂volume
  have hF_ofReal (ω : PointConfig Plane) :
      ENNReal.ofReal (F ω) =
        ∑ k ∈ Finset.Icc 1 m, volume (C ∩ {z | IsExactKCovered R_eff k ω z}) := by
    have hterm (k : ℕ) :
        ENNReal.ofReal (∫ z in C,
          ({z | IsExactKCovered R_eff k ω z}.indicator (1 : Plane → ℝ) z) ∂volume) =
          volume (C ∩ {z | IsExactKCovered R_eff k ω z}) := by
      rw [integral_indicator_one (measurableSet_isExactKCovered_left R_eff k ω), measureReal_def,
        Measure.restrict_apply (measurableSet_isExactKCovered_left R_eff k ω), inter_comm,
        ENNReal.ofReal_toReal ((measure_mono inter_subset_left).trans_lt hC_lt_top).ne]
    dsimp only [F]
    rw [ENNReal.ofReal_sum_of_nonneg
      (s := Finset.Icc 1 m)
      (f := fun k ↦
        ∫ z in C, ({z | IsExactKCovered R_eff k ω z}.indicator (1 : Plane → ℝ) z) ∂volume)
      (fun k _ ↦ integral_nonneg fun _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) _)]
    exact Finset.sum_congr rfl fun k _ ↦ hterm k
  have hF_nonneg (ω : PointConfig Plane) : 0 ≤ F ω :=
    Finset.sum_nonneg fun k _ ↦ integral_nonneg fun _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) _
  have hsum_meas : Measurable fun ω : PointConfig Plane ↦
      ∑ k ∈ Finset.Icc 1 m, volume (C ∩ {z | IsExactKCovered R_eff k ω z}) :=
    Finset.measurable_sum _ fun k _ ↦ measurable_volume_inter_isExactKCovered R_eff k hC_meas
  have hF_meas : Measurable F := by
    have heq : F = fun ω ↦
        (∑ k ∈ Finset.Icc 1 m, volume (C ∩ {z | IsExactKCovered R_eff k ω z})).toReal := by
      ext ω
      rw [← hF_ofReal ω, ENNReal.toReal_ofReal (hF_nonneg ω)]
    rw [heq]
    exact hsum_meas.ennreal_toReal
  have hF_int : Integrable F P := by
    refine ⟨hF_meas.aestronglyMeasurable, ?_⟩
    have heq_norm : (fun ω ↦ (‖F ω‖ₑ : ℝ≥0∞)) = fun ω ↦ ENNReal.ofReal (F ω) := by
      ext ω
      rw [Real.eNorm_eq_ofReal (hF_nonneg ω)]
    rw [hasFiniteIntegral_iff_eNorm]
    simp_rw [heq_norm, hF_ofReal]
    calc ∫⁻ ω, ∑ k ∈ Finset.Icc 1 m, volume (C ∩ {z | IsExactKCovered R_eff k ω z}) ∂P
        ≤ ∫⁻ _, ∑ _ ∈ Finset.Icc 1 m, volume C ∂P :=
          lintegral_mono fun _ ↦ Finset.sum_le_sum fun _ _ ↦ measure_mono inter_subset_left
      _ = ((Finset.Icc 1 m).card : ℝ≥0∞) * volume C := by simp
      _ < ∞ := ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) hC_lt_top
  change (∫⁻ ω, ∑ k ∈ Finset.Icc 1 m, volume (C ∩ {z | IsExactKCovered R_eff k ω z}) ∂P).toReal /
      volume.real C = (∫ ω, F ω ∂P) / volume.real C
  congr 1
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hF_nonneg)
    hF_int.aestronglyMeasurable]
  simp_rw [hF_ofReal]

/-- **Theorem 1.** For any measurable region `C` of positive finite area,
`\nu_m(\tau)` is independent of `C` and equals the truncated Poisson tail sum
`∑_{k=1}^m exp(-lam * π * R_eff ^ 2) * (lam * π * R_eff ^ 2) ^ k / k!`. -/
theorem atMostMSensedAreaFraction_eq (lam : ℝ≥0) {R_eff : ℝ} (hR : 0 ≤ R_eff) (m : ℕ)
    {C : Set Plane} (hC_meas : MeasurableSet C) (hC_pos : 0 < volume C)
    (hC_lt_top : volume C < ∞) :
    atMostMSensedAreaFraction lam R_eff m C =
      ∑ k ∈ Finset.Icc 1 m,
        Real.exp (-((lam : ℝ) * Real.pi * R_eff ^ 2)) *
          ((lam : ℝ) * Real.pi * R_eff ^ 2) ^ k / (Nat.factorial k : ℝ) := by
  let P : Measure (PointConfig Plane) := poissonConfigMeasure lam volume
  let p : ℕ → ℝ := fun k ↦
    Real.exp (-((lam : ℝ) * Real.pi * R_eff ^ 2)) *
      ((lam : ℝ) * Real.pi * R_eff ^ 2) ^ k / (Nat.factorial k : ℝ)
  have hterm (k : ℕ) :
      ∫⁻ ω, volume (C ∩ {z | IsExactKCovered R_eff k ω z}) ∂P =
        ENNReal.ofReal (p k) * volume C := by
    let S : Set (PointConfig Plane × Plane) :=
      (univ ×ˢ C) ∩ {q | IsExactKCovered R_eff k q.1 q.2}
    have hS : MeasurableSet S :=
      (MeasurableSet.univ.prod hC_meas).inter (measurableSet_isExactKCovered R_eff k)
    have hlhs (ω : PointConfig Plane) :
        volume (C ∩ {z | IsExactKCovered R_eff k ω z}) =
          ∫⁻ z, S.indicator (1 : PointConfig Plane × Plane → ℝ≥0∞) (ω, z) ∂volume := by
      have hsec : {z : Plane | (ω, z) ∈ S} = C ∩ {z | IsExactKCovered R_eff k ω z} := by
        ext z
        simp [S]
      rw [← hsec]
      exact (lintegral_indicator_one (measurable_prodMk_left hS)).symm
    have hrhs (z : Plane) :
        (∫⁻ ω, S.indicator (1 : PointConfig Plane × Plane → ℝ≥0∞) (ω, z) ∂P) =
          C.indicator (fun _ ↦ ENNReal.ofReal (p k)) z := by
      by_cases hz : z ∈ C
      · have hsec : (fun ω : PointConfig Plane ↦
            S.indicator (1 : PointConfig Plane × Plane → ℝ≥0∞) (ω, z)) =
            {ω | IsExactKCovered R_eff k ω z}.indicator 1 := by
          ext ω
          by_cases hω : IsExactKCovered R_eff k ω z <;> simp [S, hz, hω]
        have hmω : MeasurableSet {ω : PointConfig Plane | IsExactKCovered R_eff k ω z} :=
          measurable_prodMk_right (measurableSet_isExactKCovered R_eff k)
        rw [hsec, lintegral_indicator_one hmω, indicator_of_mem hz]
        exact prob_isExactKCovered lam hR k z
      · simp [S, hz]
    simp_rw [hlhs]
    rw [lintegral_lintegral_swap
      (f := fun ω z ↦ S.indicator (1 : PointConfig Plane × Plane → ℝ≥0∞) (ω, z))
      (measurable_one.indicator hS).aemeasurable]
    simp_rw [hrhs]
    exact lintegral_indicator_const hC_meas _
  have hsum_int :
      (∫⁻ ω, ∑ k ∈ Finset.Icc 1 m, volume (C ∩ {z | IsExactKCovered R_eff k ω z}) ∂P) =
        (∑ k ∈ Finset.Icc 1 m, ENNReal.ofReal (p k)) * volume C := by
    rw [lintegral_finsetSum _ fun k _ ↦ measurable_volume_inter_isExactKCovered R_eff k hC_meas]
    simp_rw [hterm, Finset.sum_mul]
  have hvol_ne : volume.real C ≠ 0 :=
    (ENNReal.toReal_pos hC_pos.ne' hC_lt_top.ne).ne'
  rw [atMostMSensedAreaFraction_def, hsum_int, ENNReal.toReal_mul, ← measureReal_def,
    mul_div_cancel_right₀ _ hvol_ne,
    ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top)]
  refine Finset.sum_congr rfl fun k _ ↦ ENNReal.toReal_ofReal ?_
  dsimp only [p]
  positivity

end AtMostMSensed

/-! ### 4. $\tau$-SAF, Vacant Area Fraction, and Coverage Improvement Factor -/

section SensedAndVacantAreaFraction

/-- The $\tau$-tolerance sensed area fraction ($\tau$-SAF) `\nu(\tau)` of a region `C` under a
homogeneous Poisson sensor network of intensity `lam` and effective sensing radius `R_eff`. -/
@[expose] def sensedAreaFraction (lam : ℝ≥0) (R_eff : ℝ) (C : Set Plane) : ℝ :=
  (∫⁻ ω, volume (sensedRegion R_eff ω ∩ C) ∂poissonConfigMeasure lam volume).toReal /
    volume.real C

/-- Defining equation for `sensedAreaFraction`. -/
theorem sensedAreaFraction_def (lam : ℝ≥0) (R_eff : ℝ) (C : Set Plane) :
    sensedAreaFraction lam R_eff C =
      (∫⁻ ω, volume (sensedRegion R_eff ω ∩ C) ∂poissonConfigMeasure lam volume).toReal /
        volume.real C :=
  rfl

/-- **Corollary 1 ($\tau$-SAF formula).** For any measurable region `C` of positive finite area,
`\nu(\tau) = 1 - \exp(-lam * \pi * R_eff ^ 2)`. -/
theorem sensedAreaFraction_eq (lam : ℝ≥0) {R_eff : ℝ} (hR : 0 ≤ R_eff)
    {C : Set Plane} (hC_meas : MeasurableSet C) (hC_pos : 0 < volume C)
    (hC_lt_top : volume C < ∞) :
    sensedAreaFraction lam R_eff C = 1 - Real.exp (-((lam : ℝ) * Real.pi * R_eff ^ 2)) := by
  have hprm := isPoissonRandomMeasure_toMeasure_poissonConfigMeasure lam (volume : Measure Plane)
  have hbool := hprm.lintegral_volume_germGrainSet_vadd_inter
    (isCompact_closedBall (0 : Plane) R_eff) hC_meas
  simp_rw [← sensedRegion_eq_germGrainSet] at hbool
  let r : ℝ≥0 := ⟨(lam : ℝ) * Real.pi * R_eff ^ 2, by positivity⟩
  have hrate : (lam : ℝ≥0∞) * volume (Metric.closedBall (0 : Plane) R_eff) = (r : ℝ≥0∞) := by
    have hmul : (lam : ℝ) * (Real.pi * R_eff ^ 2) = (r : ℝ) := (mul_assoc _ _ _).symm
    rw [volume_closedBall_plane (0 : Plane) hR, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (NNReal.coe_nonneg lam), hmul, ENNReal.ofReal_coe_nnreal]
  have hvol_ne : volume.real C ≠ 0 :=
    (ENNReal.toReal_pos hC_pos.ne' hC_lt_top.ne).ne'
  rw [sensedAreaFraction_def, hbool, hrate, ENNReal.toReal_mul, ← measureReal_def,
    mul_div_cancel_right₀ _ hvol_ne,
    ENNReal.toReal_sub_of_le (ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one _))
      ENNReal.one_ne_top,
    ENNReal.toReal_one, ENNReal.expNeg_coe, ENNReal.coe_toReal,
    Real.coe_toNNReal _ (Real.exp_nonneg _)]
  rfl

/-- **Eq. (6).** As `m → ∞`, the at-most-$m$-sensed area
fraction `\nu_m(\tau)` converges to `\nu(\tau)`. -/
theorem tendsto_atMostMSensedAreaFraction_atTop (lam : ℝ≥0) {R_eff : ℝ} (hR : 0 ≤ R_eff)
    {C : Set Plane} (hC_meas : MeasurableSet C) (hC_pos : 0 < volume C)
    (hC_lt_top : volume C < ∞) :
    Tendsto (fun m ↦ atMostMSensedAreaFraction lam R_eff m C) atTop
      (𝓝 (sensedAreaFraction lam R_eff C)) := by
  simp_rw [atMostMSensedAreaFraction_eq lam hR _ hC_meas hC_pos hC_lt_top]
  rw [sensedAreaFraction_eq lam hR hC_meas hC_pos hC_lt_top]
  let r : ℝ≥0 := ⟨(lam : ℝ) * Real.pi * R_eff ^ 2, by positivity⟩
  have hsum : HasSum (fun k : ℕ ↦ Real.exp (-(r : ℝ)) * (r : ℝ) ^ k / (Nat.factorial k : ℝ)) 1 := by
    simpa using TauCeti.Probability.hasSum_pow_poissonMeasure r 1
  have htend : Tendsto (fun m : ℕ ↦ ∑ k ∈ Finset.range (m + 1),
      Real.exp (-(r : ℝ)) * (r : ℝ) ^ k / (Nat.factorial k : ℝ)) atTop (𝓝 1) :=
    hsum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hr_coe : (r : ℝ) = (lam : ℝ) * Real.pi * R_eff ^ 2 := rfl
  have hsplit (m : ℕ) :
      (∑ k ∈ Finset.Icc 1 m,
        Real.exp (-((lam : ℝ) * Real.pi * R_eff ^ 2)) *
          ((lam : ℝ) * Real.pi * R_eff ^ 2) ^ k / (Nat.factorial k : ℝ)) =
      (∑ k ∈ Finset.range (m + 1),
        Real.exp (-(r : ℝ)) * (r : ℝ) ^ k / (Nat.factorial k : ℝ)) -
        Real.exp (-(r : ℝ)) := by
    have hrange : Finset.range (m + 1) = insert 0 (Finset.Icc 1 m) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    have h0 : (0 : ℕ) ∉ Finset.Icc 1 m := by simp
    rw [hrange, Finset.sum_insert h0]
    simp only [hr_coe, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one,
      add_sub_cancel_left]
  simp_rw [hsplit, ← hr_coe]
  exact htend.sub_const (Real.exp (-(r : ℝ)))

/-- The average vacant area fraction `\nu_{\mathrm{o}}(\tau) = 1 - \nu(\tau)`. -/
@[expose] def vacantAreaFraction (lam : ℝ≥0) (R_eff : ℝ) (C : Set Plane) : ℝ :=
  1 - sensedAreaFraction lam R_eff C

/-- Defining equation for `vacantAreaFraction`. -/
theorem vacantAreaFraction_def (lam : ℝ≥0) (R_eff : ℝ) (C : Set Plane) :
    vacantAreaFraction lam R_eff C = 1 - sensedAreaFraction lam R_eff C :=
  rfl

/-- **Corollary 2 (vacant area fraction formula).** For any measurable region `C` of positive
finite area, `\nu_{\mathrm{o}}(\tau) = \exp(-lam * \pi * R_eff ^ 2)`. -/
theorem vacantAreaFraction_eq (lam : ℝ≥0) {R_eff : ℝ} (hR : 0 ≤ R_eff)
    {C : Set Plane} (hC_meas : MeasurableSet C) (hC_pos : 0 < volume C)
    (hC_lt_top : volume C < ∞) :
    vacantAreaFraction lam R_eff C = Real.exp (-((lam : ℝ) * Real.pi * R_eff ^ 2)) := by
  rw [vacantAreaFraction_def, sensedAreaFraction_eq lam hR hC_meas hC_pos hC_lt_top]
  ring

/-- Expected uncovered area fraction representation of `vacantAreaFraction`. -/
theorem vacantAreaFraction_eq_uncovered (lam : ℝ≥0) (R_eff : ℝ)
    {C : Set Plane} (hC_meas : MeasurableSet C) (hC_pos : 0 < volume C)
    (hC_lt_top : volume C < ∞) :
    vacantAreaFraction lam R_eff C =
      (∫⁻ ω, volume (C \ sensedRegion R_eff ω) ∂poissonConfigMeasure lam volume).toReal /
        volume.real C := by
  let P : Measure (PointConfig Plane) := poissonConfigMeasure lam volume
  have hjoint : MeasurableSet
      {p : PointConfig Plane × Plane | p.2 ∈ sensedRegion R_eff p.1} := by
    have hm := measurableSet_mem_germGrainSet_vadd PointConfig.measurable_toMeasure
      (isCompact_closedBall (0 : Plane) R_eff)
    convert hm using 1
    ext ⟨ω, z⟩
    simp [sensedRegion_eq_germGrainSet]
  have hS_meas (ω : PointConfig Plane) : MeasurableSet (sensedRegion R_eff ω) :=
    measurable_prodMk_left hjoint
  have hpart (ω : PointConfig Plane) :
      volume (sensedRegion R_eff ω ∩ C) + volume (C \ sensedRegion R_eff ω) = volume C := by
    rw [inter_comm]
    exact measure_inter_add_sdiff C (hS_meas ω)
  have hmeas1 : Measurable fun ω : PointConfig Plane ↦ volume (sensedRegion R_eff ω ∩ C) := by
    let S₁ : Set (PointConfig Plane × Plane) :=
      {p | p.2 ∈ sensedRegion R_eff p.1} ∩ (univ ×ˢ C)
    have hS₁ : MeasurableSet S₁ := hjoint.inter (MeasurableSet.univ.prod hC_meas)
    have heq : (fun ω : PointConfig Plane ↦ volume (sensedRegion R_eff ω ∩ C)) =
        fun ω ↦ ∫⁻ z, S₁.indicator (1 : PointConfig Plane × Plane → ℝ≥0∞) (ω, z) ∂volume := by
      ext ω
      have hsec : {z : Plane | (ω, z) ∈ S₁} = sensedRegion R_eff ω ∩ C := by
        ext z
        simp [S₁]
      rw [← hsec]
      exact (lintegral_indicator_one (measurable_prodMk_left hS₁)).symm
    rw [heq]
    exact (measurable_one.indicator hS₁).lintegral_prod_right'
  have hmeas2 : Measurable fun ω : PointConfig Plane ↦ volume (C \ sensedRegion R_eff ω) := by
    let S₂ : Set (PointConfig Plane × Plane) :=
      (univ ×ˢ C) \ {p | p.2 ∈ sensedRegion R_eff p.1}
    have hS₂ : MeasurableSet S₂ := (MeasurableSet.univ.prod hC_meas).diff hjoint
    have heq : (fun ω : PointConfig Plane ↦ volume (C \ sensedRegion R_eff ω)) =
        fun ω ↦ ∫⁻ z, S₂.indicator (1 : PointConfig Plane × Plane → ℝ≥0∞) (ω, z) ∂volume := by
      ext ω
      have hsec : {z : Plane | (ω, z) ∈ S₂} = C \ sensedRegion R_eff ω := by
        ext z
        simp [S₂]
      rw [← hsec]
      exact (lintegral_indicator_one (measurable_prodMk_left hS₂)).symm
    rw [heq]
    exact (measurable_one.indicator hS₂).lintegral_prod_right'
  have hsum :
      (∫⁻ ω, volume (sensedRegion R_eff ω ∩ C) ∂P) +
        (∫⁻ ω, volume (C \ sensedRegion R_eff ω) ∂P) = volume C := by
    rw [← lintegral_add_left hmeas1]
    simp_rw [hpart]
    simp
  have hfin1 : (∫⁻ ω, volume (sensedRegion R_eff ω ∩ C) ∂P) ≠ ∞ :=
    ((lintegral_mono fun _ ↦ measure_mono inter_subset_right).trans_lt
      (by simpa using hC_lt_top)).ne
  have hfin2 : (∫⁻ ω, volume (C \ sensedRegion R_eff ω) ∂P) ≠ ∞ :=
    ((lintegral_mono fun _ ↦ measure_mono sdiff_subset).trans_lt
      (by simpa using hC_lt_top)).ne
  have hsum_real :
      (∫⁻ ω, volume (sensedRegion R_eff ω ∩ C) ∂P).toReal +
        (∫⁻ ω, volume (C \ sensedRegion R_eff ω) ∂P).toReal = volume.real C := by
    rw [← ENNReal.toReal_add hfin1 hfin2, hsum, measureReal_def]
  have hvol_ne : volume.real C ≠ 0 :=
    (ENNReal.toReal_pos hC_pos.ne' hC_lt_top.ne).ne'
  rw [vacantAreaFraction_def, sensedAreaFraction_def]
  rw [sub_eq_iff_eq_add', ← add_div, hsum_real, div_self hvol_ne]

/-- The coverage improvement factor (CIF) `\eta(\tau) = \nu(\tau) / \nu(0)` comparing
$\tau$-tolerance sensing (`R_eff = R_S + R_tol`) against exact sensing (`R_tol = 0`). -/
@[expose] def coverageImprovementFactor (lam : ℝ≥0) (R_S R_tol : ℝ) (C : Set Plane) : ℝ :=
  sensedAreaFraction lam (effectiveRadius R_S R_tol) C / sensedAreaFraction lam R_S C

/-- Defining equation for `coverageImprovementFactor`. -/
theorem coverageImprovementFactor_def (lam : ℝ≥0) (R_S R_tol : ℝ) (C : Set Plane) :
    coverageImprovementFactor lam R_S R_tol C =
      sensedAreaFraction lam (effectiveRadius R_S R_tol) C / sensedAreaFraction lam R_S C :=
  rfl

/-- Closed-form expression for the coverage improvement factor `\eta(\tau)` on any measurable
region `C` of positive finite area. -/
theorem coverageImprovementFactor_eq (lam : ℝ≥0) {R_S R_tol : ℝ} (hS : 0 ≤ R_S) (hT : 0 ≤ R_tol)
    {C : Set Plane} (hC_meas : MeasurableSet C) (hC_pos : 0 < volume C)
    (hC_lt_top : volume C < ∞) :
    coverageImprovementFactor lam R_S R_tol C =
      (1 - Real.exp (-((lam : ℝ) * Real.pi * (R_S + R_tol) ^ 2))) /
        (1 - Real.exp (-((lam : ℝ) * Real.pi * R_S ^ 2))) := by
  rw [coverageImprovementFactor_def, effectiveRadius_def,
    sensedAreaFraction_eq lam (add_nonneg hS hT) hC_meas hC_pos hC_lt_top,
    sensedAreaFraction_eq lam hS hC_meas hC_pos hC_lt_top]

end SensedAndVacantAreaFraction

end Papers.arxiv_2004_13114
