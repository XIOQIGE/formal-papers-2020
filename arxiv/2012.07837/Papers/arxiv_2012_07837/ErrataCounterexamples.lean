module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Molla Basir Ahamed, Vasudevarao Allu,
   Himadri Halder, "Improved Bohr inequalities for certain class of harmonic univalent
   functions", arXiv:2012.07837, https://arxiv.org/abs/2012.07837v1. Original paper copyright (c)
   2020 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_07837.BohrRogosinskiTheorems
public import Papers.arxiv_2012_07837.ImprovedBohrTheorems
public import Papers.arxiv_2012_07837.JacobianAndRefinedBohrTheorems

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Source Discrepancy Counterexamples for `arXiv:2012.07837v1`

This module provides Lean 4 counterexamples on `IsInHarmonicClassP0` harmonic mappings and real
parameters in the domain of the paper, documenting the statement discrepancies recorded in
`README.md#formalization-notes`.

## Main declarations

* `Papers.arxiv_2012_07837.erratum_remark_2_1_part2_counterexample`: for odd $N = 3$ and
  $M = 1/2 < \frac{1}{2(2\ln 2 - 1)}$, `bohrRogosinskiRadiusFn (1 / 2) 3` has a root in $(0, 1)$.
* `Papers.arxiv_2012_07837.erratum_remark_2_1_part3_counterexample`: for even $N = 4$ and
  $M = 1/2 < \frac{1}{2(2\ln 2 - 1)}$, `bohrRogosinskiRadiusFn (1 / 2) 4` has a root in $(0, 1)$.
* `Papers.arxiv_2012_07837.erratum_m_upper_bound_counterexample`: for
  $M = 2 \ge \frac{1}{2(2\ln 2 - 1)}$, the defining radius functions have no root in $(0, 1)$.
* `Papers.arxiv_2012_07837.erratum_e3_7b_sharpness_above_univalent_threshold`: for
  $M = 1 \in (\frac{1}{2\ln 2}, \frac{1}{2(2\ln 2 - 1)})$, `extremalFunction 1` satisfies
  $1 + 2(1 - 2\ln 2) < d(0, \partial f_1(\mathbb{D}))$, and there exists a strictly larger radius
  $R > r_2(1)$ on which the Bohr–Rogosinski inequality holds uniformly for every
  $f \in \mathcal{P}_{\mathcal{H}}^0(1)$.
* `Papers.arxiv_2012_07837.erratum_e2_9_theorem_2_7_formula`: the literal printed left-hand side
  `printedE29` of  stays strictly negative on $(0, 1)$ for $M = 1/2$, $m = 1$,
  $N = 3$.
* `Papers.arxiv_2012_07837.erratum_e2_15_theorem_2_10_formula`: the literal printed equation
  `printedE215` of  yields a root strictly exceeding `areaPolyBohrRadius (1 / 4) 1`
  at which `extremalFunction (1 / 4)` violates .
* `Papers.arxiv_2012_07837.erratum_e2_12_theorem_2_13_formula`: the literal printed left-hand
  side `printedE212` of  stays strictly negative on $(0, 1)$ for $M = 1/2$.
* `Papers.arxiv_2012_07837.erratum_e2_21_theorem_2_19_formula`: replacing the squared coefficient
  $\left(\frac{2M}{n(n-1)}\right)^2$ by the unsquared $\frac{2M}{n(n-1)}$ as printed in
   and  (`printedE330`) yields a strictly smaller non-optimal
  radius for $M = 1/4$, $p = 1$, $N = 5$ ($t = 2$).

## Source correspondence

In `Ahamed-Allu-Halder-P2.tex` (`arXiv:2012.07837v1`):
* – parameter upper bound:
  `erratum_m_upper_bound_counterexample`.
* Remark after , items (ii)–(iii) (lines 352–354):
  `erratum_remark_2_1_part2_counterexample`, `erratum_remark_2_1_part3_counterexample`.
*  (line 593) and sharpness claims above $\frac{1}{2\ln 2}$:
  `erratum_e3_7b_sharpness_above_univalent_threshold`.
*  (line 457): `printedE29`, `erratum_e2_9_theorem_2_7_formula`.
*  (lines 491–496): `printedE215`, `erratum_e2_15_theorem_2_10_formula`.
*  (line 507): `printedE212`, `erratum_e2_12_theorem_2_13_formula`.
*  (line 522) and  (line 774): `printedE330`,
  `erratum_e2_21_theorem_2_19_formula`.

## Formalization Notes

See `README.md#formalization-notes` for detailed discussion of each item formalized here.
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology

namespace Papers.arxiv_2012_07837

/-- For odd $N = 3$ and $M = 1/2 < \frac{1}{2(2\ln 2 - 1)}$, `bohrRogosinskiRadiusFn (1 / 2) 3`
admits a root in $(0, 1)$. -/
theorem erratum_remark_2_1_part2_counterexample :
    ∃ r ∈ Ioo (0 : ℝ) 1, bohrRogosinskiRadiusFn (1 / 2) 3 r = 0 := by
  have hM : (0 : ℝ) < 1 / 2 := by positivity
  have hM_lt : (1 / 2 : ℝ) < criticalMUpper := by
    rw [criticalMUpper_def, lt_div_iff₀ (mul_pos two_pos (by linarith [Real.log_two_gt_d9] :
      0 < 2 * Real.log 2 - 1))]
    linarith [Real.log_two_lt_d9]
  obtain ⟨r, hr, _⟩ := exists_unique_root_bohrRogosinskiRadiusFn hM hM_lt (by norm_num : 2 ≤ 3)
  exact ⟨r, hr.1, hr.2⟩

/-- For even $N = 4$ and $M = 1/2 < \frac{1}{2(2\ln 2 - 1)}$, `bohrRogosinskiRadiusFn (1 / 2) 4`
admits a root in $(0, 1)$. -/
theorem erratum_remark_2_1_part3_counterexample :
    ∃ r ∈ Ioo (0 : ℝ) 1, bohrRogosinskiRadiusFn (1 / 2) 4 r = 0 := by
  have hM : (0 : ℝ) < 1 / 2 := by positivity
  have hM_lt : (1 / 2 : ℝ) < criticalMUpper := by
    rw [criticalMUpper_def, lt_div_iff₀ (mul_pos two_pos (by linarith [Real.log_two_gt_d9] :
      0 < 2 * Real.log 2 - 1))]
    linarith [Real.log_two_lt_d9]
  obtain ⟨r, hr, _⟩ := exists_unique_root_bohrRogosinskiRadiusFn hM hM_lt (by norm_num : 2 ≤ 4)
  exact ⟨r, hr.1, hr.2⟩

/-- For $M = 2 \ge \frac{1}{2(2\ln 2 - 1)}$ and $N = 2$, `bohrRogosinskiRadiusFn 2 2` has no root
in $(0, 1)$, and `squaredBohrRogosinskiRadiusFn 2 2` and `coeffSquareBohrRadiusFn 2` remain
strictly positive throughout $(0, 1)$. -/
theorem erratum_m_upper_bound_counterexample :
    (∀ r ∈ Ioo (0 : ℝ) 1, bohrRogosinskiRadiusFn 2 2 r ≠ 0) ∧
    (∀ r ∈ Ioo (0 : ℝ) 1, 0 < squaredBohrRogosinskiRadiusFn 2 2 r) ∧
    (∀ r ∈ Ioo (0 : ℝ) 1, 0 < coeffSquareBohrRadiusFn 2 r) := by
  have hM_ge : criticalMUpper ≤ (2 : ℝ) := by
    rw [criticalMUpper_def, div_le_iff₀ (mul_pos two_pos (by linarith [Real.log_two_gt_d9] :
      0 < 2 * Real.log 2 - 1))]
    linarith [Real.log_two_gt_d9]
  have hM : (0 : ℝ) < 2 := by norm_num
  have h0_pos : 0 ≤ -(1 + 2 * (2 : ℝ) * (1 - 2 * Real.log 2)) := by
    linarith [one_add_two_mul_one_sub_two_log_two_le_zero hM_ge]
  refine ⟨fun r hr ↦ remark_2_1_part1 hM_ge (by norm_num : 2 ≤ 2) hr, ?_, ?_⟩
  · intro r hr
    have h0 : 0 ≤ squaredBohrRogosinskiRadiusFn 2 2 0 := by
      rw [squaredBohrRogosinskiRadiusFn_zero]; exact h0_pos
    have hgt := strictMonoOn_squaredBohrRogosinskiRadiusFn hM (by norm_num : 2 ≤ 2)
      ⟨le_rfl, zero_lt_one⟩ ⟨hr.1.le, hr.2⟩ hr.1
    linarith
  · intro r hr
    have h0 : 0 ≤ coeffSquareBohrRadiusFn 2 0 := by
      rw [coeffSquareBohrRadiusFn_zero]; exact h0_pos
    have hgt := strictMonoOn_coeffSquareBohrRadiusFn hM
      ⟨le_rfl, zero_lt_one⟩ ⟨hr.1.le, hr.2⟩ hr.1
    linarith

/-- Above the univalence threshold ($M = 1 \in (\frac{1}{2\ln 2}, \frac{1}{2(2\ln 2 - 1)})$), the
harmonic mapping `extremalFunction 1 ∈ IsInHarmonicClassP0 1` satisfies
$1 + 2(1 - 2\ln 2) < d(0, \partial f_1(\mathbb{D}))$ and strict inequality at
`bohrRogosinskiRadius 1 2`; moreover, there exists a strictly larger radius
$R \in (r_2(1), 1)$ on which the Bohr–Rogosinski inequality holds uniformly across the entire class
`IsInHarmonicClassP0 1`, so `bohrRogosinskiRadius 1 2` is not best possible. -/
theorem erratum_e3_7b_sharpness_above_univalent_threshold :
    IsInHarmonicClassP0 1 (extremalFunction 1) ∧
    1 + 2 * (1 : ℝ) * (1 - 2 * Real.log 2) < distFromOriginToFrontier (extremalFunction 1) ∧
    ‖extremalFunction 1 (bohrRogosinskiRadius 1 2 : ℂ)‖ +
      (∑' k : ℕ, (‖analyticCoeff (extremalFunction 1) (k + 2)‖ +
        ‖coanalyticCoeff (extremalFunction 1) (k + 2)‖) *
        bohrRogosinskiRadius 1 2 ^ (k + 2)) <
      distFromOriginToFrontier (extremalFunction 1) ∧
    ∃ R ∈ Ioo (bohrRogosinskiRadius 1 2) 1,
      ∀ {f : ℂ → ℂ}, IsInHarmonicClassP0 1 f → ∀ {z : ℂ}, ‖z‖ ≤ R →
        ‖f z‖ + (∑' k : ℕ, (‖analyticCoeff f (k + 2)‖ + ‖coanalyticCoeff f (k + 2)‖) *
          ‖z‖ ^ (k + 2)) ≤ distFromOriginToFrontier f := by
  have hM : (0 : ℝ) < 1 := by norm_num
  have hM_gt_raw : 1 / (2 * Real.log 2) < (1 : ℝ) := by
    rw [div_lt_one (mul_pos two_pos (Real.log_pos one_lt_two))]
    linarith [Real.log_two_gt_d9]
  have hM_gt : criticalMUnivalent < (1 : ℝ) := by
    rwa [criticalMUnivalent_def]
  have hM_lt : (1 : ℝ) < criticalMUpper := by
    rw [criticalMUpper_def, lt_div_iff₀ (mul_pos two_pos (by linarith [Real.log_two_gt_d9] :
      0 < 2 * Real.log 2 - 1))]
    linarith [Real.log_two_lt_d9]
  have hf := isInHarmonicClassP0_extremalFunction hM
  refine ⟨hf, hf.one_add_two_mul_one_sub_two_log_two_lt_distFromOriginToFrontier hM_gt_raw,
    (theorem_2_1_sharp hM hM_lt (by norm_num : 2 ≤ 2)).2 hM_gt, ?_⟩
  obtain ⟨hr_mem, hFr, _⟩ := bohrRogosinskiRadius_spec hM hM_lt (by norm_num : 2 ≤ 2)
  set rstar : ℝ := bohrRogosinskiRadius 1 2
  set δ : ℝ := radialLowerFn 1 (Real.exp (1 / (2 * (1 : ℝ))) - 1) -
    (1 + 2 * (1 : ℝ) * (1 - 2 * Real.log 2))
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    linarith [radialLowerFn_one_lt_of_gt hM_gt_raw]
  have hcont_at : ContinuousAt (bohrRogosinskiRadiusFn 1 2) rstar :=
    (continuousOn_bohrRogosinskiRadiusFn 1 2).continuousAt
      (Ico_mem_nhds hr_mem.1 hr_mem.2)
  have hFr_lt : bohrRogosinskiRadiusFn 1 2 rstar < δ := by
    rw [hFr]; exact hδ_pos
  have hneBot : (𝓝[>] rstar).NeBot := nhdsGT_neBot rstar
  obtain ⟨R, hR_mem, hFR_lt⟩ := hneBot.nonempty_of_mem <|
    Filter.inter_mem (Ioo_mem_nhdsGT hr_mem.2)
      ((hcont_at.tendsto.mono_left nhdsWithin_le_nhds) (Iio_mem_nhds hFr_lt))
  refine ⟨R, hR_mem, fun {f} hf_in {z} hz ↦ ?_⟩
  have hz1 : ‖z‖ < 1 := hz.trans_lt hR_mem.2
  have hz_ball : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hz1
  have hnorm : ‖f z‖ ≤ radialUpperFn 1 ‖z‖ := hf_in.norm_le hz_ball
  have htail := hf_in.tail_coeff_sum_le_of_mem_ball (by norm_num : 2 ≤ 2) hz_ball
  have hmono : bohrRogosinskiRadiusFn 1 2 ‖z‖ ≤ bohrRogosinskiRadiusFn 1 2 R :=
    (strictMonoOn_bohrRogosinskiRadiusFn hM (by norm_num : 2 ≤ 2)).monotoneOn
      ⟨norm_nonneg z, hz1⟩ ⟨(hr_mem.1.trans hR_mem.1).le, hR_mem.2⟩ hz
  have hdist := hf_in.radialLowerFn_exp_sub_one_le_distFromOriginToFrontier hM_gt_raw
  rw [bohrRogosinskiRadiusFn_eq] at hmono
  change bohrRogosinskiRadiusFn 1 2 R < δ at hFR_lt
  dsimp [δ] at hFR_lt
  linarith

/-- Literal printed equation function for the area-polynomial Bohr radius, containing an outer
`2 * M` factor multiplying `areaPoly` and `(1 - r ^ 2) * Real.log (1 - r ^ 2)` in the remainder. -/
noncomputable def printedE215 (M : ℝ) (N : ℕ) (r : ℝ) : ℝ :=
  r - 1 + 2 * M *
    (r - 1 + (1 - r) * Real.log (1 - r) + 2 * Real.log 2 +
      areaPoly N (r ^ 2 + 4 * M ^ 2 *
        (r ^ 2 * (realPolylogTwo (r ^ 2) - 1) + (1 - r ^ 2) * Real.log (1 - r ^ 2))))

lemma printedE215_def (M : ℝ) (N : ℕ) (r : ℝ) :
    printedE215 M N r =
      r - 1 + 2 * M *
        (r - 1 + (1 - r) * Real.log (1 - r) + 2 * Real.log 2 +
          areaPoly N (r ^ 2 + 4 * M ^ 2 *
            (r ^ 2 * (realPolylogTwo (r ^ 2) - 1) + (1 - r ^ 2) * Real.log (1 - r ^ 2)))) := rfl

/-- For $M = 1/4$ and $N = 1$, `printedE215 (1 / 4) 1` is strictly negative at the true sharp
radius `areaPolyBohrRadius (1 / 4) 1`, and any $r \in (0, 1)$ satisfying
`printedE215 (1 / 4) 1 r = 0` strictly exceeds `areaPolyBohrRadius (1 / 4) 1` and violates the
area-polynomial Bohr inequality for `extremalFunction (1 / 4)`. -/
theorem erratum_e2_15_theorem_2_10_formula :
    let M : ℝ := 1 / 4
    let rstar := areaPolyBohrRadius M 1
    IsInHarmonicClassP0 M (extremalFunction M) ∧
    printedE215 M 1 rstar < 0 ∧
    ∀ r ∈ Ioo (0 : ℝ) 1, printedE215 M 1 r = 0 →
      distFromOriginToFrontier (extremalFunction M) <
        r + (∑' k : ℕ, (‖analyticCoeff (extremalFunction M) (k + 2)‖ +
          ‖coanalyticCoeff (extremalFunction M) (k + 2)‖) * r ^ (k + 2)) +
          areaPoly 1 (harmonicSubdiskArea (extremalFunction M) r / Real.pi) := by
  have hM : (0 : ℝ) < 1 / 4 := by norm_num
  have hM_le : (1 / 4 : ℝ) ≤ criticalMUnivalent := by
    rw [criticalMUnivalent_def, le_div_iff₀ (mul_pos two_pos (Real.log_pos one_lt_two))]
    linarith [Real.log_two_lt_d9]
  have hM_lt : (1 / 4 : ℝ) < criticalMUpper :=
    lt_of_le_of_lt hM_le criticalMUnivalent_lt_criticalMUpper
  obtain ⟨hr_mem, hFr, _⟩ := areaPolyBohrRadius_spec hM hM_lt 1
  set M : ℝ := 1 / 4
  set rstar : ℝ := areaPolyBohrRadius M 1
  have hG_diff : ∀ {r : ℝ}, r ∈ Ioo (0 : ℝ) 1 →
      r ^ 2 * (realPolylogTwo (r ^ 2) - 1) + (1 - r ^ 2) * Real.log (1 - r ^ 2) ≤
        areaRemainderFn r := fun {r} hr ↦ by
    have h1r2 : 0 < 1 - r ^ 2 := sub_pos.mpr (pow_lt_one₀ hr.1.le hr.2 two_ne_zero)
    have hlog : Real.log (1 - r ^ 2) < 0 := Real.log_neg h1r2 (by nlinarith [hr.1])
    rw [areaRemainderFn_def]
    nlinarith
  have hprinted_lt : ∀ {r : ℝ}, r ∈ Ioo (0 : ℝ) 1 →
      printedE215 M 1 r < areaPolyBohrRadiusFn M 1 r := fun {r} hr ↦ by
    have hGd := hG_diff hr
    dsimp [printedE215]
    rw [areaPolyBohrRadiusFn_def, radialUpperFn_def, areaPoly_def, areaPoly_def]
    simp only [Finset.Icc_self, Finset.sum_singleton, pow_one]
    have harg_nn : 0 < r ^ 2 + 4 * M ^ 2 *
        (r ^ 2 * (realPolylogTwo (r ^ 2) - 1) + (1 - r ^ 2) * Real.log (1 - r ^ 2)) := by
      have hsub1 : (r ^ 2 : ℝ) * (realPolylogTwo (r ^ 2) - 1) +
          (1 - r ^ 2) * Real.log (1 - r ^ 2) =
          areaRemainderFn r + 2 * (1 - r ^ 2) * Real.log (1 - r ^ 2) := by
        rw [areaRemainderFn_def]; ring
      have h1r2 : 0 < 1 - r ^ 2 := sub_pos.mpr (pow_lt_one₀ hr.1.le hr.2 two_ne_zero)
      have hlog_ge : -(r ^ 2) / (1 - r ^ 2) ≤ Real.log (1 - r ^ 2) := by
        have := Real.one_sub_inv_le_log_of_pos h1r2
        calc
          -(r ^ 2) / (1 - r ^ 2) = 1 - (1 - r ^ 2)⁻¹ := by field_simp [h1r2.ne']; ring
          _ ≤ Real.log (1 - r ^ 2) := this
      have hmul_log : -(2 * r ^ 2) ≤ 2 * (1 - r ^ 2) * Real.log (1 - r ^ 2) := by
        have h := mul_le_mul_of_nonneg_left hlog_ge (mul_nonneg two_pos.le h1r2.le)
        refine le_trans (le_of_eq ?_) h
        field_simp [h1r2.ne']
      have hrem := areaRemainderFn_nonneg hr.1.le hr.2
      rw [hsub1]
      have hM2 : 4 * M ^ 2 = (1 / 4 : ℝ) := by norm_num [M]
      have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr.1
      rw [hM2]
      linarith
    have hmul_lt : 2 * M * (r ^ 2 + 4 * M ^ 2 *
        (r ^ 2 * (realPolylogTwo (r ^ 2) - 1) + (1 - r ^ 2) * Real.log (1 - r ^ 2))) <
        r ^ 2 + 4 * M ^ 2 * areaRemainderFn r := by
      have h1 : r ^ 2 + 4 * M ^ 2 *
          (r ^ 2 * (realPolylogTwo (r ^ 2) - 1) + (1 - r ^ 2) * Real.log (1 - r ^ 2)) ≤
          r ^ 2 + 4 * M ^ 2 * areaRemainderFn r := by
        nlinarith [sq_nonneg M]
      have h2M_lt1 : 2 * M < 1 := by norm_num [M]
      nlinarith
    linarith
  refine ⟨isInHarmonicClassP0_extremalFunction hM, ?_, fun r hr hpr ↦ ?_⟩
  · have hlt := hprinted_lt hr_mem
    rw [hFr] at hlt
    exact hlt
  · have hlt := hprinted_lt hr
    rw [hpr] at hlt
    have hgt_r : rstar < r := by
      by_contra hle
      push Not at hle
      have hle0 := le_root_implies_nonpos (strictMonoOn_areaPolyBohrRadiusFn hM 1)
        hr_mem hFr hr.1.le hle
      linarith
    exact (theorem_2_10_sharp hM hM_lt 1).1 hM_le |>.2 r ⟨hgt_r, hr.2⟩

/-- Literal printed equation function for the coefficient-square Bohr radius, containing
`- 2 * M * (2 * M + 1)` in place of `+ 2 * M * (2 * M + 1)`. -/
noncomputable def printedE212 (M r : ℝ) : ℝ :=
  r - 1 - 2 * M * (2 * M + 1) * (r + (1 - r) * Real.log (1 - r)) - 2 * M * (1 - Real.log 4)

lemma printedE212_def (M r : ℝ) :
    printedE212 M r =
      r - 1 - 2 * M * (2 * M + 1) * (r + (1 - r) * Real.log (1 - r)) -
        2 * M * (1 - Real.log 4) := rfl

/-- For $M = 1/2$, `printedE212 (1 / 2) r < 0` for every $r \in (0, 1)$, so `printedE212 (1 / 2)`
has no root in $(0, 1)$. -/
theorem erratum_e2_12_theorem_2_13_formula :
    ∀ r ∈ Ioo (0 : ℝ) 1, printedE212 (1 / 2) r < 0 := by
  intro r hr
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]; norm_num
  have hr2 : r ^ 2 / 2 ≤ r + (1 - r) * Real.log (1 - r) := by
    have hsum : HasSum (fun n : ℕ ↦ r ^ (n + 2) / (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)))
        (r + (1 - r) * Real.log (1 - r)) :=
      hasSum_pow_div_nat_mul_log (by rw [abs_of_nonneg hr.1.le]; exact hr.2)
    have hle := hsum.summable.le_tsum 0
      (fun _ _ ↦ div_nonneg (pow_nonneg hr.1.le _) (by positivity))
    rw [hsum.tsum_eq] at hle
    norm_num at hle
    exact hle
  dsimp [printedE212]
  rw [hlog4]
  have hlog2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hquad : r - r ^ 2 ≤ 1 / 4 := by
    have hsq : 0 ≤ (r - 1 / 2) ^ 2 := sq_nonneg _
    linarith
  nlinarith

/-- Literal printed equation function for the power-argument Bohr–Rogosinski radius, with
`- 2 * M * (...)` and `+ ∑_{n=2}^{N-1} r^n / (n(n-1))`. -/
noncomputable def printedE29 (M : ℝ) (m N : ℕ) (r : ℝ) : ℝ :=
  r ^ m - 1 - 2 * M *
    (r ^ m + r - 1 + (1 - r ^ m) * Real.log (1 - r ^ m) + (1 - r) * Real.log (1 - r) +
      ∑ n ∈ Finset.Ico 2 N, r ^ n / ((n : ℝ) * ((n : ℝ) - 1)) + Real.log 4)

lemma printedE29_def (M : ℝ) (m N : ℕ) (r : ℝ) :
    printedE29 M m N r =
      r ^ m - 1 - 2 * M *
        (r ^ m + r - 1 + (1 - r ^ m) * Real.log (1 - r ^ m) + (1 - r) * Real.log (1 - r) +
          ∑ n ∈ Finset.Ico 2 N, r ^ n / ((n : ℝ) * ((n : ℝ) - 1)) + Real.log 4) := rfl

/-- For $M = 1/2$, $m = 1$, and $N = 3$, `printedE29 (1 / 2) 1 3 r < 0` for every $r \in (0, 1)$,
so `printedE29 (1 / 2) 1 3` has no root in $(0, 1)$. -/
theorem erratum_e2_9_theorem_2_7_formula :
    ∀ r ∈ Ioo (0 : ℝ) 1, printedE29 (1 / 2) 1 3 r < 0 := by
  intro r hr
  have hlog_nn : 0 ≤ r + (1 - r) * Real.log (1 - r) := by
    have hsum : HasSum (fun n : ℕ ↦ r ^ (n + 2) / (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)))
        (r + (1 - r) * Real.log (1 - r)) :=
      hasSum_pow_div_nat_mul_log (by rw [abs_of_nonneg hr.1.le]; exact hr.2)
    exact hsum.nonneg fun _ ↦ div_nonneg (pow_nonneg hr.1.le _) (by positivity)
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]; norm_num
  have hsum_nn : 0 ≤ ∑ n ∈ Finset.Ico (2 : ℕ) 3, r ^ n / ((n : ℝ) * ((n : ℝ) - 1)) := by
    refine Finset.sum_nonneg fun n hn ↦ div_nonneg (pow_nonneg hr.1.le _) ?_
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hn).1
    nlinarith
  unfold printedE29
  rw [pow_one, hlog4]
  have hlog2 : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  nlinarith [hr.1, hr.2]

/-- Equation function with the unsquared finite-sum coefficient $\frac{2M}{n(n-1)}$ printed in
the refined Bohr radius formula (with summation starting at $n = 2$). -/
noncomputable def printedE330 (M : ℝ) (p N : ℕ) (r : ℝ) : ℝ :=
  let t := (N - 1) / 2
  (radialUpperFn M r) ^ p + 2 * M * tailLogSumFn N r +
    (∑ n ∈ Finset.Icc 2 t, (2 * M / ((n : ℝ) * ((n : ℝ) - 1)))) * (r ^ N / (1 - r)) +
    4 * M ^ 2 / (1 - r) * tailLogSumFn (max 2 (t + 1)) (r ^ 2) -
    (1 + 2 * M * (1 - 2 * Real.log 2))

lemma printedE330_def (M : ℝ) (p N : ℕ) (r : ℝ) :
    printedE330 M p N r =
      let t := (N - 1) / 2
      (radialUpperFn M r) ^ p + 2 * M * tailLogSumFn N r +
        (∑ n ∈ Finset.Icc 2 t, (2 * M / ((n : ℝ) * ((n : ℝ) - 1)))) * (r ^ N / (1 - r)) +
        4 * M ^ 2 / (1 - r) * tailLogSumFn (max 2 (t + 1)) (r ^ 2) -
        (1 + 2 * M * (1 - 2 * Real.log 2)) := rfl

/-- For $M = 1/4$, $p = 1$, and $N = 5$ ($t = 2$), `printedE330 (1 / 4) 1 5` is strictly positive
at the sharp radius `rstar = refinedBohrRadius (1 / 4) 1 5`, and any root $r \in (0, 1)$ of
`printedE330 (1 / 4) 1 5 r = 0` satisfies $r < r_*$ even though the refined Bohr inequality holds
all the way up to $r_*$ for every $f \in \mathcal{P}_{\mathcal{H}}^0(1/4)$. -/
theorem erratum_e2_21_theorem_2_19_formula :
    let M : ℝ := 1 / 4
    let rstar := refinedBohrRadius M 1 5
    0 < printedE330 M 1 5 rstar ∧
    (∀ r ∈ Ioo (0 : ℝ) 1, printedE330 M 1 5 r = 0 → r < rstar) ∧
    (∀ {f : ℂ → ℂ}, IsInHarmonicClassP0 M f → ∀ {z : ℂ}, ‖z‖ ≤ rstar →
      ‖f z‖ ^ 1 +
        (∑' k : ℕ, (‖analyticCoeff f (k + 5)‖ + ‖coanalyticCoeff f (k + 5)‖) * ‖z‖ ^ (k + 5)) +
        (∑ n ∈ Finset.Icc 2 2, (‖analyticCoeff f n‖ + ‖coanalyticCoeff f n‖) ^ 2) *
          (‖z‖ ^ 5 / (1 - ‖z‖)) +
        (1 / (1 - ‖z‖)) * (∑' k : ℕ, ((k + 3 : ℕ) : ℝ) * (((k + 3 : ℕ) : ℝ) - 1) *
          (‖analyticCoeff f (k + 3)‖ + ‖coanalyticCoeff f (k + 3)‖) ^ 2 *
          ‖z‖ ^ (2 * (k + 3))) ≤
        distFromOriginToFrontier f) := by
  have hM : (0 : ℝ) < 1 / 4 := by norm_num
  have hM_le : (1 / 4 : ℝ) ≤ criticalMUnivalent := by
    rw [criticalMUnivalent_def, le_div_iff₀ (mul_pos two_pos (Real.log_pos one_lt_two))]
    linarith [Real.log_two_lt_d9]
  have hM_lt : (1 / 4 : ℝ) < criticalMUpper :=
    lt_of_le_of_lt hM_le criticalMUnivalent_lt_criticalMUpper
  obtain ⟨hr_mem, hFr, _⟩ := refinedBohrRadius_spec hM hM_lt (by norm_num : 1 ≤ 1)
    (by norm_num : 2 ≤ 5)
  set M : ℝ := 1 / 4
  set rstar : ℝ := refinedBohrRadius M 1 5
  have hdiff : ∀ {r : ℝ}, r ∈ Ioo (0 : ℝ) 1 →
      refinedBohrRadiusFn M 1 5 r < printedE330 M 1 5 r := fun {r} hr ↦ by
    rw [refinedBohrRadiusFn_def, printedE330_def]
    dsimp only
    have ht_eq : (5 - 1) / 2 = 2 := by norm_num
    rw [ht_eq]
    simp only [Finset.Icc_self, Finset.sum_singleton]
    have hcoeff : (2 * M / ((2 : ℝ) * ((2 : ℝ) - 1))) ^ 2 <
        2 * M / ((2 : ℝ) * ((2 : ℝ) - 1)) := by
      norm_num [M]
    have hpos : 0 < r ^ 5 / (1 - r) :=
      div_pos (pow_pos hr.1 5) (sub_pos.mpr hr.2)
    nlinarith
  refine ⟨?_, fun r hr hpr ↦ ?_, fun {f} hf {z} hz ↦ ?_⟩
  · have hlt := hdiff hr_mem
    rwa [hFr] at hlt
  · have hlt := hdiff hr
    rw [hpr] at hlt
    by_contra hge
    push Not at hge
    have hmono := (strictMonoOn_refinedBohrRadiusFn hM (by norm_num : 1 ≤ 1)
      (by norm_num : 2 ≤ 5)).monotoneOn ⟨hr_mem.1.le, hr_mem.2⟩ ⟨hr.1.le, hr.2⟩ hge
    rw [hFr] at hmono
    linarith
  · simpa using theorem_2_19 hM_lt (by norm_num : 1 ≤ 1) (by norm_num : 2 ≤ 5) hf hz

end Papers.arxiv_2012_07837
