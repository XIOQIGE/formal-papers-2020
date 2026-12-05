module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juancho A. Collera, "Numerical Continuation
   and Bifurcation Analysis in a Harvested Predator-Prey Model with Time Delay using
   DDE-Biftool", arXiv:2009.12666v2, https://arxiv.org/abs/2009.12666, DOI:
   https://doi.org/10.1007/978-981-32-9832-3_12. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2009_12666.Bifurcation

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Benchmark Parameter Analysis and Joint Non-Vacuity

This module formalizes the benchmark parameter set and numerical examples from Section 2 of
Juancho A. Collera, *Numerical Continuation and Bifurcation Analysis in a Harvested Predator-Prey
Model with Time Delay using DDE-Biftool* (`arXiv:2009.12666v2`), and verifies joint non-vacuity
of all stability, root-count, critical-delay, and transversality hypotheses on the paper's
coexistence equilibrium $E_1$.

## Main declarations

- `benchmarkSystem`: parameter instance $(r, a, b, c, d, h, k) =
  (3.50, 0.04, 1.00, 0.05, 0.30, 0.02, 0.01)$ from Table 1.
- `exists_benchmarkE1`, `exists_benchmarkE2`: existence of exact positive equilibria
  $E_1 \in [6.061458, 6.061459] \times [3.254240, 3.254250]$ and
  $E_2 \in [87.432880, 87.432882] \times [0.002455, 0.002457]$ proved via the intermediate
  value theorem (Example 1).
- `benchmarkE1_coeff_bounds`, `benchmarkE1_zero_delay_stable`, `benchmarkE1_freqCoeff_bounds`,
  `benchmarkE1_two_posRoots`, `benchmarkE1_trigDenominator_pos`, `benchmarkE1_critDelay_bounds`,
  `benchmarkE1_critDelay_ordering`, `benchmarkE1_joint_hypotheses`: rigorous interval verification
  at $E_1$ of the zero-delay spectral criterion ($a_1 + a_3 > 0$, $a_2 + a_4 > 0$), enclosures for
  $\alpha$, $\beta$, $\overline{u}$, $h(\overline{u})$, $u_\pm$, and $\omega_\pm$ (Example 2),
  positivity of $C(\omega_\pm)$, numerical enclosures for all ten Table 2 critical delays
  $\tau_k^\pm$ ($k = 0, \dots, 4$), and the complete strict ordering
  $\tau_0^- < 0 < \tau_0^+ < \tau_1^- < \tau_1^+ < \tau_2^- < \tau_2^+ < \tau_3^+ < \tau_3^- <
  \tau_4^+ < \tau_4^-$ (Example 3, Table 2).

## Source correspondence

- `Collera_SEAMS_2018_revised_19_Jan_2019.tex`: Table 1, Example 1 (Eqs. (3)–(4)), Example 2
  (Eq. (19)), and Example 3 (Table 2).
-/

@[expose] public section

namespace Papers.arxiv_2009_12666

/-- Benchmark parameter set $(r, a, b, c, d, h, k) = (3.50, 0.04, 1.00, 0.05, 0.30, 0.02, 0.01)$
from Table 1 of `arXiv:2009.12666v2`. -/
noncomputable def benchmarkSystem : HarvestedPredatorPrey where
  r := 7 / 2
  a := 1 / 25
  b := 1
  c := 1 / 20
  d := 3 / 10
  h := 1 / 50
  k := 1 / 100
  hr := by norm_num
  ha := by norm_num
  hb := by norm_num
  hc := by norm_num
  hd := by norm_num
  hh := by norm_num
  hk := by norm_num

/-- Cubic equilibrium polynomial $P(x) = (r x - a x^2 - h)(c x - d) - b k x$ for a parameter
tuple `sys`. -/
def equilibriumCubic (sys : HarvestedPredatorPrey) (x : ℝ) : ℝ :=
  (sys.r * x - sys.a * x ^ 2 - sys.h) * (sys.c * x - sys.d) - sys.b * sys.k * x

private lemma continuous_equilibriumCubic (sys : HarvestedPredatorPrey) :
    Continuous (equilibriumCubic sys) := by
  unfold equilibriumCubic
  fun_prop

/-- Existence of the first positive coexistence equilibrium $E_1 = (x_1^*, y_1^*)$ of
`benchmarkSystem` inside $[6.061458, 6.061459] \times [3.254240, 3.254250]$ (Example 1). -/
theorem exists_benchmarkE1 :
    ∃ x y : ℝ,
      benchmarkSystem.IsPositiveEquilibrium x y ∧
      (6061458 / 1000000 : ℝ) ≤ x ∧ x ≤ (6061459 / 1000000 : ℝ) ∧
      (3254240 / 1000000 : ℝ) ≤ y ∧ y ≤ (3254250 / 1000000 : ℝ) := by
  let xL : ℝ := 60614581 / 10000000
  let xR : ℝ := 606145828 / 100000000
  have hxLR : xL ≤ xR := by norm_num [xL, xR]
  have hL : equilibriumCubic benchmarkSystem xL ≤ 0 := by
    norm_num [equilibriumCubic, benchmarkSystem, xL]
  have hR : 0 ≤ equilibriumCubic benchmarkSystem xR := by
    norm_num [equilibriumCubic, benchmarkSystem, xR]
  have hivt : (0 : ℝ) ∈ Set.Icc (equilibriumCubic benchmarkSystem xL)
      (equilibriumCubic benchmarkSystem xR) := ⟨hL, hR⟩
  obtain ⟨x, hxmem, hroot⟩ := intermediate_value_Icc hxLR
    (continuous_equilibriumCubic benchmarkSystem).continuousOn hivt
  have hcxd : 0 < benchmarkSystem.c * x - benchmarkSystem.d := by
    have := hxmem.1
    norm_num [benchmarkSystem, xL] at this ⊢
    linarith
  let y : ℝ := benchmarkSystem.k / (benchmarkSystem.c * x - benchmarkSystem.d)
  have hpos : benchmarkSystem.IsPositiveEquilibrium x y := by
    rw [benchmarkSystem.positiveEquilibrium_iff_cubic]
    refine ⟨?_, hcxd, rfl, ?_⟩
    · have := hxmem.1
      norm_num [xL] at this
      linarith
    · dsimp [equilibriumCubic] at hroot
      linarith
  have hy_lo : (3254240 / 1000000 : ℝ) ≤ y := by
    dsimp [y]
    rw [le_div_iff₀ hcxd]
    have := hxmem.2
    norm_num [benchmarkSystem, xR] at this ⊢
    linarith
  have hy_hi : y ≤ (3254250 / 1000000 : ℝ) := by
    dsimp [y]
    rw [div_le_iff₀ hcxd]
    have := hxmem.1
    norm_num [benchmarkSystem, xL] at this ⊢
    linarith
  have hx_lo : (6061458 / 1000000 : ℝ) ≤ x := by
    have := hxmem.1
    norm_num [xL] at this
    linarith
  have hx_hi : x ≤ (6061459 / 1000000 : ℝ) := by
    have := hxmem.2
    norm_num [xR] at this
    linarith
  exact ⟨x, y, hpos, hx_lo, hx_hi, hy_lo, hy_hi⟩

/-- Existence of the second positive coexistence equilibrium $E_2 = (x_2^*, y_2^*)$ of
`benchmarkSystem` inside $[87.432880, 87.432882] \times [0.002455, 0.002457]$ (Example 1). -/
theorem exists_benchmarkE2 :
    ∃ x y : ℝ,
      benchmarkSystem.IsPositiveEquilibrium x y ∧
      (87432880 / 1000000 : ℝ) ≤ x ∧ x ≤ (87432882 / 1000000 : ℝ) ∧
      (2455 / 1000000 : ℝ) ≤ y ∧ y ≤ (2457 / 1000000 : ℝ) := by
  let xL : ℝ := 87432880 / 1000000
  let xR : ℝ := 87432882 / 1000000
  have hxLR : xL ≤ xR := by norm_num [xL, xR]
  have hL : 0 ≤ equilibriumCubic benchmarkSystem xL := by
    norm_num [equilibriumCubic, benchmarkSystem, xL]
  have hR : equilibriumCubic benchmarkSystem xR ≤ 0 := by
    norm_num [equilibriumCubic, benchmarkSystem, xR]
  have hivt : (0 : ℝ) ∈ Set.Icc (equilibriumCubic benchmarkSystem xR)
      (equilibriumCubic benchmarkSystem xL) := ⟨hR, hL⟩
  obtain ⟨x, hxmem, hroot⟩ := intermediate_value_Icc' hxLR
    (continuous_equilibriumCubic benchmarkSystem).continuousOn hivt
  have hcxd : 0 < benchmarkSystem.c * x - benchmarkSystem.d := by
    have := hxmem.1
    norm_num [benchmarkSystem, xL] at this ⊢
    linarith
  let y : ℝ := benchmarkSystem.k / (benchmarkSystem.c * x - benchmarkSystem.d)
  have hpos : benchmarkSystem.IsPositiveEquilibrium x y := by
    rw [benchmarkSystem.positiveEquilibrium_iff_cubic]
    refine ⟨?_, hcxd, rfl, ?_⟩
    · have := hxmem.1
      norm_num [xL] at this
      linarith
    · dsimp [equilibriumCubic] at hroot
      linarith
  have hy_lo : (2455 / 1000000 : ℝ) ≤ y := by
    dsimp [y]
    rw [le_div_iff₀ hcxd]
    have := hxmem.2
    norm_num [benchmarkSystem, xR] at this ⊢
    linarith
  have hy_hi : y ≤ (2457 / 1000000 : ℝ) := by
    dsimp [y]
    rw [div_le_iff₀ hcxd]
    have := hxmem.1
    norm_num [benchmarkSystem, xL] at this ⊢
    linarith
  exact ⟨x, y, hpos, hxmem.1, hxmem.2, hy_lo, hy_hi⟩

/-- Tight bounds on the characteristic coefficients $a_1, a_2, a_3, a_4$ for any point in the
$E_1$ enclosure box $[6.061458, 6.061459] \times [3.254240, 3.254250]$. -/
theorem benchmarkE1_coeff_bounds {x y : ℝ}
    (hx1 : (6061458 / 1000000 : ℝ) ≤ x) (hx2 : x ≤ (6061459 / 1000000 : ℝ))
    (hy1 : (3254240 / 1000000 : ℝ) ≤ y) (hy2 : y ≤ (3254250 / 1000000 : ℝ)) :
    (-6375 / 1000000 : ℝ) < benchmarkSystem.coeffA1 x y ∧
      benchmarkSystem.coeffA1 x y < (-6364 / 1000000 : ℝ) ∧
    (986282 / 1000000 : ℝ) < benchmarkSystem.coeffA2 x y ∧
      benchmarkSystem.coeffA2 x y < (986286 / 1000000 : ℝ) ∧
    (242458 / 1000000 : ℝ) < benchmarkSystem.coeffA3 x y ∧
      benchmarkSystem.coeffA3 x y < (242459 / 1000000 : ℝ) ∧
    (-746 / 1000000 : ℝ) < benchmarkSystem.coeffA4 x y ∧
      benchmarkSystem.coeffA4 x y < (-745 / 1000000 : ℝ) := by
  simp only [HarvestedPredatorPrey.coeffA1_def, HarvestedPredatorPrey.coeffA2_def,
    HarvestedPredatorPrey.coeffA3_def, HarvestedPredatorPrey.coeffA4_def, benchmarkSystem]
  set p : ℝ := 7 / 2 - 1 / 25 * x - 1 * y
  set q : ℝ := 1 / 20 * x - 3 / 10
  have hp_lo : (329164 / 100000000 : ℝ) ≤ p := by dsimp [p]; linarith
  have hp_hi : p ≤ (330168 / 100000000 : ℝ) := by dsimp [p]; linarith
  have hq_lo : (307290 / 100000000 : ℝ) ≤ q := by dsimp [q]; linarith
  have hq_hi : q ≤ (307295 / 100000000 : ℝ) := by dsimp [q]; linarith
  have hpq_lo : (10114 / 1000000000 : ℝ) ≤ p * q := by nlinarith
  have hpq_hi : p * q ≤ (10146 / 1000000000 : ℝ) := by nlinarith
  have hxy_lo : (19725439 / 1000000 : ℝ) ≤ x * y := by nlinarith only [hx1, hy1]
  have hxy_hi : x * y ≤ (19725505 / 1000000 : ℝ) := by nlinarith only [hx1, hx2, hy1, hy2]
  refine ⟨by linarith only [hp_hi, hq_hi],
    by linarith only [hp_lo, hq_lo],
    ?_, ?_, by linarith only [hx1], by linarith only [hx2], ?_, ?_⟩
  · change (986282 / 1000000 : ℝ) < p * q + 1 * (1 / 20) * x * y
    linarith only [hpq_lo, hxy_lo]
  · change p * q + 1 * (1 / 20) * x * y < (986286 / 1000000 : ℝ)
    linarith only [hpq_hi, hxy_hi]
  · change (-746 / 1000000 : ℝ) < -(1 / 25) * x * q
    nlinarith only [hx1, hx2, hq_lo, hq_hi]
  · change -(1 / 25) * x * q < (-745 / 1000000 : ℝ)
    nlinarith only [hx1, hq_lo]

/-- Zero-delay spectral stability criterion at $E_1$: $a_1 + a_3 > 0$ and $a_2 + a_4 > 0$. -/
theorem benchmarkE1_zero_delay_stable {x y : ℝ}
    (hx1 : (6061458 / 1000000 : ℝ) ≤ x) (hx2 : x ≤ (6061459 / 1000000 : ℝ))
    (hy1 : (3254240 / 1000000 : ℝ) ≤ y) (hy2 : y ≤ (3254250 / 1000000 : ℝ)) :
    0 < benchmarkSystem.coeffA1 x y + benchmarkSystem.coeffA3 x y ∧
      0 < benchmarkSystem.coeffA2 x y + benchmarkSystem.coeffA4 x y := by
  obtain ⟨ha1_lo, _, ha2_lo, _, ha3_lo, _, ha4_lo, _⟩ :=
    benchmarkE1_coeff_bounds hx1 hx2 hy1 hy2
  exact ⟨by linarith, by linarith⟩

/-- Enclosures for $\alpha$, $\beta$, the vertex $\overline{u}$, and the vertex ordinate
$h(\overline{u})$ at $E_1$ (Example 2), verifying $\alpha < 0$, $\beta > 0$, and
$h(\overline{u}) < 0$. -/
theorem benchmarkE1_freqCoeff_bounds {x y : ℝ}
    (hx1 : (6061458 / 1000000 : ℝ) ≤ x) (hx2 : x ≤ (6061459 / 1000000 : ℝ))
    (hy1 : (3254240 / 1000000 : ℝ) ≤ y) (hy2 : y ≤ (3254250 / 1000000 : ℝ)) :
    (-203132 / 100000 : ℝ) < benchmarkSystem.freqCoeffAlpha x y ∧
      benchmarkSystem.freqCoeffAlpha x y < (-203130 / 100000 : ℝ) ∧
    (97275 / 100000 : ℝ) < benchmarkSystem.freqCoeffBeta x y ∧
      benchmarkSystem.freqCoeffBeta x y < (97276 / 100000 : ℝ) ∧
    (101565 / 100000 : ℝ) < freqVertex (benchmarkSystem.freqCoeffAlpha x y) ∧
      freqVertex (benchmarkSystem.freqCoeffAlpha x y) < (101566 / 100000 : ℝ) ∧
    (-5882 / 100000 : ℝ) <
        freqQuad (benchmarkSystem.freqCoeffAlpha x y) (benchmarkSystem.freqCoeffBeta x y)
          (freqVertex (benchmarkSystem.freqCoeffAlpha x y)) ∧
      freqQuad (benchmarkSystem.freqCoeffAlpha x y) (benchmarkSystem.freqCoeffBeta x y)
        (freqVertex (benchmarkSystem.freqCoeffAlpha x y)) < (-5878 / 100000 : ℝ) := by
  obtain ⟨ha1_lo, ha1_hi, ha2_lo, ha2_hi, ha3_lo, ha3_hi, ha4_lo, ha4_hi⟩ :=
    benchmarkE1_coeff_bounds hx1 hx2 hy1 hy2
  have hα_lo : (-203132 / 100000 : ℝ) < benchmarkSystem.freqCoeffAlpha x y := by
    simp only [HarvestedPredatorPrey.freqCoeffAlpha_def]
    nlinarith only [ha1_lo, ha1_hi, ha2_hi, ha3_lo, ha3_hi]
  have hα_hi : benchmarkSystem.freqCoeffAlpha x y < (-203130 / 100000 : ℝ) := by
    simp only [HarvestedPredatorPrey.freqCoeffAlpha_def]
    nlinarith only [ha1_lo, ha1_hi, ha2_lo, ha3_lo]
  have hβ_lo : (97275 / 100000 : ℝ) < benchmarkSystem.freqCoeffBeta x y := by
    simp only [HarvestedPredatorPrey.freqCoeffBeta_def]
    nlinarith only [ha2_lo, ha4_lo, ha4_hi]
  have hβ_hi : benchmarkSystem.freqCoeffBeta x y < (97276 / 100000 : ℝ) := by
    simp only [HarvestedPredatorPrey.freqCoeffBeta_def]
    nlinarith only [ha2_lo, ha2_hi, ha4_hi]
  have hu_lo : (101565 / 100000 : ℝ) < freqVertex (benchmarkSystem.freqCoeffAlpha x y) := by
    rw [freqVertex_def]
    linarith only [hα_hi]
  have hu_hi : freqVertex (benchmarkSystem.freqCoeffAlpha x y) < (101566 / 100000 : ℝ) := by
    rw [freqVertex_def]
    linarith only [hα_lo]
  have hv_lo : (-5882 / 100000 : ℝ) <
      freqQuad (benchmarkSystem.freqCoeffAlpha x y) (benchmarkSystem.freqCoeffBeta x y)
        (freqVertex (benchmarkSystem.freqCoeffAlpha x y)) := by
    rw [freqQuad_vertex]
    nlinarith only [hα_lo, hα_hi, hβ_lo]
  have hv_hi : freqQuad (benchmarkSystem.freqCoeffAlpha x y) (benchmarkSystem.freqCoeffBeta x y)
      (freqVertex (benchmarkSystem.freqCoeffAlpha x y)) < (-5878 / 100000 : ℝ) := by
    rw [freqQuad_vertex]
    nlinarith only [hα_lo, hα_hi, hβ_hi]
  exact ⟨hα_lo, hα_hi, hβ_lo, hβ_hi, hu_lo, hu_hi, hv_lo, hv_hi⟩

private lemma two_posRoots_enclosure {α β : ℝ}
    (hα_lo : (-203132 / 100000 : ℝ) < α) (hα_hi : α < (-203130 / 100000 : ℝ))
    (hβ_lo : (97275 / 100000 : ℝ) < β)
    (hv_lo : (-5882 / 100000 : ℝ) < freqQuad α β (freqVertex α))
    (hv_hi : freqQuad α β (freqVertex α) < (-5878 / 100000 : ℝ)) :
    Set.ncard (posRoots α β) = 2 ∧
    (7731 / 10000 : ℝ) < posRootMinus α β ∧ posRootMinus α β < (7733 / 10000 : ℝ) ∧
    (12580 / 10000 : ℝ) < posRootPlus α β ∧ posRootPlus α β < (12582 / 10000 : ℝ) ∧
    (87926 / 100000 : ℝ) < critFreqMinus α β ∧ critFreqMinus α β < (87938 / 100000 : ℝ) ∧
    (112160 / 100000 : ℝ) < critFreqPlus α β ∧ critFreqPlus α β < (112170 / 100000 : ℝ) := by
  have hα : α < 0 := by linarith
  have hβ : 0 < β := by linarith
  have hv0 : freqQuad α β (freqVertex α) < 0 := by linarith
  have hcard : Set.ncard (posRoots α β) = 2 :=
    (posRoots_eq_pair_of_vertex_neg hα hβ hv0).2
  set δ := Real.sqrt (-freqQuad α β (freqVertex α))
  have hδ_nonneg : 0 ≤ δ := Real.sqrt_nonneg _
  have hδ_sq : δ ^ 2 = -freqQuad α β (freqVertex α) := Real.sq_sqrt (by linarith)
  have hδ_lo : (24244 / 100000 : ℝ) < δ := by
    have hsq : (24244 / 100000 : ℝ) ^ 2 < δ ^ 2 := by nlinarith
    nlinarith [sq_nonneg δ]
  have hδ_hi : δ < (24253 / 100000 : ℝ) := by
    have hsq : δ ^ 2 < (24253 / 100000 : ℝ) ^ 2 := by nlinarith
    nlinarith [sq_nonneg δ]
  have hum_lo : (7731 / 10000 : ℝ) < posRootMinus α β := by
    rw [posRootMinus_def, freqVertex_def]
    change (7731 / 10000 : ℝ) < -α / 2 - δ
    linarith
  have hum_hi : posRootMinus α β < (7733 / 10000 : ℝ) := by
    rw [posRootMinus_def, freqVertex_def]
    change -α / 2 - δ < (7733 / 10000 : ℝ)
    linarith
  have hup_lo : (12580 / 10000 : ℝ) < posRootPlus α β := by
    rw [posRootPlus_def, freqVertex_def]
    change (12580 / 10000 : ℝ) < -α / 2 + δ
    linarith
  have hup_hi : posRootPlus α β < (12582 / 10000 : ℝ) := by
    rw [posRootPlus_def, freqVertex_def]
    change -α / 2 + δ < (12582 / 10000 : ℝ)
    linarith
  have hωm_nonneg : 0 ≤ critFreqMinus α β := Real.sqrt_nonneg _
  have hωp_nonneg : 0 ≤ critFreqPlus α β := Real.sqrt_nonneg _
  have hωm_sq : (critFreqMinus α β) ^ 2 = posRootMinus α β :=
    Real.sq_sqrt (by linarith only [hum_lo])
  have hωp_sq : (critFreqPlus α β) ^ 2 = posRootPlus α β :=
    Real.sq_sqrt (by linarith only [hup_lo])
  refine ⟨hcard, hum_lo, hum_hi, hup_lo, hup_hi, ?_, ?_, ?_, ?_⟩
  · have h1 : (87926 / 100000 : ℝ) ^ 2 < (critFreqMinus α β) ^ 2 := by
      linarith only [hωm_sq, hum_lo]
    nlinarith only [hωm_nonneg, h1]
  · have h1 : (critFreqMinus α β) ^ 2 < (87938 / 100000 : ℝ) ^ 2 := by
      linarith only [hωm_sq, hum_hi]
    nlinarith only [hωm_nonneg, h1]
  · have h1 : (112160 / 100000 : ℝ) ^ 2 < (critFreqPlus α β) ^ 2 := by
      linarith only [hωp_sq, hup_lo]
    nlinarith only [hωp_nonneg, h1]
  · have h1 : (critFreqPlus α β) ^ 2 < (112170 / 100000 : ℝ) ^ 2 := by
      linarith only [hωp_sq, hup_hi]
    nlinarith only [hωp_nonneg, h1]

/-- At $E_1$, the auxiliary quadratic $h(u)$ has two distinct positive roots
$u_- \in (0.7731, 0.7733)$, $u_+ \in (1.2580, 1.2582)$ and critical frequencies
$\omega_- \in (0.87926, 0.87938)$, $\omega_+ \in (1.12160, 1.12170)$ (Example 2, Eq. (19)). -/
theorem benchmarkE1_two_posRoots {x y : ℝ}
    (hx1 : (6061458 / 1000000 : ℝ) ≤ x) (hx2 : x ≤ (6061459 / 1000000 : ℝ))
    (hy1 : (3254240 / 1000000 : ℝ) ≤ y) (hy2 : y ≤ (3254250 / 1000000 : ℝ)) :
    Set.ncard (posRoots (benchmarkSystem.freqCoeffAlpha x y)
      (benchmarkSystem.freqCoeffBeta x y)) = 2 ∧
    (7731 / 10000 : ℝ) < posRootMinus (benchmarkSystem.freqCoeffAlpha x y)
      (benchmarkSystem.freqCoeffBeta x y) ∧
    posRootMinus (benchmarkSystem.freqCoeffAlpha x y)
      (benchmarkSystem.freqCoeffBeta x y) < (7733 / 10000 : ℝ) ∧
    (12580 / 10000 : ℝ) < posRootPlus (benchmarkSystem.freqCoeffAlpha x y)
      (benchmarkSystem.freqCoeffBeta x y) ∧
    posRootPlus (benchmarkSystem.freqCoeffAlpha x y)
      (benchmarkSystem.freqCoeffBeta x y) < (12582 / 10000 : ℝ) ∧
    (87926 / 100000 : ℝ) < critFreqMinus (benchmarkSystem.freqCoeffAlpha x y)
      (benchmarkSystem.freqCoeffBeta x y) ∧
    critFreqMinus (benchmarkSystem.freqCoeffAlpha x y)
      (benchmarkSystem.freqCoeffBeta x y) < (87938 / 100000 : ℝ) ∧
    (112160 / 100000 : ℝ) < critFreqPlus (benchmarkSystem.freqCoeffAlpha x y)
      (benchmarkSystem.freqCoeffBeta x y) ∧
    critFreqPlus (benchmarkSystem.freqCoeffAlpha x y)
      (benchmarkSystem.freqCoeffBeta x y) < (112170 / 100000 : ℝ) := by
  obtain ⟨hα_lo, hα_hi, hβ_lo, _, _, _, hv_lo, hv_hi⟩ :=
    benchmarkE1_freqCoeff_bounds hx1 hx2 hy1 hy2
  exact two_posRoots_enclosure hα_lo hα_hi hβ_lo hv_lo hv_hi

/-- Positivity of the cosine numerator $C(\omega_\pm) = (a_4 - a_1 a_3)\omega_\pm^2 - a_2 a_4$
at $E_1$, confirming that every $\tau_k^\pm$ ($k \in \mathbb{Z}$) yields exact purely
imaginary characteristic roots $\pm i\omega_\pm$ (Example 3). -/
theorem benchmarkE1_trigDenominator_pos {x y : ℝ}
    (hx1 : (6061458 / 1000000 : ℝ) ≤ x) (hx2 : x ≤ (6061459 / 1000000 : ℝ))
    (hy1 : (3254240 / 1000000 : ℝ) ≤ y) (hy2 : y ≤ (3254250 / 1000000 : ℝ)) :
    0 < benchmarkSystem.trigDenominator x y
        (critFreqMinus (benchmarkSystem.freqCoeffAlpha x y)
          (benchmarkSystem.freqCoeffBeta x y)) ∧
      0 < benchmarkSystem.trigDenominator x y
        (critFreqPlus (benchmarkSystem.freqCoeffAlpha x y)
          (benchmarkSystem.freqCoeffBeta x y)) := by
  obtain ⟨ha1_lo, ha1_hi, ha2_lo, ha2_hi, ha3_lo, ha3_hi, ha4_lo, ha4_hi⟩ :=
    benchmarkE1_coeff_bounds hx1 hx2 hy1 hy2
  obtain ⟨_, _, _, _, _, hωm_lo, _, hωp_lo, _⟩ := benchmarkE1_two_posRoots hx1 hx2 hy1 hy2
  have hcoef : 0 < benchmarkSystem.coeffA4 x y -
      benchmarkSystem.coeffA1 x y * benchmarkSystem.coeffA3 x y := by
    nlinarith
  have hconst : 0 < -benchmarkSystem.coeffA2 x y * benchmarkSystem.coeffA4 x y := by
    nlinarith
  have hωm_sq : 0 < (critFreqMinus (benchmarkSystem.freqCoeffAlpha x y)
      (benchmarkSystem.freqCoeffBeta x y)) ^ 2 := sq_pos_of_pos (by linarith)
  have hωp_sq : 0 < (critFreqPlus (benchmarkSystem.freqCoeffAlpha x y)
      (benchmarkSystem.freqCoeffBeta x y)) ^ 2 := sq_pos_of_pos (by linarith)
  refine ⟨?_, ?_⟩
  · simp only [HarvestedPredatorPrey.trigDenominator_def]
    nlinarith
  · simp only [HarvestedPredatorPrey.trigDenominator_def]
    nlinarith

private lemma arctan_bounds_of_pos {u : ℝ} (hu : 0 < u) :
    u / (1 + u ^ 2) < Real.arctan u ∧ Real.arctan u < u := by
  obtain ⟨c, ⟨hc0, hcu⟩, hslope⟩ :=
    exists_hasDerivAt_eq_slope Real.arctan (fun t ↦ (1 + t ^ 2)⁻¹) hu
      Real.continuous_arctan.continuousOn (fun t _ ↦ Real.hasDerivAt_arctan' t)
  rw [Real.arctan_zero, sub_zero, sub_zero] at hslope
  have hdiv : Real.arctan u = u * (1 + c ^ 2)⁻¹ := by
    rw [eq_div_iff (ne_of_gt hu)] at hslope
    linarith
  have hc1 : 1 < 1 + c ^ 2 := by nlinarith
  have hc2 : 1 + c ^ 2 < 1 + u ^ 2 := by nlinarith
  have hinv_lt : (1 + c ^ 2)⁻¹ < 1 := by
    rw [inv_lt_one_iff₀]
    exact Or.inr hc1
  have hinv_gt : (1 + u ^ 2)⁻¹ < (1 + c ^ 2)⁻¹ :=
    inv_strictAnti₀ (by linarith) hc2
  refine ⟨?_, ?_⟩
  · rw [hdiv, div_eq_mul_inv]
    exact mul_lt_mul_of_pos_left hinv_gt hu
  · rw [hdiv]
    nlinarith

private lemma critDelay_bounds_of_trig
    {num_m num_p den_m den_p ωm ωp : ℝ}
    (hωm_lo : (87926 / 100000 : ℝ) < ωm) (hωm_hi : ωm < (87938 / 100000 : ℝ))
    (hωp_lo : (112160 / 100000 : ℝ) < ωp) (hωp_hi : ωp < (112170 / 100000 : ℝ))
    (hnum_m_lo : (-4547 / 100000 : ℝ) < num_m) (hnum_m_hi : num_m < (-4538 / 100000 : ℝ))
    (hden_m_lo : (1350 / 1000000 : ℝ) < den_m) (hden_m_hi : den_m < (1356 / 1000000 : ℝ))
    (hnum_p_lo : (7389 / 100000 : ℝ) < num_p) (hnum_p_hi : num_p < (7398 / 100000 : ℝ))
    (hden_p_lo : (1737 / 1000000 : ℝ) < den_p) (hden_p_hi : den_p < (1744 / 1000000 : ℝ)) :
    let τm := fun k : ℤ ↦ (Real.arctan (num_m / den_m) + 2 * Real.pi * (k : ℝ)) / ωm
    let τp := fun k : ℤ ↦ (Real.arctan (num_p / den_p) + 2 * Real.pi * (k : ℝ)) / ωp
    ((-1753 / 1000 : ℝ) < τm 0 ∧ τm 0 < (-1752 / 1000 : ℝ)) ∧
    ((1379 / 1000 : ℝ) < τp 0 ∧ τp 0 < (1380 / 1000 : ℝ)) ∧
    ((5392 / 1000 : ℝ) < τm 1 ∧ τm 1 < (5394 / 1000 : ℝ)) ∧
    ((6980 / 1000 : ℝ) < τp 1 ∧ τp 1 < (6982 / 1000 : ℝ)) ∧
    ((12537 / 1000 : ℝ) < τm 2 ∧ τm 2 < (12540 / 1000 : ℝ)) ∧
    ((12582 / 1000 : ℝ) < τp 2 ∧ τp 2 < (12584 / 1000 : ℝ)) ∧
    ((19682 / 1000 : ℝ) < τm 3 ∧ τm 3 < (19686 / 1000 : ℝ)) ∧
    ((18183 / 1000 : ℝ) < τp 3 ∧ τp 3 < (18186 / 1000 : ℝ)) ∧
    ((26827 / 1000 : ℝ) < τm 4 ∧ τm 4 < (26832 / 1000 : ℝ)) ∧
    ((23785 / 1000 : ℝ) < τp 4 ∧ τp 4 < (23788 / 1000 : ℝ)) := by
  intro τm τp
  have hpi_lo : (3141592 / 1000000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hpi_hi : Real.pi < (3141593 / 1000000 : ℝ) := by linarith [Real.pi_lt_d6]
  set rm : ℝ := den_m / (-num_m)
  have hrm_pos : 0 < rm := div_pos (by linarith) (by linarith)
  have hrm_lo : (2968 / 100000 : ℝ) < rm := by
    dsimp [rm]; rw [lt_div_iff₀ (by linarith)]; linarith
  have hrm_hi : rm < (2989 / 100000 : ℝ) := by
    dsimp [rm]; rw [div_lt_iff₀ (by linarith)]; linarith
  have hatan_m_eq : Real.arctan (num_m / den_m) = -(Real.pi / 2) + Real.arctan rm := by
    have hinv : num_m / den_m = -(rm⁻¹) := by
      dsimp [rm]; rw [inv_div, neg_div, neg_neg]
    rw [hinv, Real.arctan_neg, Real.arctan_inv_of_pos hrm_pos]
    ring
  have hatan_rm_lo : (2965 / 100000 : ℝ) < Real.arctan rm := by
    have h1 := (arctan_bounds_of_pos (by norm_num : (0 : ℝ) < 2968 / 100000)).1
    have h2 : Real.arctan (2968 / 100000 : ℝ) < Real.arctan rm := Real.arctan_strictMono hrm_lo
    have h3 : (2965 / 100000 : ℝ) < (2968 / 100000 : ℝ) / (1 + (2968 / 100000 : ℝ) ^ 2) := by
      norm_num
    linarith
  have hatan_rm_hi : Real.arctan rm < (2989 / 100000 : ℝ) :=
    lt_trans (arctan_bounds_of_pos hrm_pos).2 hrm_hi
  have hatan_m_lo : (-154115 / 100000 : ℝ) < Real.arctan (num_m / den_m) := by
    rw [hatan_m_eq]; linarith
  have hatan_m_hi : Real.arctan (num_m / den_m) < (-154090 / 100000 : ℝ) := by
    rw [hatan_m_eq]; linarith
  set rp : ℝ := den_p / num_p
  have hrp_pos : 0 < rp := div_pos (by linarith) (by linarith)
  have hrp_lo : (2347 / 100000 : ℝ) < rp := by
    dsimp [rp]; rw [lt_div_iff₀ (by linarith)]; linarith
  have hrp_hi : rp < (2361 / 100000 : ℝ) := by
    dsimp [rp]; rw [div_lt_iff₀ (by linarith)]; linarith
  have hatan_p_eq : Real.arctan (num_p / den_p) = Real.pi / 2 - Real.arctan rp := by
    have hinv : num_p / den_p = rp⁻¹ := by
      dsimp [rp]; rw [inv_div]
    rw [hinv, Real.arctan_inv_of_pos hrp_pos]
  have hatan_rp_lo : (2345 / 100000 : ℝ) < Real.arctan rp := by
    have h1 := (arctan_bounds_of_pos (by norm_num : (0 : ℝ) < 2347 / 100000)).1
    have h2 : Real.arctan (2347 / 100000 : ℝ) < Real.arctan rp := Real.arctan_strictMono hrp_lo
    have h3 : (2345 / 100000 : ℝ) < (2347 / 100000 : ℝ) / (1 + (2347 / 100000 : ℝ) ^ 2) := by
      norm_num
    linarith
  have hatan_rp_hi : Real.arctan rp < (2361 / 100000 : ℝ) :=
    lt_trans (arctan_bounds_of_pos hrp_pos).2 hrp_hi
  have hatan_p_lo : (154718 / 100000 : ℝ) < Real.arctan (num_p / den_p) := by
    rw [hatan_p_eq]; linarith
  have hatan_p_hi : Real.arctan (num_p / den_p) < (154736 / 100000 : ℝ) := by
    rw [hatan_p_eq]; linarith
  have hωm_pos : 0 < ωm := by linarith
  have hωp_pos : 0 < ωp := by linarith
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩,
    ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · dsimp [τm]; push_cast; rw [mul_zero, add_zero, lt_div_iff₀ hωm_pos]; linarith
  · dsimp [τm]; push_cast; rw [mul_zero, add_zero, div_lt_iff₀ hωm_pos]; linarith
  · dsimp [τp]; push_cast; rw [mul_zero, add_zero, lt_div_iff₀ hωp_pos]; linarith
  · dsimp [τp]; push_cast; rw [mul_zero, add_zero, div_lt_iff₀ hωp_pos]; linarith
  · dsimp [τm]; push_cast; rw [mul_one, lt_div_iff₀ hωm_pos]; linarith
  · dsimp [τm]; push_cast; rw [mul_one, div_lt_iff₀ hωm_pos]; linarith
  · dsimp [τp]; push_cast; rw [mul_one, lt_div_iff₀ hωp_pos]; linarith
  · dsimp [τp]; push_cast; rw [mul_one, div_lt_iff₀ hωp_pos]; linarith
  · dsimp [τm]; push_cast; rw [lt_div_iff₀ hωm_pos]; linarith
  · dsimp [τm]; push_cast; rw [div_lt_iff₀ hωm_pos]; linarith
  · dsimp [τp]; push_cast; rw [lt_div_iff₀ hωp_pos]; linarith
  · dsimp [τp]; push_cast; rw [div_lt_iff₀ hωp_pos]; linarith
  · dsimp [τm]; push_cast; rw [lt_div_iff₀ hωm_pos]; linarith
  · dsimp [τm]; push_cast; rw [div_lt_iff₀ hωm_pos]; linarith
  · dsimp [τp]; push_cast; rw [lt_div_iff₀ hωp_pos]; linarith
  · dsimp [τp]; push_cast; rw [div_lt_iff₀ hωp_pos]; linarith
  · dsimp [τm]; push_cast; rw [lt_div_iff₀ hωm_pos]; linarith
  · dsimp [τm]; push_cast; rw [div_lt_iff₀ hωm_pos]; linarith
  · dsimp [τp]; push_cast; rw [lt_div_iff₀ hωp_pos]; linarith
  · dsimp [τp]; push_cast; rw [div_lt_iff₀ hωp_pos]; linarith

/-- Rigorous numerical enclosures for all ten critical time delays $\tau_k^-$ and $\tau_k^+$
($k = 0, 1, 2, 3, 4$) at $E_1$ (Example 3, Table 2):
$\tau_0^- \in (-1.753, -1.752)$, $\tau_0^+ \in (1.379, 1.380)$,
$\tau_1^- \in (5.392, 5.394)$, $\tau_1^+ \in (6.980, 6.982)$,
$\tau_2^- \in (12.537, 12.540)$, $\tau_2^+ \in (12.582, 12.584)$,
$\tau_3^- \in (19.682, 19.686)$, $\tau_3^+ \in (18.183, 18.186)$,
$\tau_4^- \in (26.827, 26.832)$, $\tau_4^+ \in (23.785, 23.788)$. -/
theorem benchmarkE1_critDelay_bounds {x y : ℝ}
    (hx1 : (6061458 / 1000000 : ℝ) ≤ x) (hx2 : x ≤ (6061459 / 1000000 : ℝ))
    (hy1 : (3254240 / 1000000 : ℝ) ≤ y) (hy2 : y ≤ (3254250 / 1000000 : ℝ)) :
    ((-1753 / 1000 : ℝ) < benchmarkSystem.critDelayMinus x y 0 ∧
      benchmarkSystem.critDelayMinus x y 0 < (-1752 / 1000 : ℝ)) ∧
    ((1379 / 1000 : ℝ) < benchmarkSystem.critDelayPlus x y 0 ∧
      benchmarkSystem.critDelayPlus x y 0 < (1380 / 1000 : ℝ)) ∧
    ((5392 / 1000 : ℝ) < benchmarkSystem.critDelayMinus x y 1 ∧
      benchmarkSystem.critDelayMinus x y 1 < (5394 / 1000 : ℝ)) ∧
    ((6980 / 1000 : ℝ) < benchmarkSystem.critDelayPlus x y 1 ∧
      benchmarkSystem.critDelayPlus x y 1 < (6982 / 1000 : ℝ)) ∧
    ((12537 / 1000 : ℝ) < benchmarkSystem.critDelayMinus x y 2 ∧
      benchmarkSystem.critDelayMinus x y 2 < (12540 / 1000 : ℝ)) ∧
    ((12582 / 1000 : ℝ) < benchmarkSystem.critDelayPlus x y 2 ∧
      benchmarkSystem.critDelayPlus x y 2 < (12584 / 1000 : ℝ)) ∧
    ((19682 / 1000 : ℝ) < benchmarkSystem.critDelayMinus x y 3 ∧
      benchmarkSystem.critDelayMinus x y 3 < (19686 / 1000 : ℝ)) ∧
    ((18183 / 1000 : ℝ) < benchmarkSystem.critDelayPlus x y 3 ∧
      benchmarkSystem.critDelayPlus x y 3 < (18186 / 1000 : ℝ)) ∧
    ((26827 / 1000 : ℝ) < benchmarkSystem.critDelayMinus x y 4 ∧
      benchmarkSystem.critDelayMinus x y 4 < (26832 / 1000 : ℝ)) ∧
    ((23785 / 1000 : ℝ) < benchmarkSystem.critDelayPlus x y 4 ∧
      benchmarkSystem.critDelayPlus x y 4 < (23788 / 1000 : ℝ)) := by
  obtain ⟨ha1_lo, ha1_hi, ha2_lo, ha2_hi, ha3_lo, ha3_hi, ha4_lo, ha4_hi⟩ :=
    benchmarkE1_coeff_bounds hx1 hx2 hy1 hy2
  obtain ⟨_, hum_lo, hum_hi, hup_lo, hup_hi, hωm_lo, hωm_hi, hωp_lo, hωp_hi⟩ :=
    benchmarkE1_two_posRoots hx1 hx2 hy1 hy2
  set α := benchmarkSystem.freqCoeffAlpha x y
  set β := benchmarkSystem.freqCoeffBeta x y
  set ωm := critFreqMinus α β
  set ωp := critFreqPlus α β
  have hωm_sq : ωm ^ 2 = posRootMinus α β := Real.sq_sqrt (by linarith only [hum_lo])
  have hωp_sq : ωp ^ 2 = posRootPlus α β := Real.sq_sqrt (by linarith only [hup_lo])
  have hlead_lo : (7969 / 10000000 : ℝ) < benchmarkSystem.coeffA4 x y -
      benchmarkSystem.coeffA1 x y * benchmarkSystem.coeffA3 x y := by
    nlinarith only [ha1_hi, ha3_lo, ha4_lo]
  have hlead_hi : benchmarkSystem.coeffA4 x y -
      benchmarkSystem.coeffA1 x y * benchmarkSystem.coeffA3 x y < (8008 / 10000000 : ℝ) := by
    nlinarith only [ha1_lo, ha1_hi, ha3_lo, ha3_hi, ha4_hi]
  have hconst_lo : (7347 / 10000000 : ℝ) <
      -(benchmarkSystem.coeffA2 x y * benchmarkSystem.coeffA4 x y) := by
    nlinarith only [ha2_lo, ha4_hi]
  have hconst_hi : -(benchmarkSystem.coeffA2 x y * benchmarkSystem.coeffA4 x y) <
      (7358 / 10000000 : ℝ) := by
    nlinarith only [ha2_lo, ha2_hi, ha4_lo, ha4_hi]
  have ha1a4_lo : (474 / 100000000 : ℝ) <
      benchmarkSystem.coeffA1 x y * benchmarkSystem.coeffA4 x y := by
    nlinarith only [ha1_hi, ha4_hi]
  have ha1a4_hi : benchmarkSystem.coeffA1 x y * benchmarkSystem.coeffA4 x y <
      (476 / 100000000 : ℝ) := by
    nlinarith only [ha1_lo, ha1_hi, ha4_lo, ha4_hi]
  have ha2a3_lo : (239131 / 1000000 : ℝ) <
      benchmarkSystem.coeffA2 x y * benchmarkSystem.coeffA3 x y := by
    nlinarith only [ha2_lo, ha3_lo]
  have ha2a3_hi : benchmarkSystem.coeffA2 x y * benchmarkSystem.coeffA3 x y <
      (239134 / 1000000 : ℝ) := by
    nlinarith only [ha2_lo, ha2_hi, ha3_lo, ha3_hi]
  have hinm_lo : (-5170 / 100000 : ℝ) < benchmarkSystem.coeffA3 x y * ωm ^ 2 +
      benchmarkSystem.coeffA1 x y * benchmarkSystem.coeffA4 x y -
      benchmarkSystem.coeffA2 x y * benchmarkSystem.coeffA3 x y := by
    rw [hωm_sq]; nlinarith only [ha3_lo, hum_lo, ha1a4_lo, ha2a3_hi]
  have hinm_hi : benchmarkSystem.coeffA3 x y * ωm ^ 2 +
      benchmarkSystem.coeffA1 x y * benchmarkSystem.coeffA4 x y -
      benchmarkSystem.coeffA2 x y * benchmarkSystem.coeffA3 x y < (-5162 / 100000 : ℝ) := by
    rw [hωm_sq]; nlinarith only [ha3_lo, ha3_hi, hum_lo, hum_hi, ha1a4_hi, ha2a3_lo]
  have hinp_lo : (6588 / 100000 : ℝ) < benchmarkSystem.coeffA3 x y * ωp ^ 2 +
      benchmarkSystem.coeffA1 x y * benchmarkSystem.coeffA4 x y -
      benchmarkSystem.coeffA2 x y * benchmarkSystem.coeffA3 x y := by
    rw [hωp_sq]; nlinarith only [ha3_lo, hup_lo, ha1a4_lo, ha2a3_hi]
  have hinp_hi : benchmarkSystem.coeffA3 x y * ωp ^ 2 +
      benchmarkSystem.coeffA1 x y * benchmarkSystem.coeffA4 x y -
      benchmarkSystem.coeffA2 x y * benchmarkSystem.coeffA3 x y < (6595 / 100000 : ℝ) := by
    rw [hωp_sq]; nlinarith only [ha3_lo, ha3_hi, hup_lo, hup_hi, ha1a4_hi, ha2a3_lo]
  have hωm_pos : 0 < ωm := by linarith only [hωm_lo]
  have hωp_pos : 0 < ωp := by linarith only [hωp_lo]
  have hnum_m_lo : (-4547 / 100000 : ℝ) < benchmarkSystem.trigNumerator x y ωm := by
    rw [HarvestedPredatorPrey.trigNumerator_def]
    have hmul := mul_lt_mul_of_pos_left hinm_lo hωm_pos
    linarith only [hmul, hωm_hi]
  have hnum_m_hi : benchmarkSystem.trigNumerator x y ωm < (-4538 / 100000 : ℝ) := by
    rw [HarvestedPredatorPrey.trigNumerator_def]
    have hmul := mul_lt_mul_of_pos_left hinm_hi hωm_pos
    linarith only [hmul, hωm_lo]
  have hden_m_lo : (1350 / 1000000 : ℝ) < benchmarkSystem.trigDenominator x y ωm := by
    rw [HarvestedPredatorPrey.trigDenominator_def, hωm_sq]
    nlinarith only [hlead_lo, hum_lo, hconst_lo]
  have hden_m_hi : benchmarkSystem.trigDenominator x y ωm < (1356 / 1000000 : ℝ) := by
    rw [HarvestedPredatorPrey.trigDenominator_def, hωm_sq]
    nlinarith only [hlead_lo, hlead_hi, hum_lo, hum_hi, hconst_hi]
  have hnum_p_lo : (7389 / 100000 : ℝ) < benchmarkSystem.trigNumerator x y ωp := by
    rw [HarvestedPredatorPrey.trigNumerator_def]
    have hmul := mul_lt_mul_of_pos_left hinp_lo hωp_pos
    linarith only [hmul, hωp_lo]
  have hnum_p_hi : benchmarkSystem.trigNumerator x y ωp < (7398 / 100000 : ℝ) := by
    rw [HarvestedPredatorPrey.trigNumerator_def]
    have hmul := mul_lt_mul_of_pos_left hinp_hi hωp_pos
    linarith only [hmul, hωp_hi]
  have hden_p_lo : (1737 / 1000000 : ℝ) < benchmarkSystem.trigDenominator x y ωp := by
    rw [HarvestedPredatorPrey.trigDenominator_def, hωp_sq]
    nlinarith only [hlead_lo, hup_lo, hconst_lo]
  have hden_p_hi : benchmarkSystem.trigDenominator x y ωp < (1744 / 1000000 : ℝ) := by
    rw [HarvestedPredatorPrey.trigDenominator_def, hωp_sq]
    nlinarith only [hlead_lo, hlead_hi, hup_lo, hup_hi, hconst_hi]
  simp only [HarvestedPredatorPrey.critDelayMinus_def, HarvestedPredatorPrey.critDelayPlus_def,
    HarvestedPredatorPrey.critDelay_def]
  exact critDelay_bounds_of_trig hωm_lo hωm_hi hωp_lo hωp_hi
    hnum_m_lo hnum_m_hi hden_m_lo hden_m_hi hnum_p_lo hnum_p_hi hden_p_lo hden_p_hi

/-- Complete strict total ordering of the critical time delays for $k = 0, 1, 2, 3, 4$ at $E_1$,
including the closely spaced stability-switch pair $\tau_2^- < \tau_2^+$:
$\tau_0^- < 0 < \tau_0^+ < \tau_1^- < \tau_1^+ < \tau_2^- < \tau_2^+ < \tau_3^+ < \tau_3^- <
\tau_4^+ < \tau_4^-$ (Table 2, Example 3). -/
theorem benchmarkE1_critDelay_ordering {x y : ℝ}
    (hx1 : (6061458 / 1000000 : ℝ) ≤ x) (hx2 : x ≤ (6061459 / 1000000 : ℝ))
    (hy1 : (3254240 / 1000000 : ℝ) ≤ y) (hy2 : y ≤ (3254250 / 1000000 : ℝ)) :
    benchmarkSystem.critDelayMinus x y 0 < 0 ∧
      0 < benchmarkSystem.critDelayPlus x y 0 ∧
      benchmarkSystem.critDelayPlus x y 0 < benchmarkSystem.critDelayMinus x y 1 ∧
      benchmarkSystem.critDelayMinus x y 1 < benchmarkSystem.critDelayPlus x y 1 ∧
      benchmarkSystem.critDelayPlus x y 1 < benchmarkSystem.critDelayMinus x y 2 ∧
      benchmarkSystem.critDelayMinus x y 2 < benchmarkSystem.critDelayPlus x y 2 ∧
      benchmarkSystem.critDelayPlus x y 2 < benchmarkSystem.critDelayPlus x y 3 ∧
      benchmarkSystem.critDelayPlus x y 3 < benchmarkSystem.critDelayMinus x y 3 ∧
      benchmarkSystem.critDelayMinus x y 3 < benchmarkSystem.critDelayPlus x y 4 ∧
      benchmarkSystem.critDelayPlus x y 4 < benchmarkSystem.critDelayMinus x y 4 := by
  obtain ⟨⟨_, h0m_hi⟩, ⟨h0p_lo, h0p_hi⟩, ⟨h1m_lo, h1m_hi⟩, ⟨h1p_lo, h1p_hi⟩,
    ⟨h2m_lo, h2m_hi⟩, ⟨h2p_lo, h2p_hi⟩, ⟨h3m_lo, h3m_hi⟩, ⟨h3p_lo, h3p_hi⟩,
    ⟨h4m_lo, _⟩, ⟨h4p_lo, h4p_hi⟩⟩ := benchmarkE1_critDelay_bounds hx1 hx2 hy1 hy2
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- Joint non-vacuity witness on the coexistence equilibrium $E_1$ of `benchmarkSystem`:
all positivity, zero-delay spectral stability, two-root frequency, positive trigonometric
denominator, critical-delay root, and transversality hypotheses hold simultaneously. -/
theorem benchmarkE1_joint_hypotheses :
    ∃ x y : ℝ,
      benchmarkSystem.IsPositiveEquilibrium x y ∧
      0 < benchmarkSystem.coeffA1 x y + benchmarkSystem.coeffA3 x y ∧
      0 < benchmarkSystem.coeffA2 x y + benchmarkSystem.coeffA4 x y ∧
      benchmarkSystem.freqCoeffAlpha x y < 0 ∧
      0 < benchmarkSystem.freqCoeffBeta x y ∧
      freqQuad (benchmarkSystem.freqCoeffAlpha x y) (benchmarkSystem.freqCoeffBeta x y)
        (freqVertex (benchmarkSystem.freqCoeffAlpha x y)) < 0 ∧
      0 < benchmarkSystem.trigDenominator x y
        (critFreqMinus (benchmarkSystem.freqCoeffAlpha x y)
          (benchmarkSystem.freqCoeffBeta x y)) ∧
      0 < benchmarkSystem.trigDenominator x y
        (critFreqPlus (benchmarkSystem.freqCoeffAlpha x y)
          (benchmarkSystem.freqCoeffBeta x y)) ∧
      (∀ k : ℤ,
        benchmarkSystem.charPoly x y (benchmarkSystem.critDelayMinus x y k)
          (Complex.I * (critFreqMinus (benchmarkSystem.freqCoeffAlpha x y)
            (benchmarkSystem.freqCoeffBeta x y) : ℂ)) = 0 ∧
        benchmarkSystem.charPoly x y (benchmarkSystem.critDelayPlus x y k)
          (Complex.I * (critFreqPlus (benchmarkSystem.freqCoeffAlpha x y)
            (benchmarkSystem.freqCoeffBeta x y) : ℂ)) = 0) := by
  obtain ⟨x, y, hpos, hx1, hx2, hy1, hy2⟩ := exists_benchmarkE1
  obtain ⟨h13, h24⟩ := benchmarkE1_zero_delay_stable hx1 hx2 hy1 hy2
  obtain ⟨_, hα_hi, hβ_lo, _, _, _, _, hv_hi⟩ := benchmarkE1_freqCoeff_bounds hx1 hx2 hy1 hy2
  obtain ⟨hden_m, hden_p⟩ := benchmarkE1_trigDenominator_pos hx1 hx2 hy1 hy2
  have hα : benchmarkSystem.freqCoeffAlpha x y < 0 := by linarith
  have hβ : 0 < benchmarkSystem.freqCoeffBeta x y := by linarith
  have hv0 : freqQuad (benchmarkSystem.freqCoeffAlpha x y) (benchmarkSystem.freqCoeffBeta x y)
      (freqVertex (benchmarkSystem.freqCoeffAlpha x y)) < 0 := by linarith
  refine ⟨x, y, hpos, h13, h24, hα, hβ, hv0, hden_m, hden_p, fun k ↦ ?_⟩
  exact ⟨benchmarkSystem.charPoly_critDelayMinus_eq_zero hα hβ hv0 hden_m k,
    benchmarkSystem.charPoly_critDelayPlus_eq_zero hα hβ hv0 hden_p k⟩

end Papers.arxiv_2009_12666
