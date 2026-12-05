/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajan Puri, "Non-uniqueness for the ab
   family of equations in periodic case", arXiv:2003.09250v1, https://arxiv.org/abs/2003.09250v1.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2003_09250.Defs
public import Papers.arxiv_2003_09250.PeakonSystem
public import Papers.arxiv_2003_09250.SobolevLimit

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Order.IntermediateValue

/-!
# Source Discrepancies, Counterexamples, and Sharp Repairs for `arXiv:2003.09250v1`

Formalizes genuine-carrier counterexamples and sharp mathematical repairs for the five compiled
discrepancies in Rajan Puri, *Non-uniqueness for the ab-family of equations in Periodic case*
(`arXiv:2003.09250v1`, `periodic_case.tex`), proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2003_09250.erratum_periodic_peakon_not_integrable_on_real`,
  `Papers.arxiv_2003_09250.erratum_periodic_peakon_not_memLp_on_real`,
  `Papers.arxiv_2003_09250.erratum_periodic_peakon_mem_circleSobolev_iff`: non-integrability and
  non-$L^p(\mathbb{R})$ membership of periodic peakons on $\mathbb{R}$ versus the sharp
  $H^s(\mathbb{T})$ threshold $s < 3 / 2$ on `AddCircle (2 * π)`.
* `Papers.arxiv_2003_09250.erratum_onePeakonWave_denom_neg`,
  `Papers.arxiv_2003_09250.erratum_onePeakonWave_no_positive_speed_at_two`,
  `Papers.arxiv_2003_09250.erratum_onePeakonWave_pos_denom_iff`: negativity of
  $1 + (1 - a)\sinh^2\pi$ at $a = 2$, impossibility of positive-speed periodic one-peakons there,
  and exact domain $a < 1 + \sinh^{-2}\pi$ for the normalized formula versus unrestricted
  `travelingPeakon`.
* `Papers.arxiv_2003_09250.erratum_lemma2_1_zero_momentum_counterexample`,
  `Papers.arxiv_2003_09250.erratum_lemma2_1_coincident_positions_counterexample`,
  `Papers.arxiv_2003_09250.erratum_lemma2_1_canceling_coincident_weakSolution_not_ode`:
  degenerate-momentum ($p_1 \equiv 0$) and coincident-position ($q_1 \equiv q_2$) counterexamples
  to the unguarded "only if" direction of the two-peakon ODE characterization, including an
  unconditional `IsABWeakSolution` refutation for every $a \neq 0$ and $b \in \mathbb{R}$.
* `Papers.arxiv_2003_09250.erratum_kernelFactor_zero_ne_two_mul`,
  `Papers.arxiv_2003_09250.erratum_literal_mu_formula_inconsistent`,
  `Papers.arxiv_2003_09250.erratum_kernelFactor_forall_ne_zero_nonneg_iff`: refutation of the
  omitted $\sinh^2\pi$ factor in $L_a(0)$ and $L_a(\mu) = c a$, together with the restored
  $c a \sinh^2\pi$ target and the exact parameter range $a \in (0, 1)$ where $L_a(\mu) \neq 0$ for
  all $\mu \ge 0$.
* `Papers.arxiv_2003_09250.erratum_eq18_literal_constant_vs_peakon`,
  `Papers.arxiv_2003_09250.erratum_eq18_fourierCoeff_literal_vs_peakon`: distinction between the
  literal constant expression $p^*\cosh([q^*]_p - \pi)$ and the intended single-peakon collision
  profile $p^*\cosh([x - q^*]_p - \pi)$ in both physical and Fourier space.

## Source correspondence

* `periodic_case.tex` (`arXiv:2003.09250v1`):
  1. Eq. (2) (line 114): writes $u_0 \in H^s(\mathbb{R})$ instead of $H^s(\mathbb{T})$.
  2. One-peakon formula (line 130): omits $1 + (1 - a)\sinh^2\pi > 0$ ($a < 1 + \sinh^{-2}\pi$).
  3. Lemma 2.1 (lines 148–162): omits $p_1(t) \neq 0$, $p_2(t) \neq 0$, and
     $q_2(t) - q_1(t) \notin 2\pi\mathbb{Z}$ in the "only if" direction.
  4. Initial separation and $L_a$ bounds (lines 202–208, 356–361, 397–405): omits $\sinh^2\pi$ in
     $L_a(\mu) = c a$ and $L_a(0) = 2 a$, and asserts $L_a(\mu) \neq 0$ on $\mu \ge 0$ for all
     $a \neq 0$ rather than $a \in (0, 1)$ (or $[0, \mu(a)]$).
  5. Collision function Eq. (17) (line 430): writes $p^*\cosh([q^*]_p - \pi)$ instead of
     $p^*\cosh([x - q^*]_p - \pi)$ (cf. line 443).
* See `## Formalization Notes` in `README.md` for full exposition.
-/

public noncomputable section

namespace Papers.arxiv_2003_09250

open MeasureTheory Set
open scoped ENNReal Real

local instance instFactTwoPiPosErrata : Fact (0 < 2 * Real.pi) := ⟨two_pi_pos⟩

/-! ### Elementary bounds on `sinh π` and `cosh π` -/

private lemma two_lt_sinh_pi : 2 < Real.sinh Real.pi := by
  have hexp1 : 2 < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hexp3 : 8 < Real.exp 3 := by
    have hpow : (2 : ℝ) ^ 3 < Real.exp 1 ^ 3 := pow_lt_pow_left₀ hexp1 (by positivity) (by omega)
    have hmul : Real.exp 1 ^ 3 = Real.exp 3 := by
      rw [← Real.exp_nat_mul]
      norm_num
    linarith
  have hexp_pi : 8 < Real.exp Real.pi :=
    hexp3.trans (Real.exp_lt_exp.mpr Real.pi_gt_three)
  have hexp_neg_pi : Real.exp (-Real.pi) < 1 :=
    Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr Real.pi_pos)
  rw [Real.sinh_eq]
  linarith

private lemma four_lt_sinh_pi_sq : 4 < Real.sinh Real.pi ^ 2 := by
  have h := pow_lt_pow_left₀ two_lt_sinh_pi (by positivity) two_ne_zero
  norm_num at h
  exact h

private lemma one_lt_sinh_pi_sq : 1 < Real.sinh Real.pi ^ 2 := by
  linarith [four_lt_sinh_pi_sq]

private lemma sinh_pi_pos : 0 < Real.sinh Real.pi := by
  linarith [two_lt_sinh_pi]

/-! ### 1. Spatial domain `H^s(ℝ)` vs `H^s(𝕋)` -/

/-- The periodic peakon kernel `x ↦ cosh([x]_p - π)` is not Lebesgue integrable on `ℝ`, since it
is bounded below globally by `1`. -/
theorem erratum_periodic_peakon_not_integrable_on_real :
    ¬ Integrable (fun x : ℝ ↦ peakonKernel x) volume := by
  intro hint
  have hconst : Integrable (fun _ : ℝ ↦ (1 : ℝ)) volume :=
    hint.mono' aestronglyMeasurable_const (.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg zero_le_one]
      exact one_le_peakonKernel x)
  rcases integrable_const_iff.mp hconst with hzero | hfin
  · exact one_ne_zero hzero
  · have hlt : volume (Set.univ : Set ℝ) < ⊤ := @measure_lt_top ℝ _ volume hfin Set.univ
    rw [Real.volume_univ] at hlt
    exact lt_irrefl _ hlt

/-- No nonzero periodic peakon profile `x ↦ c * cosh([x - q]_p - π)` belongs to `L^p(ℝ)` for any
finite nonzero exponent `p` (in particular `p = 2`, ruling out membership in `H^s(ℝ)` for
`0 ≤ s < 3 / 2`). -/
theorem erratum_periodic_peakon_not_memLp_on_real {c : ℝ} (hc : c ≠ 0) (q : ℝ) {p : ℝ≥0∞}
    (hp0 : p ≠ 0) (hptop : p ≠ ⊤) :
    ¬ MemLp (fun x : ℝ ↦ c * peakonKernel (x - q)) p volume := by
  intro hmem
  have hconst : MemLp (fun _ : ℝ ↦ |c|) p volume :=
    hmem.norm.mono' aestronglyMeasurable_const (.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (abs_nonneg c), Real.norm_eq_abs, abs_mul,
        abs_of_pos (peakonKernel_pos (x - q))]
      exact le_mul_of_one_le_right (abs_nonneg c) (one_le_peakonKernel (x - q)))
  rcases (memLp_const_iff hp0 hptop).mp hconst with habs | hfin
  · exact abs_ne_zero.mpr hc habs
  · rw [Real.volume_univ] at hfin
    exact lt_irrefl _ hfin

/-- Sharp periodic repair on `AddCircle (2 * π)`: for any nonzero amplitude `c ≠ 0` and peak
center `q : ℝ`, the periodic peakon Fourier coefficient sequence `peakonFourierCoeff c q` defines
an element of `TauCeti.CircleSobolev s ℂ` if and only if `s < 3 / 2`. -/
theorem erratum_periodic_peakon_mem_circleSobolev_iff {s c : ℝ} (hc : c ≠ 0) (q : ℝ) :
    (∃ U : TauCeti.CircleSobolev s ℂ, U.coeff = peakonFourierCoeff c q) ↔ s < 3 / 2 :=
  exists_circleSobolev_peakonFourierCoeff_iff hc q

/-! ### 2. One-peakon normalization factor `(1 + (1 - a) sinh² π)^(-1/2)` -/

/-- At `a = 2` (which satisfies `a ≠ 0`), the quantity `1 + (1 - a) * sinh² π` appearing inside
the square-root normalization of the periodic one-peakon formula is strictly negative. -/
theorem erratum_onePeakonWave_denom_neg :
    1 + (1 - (2 : ℝ)) * Real.sinh Real.pi ^ 2 < 0 := by
  linarith [one_lt_sinh_pi_sq]

/-- At `a = 2`, no real periodic peakon amplitude `p_star` can produce a positive traveling wave
speed `c > 0` via `c = p_star² * (1 + (1 - a) * sinh² π)`. -/
theorem erratum_onePeakonWave_no_positive_speed_at_two {c : ℝ} (hc : 0 < c) :
    ¬ ∃ p_star : ℝ, p_star ^ 2 * (1 + (1 - (2 : ℝ)) * Real.sinh Real.pi ^ 2) = c := by
  rintro ⟨p_star, hp⟩
  have hle : p_star ^ 2 * (1 + (1 - (2 : ℝ)) * Real.sinh Real.pi ^ 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sq_nonneg p_star) erratum_onePeakonWave_denom_neg.le
  linarith

/-- Exact sign condition under which the periodic one-peakon normalization denominator
`1 + (1 - a) * sinh² π` is strictly positive: `a < 1 + (sinh² π)⁻¹`. -/
theorem erratum_onePeakonWave_pos_denom_iff (a : ℝ) :
    0 < 1 + (1 - a) * Real.sinh Real.pi ^ 2 ↔ a < 1 + (Real.sinh Real.pi ^ 2)⁻¹ := by
  have hpos : 0 < Real.sinh Real.pi ^ 2 := sq_pos_of_pos sinh_pi_pos
  constructor
  · intro h
    have hlt : (a - 1) * Real.sinh Real.pi ^ 2 < 1 := by linarith
    have hdiv : a - 1 < 1 / Real.sinh Real.pi ^ 2 := (lt_div_iff₀ hpos).mpr hlt
    linarith [one_div (Real.sinh Real.pi ^ 2)]
  · intro h
    have hdiv : a - 1 < 1 / Real.sinh Real.pi ^ 2 := by
      linarith [one_div (Real.sinh Real.pi ^ 2)]
    have hlt : (a - 1) * Real.sinh Real.pi ^ 2 < 1 := (lt_div_iff₀ hpos).mp hdiv
    linarith

/-! ### 3. Degenerate and colliding counterexamples to the converse of the two-peakon ODE lemma -/

/-- Zero-momentum counterexample to the unguarded "only if" direction of the periodic two-peakon
ODE characterization: for `a = 1 ≠ 0` and `b = 0`, setting `p₁(t) = 0`, `p₂(t) = 1`, `q₁(t) = 0`,
and `q₂(t) = t` makes `circleTwoPeakonProfile q₁ q₂ p₁ p₂` equal to `travelingPeakon 1 1 0`, yet
`HasDerivAt q₁ 0 0` holds whereas `twoPeakonQ1RHS 1 (q₁ 0) (q₂ 0) (p₁ 0) (p₂ 0)` equals
`1 + (1 - 3) * (-sinh π)² ≠ 0`, so `IsTwoPeakonODESol` fails on `ℝ`. -/
theorem erratum_lemma2_1_zero_momentum_counterexample :
    let q₁ : ℝ → ℝ := fun _ ↦ 0
    let q₂ : ℝ → ℝ := fun t ↦ t
    let p₁ : ℝ → ℝ := fun _ ↦ 0
    let p₂ : ℝ → ℝ := fun _ ↦ 1
    circleTwoPeakonProfile q₁ q₂ p₁ p₂ = travelingPeakon 1 1 0 ∧
      HasDerivAt q₁ 0 0 ∧
      twoPeakonQ1RHS 1 (q₁ 0) (q₂ 0) (p₁ 0) (p₂ 0) =
        1 + (1 - 3) * (-Real.sinh Real.pi) ^ 2 ∧
      twoPeakonQ1RHS 1 (q₁ 0) (q₂ 0) (p₁ 0) (p₂ 0) ≠ 0 ∧
      ¬ IsTwoPeakonODESol 1 0 Set.univ q₁ q₂ p₁ p₂ := by
  dsimp only
  have hprof : circleTwoPeakonProfile (fun _ ↦ 0) (fun t ↦ t) (fun _ ↦ 0) (fun _ ↦ 1) =
      travelingPeakon 1 1 0 := by
    ext t x
    rw [circleTwoPeakonProfile_def, travelingPeakon_def, circlePeakonProfile_zero_left, zero_add]
    exact congrArg (fun q ↦ circlePeakonProfile 1 q x) (by ring)
  have hrhs : twoPeakonQ1RHS 1 0 0 0 1 = 1 + (1 - 3) * (-Real.sinh Real.pi) ^ 2 := by
    rw [twoPeakonQ1RHS_def, sub_zero, peakonDerivKernel_zero]
    ring
  have hrhs_ne : twoPeakonQ1RHS 1 0 0 0 1 ≠ 0 := by
    rw [hrhs]
    nlinarith [one_lt_sinh_pi_sq]
  refine ⟨hprof, hasDerivAt_const (0 : ℝ) (0 : ℝ), hrhs, hrhs_ne, fun hode ↦ ?_⟩
  rw [isTwoPeakonODESol_iff] at hode
  exact hrhs_ne ((hode 0 (mem_univ 0)).1.unique (hasDerivAt_const (0 : ℝ) (0 : ℝ)))

/-- Coincident-position counterexample to the unguarded "only if" direction of the periodic
two-peakon ODE characterization: when `q₁ = q₂ = fun _ ↦ 0` and `p₁ = p₂ = fun _ ↦ 1` (`b = 0`),
at `a₀ = 1 + (sinh² π)⁻¹ ≠ 0` the profile equals `travelingPeakon a₀ 2 0`, yet `HasDerivAt p₁ 0 0`
holds whereas `twoPeakonP1RHS 0 0 0 1 1 = 2 * 1 * 1 * (-sinh π) * (cosh π + cosh π) ≠ 0`,
refuting `IsTwoPeakonODESol` for all `a`. -/
theorem erratum_lemma2_1_coincident_positions_counterexample :
    let a₀ : ℝ := 1 + (Real.sinh Real.pi ^ 2)⁻¹
    let q : ℝ → ℝ := fun _ ↦ 0
    let p : ℝ → ℝ := fun _ ↦ 1
    a₀ ≠ 0 ∧
      circleTwoPeakonProfile q q p p = travelingPeakon a₀ 2 0 ∧
      HasDerivAt p 0 0 ∧
      twoPeakonP1RHS 0 0 0 1 1 =
        2 * 1 * 1 * (-Real.sinh Real.pi) * (Real.cosh Real.pi + Real.cosh Real.pi) ∧
      twoPeakonP1RHS 0 0 0 1 1 ≠ 0 ∧
      ∀ a : ℝ, ¬ IsTwoPeakonODESol a 0 Set.univ q q p p := by
  dsimp only
  have hsinh_sq_pos : 0 < Real.sinh Real.pi ^ 2 := sq_pos_of_pos sinh_pi_pos
  have ha₀_pos : 0 < 1 + (Real.sinh Real.pi ^ 2)⁻¹ := by positivity
  have hprof : circleTwoPeakonProfile (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 1) =
      travelingPeakon (1 + (Real.sinh Real.pi ^ 2)⁻¹) 2 0 := by
    ext t x
    have hspeed : 1 + (1 - (1 + (Real.sinh Real.pi ^ 2)⁻¹)) * Real.sinh Real.pi ^ 2 = 0 := by
      field_simp [hsinh_sq_pos.ne']
      ring
    rw [circleTwoPeakonProfile_def, travelingPeakon_def, hspeed, mul_zero, zero_mul, add_zero,
      circlePeakonProfile_def, circlePeakonProfile_def]
    ring
  have hrhs : twoPeakonP1RHS 0 0 0 1 1 =
      2 * 1 * 1 * (-Real.sinh Real.pi) * (Real.cosh Real.pi + Real.cosh Real.pi) := by
    rw [twoPeakonP1RHS_def, sub_zero, sub_zero, peakonDerivKernel_zero, peakonKernel_zero]
    ring
  have hrhs_ne : twoPeakonP1RHS 0 0 0 1 1 ≠ 0 := by
    rw [hrhs]
    have hc : 0 < Real.cosh Real.pi := Real.cosh_pos Real.pi
    nlinarith [sinh_pi_pos]
  refine ⟨ha₀_pos.ne', hprof, hasDerivAt_const (0 : ℝ) (1 : ℝ), hrhs, hrhs_ne, fun a hode ↦ ?_⟩
  rw [isTwoPeakonODESol_iff] at hode
  exact hrhs_ne ((hode 0 (mem_univ 0)).2.2.1.unique (hasDerivAt_const (0 : ℝ) (1 : ℝ)))

/-- Unconditional weak-solution counterexample with nonzero momenta and coincident positions for
every `a ≠ 0` and `b ∈ ℝ`: taking `q₁ = q₂ = fun _ ↦ 0`, `p₁ = fun _ ↦ 1`, and `p₂ = fun _ ↦ -1`
produces the zero profile (hence a genuine `IsABWeakSolution` on `ℝ` for all `a, b`), yet
`twoPeakonQ1RHS a 0 0 1 (-1) = -4 * a * sinh² π ≠ 0`, so `IsTwoPeakonODESol` fails on `ℝ`. -/
theorem erratum_lemma2_1_canceling_coincident_weakSolution_not_ode {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    let q : ℝ → ℝ := fun _ ↦ 0
    let p₁ : ℝ → ℝ := fun _ ↦ 1
    let p₂ : ℝ → ℝ := fun _ ↦ -1
    (∀ t, p₁ t ≠ 0 ∧ p₂ t ≠ 0) ∧
      IsABWeakSolution a b Set.univ (circleTwoPeakonProfile q q p₁ p₂) ∧
      twoPeakonQ1RHS a 0 0 1 (-1) = -4 * a * Real.sinh Real.pi ^ 2 ∧
      twoPeakonQ1RHS a 0 0 1 (-1) ≠ 0 ∧
      ¬ IsTwoPeakonODESol a b Set.univ q q p₁ p₂ := by
  dsimp only
  have hzero_prof :
      circleTwoPeakonProfile (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ -1) =
        fun _ _ ↦ 0 := by
    ext t x
    rw [circleTwoPeakonProfile_def, circlePeakonProfile_def, circlePeakonProfile_def]
    ring
  have hrhs : twoPeakonQ1RHS a 0 0 1 (-1) = -4 * a * Real.sinh Real.pi ^ 2 := by
    have hcosh : Real.cosh Real.pi ^ 2 = 1 + Real.sinh Real.pi ^ 2 := by
      linarith [Real.cosh_sq_sub_sinh_sq Real.pi]
    rw [twoPeakonQ1RHS_def, sub_zero, peakonKernel_zero, peakonDerivKernel_zero]
    linear_combination -2 * hcosh
  have hrhs_ne : twoPeakonQ1RHS a 0 0 1 (-1) ≠ 0 := by
    rw [hrhs]
    exact mul_ne_zero (mul_ne_zero (by norm_num) ha) (sq_pos_of_pos sinh_pi_pos).ne'
  refine ⟨fun _ ↦ ⟨one_ne_zero, neg_ne_zero.mpr one_ne_zero⟩, ?_, hrhs, hrhs_ne, fun hode ↦ ?_⟩
  · rw [hzero_prof]
    exact isABWeakSolution_zero a b Set.univ
  · rw [isTwoPeakonODESol_iff] at hode
    exact hrhs_ne ((hode 0 (mem_univ 0)).1.unique (hasDerivAt_const (0 : ℝ) (0 : ℝ)))

/-! ### 4. Omitted `sinh² π` factor in `L_a(0)`, `L_a(μ)`, and nonvanishing domain of `L_a` -/

/-- Whenever `a ≠ 0`, `abKernelFactor a 0 = 2 * a * sinh² π` is strictly different from `2 * a`:
specifically, `2 * a < abKernelFactor a 0` for `a > 0` and `abKernelFactor a 0 < 2 * a` for
`a < 0`. -/
theorem erratum_kernelFactor_zero_ne_two_mul {a : ℝ} (ha : a ≠ 0) :
    abKernelFactor a 0 = 2 * a * Real.sinh Real.pi ^ 2 ∧
      abKernelFactor a 0 ≠ 2 * a ∧
      (0 < a → 2 * a < abKernelFactor a 0) ∧
      (a < 0 → abKernelFactor a 0 < 2 * a) := by
  rw [abKernelFactor_zero]
  refine ⟨rfl, ?_, fun hpos ↦ ?_, fun hneg ↦ ?_⟩
  · intro heq
    have hdiff : 2 * a * (Real.sinh Real.pi ^ 2 - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hdiff with h2a | hsinh
    · exact ha (by linarith)
    · linarith [one_lt_sinh_pi_sq]
  · nlinarith [one_lt_sinh_pi_sq]
  · nlinarith [one_lt_sinh_pi_sq]

/-- At `a = 1 / 2` and any `c ∈ (1, 2)`, there is no `μ ∈ [0, π]` (indeed no real `μ` at all)
such that `abKernelFactor (1 / 2) μ = c * (1 / 2)`, since
`abKernelFactor (1 / 2) μ > 2 > c * (1 / 2)`; whereas restoring the omitted `sinh² π` factor
produces a solution `μ ∈ (0, π)` with `abKernelFactor (1 / 2) μ = c * (1 / 2) * sinh² π`. -/
theorem erratum_literal_mu_formula_inconsistent {c : ℝ} (hc : c ∈ Set.Ioo (1 : ℝ) 2) :
    (¬ ∃ μ ∈ Set.Icc (0 : ℝ) Real.pi, abKernelFactor (1 / 2) μ = c * (1 / 2)) ∧
      (∃ μ ∈ Set.Ioo (0 : ℝ) Real.pi,
        abKernelFactor (1 / 2) μ = c * (1 / 2) * Real.sinh Real.pi ^ 2) := by
  constructor
  · rintro ⟨μ, _, hμ⟩
    rw [abKernelFactor_def] at hμ
    have hsq : 0 ≤ peakonDerivKernel μ ^ 2 := sq_nonneg _
    nlinarith [four_lt_sinh_pi_sq, hc.2]
  · have hcont : ContinuousOn (abKernelFactorSmooth (1 / 2)) (Set.Icc 0 Real.pi) := by
      have hc_all : Continuous (abKernelFactorSmooth (1 / 2)) := by
        rw [funext (abKernelFactorSmooth_def (1 / 2))]
        fun_prop
      exact hc_all.continuousOn
    have h0 : abKernelFactorSmooth (1 / 2) 0 = Real.sinh Real.pi ^ 2 := by
      rw [abKernelFactorSmooth_def, zero_sub, Real.sinh_neg, neg_sq]
      ring
    have hpi : abKernelFactorSmooth (1 / 2) Real.pi = (1 / 2) * Real.sinh Real.pi ^ 2 := by
      rw [abKernelFactorSmooth_def, sub_self, Real.sinh_zero]
      ring
    have hpos : 0 < Real.sinh Real.pi ^ 2 := sq_pos_of_pos sinh_pi_pos
    have hmem : c * (1 / 2) * Real.sinh Real.pi ^ 2 ∈
        Set.Ioo (abKernelFactorSmooth (1 / 2) Real.pi) (abKernelFactorSmooth (1 / 2) 0) := by
      rw [hpi, h0, Set.mem_Ioo]
      exact ⟨by nlinarith [hc.1], by nlinarith [hc.2]⟩
    obtain ⟨μ, hμ_mem, hμ_eq⟩ := intermediate_value_Ioo' Real.pi_pos.le hcont hmem
    refine ⟨μ, hμ_mem, ?_⟩
    rw [abKernelFactor_eq_smooth hμ_mem.1.le (by linarith [hμ_mem.2, Real.pi_pos]), hμ_eq]

/-- Exact parameter characterization for global nonvanishing of `abKernelFactor a μ` on `μ ≥ 0`:
`abKernelFactor a μ ≠ 0` holds for all `μ ≥ 0` if and only if `a ∈ (0, 1)` (refuting the claim
that `a ≠ 0` suffices on all of `μ ≥ 0`, since `abKernelFactor a` vanishes on `[0, π]` whenever
`a ≤ 0` or `1 ≤ a`). -/
theorem erratum_kernelFactor_forall_ne_zero_nonneg_iff {a : ℝ} :
    (∀ μ : ℝ, 0 ≤ μ → abKernelFactor a μ ≠ 0) ↔ a ∈ Set.Ioo (0 : ℝ) 1 := by
  have hpos_sinh : 0 < Real.sinh Real.pi ^ 2 := sq_pos_of_pos sinh_pi_pos
  constructor
  · intro hforall
    rw [Set.mem_Ioo]
    by_contra hnot
    rw [not_and_or, not_lt, not_lt] at hnot
    have hcont : ContinuousOn (abKernelFactorSmooth a) (Set.Icc 0 Real.pi) := by
      have hc_all : Continuous (abKernelFactorSmooth a) := by
        rw [funext (abKernelFactorSmooth_def a)]; fun_prop
      exact hc_all.continuousOn
    have h0 : abKernelFactorSmooth a 0 = 2 * a * Real.sinh Real.pi ^ 2 := by
      rw [abKernelFactorSmooth_def, zero_sub, Real.sinh_neg, neg_sq]; ring
    have hpi : abKernelFactorSmooth a Real.pi = (1 - a) * Real.sinh Real.pi ^ 2 := by
      rw [abKernelFactorSmooth_def, sub_self, Real.sinh_zero]; ring
    rcases hnot with ha_le0 | ha_ge1
    · rcases eq_or_lt_of_le ha_le0 with rfl | ha_neg
      · exact hforall 0 le_rfl (by rw [abKernelFactor_zero]; ring)
      · have hmem : (0 : ℝ) ∈
            Set.Ioo (abKernelFactorSmooth a 0) (abKernelFactorSmooth a Real.pi) := by
          rw [h0, hpi, Set.mem_Ioo]
          exact ⟨by nlinarith, by nlinarith⟩
        obtain ⟨μ, hμ_mem, hμ_eq⟩ := intermediate_value_Ioo Real.pi_pos.le hcont hmem
        have hμ2 : μ < 2 * Real.pi := by linarith [hμ_mem.2, Real.pi_pos]
        exact hforall μ hμ_mem.1.le ((abKernelFactor_eq_smooth hμ_mem.1.le hμ2).trans hμ_eq)
    · rcases eq_or_lt_of_le ha_ge1 with rfl | ha_gt1
      · exact hforall Real.pi Real.pi_pos.le (by rw [abKernelFactor_pi]; ring)
      · have hmem : (0 : ℝ) ∈
            Set.Ioo (abKernelFactorSmooth a Real.pi) (abKernelFactorSmooth a 0) := by
          rw [hpi, h0, Set.mem_Ioo]
          exact ⟨by nlinarith, by nlinarith⟩
        obtain ⟨μ, hμ_mem, hμ_eq⟩ := intermediate_value_Ioo' Real.pi_pos.le hcont hmem
        have hμ2 : μ < 2 * Real.pi := by linarith [hμ_mem.2, Real.pi_pos]
        exact hforall μ hμ_mem.1.le ((abKernelFactor_eq_smooth hμ_mem.1.le hμ2).trans hμ_eq)
  · rintro ⟨ha0, ha1⟩ μ _
    rw [abKernelFactor_def]
    have hderiv_le : peakonDerivKernel μ ^ 2 ≤ Real.sinh Real.pi ^ 2 := by
      have habs := abs_peakonDerivKernel_le_sinh_pi μ
      have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
      rwa [sq_abs] at hsq
    have hderiv_nonneg : 0 ≤ peakonDerivKernel μ ^ 2 := sq_nonneg _
    have hsplit : (1 - a) * Real.sinh Real.pi ^ 2 + (3 * a - 1) * peakonDerivKernel μ ^ 2 =
        (1 - a) * (Real.sinh Real.pi ^ 2 - peakonDerivKernel μ ^ 2) +
          2 * a * peakonDerivKernel μ ^ 2 := by
      ring
    have hpos_val :
        0 < (1 - a) * Real.sinh Real.pi ^ 2 + (3 * a - 1) * peakonDerivKernel μ ^ 2 := by
      rw [hsplit]
      rcases eq_or_lt_of_le hderiv_nonneg with hzero | hpos_d
      · rw [← hzero]; nlinarith
      · have h1 : 0 ≤ (1 - a) * (Real.sinh Real.pi ^ 2 - peakonDerivKernel μ ^ 2) :=
          mul_nonneg (by linarith) (by linarith)
        have h2 : 0 < 2 * a * peakonDerivKernel μ ^ 2 := by positivity
        linarith
    exact hpos_val.ne'

/-! ### 5. Collision profile `p* cosh([q*]_p - π)` vs `p* cosh([x - q*]_p - π)` -/

/-- At `p_star = 1` and `q_star = 0`, the literal spatially constant formula
`x ↦ 1 * cosh([0]_p - π)` takes the value `cosh π` at both `x = 0` and `x = π` in
`AddCircle (2 * π)`, whereas the single-peakon profile `circlePeakonProfile 1 0` equals `cosh π`
at `x = 0` and `1` at `x = π`, with `cosh π ≠ 1`. -/
theorem erratum_eq18_literal_constant_vs_peakon :
    let c_lit : AddCircle (2 * Real.pi) → ℝ := fun _ ↦ 1 * Real.cosh (periodicWrap 0 - Real.pi)
    c_lit (0 : AddCircle (2 * Real.pi)) = Real.cosh Real.pi ∧
      c_lit (Real.pi : AddCircle (2 * Real.pi)) = Real.cosh Real.pi ∧
      circlePeakonProfile 1 0 (0 : AddCircle (2 * Real.pi)) = Real.cosh Real.pi ∧
      circlePeakonProfile 1 0 (Real.pi : AddCircle (2 * Real.pi)) = 1 ∧
      Real.cosh Real.pi ≠ 1 ∧
      c_lit ≠ circlePeakonProfile 1 0 := by
  dsimp only
  have hc0 : (1 : ℝ) * Real.cosh (periodicWrap 0 - Real.pi) = Real.cosh Real.pi := by
    simp
  have hp0 : circlePeakonProfile 1 0 ((0 : ℝ) : AddCircle (2 * Real.pi)) = Real.cosh Real.pi := by
    rw [circlePeakonProfile_coe, sub_zero, one_mul, peakonKernel_zero]
  have hppi : circlePeakonProfile 1 0 (Real.pi : AddCircle (2 * Real.pi)) = 1 := by
    rw [circlePeakonProfile_coe, sub_zero, one_mul, peakonKernel_pi]
  have hc_ne : Real.cosh Real.pi ≠ 1 := by
    have hsq := Real.cosh_sq_sub_sinh_sq Real.pi
    have hc_pos : 0 < Real.cosh Real.pi := Real.cosh_pos Real.pi
    intro heq
    rw [heq] at hsq
    linarith [one_lt_sinh_pi_sq]
  refine ⟨hc0, hc0, by simpa using hp0, hppi, hc_ne, fun hfun ↦ ?_⟩
  have heval := congrFun hfun (Real.pi : AddCircle (2 * Real.pi))
  rw [hc0, hppi] at heval
  exact hc_ne heval

/-- In Fourier space on `AddCircle (2 * π)` (`s < 3 / 2`), for every nonzero amplitude
`p_star ≠ 0` and every nonzero frequency `n ≠ 0`, the literal constant expression
`x ↦ p_star * cosh([q_star]_p - π)` has zero `n`-th Fourier coefficient, whereas the Sobolev
collision profile `circlePeakonSobolev s hs p_star q_star` has nonzero `n`-th Fourier coefficient
`peakonFourierCoeff p_star q_star n`. -/
theorem erratum_eq18_fourierCoeff_literal_vs_peakon {s : ℝ} (hs : s < 3 / 2) {p_star : ℝ}
    (hp : p_star ≠ 0) (q_star : ℝ) {n : ℤ} (hn : n ≠ 0) :
    fourierCoeff
        (fun _ : AddCircle (2 * Real.pi) ↦
          ((p_star * Real.cosh (periodicWrap q_star - Real.pi) : ℝ) : ℂ)) n = 0 ∧
      (circlePeakonSobolev s hs p_star q_star).coeff n = peakonFourierCoeff p_star q_star n ∧
      peakonFourierCoeff p_star q_star n ≠ 0 := by
  refine ⟨?_, coeff_circlePeakonSobolev s hs p_star q_star n, ?_⟩
  · rw [congrFun (fourierCoeff_const
      ((p_star * Real.cosh (periodicWrap q_star - Real.pi) : ℝ) : ℂ)) n,
      Pi.single_eq_of_ne hn]
  · intro hzero
    have hnorm := congrArg norm hzero
    rw [norm_zero, norm_peakonFourierCoeff] at hnorm
    have hpos1 : 0 < |p_star| := abs_pos.mpr hp
    have hpos2 : 0 < Real.sinh Real.pi / Real.pi := div_pos sinh_pi_pos Real.pi_pos
    have hpos3 : 0 < (1 + (n : ℝ) ^ 2)⁻¹ := inv_pos.mpr (by positivity)
    have hprod : 0 < |p_star| * (Real.sinh Real.pi / Real.pi) * (1 + (n : ℝ) ^ 2)⁻¹ := by
      positivity
    linarith

end Papers.arxiv_2003_09250

end
