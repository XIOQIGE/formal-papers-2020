module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joel L. Schiff, "The Arithmetic Fourier
   Transform", arXiv:2012.06963, https://arxiv.org/abs/2012.06963v1. Original paper copyright (c)
   2020 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.BernoulliPolynomial.PeriodicBernoulli
public import Papers.arxiv_2012_06963.Sampling
public import Papers.arxiv_2012_06963.WintnerAFT
public import Mathlib.Algebra.Group.EvenFunction
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.PNat.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.UniformSpace.UniformConvergence

import PaperLib.NumberTheory.MoebiusAsymptotics.DavenportSeries
import Papers.arxiv_2012_06963.MoebiusInversion
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Even Step-Function AFT and Delay-Line Filter Banks

Formalization of Sections 8 and 9 of Joel L. Schiff, "The Arithmetic Fourier Transform"
(`main.tex`, lines 686–918, `arXiv:2012.06963`), using standard
Lean axioms:

1. **Sawtooth, Davenport's formula, and converse to PNT** (lines 692–751): identifies $\{t\}$ with
   `Real.periodicBernoulli 1`, exports eq. (18) from `DavenportSeries`, and proves the converse
   `tendsto_moebius_div_of_davenport` ($\sum \mu(k)/k = 0$).
2. **Even step-functions and Theorem 8** (lines 758–867): proves literal minus-sign `(ii)` forces
   $f \equiv 0$ (`even_step_literal_mid_diff_eq_zero`), develops `basicEvenStep` ($g_b$) and
   `normBasicEvenStep` ($f_b$), proves eq. (20) (`sum_range_normBasicEvenStep_eq`), Davenport's AFT
   on $f_b$ (`theorem8_basicEvenStep`), the `normBasicEvenStep` decomposition of
   `IsEvenPeriodicMidpointStep`, repaired `theorem8_even_step_aft`, and the $\pi/3$ witness
   (`normBasicEvenStep_pi_div_three_witness`).
3. **Tufts–Sadasiv delay-line filter AFT** (lines 875–915): defines `delayLineFilter`, links it to
   `samplingAvg`, proves eq. (21) vanishing (`delayLineFilter_harmonicSignal_eq_zero_of_gt`),
   establishes `section9_tufts_sadasiv_aft_hasSum` and `section9_tufts_sadasiv_aft_finset`, and
   gives an `N = 2` witness (`section9_tufts_sadasiv_two_harmonic_witness`).

## Formalization Notes

- Sec. 8, Thm. 8 `(ii)` (`main.tex` line 770) prints
  $f(\theta) = \frac{1}{2}(f(\theta+) - f(\theta-))$ (sign typo for `+`); under the literal
  minus-sign condition every zero-mean even $2\pi$-periodic step function vanishes
  (`even_step_literal_mid_diff_eq_zero`), making literal Thm. 8 vacuously true, while the
  repaired plus-sign condition yields `theorem8_even_step_aft`.
- Sec. 8 (`main.tex` lines 793, 808) prints $b < \theta \le \pi$ for $b < |\theta| \le \pi$
  (tacit $0 < b < \pi$).
- Sec. 8 (`main.tex` line 749) prints $\sum_{n=1}^{\infty} \mu(k)/k = 0$ ($n$ for $k$), and
  Sec. 9 (`main.tex` line 899, eq. (21)) prints $s_k = 0,\ n = N+1, \dots$ ($n$ for $k$).
-/

public section

namespace Papers.arxiv_2012_06963

open Complex Filter Finset MeasureTheory Metric Real Topology
open scoped ArithmeticFunction.Moebius

/-! ### Section 8.1: First Bernoullian Function, Davenport's Formula, and Converse to PNT -/

/-- Piecewise formula for `Real.periodicBernoulli 1`: `0` on integers, `t - ⌊t⌋ - 1/2` else. -/
theorem periodicBernoulli_one_eq_ite (t : ℝ) :
    Real.periodicBernoulli 1 t = if t = (⌊t⌋ : ℝ) then 0 else t - (⌊t⌋ : ℝ) - 1 / 2 := by
  rw [Real.periodicBernoulli_one]; simp only [Int.fract, sub_eq_zero]

/-- **Davenport's uniform sawtooth formula** (eq. (18)): uniform convergence on `ℝ` to
`-Real.sin (2 * π * θ) / π`. -/
theorem davenport_sawtooth_uniform :
    TendstoUniformly
      (fun N : ℕ ↦ fun θ : ℝ ↦ ∑ k ∈ Finset.Icc 1 N,
        (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) * Real.periodicBernoulli 1 ((k : ℝ) * θ))
      (fun θ : ℝ ↦ -Real.sin (2 * Real.pi * θ) / Real.pi) Filter.atTop :=
  Real.tendstoUniformly_moebius_div_periodicBernoulli_one

/-- Pointwise convergence of Davenport's sawtooth series for every `θ : ℝ`. -/
theorem davenport_sawtooth_tendsto (θ : ℝ) :
    Tendsto
      (fun N : ℕ ↦ ∑ k ∈ Finset.Icc 1 N,
        (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) * Real.periodicBernoulli 1 ((k : ℝ) * θ))
      Filter.atTop (𝓝 (-Real.sin (2 * Real.pi * θ) / Real.pi)) :=
  Real.tendsto_sum_Icc_moebius_div_periodicBernoulli_one θ

/-- **Converse implication from Davenport's formula to `∑ μ(k)/k = 0`**: uniform convergence on
`[0, 2π]` of the Davenport sawtooth partial sums implies `∑_{k=1}^N μ(k)/k → 0`. -/
theorem tendsto_moebius_div_of_davenport
    (hconv : TendstoUniformlyOn
      (fun N : ℕ ↦ fun θ : ℝ ↦ ∑ k ∈ Finset.Icc 1 N,
        (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) * Real.periodicBernoulli 1 ((k : ℝ) * θ))
      (fun θ : ℝ ↦ -Real.sin (2 * Real.pi * θ) / Real.pi) Filter.atTop
      (Set.Icc (0 : ℝ) (2 * Real.pi))) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius k : ℝ) / (k : ℝ))
      Filter.atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  let δ : ℝ := ε / 6; have hδ : 0 < δ := by positivity
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hconv δ hδ)
  refine ⟨max N₀ 1, fun N hN ↦ ?_⟩
  have hN1 : 1 ≤ N := (le_max_right N₀ 1).trans hN
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  let θ : ℝ := min (1 / (2 * (N : ℝ))) (min (δ / 4) (δ / (2 * (N : ℝ))))
  have hθ_pos : 0 < θ := by dsimp only [θ]; positivity
  have hθN_le : (N : ℝ) * θ ≤ 1 / 2 := (mul_le_mul_of_nonneg_left (min_le_left _ _)
    hN_pos.le).trans_eq (by field_simp [hN_pos.ne'])
  have hθN_lt : (N : ℝ) * θ < δ := ((mul_le_mul_of_nonneg_left ((min_le_right _ _).trans
    (min_le_right _ _)) hN_pos.le).trans_eq (by field_simp [hN_pos.ne'] :
      (N : ℝ) * (δ / (2 * (N : ℝ))) = δ / 2)).trans_lt (by linarith)
  have hθ_mem : θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := ⟨hθ_pos.le, by
    have : θ ≤ 1 := (le_mul_of_one_le_left hθ_pos.le (by exact_mod_cast hN1)).trans
      (hθN_le.trans (by norm_num))
    linarith [Real.two_le_pi]⟩
  set D := ∑ k ∈ Finset.Icc 1 N,
    (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) * Real.periodicBernoulli 1 ((k : ℝ) * θ)
  have hunif : |(-Real.sin (2 * Real.pi * θ) / Real.pi) - D| < δ := by
    simpa only [Real.dist_eq] using hN₀ N ((le_max_left N₀ 1).trans hN) θ hθ_mem
  have hsin_lt : |-Real.sin (2 * Real.pi * θ) / Real.pi| < δ := by
    rw [abs_div, abs_neg, abs_of_pos Real.pi_pos]
    have h1 : |Real.sin (2 * Real.pi * θ)| / Real.pi ≤ 2 * θ :=
      (div_le_div_of_nonneg_right Real.abs_sin_le_abs Real.pi_pos.le).trans_eq
        (by rw [abs_of_pos (by positivity)]; field_simp [Real.pi_ne_zero])
    linarith [show θ ≤ δ / 4 from (min_le_right _ _).trans (min_le_left _ _)]
  have hsum_lt : |D| < 2 * δ := by
    have htri := abs_sub_le (0 : ℝ) (-Real.sin (2 * Real.pi * θ) / Real.pi) D
    simp only [zero_sub, abs_neg] at htri; linarith
  set S₁ := ∑ k ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius k : ℝ) * θ
  set S₂ := ∑ k ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius k : ℝ) / (k : ℝ)
  have hsplit : D = S₁ - (1 / 2 : ℝ) * S₂ := by
    rw [show S₁ - (1 / 2 : ℝ) * S₂ = ∑ k ∈ Finset.Icc 1 N, ((ArithmeticFunction.moebius k : ℝ) *
        θ - (1 / 2 : ℝ) * ((ArithmeticFunction.moebius k : ℝ) / (k : ℝ))) by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Finset.mem_Icc.mp hk).1
    have hkθ_pos : 0 < (k : ℝ) * θ := mul_pos hk_pos hθ_pos
    have hkθ_lt : (k : ℝ) * θ < 1 := (mul_le_mul_of_nonneg_right
      (by exact_mod_cast (Finset.mem_Icc.mp hk).2) hθ_pos.le).trans_lt
      (hθN_le.trans_lt (by norm_num))
    have hfl : ⌊(k : ℝ) * θ⌋ = 0 :=
      Int.floor_eq_iff.mpr ⟨by simp [hkθ_pos.le], by simp [hkθ_lt]⟩
    rw [periodicBernoulli_one_eq_ite, hfl, Int.cast_zero, ite_eq_right hkθ_pos.ne']
    field_simp [hk_pos.ne']; ring
  have hθ_sum_le : |S₁| ≤ (N : ℝ) * θ := by
    have hle : ∑ k ∈ Finset.Icc 1 N, |(ArithmeticFunction.moebius k : ℝ) * θ| ≤
        ∑ _k ∈ Finset.Icc 1 N, θ := Finset.sum_le_sum fun k _ ↦ by
      rw [abs_mul, abs_of_pos hθ_pos]
      have hμ : |(ArithmeticFunction.moebius k : ℝ)| ≤ 1 := by
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := k)
      nlinarith
    exact (Finset.abs_sum_le_sum_abs _ _).trans (hle.trans_eq (by simp [Nat.card_Icc]))
  have htri : (1 / 2 : ℝ) * |S₂| ≤ |S₁| + |S₁ - (1 / 2 : ℝ) * S₂| := by
    have h12 : (1 / 2 : ℝ) * |S₂| = |S₁ - (S₁ - (1 / 2 : ℝ) * S₂)| := by
      rw [show S₁ - (S₁ - (1 / 2 : ℝ) * S₂) = (1 / 2 : ℝ) * S₂ by ring, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    rw [h12]
    simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le S₁ 0 (S₁ - (1 / 2 : ℝ) * S₂)
  rw [hsplit] at hsum_lt; rw [Real.dist_eq, sub_zero]; dsimp only [δ] at *; linarith

/-- Deduction of `∑_{k=1}^N μ(k)/k → 0` directly from `davenport_sawtooth_uniform`. -/
theorem tendsto_moebius_div_of_davenport_corollary :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius k : ℝ) / (k : ℝ))
      Filter.atTop (𝓝 0) :=
  tendsto_moebius_div_of_davenport davenport_sawtooth_uniform.tendstoUniformlyOn

/-! ### Section 8.2: Canonical Even Step Basis `g_b` and `f_b` -/

private noncomputable def wrapPi (θ : ℝ) : ℝ :=
  θ - (2 * Real.pi) * ⌊(θ + Real.pi) / (2 * Real.pi)⌋

private lemma wrapPi_mem_Ico (θ : ℝ) : wrapPi θ ∈ Set.Ico (-Real.pi) Real.pi := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  have h1 := (le_div_iff₀ h2pi).mp (Int.floor_le ((θ + Real.pi) / (2 * Real.pi)))
  have h2 := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one ((θ + Real.pi) / (2 * Real.pi)))
  dsimp only [wrapPi]; exact ⟨by linarith, by linarith⟩

private lemma wrapPi_add_int_mul_two_pi (θ : ℝ) (z : ℤ) :
    wrapPi (θ + (z : ℝ) * (2 * Real.pi)) = wrapPi θ := by
  dsimp only [wrapPi]
  rw [show (θ + (z : ℝ) * (2 * Real.pi) + Real.pi) / (2 * Real.pi) =
    (θ + Real.pi) / (2 * Real.pi) + (z : ℝ) by field_simp [Real.pi_ne_zero]; ring,
    Int.floor_add_intCast]; push_cast; ring

private lemma wrapPi_eq_self_of_mem_Ico {θ : ℝ} (hθ : θ ∈ Set.Ico (-Real.pi) Real.pi) :
    wrapPi θ = θ := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hfl : ⌊(θ + Real.pi) / (2 * Real.pi)⌋ = 0 := Int.floor_eq_iff.mpr
    ⟨by simpa using div_nonneg (by linarith [hθ.1]) h2pi.le,
     by simpa using (div_lt_one h2pi).mpr (by linarith [hθ.2])⟩
  dsimp only [wrapPi]; rw [hfl]; simp

private lemma abs_wrapPi_neg (θ : ℝ) : |wrapPi (-θ)| = |wrapPi θ| := by
  let k : ℤ := ⌊(θ + Real.pi) / (2 * Real.pi)⌋; have hr := wrapPi_mem_Ico θ
  rw [show -θ = -wrapPi θ + (-k : ℤ) * (2 * Real.pi) by dsimp only [wrapPi, k]; push_cast; ring,
    wrapPi_add_int_mul_two_pi]
  rcases eq_or_lt_of_le hr.1 with hnp | hgt
  · rw [show -wrapPi θ = -Real.pi + ((1 : ℤ) : ℝ) * (2 * Real.pi) by push_cast; linarith [hnp],
      wrapPi_add_int_mul_two_pi, wrapPi_eq_self_of_mem_Ico ⟨le_rfl, by linarith [Real.pi_pos]⟩,
      ← hnp]
  · rw [wrapPi_eq_self_of_mem_Ico ⟨by linarith [hr.2], by linarith⟩, abs_neg]

private lemma abs_wrapPi_eq_abs_of_mem_Icc {θ : ℝ} (hθ : θ ∈ Set.Icc (-Real.pi) Real.pi) :
    |wrapPi θ| = |θ| := by
  rcases eq_or_lt_of_le hθ.2 with rfl | hlt
  · conv_lhs => rw [show Real.pi = -Real.pi + ((1 : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
      wrapPi_add_int_mul_two_pi, wrapPi_eq_self_of_mem_Ico ⟨le_rfl, by linarith [Real.pi_pos]⟩,
      abs_neg]
  · rw [wrapPi_eq_self_of_mem_Ico ⟨hθ.1, hlt⟩]

private lemma wrapPi_near_of_mem_Ioo {θ x : ℝ}
    (hx : |x - θ| < min (Real.pi - wrapPi θ) (wrapPi θ + Real.pi)) :
    wrapPi x = wrapPi θ + (x - θ) := by
  rw [abs_lt] at hx; let k : ℤ := ⌊(θ + Real.pi) / (2 * Real.pi)⌋
  have hlo : -Real.pi ≤ wrapPi θ + (x - θ) := by
    linarith [min_le_right (Real.pi - wrapPi θ) (wrapPi θ + Real.pi)]
  have hhi : wrapPi θ + (x - θ) < Real.pi := by
    linarith [min_le_left (Real.pi - wrapPi θ) (wrapPi θ + Real.pi)]
  conv_lhs =>
    rw [show x = (wrapPi θ + (x - θ)) + (k : ℝ) * (2 * Real.pi) by dsimp only [wrapPi, k]; ring]
  rw [wrapPi_add_int_mul_two_pi, wrapPi_eq_self_of_mem_Ico ⟨hlo, hhi⟩]

private lemma wrapPi_add_of_eq_neg_pi {θ h : ℝ} (hθ : wrapPi θ = -Real.pi) :
    (0 < h → h < 2 * Real.pi → wrapPi (θ + h) = -Real.pi + h) ∧
      (-2 * Real.pi < h → h < 0 → wrapPi (θ + h) = Real.pi + h) := by
  let k : ℤ := ⌊(θ + Real.pi) / (2 * Real.pi)⌋
  have hθ_eq : θ = -Real.pi + (k : ℝ) * (2 * Real.pi) := by
    have := congrArg (· + (2 * Real.pi) * (k : ℝ)) hθ; dsimp only [wrapPi, k] at this ⊢; linarith
  refine ⟨fun h0 h2 ↦ ?_, fun hm2 h0 ↦ ?_⟩
  · rw [show θ + h = (-Real.pi + h) + (k : ℝ) * (2 * Real.pi) by linarith [hθ_eq],
      wrapPi_add_int_mul_two_pi, wrapPi_eq_self_of_mem_Ico ⟨by linarith, by linarith⟩]
  · rw [show θ + h = (Real.pi + h) + ((k - 1 : ℤ) : ℝ) * (2 * Real.pi) by push_cast; linarith,
      wrapPi_add_int_mul_two_pi, wrapPi_eq_self_of_mem_Ico ⟨by linarith, by linarith⟩]

/-- Canonical $2\pi$-periodic even basic step function $g_b(\theta)$ (`1` for $|\theta| < b$,
`1/2` for $|\theta| = b$, `0` for $b < |\theta| \le \pi$, extended $2\pi$-periodically). -/
@[expose] noncomputable def basicEvenStep (b θ : ℝ) : ℝ :=
  let u := |θ - (2 * Real.pi) * ⌊(θ + Real.pi) / (2 * Real.pi)⌋|
  if u < b then 1 else if u = b then (1 / 2 : ℝ) else 0

private lemma basicEvenStep_eq_wrapPi (b θ : ℝ) :
    basicEvenStep b θ =
      if |wrapPi θ| < b then 1 else if |wrapPi θ| = b then (1 / 2 : ℝ) else 0 := rfl

/-- Definitional unfolding of `basicEvenStep`. -/
theorem basicEvenStep_def (b θ : ℝ) :
    basicEvenStep b θ =
      let u := |θ - (2 * Real.pi) * ⌊(θ + Real.pi) / (2 * Real.pi)⌋|
      if u < b then 1 else if u = b then (1 / 2 : ℝ) else 0 := rfl

/-- Zero-mean normalization $f_b(\theta) = g_b(\theta) - b/\pi$ of `basicEvenStep b`. -/
@[expose] noncomputable def normBasicEvenStep (b θ : ℝ) : ℝ := basicEvenStep b θ - b / Real.pi

/-- Definitional unfolding of `normBasicEvenStep`. -/
theorem normBasicEvenStep_def (b θ : ℝ) :
    normBasicEvenStep b θ = basicEvenStep b θ - b / Real.pi := rfl

/-- The $n$-th Fourier cosine coefficient $\pi^{-1} \int_{-\pi}^{\pi} f(\theta) \cos(n\theta)
\,d\theta$ of a $2\pi$-periodic function $f : \mathbb{R} \to \mathbb{R}$. -/
@[expose] noncomputable def fourierCosCoeffTwoPi (f : ℝ → ℝ) (n : ℕ) : ℝ :=
  Real.pi⁻¹ * ∫ θ in -Real.pi..Real.pi, f θ * Real.cos ((n : ℝ) * θ)

/-- Definitional unfolding of `fourierCosCoeffTwoPi`. -/
theorem fourierCosCoeffTwoPi_def (f : ℝ → ℝ) (n : ℕ) :
    fourierCosCoeffTwoPi f n =
      Real.pi⁻¹ * ∫ θ in -Real.pi..Real.pi, f θ * Real.cos ((n : ℝ) * θ) := rfl

/-- `basicEvenStep b` is an even function on `ℝ`. -/
theorem even_basicEvenStep (b : ℝ) : Function.Even (basicEvenStep b) := fun θ ↦ by
  simp only [basicEvenStep_eq_wrapPi, abs_wrapPi_neg]

/-- `basicEvenStep b` is `2 * π`-periodic on `ℝ`. -/
theorem periodic_basicEvenStep (b : ℝ) : Function.Periodic (basicEvenStep b) (2 * Real.pi) :=
  fun θ ↦ by simp only [basicEvenStep_eq_wrapPi, show wrapPi (θ + 2 * Real.pi) = wrapPi θ by
    simpa using wrapPi_add_int_mul_two_pi θ 1]

/-- `normBasicEvenStep b` is an even function on `ℝ`. -/
theorem even_normBasicEvenStep (b : ℝ) : Function.Even (normBasicEvenStep b) := fun θ ↦ by
  simp only [normBasicEvenStep_def, even_basicEvenStep b θ]

/-- `normBasicEvenStep b` is `2 * π`-periodic on `ℝ`. -/
theorem periodic_normBasicEvenStep (b : ℝ) :
    Function.Periodic (normBasicEvenStep b) (2 * Real.pi) := fun θ ↦ by
  simp only [normBasicEvenStep_def, periodic_basicEvenStep b θ]

/-- Explicit piecewise formula for `basicEvenStep b θ` when `θ ∈ [-π, π]`. -/
theorem basicEvenStep_eq_of_abs_le_pi (b : ℝ) {θ : ℝ} (hθ : |θ| ≤ Real.pi) :
    basicEvenStep b θ = if |θ| < b then 1 else if |θ| = b then (1 / 2 : ℝ) else 0 := by
  rw [basicEvenStep_eq_wrapPi, abs_wrapPi_eq_abs_of_mem_Icc (abs_le.mp hθ)]

/-- For `|θ| ≤ π` and `|θ| < b`, `basicEvenStep b θ = 1`. -/
theorem basicEvenStep_eq_one_of_abs_lt {b θ : ℝ} (hθ : |θ| ≤ Real.pi) (hlt : |θ| < b) :
    basicEvenStep b θ = 1 := by rw [basicEvenStep_eq_of_abs_le_pi b hθ, ite_eq_left hlt]

/-- For `|θ| ≤ π` and `|θ| = b`, `basicEvenStep b θ = 1 / 2`. -/
theorem basicEvenStep_eq_half_of_abs_eq {b θ : ℝ} (hθ : |θ| ≤ Real.pi) (heq : |θ| = b) :
    basicEvenStep b θ = (1 / 2 : ℝ) := by
  rw [basicEvenStep_eq_of_abs_le_pi b hθ, ite_eq_right (by linarith), ite_eq_left heq]

/-- For `|θ| ≤ π` and `b < |θ|`, `basicEvenStep b θ = 0`. -/
theorem basicEvenStep_eq_zero_of_lt_abs {b θ : ℝ} (hθ : |θ| ≤ Real.pi) (hgt : b < |θ|) :
    basicEvenStep b θ = 0 := by
  rw [basicEvenStep_eq_of_abs_le_pi b hθ, ite_eq_right (by linarith), ite_eq_right (by linarith)]

private lemma tendsto_neg_nhdsLT (θ : ℝ) : Tendsto (fun t : ℝ ↦ -t) (𝓝[<] (-θ)) (𝓝[>] θ) :=
  tendsto_nhdsWithin_iff.mpr
    ⟨(by simpa only [neg_neg] using (continuous_neg.continuousAt (x := -θ)).tendsto :
        Tendsto (fun t : ℝ ↦ -t) (𝓝 (-θ)) (𝓝 θ)).mono_left nhdsWithin_le_nhds,
      Filter.eventually_of_mem self_mem_nhdsWithin fun _ ht ↦ lt_neg.mp (Set.mem_Iio.mp ht)⟩

private lemma tendsto_neg_nhdsGT (θ : ℝ) : Tendsto (fun t : ℝ ↦ -t) (𝓝[>] (-θ)) (𝓝[<] θ) :=
  tendsto_nhdsWithin_iff.mpr
    ⟨(by simpa only [neg_neg] using (continuous_neg.continuousAt (x := -θ)).tendsto :
        Tendsto (fun t : ℝ ↦ -t) (𝓝 (-θ)) (𝓝 θ)).mono_left nhdsWithin_le_nhds,
      Filter.eventually_of_mem self_mem_nhdsWithin fun _ ht ↦ neg_lt.mp (Set.mem_Ioi.mp ht)⟩

private lemma tendsto_basicEvenStep_nhds_const {b θ c δ : ℝ} (hδ : 0 < δ)
    (hc : ∀ x ∈ Set.Ioo (θ - δ) (θ + δ), basicEvenStep b x = c) :
    Tendsto (basicEvenStep b) (𝓝[<] θ) (𝓝 c) ∧ Tendsto (basicEvenStep b) (𝓝[>] θ) (𝓝 c) :=
  ⟨tendsto_const_nhds.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsLT (by linarith : θ - δ < θ))
    fun x hx ↦ (hc x ⟨hx.1, hx.2.trans (by linarith)⟩).symm),
   tendsto_const_nhds.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsGT (by linarith : θ < θ + δ))
    fun x hx ↦ (hc x ⟨(by linarith : θ - δ < θ).trans hx.1, hx.2⟩).symm)⟩

private lemma basicEvenStep_midpoint_pos_jump {b θ : ℝ} (hb0 : 0 < b) (hbπ : b < Real.pi)
    (hu : wrapPi θ = b) :
    Tendsto (basicEvenStep b) (𝓝[<] θ) (𝓝 1) ∧
      Tendsto (basicEvenStep b) (𝓝[>] θ) (𝓝 0) ∧ basicEvenStep b θ = (1 + 0) / 2 := by
  let δ := min (min (Real.pi - wrapPi θ) (wrapPi θ + Real.pi)) (min b (Real.pi - b))
  have hδ : 0 < δ := lt_min (lt_min (by linarith) (by linarith)) (lt_min hb0 (by linarith))
  have hnear (x : ℝ) (hx1 : θ - δ < x) (hx2 : x < θ + δ) : wrapPi x = b + (x - θ) := by
    rw [← hu]; exact wrapPi_near_of_mem_Ioo
      ((abs_lt.mpr ⟨by linarith, by linarith⟩).trans_le (min_le_left _ _))
  refine ⟨tendsto_const_nhds.congr' (Filter.eventually_of_mem
      (Ioo_mem_nhdsLT (by linarith : θ - δ < θ)) fun x hx ↦ ?_),
    tendsto_const_nhds.congr' (Filter.eventually_of_mem
      (Ioo_mem_nhdsGT (by linarith : θ < θ + δ)) fun x hx ↦ ?_), ?_⟩
  · have hδb : δ ≤ b := (min_le_right _ _).trans (min_le_left _ _)
    have habs : |wrapPi x| < b := by
      rw [hnear x hx.1 (hx.2.trans (by linarith)), abs_lt]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    symm; rw [basicEvenStep_eq_wrapPi, ite_eq_left habs]
  · have habs : b < |wrapPi x| := by
      rw [hnear x ((by linarith : θ - δ < θ).trans hx.1) hx.2, abs_of_pos (by linarith [hx.1])]
      linarith [hx.1]
    symm; rw [basicEvenStep_eq_wrapPi, ite_eq_right (by linarith), ite_eq_right (by linarith)]
  · rw [basicEvenStep_eq_wrapPi, hu, abs_of_pos hb0, ite_eq_right (by linarith), ite_eq_left rfl]
    norm_num

/-- When `0 < b < π`, `basicEvenStep b` satisfies `f(θ) = (1/2) (f(θ-) + f(θ+))` at all `θ`. -/
theorem basicEvenStep_midpoint {b : ℝ} (hb0 : 0 < b) (hbπ : b < Real.pi) (θ : ℝ) :
    ∃ l r : ℝ, Tendsto (basicEvenStep b) (𝓝[<] θ) (𝓝 l) ∧
      Tendsto (basicEvenStep b) (𝓝[>] θ) (𝓝 r) ∧ basicEvenStep b θ = (l + r) / 2 := by
  set u := wrapPi θ; have hu_mem := wrapPi_mem_Ico θ
  rcases eq_or_lt_of_le hu_mem.1 with hu_neg_pi | hu_gt_neg_pi
  · have h_eq : ∀ x ∈ Set.Ioo (θ - (Real.pi - b)) (θ + (Real.pi - b)),
        basicEvenStep b x = 0 := fun x hx ↦ by
      rw [show x = θ + (x - θ) by ring, basicEvenStep_eq_wrapPi]
      have habs : b < |wrapPi (θ + (x - θ))| := by
        rcases lt_trichotomy (x - θ) 0 with hlt | heq | hgt
        · rw [(wrapPi_add_of_eq_neg_pi hu_neg_pi.symm).2 (by linarith [hx.1]) hlt,
            abs_of_pos (by linarith [hx.1])]; linarith [hx.1]
        · rw [heq, add_zero, ← hu_neg_pi, abs_neg, abs_of_pos Real.pi_pos]; exact hbπ
        · rw [(wrapPi_add_of_eq_neg_pi hu_neg_pi.symm).1 hgt (by linarith [hx.2]),
            abs_of_neg (by linarith [hx.2])]; linarith [hx.2]
      rw [ite_eq_right (by linarith), ite_eq_right (by linarith)]
    obtain ⟨hl, hr⟩ := tendsto_basicEvenStep_nhds_const (by linarith : 0 < Real.pi - b) h_eq
    exact ⟨0, 0, hl, hr, by rw [h_eq θ ⟨by linarith, by linarith⟩]; norm_num⟩
  · let δ₀ : ℝ := min (Real.pi - u) (u + Real.pi)
    have hδ₀ : 0 < δ₀ := lt_min (by linarith [hu_mem.2]) (by linarith [hu_gt_neg_pi])
    rcases lt_trichotomy (|u|) b with hu_lt | hu_eq | hu_gt
    · let δ : ℝ := min δ₀ (b - |u|); have hδ : 0 < δ := lt_min hδ₀ (by linarith)
      have h_eq : ∀ x ∈ Set.Ioo (θ - δ) (θ + δ), basicEvenStep b x = 1 := fun x hx ↦ by
        have hx_sub : |x - θ| < δ := abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
        rw [basicEvenStep_eq_wrapPi, ite_eq_left (by
          rw [wrapPi_near_of_mem_Ioo (hx_sub.trans_le (min_le_left _ _))]
          linarith [abs_add_le u (x - θ), hx_sub.trans_le (min_le_right _ _)])]
      obtain ⟨hl, hr⟩ := tendsto_basicEvenStep_nhds_const hδ h_eq
      exact ⟨1, 1, hl, hr, by rw [h_eq θ ⟨by linarith, by linarith⟩]; norm_num⟩
    · rcases (abs_eq hb0.le).mp hu_eq with hu_pos | hu_neg
      · obtain ⟨hl, hr, hmid⟩ := basicEvenStep_midpoint_pos_jump hb0 hbπ hu_pos
        exact ⟨1, 0, hl, hr, hmid⟩
      · have hw_neg : wrapPi (-θ) = b := by
          let k : ℤ := ⌊(θ + Real.pi) / (2 * Real.pi)⌋
          have hθ_eq : θ = -b + (k : ℝ) * (2 * Real.pi) := by
            have := congrArg (· + (2 * Real.pi) * (k : ℝ)) hu_neg
            dsimp only [u, wrapPi, k] at this ⊢; linarith
          rw [show -θ = b + (-k : ℤ) * (2 * Real.pi) by rw [hθ_eq]; push_cast; ring,
            wrapPi_add_int_mul_two_pi, wrapPi_eq_self_of_mem_Ico ⟨by linarith [Real.pi_pos], hbπ⟩]
        obtain ⟨hlp, hrp, hmidp⟩ := basicEvenStep_midpoint_pos_jump hb0 hbπ hw_neg
        have ht1 := hrp.comp (by simpa only [neg_neg] using tendsto_neg_nhdsLT (-θ))
        have ht2 := hlp.comp (by simpa only [neg_neg] using tendsto_neg_nhdsGT (-θ))
        exact ⟨0, 1, ht1.congr (even_basicEvenStep b), ht2.congr (even_basicEvenStep b),
          by rw [← even_basicEvenStep b θ, hmidp]; norm_num⟩
    · let δ : ℝ := min δ₀ (|u| - b); have hδ : 0 < δ := lt_min hδ₀ (by linarith)
      have h_eq : ∀ x ∈ Set.Ioo (θ - δ) (θ + δ), basicEvenStep b x = 0 := fun x hx ↦ by
        have hx_sub : |x - θ| < δ := abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
        have habs : b < |wrapPi x| := by
          rw [wrapPi_near_of_mem_Ioo (hx_sub.trans_le (min_le_left _ _))]
          have htri := abs_add_le (u + (x - θ)) (-(x - θ))
          rw [add_neg_cancel_right, abs_neg] at htri; linarith [hx_sub.trans_le (min_le_right _ _)]
        rw [basicEvenStep_eq_wrapPi, ite_eq_right (by linarith), ite_eq_right (by linarith)]
      obtain ⟨hl, hr⟩ := tendsto_basicEvenStep_nhds_const hδ h_eq
      exact ⟨0, 0, hl, hr, by rw [h_eq θ ⟨by linarith, by linarith⟩]; norm_num⟩

/-- When `0 < b < π`, `normBasicEvenStep b` satisfies `f(θ) = (1/2) (f(θ-) + f(θ+))` at all `θ`. -/
theorem normBasicEvenStep_midpoint {b : ℝ} (hb0 : 0 < b) (hbπ : b < Real.pi) (θ : ℝ) :
    ∃ l r : ℝ, Tendsto (normBasicEvenStep b) (𝓝[<] θ) (𝓝 l) ∧
      Tendsto (normBasicEvenStep b) (𝓝[>] θ) (𝓝 r) ∧ normBasicEvenStep b θ = (l + r) / 2 := by
  obtain ⟨l, r, hl, hr, hmid⟩ := basicEvenStep_midpoint hb0 hbπ θ
  exact ⟨l - b / Real.pi, r - b / Real.pi,
    (hl.sub_const _).congr fun x ↦ (normBasicEvenStep_def b x).symm,
    (hr.sub_const _).congr fun x ↦ (normBasicEvenStep_def b x).symm,
    by rw [normBasicEvenStep_def, hmid]; ring⟩

private lemma ae_ne_real (c : ℝ) : ∀ᵐ θ : ℝ, θ ≠ c := by rw [ae_iff]; simp

private lemma intervalIntegrable_mul_basicEvenStep {b : ℝ} (hb0 : 0 ≤ b) (hbπ : b ≤ Real.pi)
    {g : ℝ → ℝ} (hg : Continuous g) :
    IntervalIntegrable (fun θ ↦ basicEvenStep b θ * g θ) volume (-Real.pi) Real.pi ∧
      ∫ θ in -Real.pi..Real.pi, basicEvenStep b θ * g θ = ∫ θ in -b..b, g θ := by
  have hzero_left : ∀ᵐ θ : ℝ, θ ∈ Set.uIoc (-Real.pi) (-b) → basicEvenStep b θ * g θ = 0 := by
    filter_upwards [ae_ne_real (-b)] with θ hne hmem
    rw [Set.uIoc_of_le (by linarith)] at hmem
    have hlt : θ < -b := lt_of_le_of_ne hmem.2 hne
    have hgt : b < |θ| := by rw [abs_of_neg (hlt.trans_le (by linarith))]; linarith
    rw [basicEvenStep_eq_zero_of_lt_abs (abs_le.mpr ⟨hmem.1.le, by linarith [Real.pi_pos]⟩) hgt,
      zero_mul]
  have hmid : ∀ᵐ θ : ℝ, θ ∈ Set.uIoc (-b) b → basicEvenStep b θ * g θ = g θ := by
    filter_upwards [ae_ne_real b] with θ hne hmem
    rw [Set.uIoc_of_le (by linarith)] at hmem
    simp [basicEvenStep_eq_one_of_abs_lt (abs_le.mpr ⟨by linarith [hmem.1], by linarith [hmem.2]⟩)
      (abs_lt.mpr ⟨hmem.1, lt_of_le_of_ne hmem.2 hne⟩)]
  have hzero_right : ∀ᵐ θ : ℝ, θ ∈ Set.uIoc b Real.pi → basicEvenStep b θ * g θ = 0 := by
    filter_upwards [ae_ne_real Real.pi] with θ _ hmem
    rw [Set.uIoc_of_le (by linarith)] at hmem
    rw [basicEvenStep_eq_zero_of_lt_abs (abs_le.mpr ⟨by linarith [hmem.1], hmem.2⟩)
      (by rw [abs_of_nonneg (by linarith [hmem.1])]; exact hmem.1), zero_mul]
  have hi_z (a c : ℝ) (h : ∀ᵐ θ : ℝ, θ ∈ Set.uIoc a c → basicEvenStep b θ * g θ = 0) :
      IntervalIntegrable (fun θ ↦ basicEvenStep b θ * g θ) volume a c :=
    (intervalIntegrable_const (c := (0 : ℝ))).congr_ae
      (((MeasureTheory.ae_restrict_iff' measurableSet_uIoc).mpr h).mono fun _ hz ↦ hz.symm)
  have hi1 := hi_z (-Real.pi) (-b) hzero_left
  have hi2 : IntervalIntegrable (fun θ ↦ basicEvenStep b θ * g θ) volume (-b) b :=
    (hg.intervalIntegrable (-b) b).congr_ae
      (((MeasureTheory.ae_restrict_iff' measurableSet_uIoc).mpr hmid).mono fun _ h ↦ h.symm)
  have hi3 := hi_z b Real.pi hzero_right
  refine ⟨(hi1.trans hi2).trans hi3, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3,
    ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
    intervalIntegral.integral_congr_ae hzero_left, intervalIntegral.integral_congr_ae hmid,
    intervalIntegral.integral_congr_ae hzero_right]; simp

/-- For `0 ≤ b ≤ π`, `basicEvenStep b` is interval integrable on `[-π, π]`. -/
theorem intervalIntegrable_basicEvenStep {b : ℝ} (hb0 : 0 ≤ b) (hbπ : b ≤ Real.pi) :
    IntervalIntegrable (basicEvenStep b) volume (-Real.pi) Real.pi := by
  simpa using (intervalIntegrable_mul_basicEvenStep hb0 hbπ continuous_const (g := fun _ ↦ 1)).1

/-- For `0 ≤ b ≤ π`, `normBasicEvenStep b` is interval integrable on `[-π, π]`. -/
theorem intervalIntegrable_normBasicEvenStep {b : ℝ} (hb0 : 0 ≤ b) (hbπ : b ≤ Real.pi) :
    IntervalIntegrable (normBasicEvenStep b) volume (-Real.pi) Real.pi :=
  (intervalIntegrable_basicEvenStep hb0 hbπ).sub intervalIntegrable_const

/-- For `0 ≤ b ≤ π`, `∫ θ in -π..π, basicEvenStep b θ = 2 * b`. -/
theorem integral_basicEvenStep {b : ℝ} (hb0 : 0 ≤ b) (hbπ : b ≤ Real.pi) :
    ∫ θ in -Real.pi..Real.pi, basicEvenStep b θ = 2 * b := by
  have h := (intervalIntegrable_mul_basicEvenStep hb0 hbπ continuous_const (g := fun _ ↦ 1)).2
  simp only [mul_one, intervalIntegral.integral_const, smul_eq_mul] at h; linarith

/-- For `0 ≤ b ≤ π`, `normBasicEvenStep b` has zero mean on `[-π, π]`. -/
theorem integral_normBasicEvenStep_zero {b : ℝ} (hb0 : 0 ≤ b) (hbπ : b ≤ Real.pi) :
    ∫ θ in -Real.pi..Real.pi, normBasicEvenStep b θ = 0 := by
  simp only [normBasicEvenStep_def]
  rw [intervalIntegral.integral_sub (intervalIntegrable_basicEvenStep hb0 hbπ)
    intervalIntegrable_const, integral_basicEvenStep hb0 hbπ, intervalIntegral.integral_const,
    smul_eq_mul]; field_simp [Real.pi_ne_zero]; ring

private lemma normBasicEvenStep_mul_cos_eq (b : ℝ) (n : ℕ+) :
    (fun θ ↦ normBasicEvenStep b θ * Real.cos (((n : ℕ) : ℝ) * θ)) =
      fun θ ↦ basicEvenStep b θ * Real.cos (((n : ℕ) : ℝ) * θ) -
        (b / Real.pi) * Real.cos (((n : ℕ) : ℝ) * θ) :=
  funext fun θ ↦ by rw [normBasicEvenStep_def, sub_mul]

private lemma normBasicEvenStep_mul_cos_intervalIntegrable {b : ℝ} (hb0 : 0 ≤ b)
    (hbπ : b ≤ Real.pi) (n : ℕ+) : IntervalIntegrable
      (fun θ ↦ normBasicEvenStep b θ * Real.cos (((n : ℕ) : ℝ) * θ)) volume (-Real.pi) Real.pi := by
  rw [normBasicEvenStep_mul_cos_eq]
  exact (intervalIntegrable_mul_basicEvenStep hb0 hbπ (by fun_prop : Continuous
    (fun θ : ℝ ↦ Real.cos (((n : ℕ) : ℝ) * θ)))).1.sub
    (Continuous.intervalIntegrable (by fun_prop) (-Real.pi) Real.pi)

/-- For `0 ≤ b ≤ π` and `n : ℕ+`, `fourierCosCoeffTwoPi (basicEvenStep b) n` equals
`(2 / (n * π)) * sin (n * b)`. -/
theorem fourierCosCoeffTwoPi_basicEvenStep {b : ℝ} (hb0 : 0 ≤ b) (hbπ : b ≤ Real.pi) (n : ℕ+) :
    fourierCosCoeffTwoPi (basicEvenStep b) n =
      (2 / ((n : ℝ) * Real.pi)) * Real.sin ((n : ℝ) * b) := by
  have hn0 : ((n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.2.ne'
  rw [fourierCosCoeffTwoPi_def, (intervalIntegrable_mul_basicEvenStep hb0 hbπ
      (by fun_prop : Continuous (fun θ : ℝ ↦ Real.cos (((n : ℕ) : ℝ) * θ)))).2,
    intervalIntegral.integral_comp_mul_left Real.cos hn0, integral_cos, smul_eq_mul, mul_neg,
    Real.sin_neg]; field_simp [hn0, Real.pi_ne_zero]; ring

/-- For `0 ≤ b ≤ π` and `n : ℕ+`, `fourierCosCoeffTwoPi (normBasicEvenStep b) n` equals
`(2 / (n * π)) * sin (n * b)`. -/
theorem fourierCosCoeffTwoPi_normBasicEvenStep {b : ℝ} (hb0 : 0 ≤ b) (hbπ : b ≤ Real.pi)
    (n : ℕ+) :
    fourierCosCoeffTwoPi (normBasicEvenStep b) n =
      (2 / ((n : ℝ) * Real.pi)) * Real.sin ((n : ℝ) * b) := by
  have hn0 : ((n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.2.ne'
  have hcos_int : ∫ θ in -Real.pi..Real.pi, Real.cos (((n : ℕ) : ℝ) * θ) = 0 := by
    rw [intervalIntegral.integral_comp_mul_left Real.cos hn0, integral_cos, smul_eq_mul, mul_neg,
      Real.sin_neg, show Real.sin (((n : ℕ) : ℝ) * Real.pi) = 0 by
        simpa only [mul_comm] using Real.sin_nat_mul_pi (n : ℕ)]; ring
  rw [fourierCosCoeffTwoPi_def, normBasicEvenStep_mul_cos_eq,
    intervalIntegral.integral_sub (intervalIntegrable_mul_basicEvenStep hb0 hbπ
      (by fun_prop : Continuous (fun θ : ℝ ↦ Real.cos (((n : ℕ) : ℝ) * θ)))).1
      (Continuous.intervalIntegrable (by fun_prop) (-Real.pi) Real.pi),
    intervalIntegral.integral_const_mul, hcos_int, mul_zero, sub_zero,
    ← fourierCosCoeffTwoPi_def, fourierCosCoeffTwoPi_basicEvenStep hb0 hbπ n]

/-- Bridge between `fourierCosCoeffTwoPi f n` and `fourierCosCoeff (fun t ↦ f (2 * π * t)) n`. -/
theorem fourierCosCoeffTwoPi_eq_fourierCosCoeff {f : ℝ → ℝ}
    (hper : Function.Periodic f (2 * Real.pi)) (n : ℕ) :
    fourierCosCoeffTwoPi f n = fourierCosCoeff (fun t ↦ f (2 * Real.pi * t)) n := by
  have h2pi0 : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hcomp : ∫ t in (0 : ℝ)..1, f (2 * Real.pi * t) * Real.cos (2 * Real.pi * (n : ℝ) * t) =
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ * Real.cos ((n : ℝ) * θ) := by
    rw [show (fun t ↦ f (2 * Real.pi * t) * Real.cos (2 * Real.pi * (n : ℝ) * t)) =
          fun t ↦ (fun θ ↦ f θ * Real.cos ((n : ℝ) * θ)) (2 * Real.pi * t) from
        funext fun t ↦ by ring_nf,
      intervalIntegral.integral_comp_mul_left (fun θ ↦ f θ * Real.cos ((n : ℝ) * θ)) h2pi0,
      mul_zero, mul_one, smul_eq_mul]
  have hper_prod : Function.Periodic (fun θ ↦ f θ * Real.cos ((n : ℝ) * θ)) (2 * Real.pi) :=
    fun θ ↦ by dsimp only; rw [hper θ, show (n : ℝ) * (θ + 2 * Real.pi) =
      (n : ℝ) * θ + (n : ℕ) * (2 * Real.pi) by ring, Real.cos_add_nat_mul_two_pi]
  have hshift := hper_prod.intervalIntegral_add_eq (-Real.pi) 0
  rw [show (-Real.pi : ℝ) + 2 * Real.pi = Real.pi by ring,
    show (0 : ℝ) + 2 * Real.pi = 2 * Real.pi by ring] at hshift
  rw [fourierCosCoeff_def, fourierCosCoeffTwoPi_def, hcomp, ← hshift]; field_simp [Real.pi_ne_zero]

/-! ### Section 8.3: Eq. (20) and Davenport AFT for `f_b` -/

private lemma basicEvenStep_two_pi_sub (b θ : ℝ) :
    basicEvenStep b (2 * Real.pi - θ) = basicEvenStep b θ := by
  rw [show 2 * Real.pi - θ = (-θ) + 2 * Real.pi by ring, periodic_basicEvenStep b (-θ),
    even_basicEvenStep b θ]

/-- Equation (20) evaluation for `normBasicEvenStep b`: for `0 < b < π` and `1 ≤ N`,
`∑ m ∈ Finset.range N, normBasicEvenStep b (2 * π * m / N) = -2 * Real.periodicBernoulli 1
(b * N / (2 * π))`. Handles both Case 1 (`b * N / (2 * π) ∈ ℤ`) and Case 2 (`∉ ℤ`). -/
theorem sum_range_normBasicEvenStep_eq {b : ℝ} (hb0 : 0 < b) (hbπ : b < Real.pi)
    {N : ℕ} (hN : 1 ≤ N) :
    ∑ m ∈ Finset.range N, normBasicEvenStep b (2 * Real.pi * (m : ℝ) / (N : ℝ)) =
      -2 * Real.periodicBernoulli 1 (b * (N : ℝ) / (2 * Real.pi)) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  let x : ℝ := b * (N : ℝ) / (2 * Real.pi); have hx_pos : 0 < x := by dsimp only [x]; positivity
  have hx_lt_half : x < (N : ℝ) / 2 := (div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hbπ
    hN_pos) h2pi_pos).trans_eq (by field_simp [Real.pi_ne_zero])
  have hsplit_norm : ∑ m ∈ Finset.range N, normBasicEvenStep b (2 * Real.pi * (m : ℝ) / (N : ℝ)) =
      (∑ m ∈ Finset.range N, basicEvenStep b (2 * Real.pi * (m : ℝ) / (N : ℝ))) - 2 * x := by
    simp only [normBasicEvenStep_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    rw [show (N : ℝ) * (b / Real.pi) = 2 * x by dsimp only [x]; field_simp [Real.pi_ne_zero]]
  let halfLo := (Finset.Ioo 0 N).filter (fun m ↦ 2 * m < N)
  let halfEq := (Finset.Ioo 0 N).filter (fun m ↦ 2 * m = N)
  let halfHi := (Finset.Ioo 0 N).filter (fun m ↦ N < 2 * m)
  have hmid_zero : ∑ m ∈ halfEq, basicEvenStep b (2 * Real.pi * (m : ℝ) / (N : ℝ)) = 0 :=
    Finset.sum_eq_zero fun m hm ↦ by
      have h2mR : (2 : ℝ) * (m : ℝ) = (N : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hm).2
      rw [show 2 * Real.pi * (m : ℝ) / (N : ℝ) = Real.pi by field_simp [hN_pos.ne']; linarith]
      exact basicEvenStep_eq_zero_of_lt_abs (by rw [abs_of_pos Real.pi_pos])
        (by rwa [abs_of_pos Real.pi_pos])
  have hhi_eq_lo : ∑ m ∈ halfHi, basicEvenStep b (2 * Real.pi * (m : ℝ) / (N : ℝ)) =
      ∑ m ∈ halfLo, basicEvenStep b (2 * Real.pi * (m : ℝ) / (N : ℝ)) :=
    Finset.sum_bij (fun m _ ↦ N - m)
      (fun m hm ↦ by rw [Finset.mem_filter, Finset.mem_Ioo] at hm ⊢; omega)
      (fun _ hm₁ _ hm₂ h ↦ by rw [Finset.mem_filter, Finset.mem_Ioo] at hm₁ hm₂; omega)
      (fun k hk ↦ by rw [Finset.mem_filter, Finset.mem_Ioo] at hk; exact ⟨N - k,
        Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, by omega⟩, by omega⟩)
      fun m hm ↦ by
        rw [Finset.mem_filter, Finset.mem_Ioo] at hm
        rw [show 2 * Real.pi * ((N - m : ℕ) : ℝ) / (N : ℝ) = 2 * Real.pi -
          2 * Real.pi * (m : ℝ) / (N : ℝ) by rw [Nat.cast_sub hm.1.2.le]; field_simp [hN_pos.ne'],
          basicEvenStep_two_pi_sub]
  have hg_sum_eq : ∑ m ∈ Finset.range N, basicEvenStep b (2 * Real.pi * (m : ℝ) / (N : ℝ)) =
      1 + 2 * ∑ m ∈ halfLo, basicEvenStep b (2 * Real.pi * (m : ℝ) / (N : ℝ)) := by
    have hd1 : Disjoint halfLo (halfEq ∪ halfHi) := Finset.disjoint_left.mpr fun m h1 h2 ↦ by
      simp only [halfLo, halfEq, halfHi, Finset.mem_union, Finset.mem_filter] at h1 h2; omega
    have hd2 : Disjoint halfEq halfHi := Finset.disjoint_left.mpr fun m h1 h2 ↦ by
      simp only [halfEq, halfHi, Finset.mem_filter] at h1 h2; omega
    rw [show Finset.range N = insert 0 (Finset.Ioo 0 N) by ext m; simp; omega,
      Finset.sum_insert (by simp), Nat.cast_zero, mul_zero, zero_div,
      basicEvenStep_eq_one_of_abs_lt (by simpa using Real.pi_pos.le) (by simpa using hb0),
      show Finset.Ioo 0 N = halfLo ∪ (halfEq ∪ halfHi) by
        ext m; simp only [halfLo, halfEq, halfHi, Finset.mem_union, Finset.mem_filter,
          Finset.mem_Ioo]; omega,
      Finset.sum_union hd1, Finset.sum_union hd2, hmid_zero, zero_add, hhi_eq_lo, ← two_mul]
  have hlo_term (m : ℕ) (hm : m ∈ halfLo) :
      basicEvenStep b (2 * Real.pi * (m : ℝ) / (N : ℝ)) =
        if (m : ℝ) < x then 1 else if (m : ℝ) = x then (1 / 2 : ℝ) else 0 := by
    rw [Finset.mem_filter, Finset.mem_Ioo] at hm
    have hm_le : 2 * Real.pi * (m : ℝ) / (N : ℝ) ≤ Real.pi := (div_le_iff₀ hN_pos).mpr (by
      have h2m : (2 : ℝ) * m ≤ N := by exact_mod_cast hm.2.le
      nlinarith [Real.pi_pos])
    have habs : |2 * Real.pi * (m : ℝ) / (N : ℝ)| = 2 * Real.pi * (m : ℝ) / (N : ℝ) :=
      abs_of_nonneg (by positivity)
    have hlt_iff : 2 * Real.pi * (m : ℝ) / (N : ℝ) < b ↔ (m : ℝ) < x := by
      dsimp only [x]; rw [div_lt_iff₀ hN_pos, lt_div_iff₀ h2pi_pos]
      constructor <;> intro h <;> linarith
    have heq_iff : 2 * Real.pi * (m : ℝ) / (N : ℝ) = b ↔ (m : ℝ) = x := by
      dsimp only [x]; rw [div_eq_iff hN_pos.ne', eq_div_iff h2pi_pos.ne']
      constructor <;> intro h <;> linarith
    rw [basicEvenStep_eq_of_abs_le_pi b (by rwa [habs]), habs]
    simp only [hlt_iff, heq_iff]
  have hmem_halfLo {m : ℕ} (hm1 : 1 ≤ m) (hmx : (m : ℝ) ≤ x) : m ∈ halfLo :=
    Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨by omega, by exact_mod_cast (by
      linarith [hmx.trans_lt hx_lt_half] : (m : ℝ) < N)⟩,
      by exact_mod_cast (by linarith [hmx.trans_lt hx_lt_half] : (2 : ℝ) * m < N)⟩
  rw [hsplit_norm, hg_sum_eq, Finset.sum_congr rfl hlo_term, Real.periodicBernoulli_one]
  by_cases hfr : Int.fract x = 0
  · rw [ite_eq_left hfr, mul_zero]; obtain ⟨k, hk⟩ := Int.fract_eq_zero_iff.mp hfr
    have hk_pos : 0 < k := by exact_mod_cast (by linarith [hx_pos] : (0 : ℝ) < (k : ℝ))
    set kN : ℕ := k.toNat
    have hkN_pos : 1 ≤ kN := by have : (kN : ℤ) = k := Int.toNat_of_nonneg hk_pos.le; omega
    have hx_eq_kN : x = (kN : ℝ) := by
      rw [← hk]; exact_mod_cast (Int.toNat_of_nonneg hk_pos.le).symm
    have hhalf_eq : halfLo.filter (fun m : ℕ ↦ (m : ℝ) < x) = Finset.Icc 1 (kN - 1) := by
      ext m; simp only [Finset.mem_filter, Finset.mem_Icc, hx_eq_kN, Nat.cast_lt]
      exact ⟨fun ⟨hm, _⟩ ↦ by rw [Finset.mem_filter, Finset.mem_Ioo] at hm; omega,
        fun ⟨hm1, _⟩ ↦ ⟨hmem_halfLo hm1 (by rw [hx_eq_kN]; exact_mod_cast (by omega : m ≤ kN)),
          by omega⟩⟩
    have h1 : ∀ m ∈ halfLo, (if (m : ℝ) < x then (1 : ℝ) else if (m : ℝ) = x then 1 / 2 else 0) =
        (if (m : ℝ) < x then (1 : ℝ) else 0) + (if m = kN then 1 / 2 else 0) := fun m _ ↦ by
      simp only [hx_eq_kN, Nat.cast_lt, Nat.cast_inj]
      rcases lt_trichotomy m kN with hlt | rfl | hgt <;> simp [*, ne_of_lt, ne_of_gt]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.sum_filter,
      Finset.sum_ite_eq' halfLo kN, ite_eq_left (hmem_halfLo hkN_pos hx_eq_kN.symm.le),
      hhalf_eq, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one,
      hx_eq_kN, Nat.cast_sub hkN_pos, Nat.cast_one]; ring
  · rw [ite_eq_right hfr]
    have hne_int : ∀ m : ℕ, (m : ℝ) ≠ x := fun m hmx ↦ hfr (by rw [← hmx, Int.fract_natCast])
    set k : ℕ := ⌊x⌋₊
    have hk_eq : (k : ℤ) = ⌊x⌋ :=
      (Int.floor_eq_iff.mpr (by exact_mod_cast (Nat.floor_eq_iff hx_pos.le).mp rfl)).symm
    have hset : halfLo.filter (fun m : ℕ ↦ (m : ℝ) < x) = Finset.Icc 1 k := by
      ext m; simp only [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨fun ⟨hm, hlt⟩ ↦ ?_, fun ⟨hm1, hmk⟩ ↦ ?_⟩
      · rw [Finset.mem_filter, Finset.mem_Ioo] at hm; exact ⟨by omega, Nat.le_floor hlt.le⟩
      · have hmx : (m : ℝ) ≤ x := (Nat.cast_le.mpr hmk).trans (Nat.floor_le hx_pos.le)
        exact ⟨hmem_halfLo hm1 hmx, lt_of_le_of_ne hmx (hne_int m)⟩
    rw [Finset.sum_congr rfl fun m _ ↦ by rw [ite_eq_right (hne_int m)], ← Finset.sum_filter,
      hset, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one,
      show (k : ℝ) = (⌊x⌋ : ℝ) by exact_mod_cast hk_eq, Int.fract]; ring

/-- Arithmetic Fourier Transform for `normBasicEvenStep b` (`0 < b < π`): for every `n : ℕ+`, the
Davenport partial sums converge to `(2 / (n * π)) * sin (n * b)`. -/
theorem theorem8_basicEvenStep {b : ℝ} (hb0 : 0 < b) (hbπ : b < Real.pi) (n : ℕ+) :
    Tendsto
      (fun K : ℕ ↦ ∑ k ∈ Finset.Icc 1 K,
        ((ArithmeticFunction.moebius k : ℝ) / ((k : ℝ) * (n : ℝ))) *
          ∑ m ∈ Finset.range (k * (n : ℕ)),
            normBasicEvenStep b (2 * Real.pi * (m : ℝ) / ((k : ℝ) * (n : ℝ))))
      Filter.atTop (𝓝 ((2 / ((n : ℝ) * Real.pi)) * Real.sin ((n : ℝ) * b))) := by
  let θ : ℝ := (n : ℝ) * b / (2 * Real.pi)
  have hdav := (davenport_sawtooth_tendsto θ).const_mul (-2 / (n : ℝ))
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.2.ne'
  have hfn : (fun K : ℕ ↦ (-2 / (n : ℝ)) * ∑ k ∈ Finset.Icc 1 K,
        (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) * Real.periodicBernoulli 1 ((k : ℝ) * θ)) =
      fun K : ℕ ↦ ∑ k ∈ Finset.Icc 1 K,
        ((ArithmeticFunction.moebius k : ℝ) / ((k : ℝ) * (n : ℝ))) *
          ∑ m ∈ Finset.range (k * (n : ℕ)),
            normBasicEvenStep b (2 * Real.pi * (m : ℝ) / ((k : ℝ) * (n : ℝ))) := by
    ext K; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hk).1; omega)
    have h := sum_range_normBasicEvenStep_eq hb0 hbπ (Nat.mul_pos (Finset.mem_Icc.mp hk).1 n.2)
    have hsum : ∑ m ∈ Finset.range (k * (n : ℕ)),
          normBasicEvenStep b (2 * Real.pi * (m : ℝ) / ((k * (n : ℕ) : ℕ) : ℝ)) =
        ∑ m ∈ Finset.range (k * (n : ℕ)),
          normBasicEvenStep b (2 * Real.pi * (m : ℝ) / ((k : ℝ) * (n : ℝ))) :=
      Finset.sum_congr rfl fun m _ ↦ by congr 2; push_cast; rfl
    rw [hsum.symm.trans (h.trans (congrArg (fun y ↦ -2 * Real.periodicBernoulli 1 y)
      (by dsimp only [θ]; push_cast; ring : b * ((k * (n : ℕ) : ℕ) : ℝ) / (2 * Real.pi) =
        (k : ℝ) * θ)))]; field_simp [hn0, hk0]
  have hlim : (-2 / (n : ℝ)) * (-Real.sin (2 * Real.pi * θ) / Real.pi) =
      (2 / ((n : ℝ) * Real.pi)) * Real.sin ((n : ℝ) * b) := by
    rw [show 2 * Real.pi * θ = (n : ℝ) * b by dsimp only [θ]; field_simp [Real.pi_ne_zero]]
    field_simp [hn0, Real.pi_ne_zero]
  rwa [hfn, hlim] at hdav

/-! ### Section 8.4: Literal `(ii)` Vacuity, General Even Step-Function AFT, and Witness -/

/-- An even, `2π`-periodic step function on `ℝ` satisfying the repaired midpoint condition
`f(θ) = (1/2) (f(θ-) + f(θ+))` at every point `θ : ℝ`. -/
def IsEvenPeriodicMidpointStep (f : ℝ → ℝ) : Prop :=
  Function.Even f ∧ Function.Periodic f (2 * Real.pi) ∧
  (∃ s : Finset ℝ, (∀ b ∈ s, 0 < b ∧ b < Real.pi) ∧
    ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ Real.pi → (∀ x ∈ Set.Ioo a b, x ∉ s) →
      ∃ c : ℝ, ∀ θ ∈ Set.Ioo a b, f θ = c) ∧
  (∀ θ : ℝ, ∃ l r : ℝ,
    Tendsto f (𝓝[<] θ) (𝓝 l) ∧ Tendsto f (𝓝[>] θ) (𝓝 r) ∧ f θ = (l + r) / 2)

/-- Definitional characterization of `IsEvenPeriodicMidpointStep`. -/
theorem isEvenPeriodicMidpointStep_iff (f : ℝ → ℝ) :
    IsEvenPeriodicMidpointStep f ↔
      Function.Even f ∧ Function.Periodic f (2 * Real.pi) ∧
      (∃ s : Finset ℝ, (∀ b ∈ s, 0 < b ∧ b < Real.pi) ∧
        ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ Real.pi → (∀ x ∈ Set.Ioo a b, x ∉ s) →
          ∃ c : ℝ, ∀ θ ∈ Set.Ioo a b, f θ = c) ∧
      (∀ θ : ℝ, ∃ l r : ℝ,
        Tendsto f (𝓝[<] θ) (𝓝 l) ∧ Tendsto f (𝓝[>] θ) (𝓝 r) ∧ f θ = (l + r) / 2) := by rfl

/-- For `0 < b < π`, `normBasicEvenStep b` satisfies `IsEvenPeriodicMidpointStep`. -/
theorem normBasicEvenStep_isEvenPeriodicMidpointStep {b : ℝ} (hb0 : 0 < b) (hbπ : b < Real.pi) :
    IsEvenPeriodicMidpointStep (normBasicEvenStep b) := by
  refine ⟨even_normBasicEvenStep b, periodic_normBasicEvenStep b, ?_,
    normBasicEvenStep_midpoint hb0 hbπ⟩
  refine ⟨{b}, fun x hx ↦ (Finset.mem_singleton.mp hx) ▸ ⟨hb0, hbπ⟩, fun a c _ _ _ hno ↦ ?_⟩
  by_cases hcb : c ≤ b
  · exact ⟨1 - b / Real.pi, fun θ hθ ↦ by rw [normBasicEvenStep_def,
      basicEvenStep_eq_one_of_abs_lt (abs_le.mpr ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)
        (by rw [abs_of_nonneg (by linarith [hθ.1])]; exact hθ.2.trans_le hcb)]⟩
  · have hba : b ≤ a := by
      by_contra hab; exact hno b ⟨not_le.mp hab, lt_of_not_ge hcb⟩ (Finset.mem_singleton_self b)
    exact ⟨-(b / Real.pi), fun θ hθ ↦ by rw [normBasicEvenStep_def,
      basicEvenStep_eq_zero_of_lt_abs (abs_le.mpr ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)
        (by rw [abs_of_nonneg (by linarith [hθ.1])]; exact hba.trans_lt hθ.1)]; ring⟩

private lemma tendsto_two_pi_sub_nhdsGT_pi :
    Tendsto (fun t : ℝ ↦ 2 * Real.pi - t) (𝓝[>] Real.pi) (𝓝[<] Real.pi) := by
  have hc : ContinuousAt (fun t : ℝ ↦ 2 * Real.pi - t) Real.pi := by fun_prop
  have hct : Tendsto (fun t : ℝ ↦ 2 * Real.pi - t) (𝓝 Real.pi) (𝓝 Real.pi) := by
    simpa only [show 2 * Real.pi - Real.pi = Real.pi by ring] using hc.tendsto
  exact tendsto_nhdsWithin_iff.mpr ⟨hct.mono_left nhdsWithin_le_nhds,
    Filter.eventually_of_mem self_mem_nhdsWithin fun _ ht ↦
      by change 2 * Real.pi - _ < Real.pi; linarith [Set.mem_Ioi.mp ht]⟩

private lemma sorted_partition_on_pi {f : ℝ → ℝ}
    (hf_even : Function.Even f) (hf_per : Function.Periodic f (2 * Real.pi))
    {s : Finset ℝ} (hs : ∀ b ∈ s, 0 < b ∧ b < Real.pi)
    (hf_const : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ Real.pi → (∀ x ∈ Set.Ioo a b, x ∉ s) →
      ∃ c : ℝ, ∀ θ ∈ Set.Ioo a b, f θ = c) :
    ∃ (len : ℕ) (node val : ℕ → ℝ),
      2 ≤ len ∧ (∀ ⦃i j : ℕ⦄, i < len → j < len → i < j → node i < node j) ∧
      (∀ x, (∃ i < len, node i = x) ↔ x = 0 ∨ x = Real.pi ∨ x ∈ s) ∧
      node 0 = 0 ∧ node (len - 1) = Real.pi ∧
      (∀ i, i + 1 < len → ∀ θ ∈ Set.Ioo (node i) (node (i + 1)), f θ = val i) ∧
      (∀ i, i + 1 < len → Tendsto f (𝓝[>] (node i)) (𝓝 (val i)) ∧
        Tendsto f (𝓝[<] (node (i + 1))) (𝓝 (val i))) ∧
      Tendsto f (𝓝[<] 0) (𝓝 (val 0)) ∧ Tendsto f (𝓝[>] Real.pi) (𝓝 (val (len - 2))) := by
  classical
  let L : List ℝ := (insert 0 (insert Real.pi s)).sort (· ≤ ·)
  have hL_sorted : L.SortedLT := Finset.sortedLT_sort _
  let node : ℕ → ℝ := fun i ↦ L.getD i 0
  have hnode_eq (i : ℕ) (hi : i < L.length) : node i = L[i] := List.getD_eq_getElem L 0 hi
  have hL_mem x : x ∈ L ↔ x = 0 ∨ x = Real.pi ∨ x ∈ s := by simp [L]
  have hL_bounds x (hx : x ∈ L) : 0 ≤ x ∧ x ≤ Real.pi := by
    rcases (hL_mem x).mp hx with rfl | rfl | hxs
    exacts [⟨le_rfl, Real.pi_pos.le⟩, ⟨Real.pi_pos.le, le_rfl⟩, ⟨(hs x hxs).1.le, (hs x hxs).2.le⟩]
  obtain ⟨i0, _, hLi0⟩ := List.mem_iff_getElem.mp ((hL_mem 0).mpr (Or.inl rfl))
  obtain ⟨ipi, hipi, hLipi⟩ := List.mem_iff_getElem.mp ((hL_mem Real.pi).mpr (Or.inr (Or.inl rfl)))
  have hL_len : 2 ≤ L.length := by
    have : i0 ≠ ipi := fun h ↦ by subst h; linarith [Real.pi_pos, hLi0, hLipi]
    omega
  have hnode0 : node 0 = 0 := by
    have h0_lt : 0 < L.length := by omega
    have hle : L[0] ≤ L[i0] := hL_sorted.getElem_le_getElem_iff.mpr (Nat.zero_le i0)
    rw [hnode_eq 0 h0_lt]; linarith [(hL_bounds L[0] (List.getElem_mem h0_lt)).1, hLi0]
  have hnode_last : node (L.length - 1) = Real.pi := by
    have hl_lt : L.length - 1 < L.length := by omega
    have hle : L[ipi] ≤ L[L.length - 1] := hL_sorted.getElem_le_getElem_iff.mpr (by omega)
    rw [hnode_eq (L.length - 1) hl_lt]
    linarith [(hL_bounds L[L.length - 1] (List.getElem_mem hl_lt)).2, hLipi]
  have hstrict : ∀ ⦃i j : ℕ⦄, i < L.length → j < L.length → i < j → node i < node j :=
    fun i j hi hj hij ↦ by
      rw [hnode_eq i hi, hnode_eq j hj]; exact hL_sorted.getElem_lt_getElem_iff.mpr hij
  have hex_const (i : ℕ) (hi : i + 1 < L.length) :
      ∃ c : ℝ, ∀ θ ∈ Set.Ioo (node i) (node (i + 1)), f θ = c := by
    have hi_lt : i < L.length := by omega
    refine hf_const (node i) (node (i + 1))
      (hnode_eq i hi_lt ▸ (hL_bounds _ (List.getElem_mem hi_lt)).1) (hstrict hi_lt hi (by omega))
      (hnode_eq (i + 1) hi ▸ (hL_bounds _ (List.getElem_mem hi)).2) fun x hx hxs ↦ ?_
    obtain ⟨j, _, hLj⟩ := List.mem_iff_getElem.mp ((hL_mem x).mpr (Or.inr (Or.inr hxs)))
    rw [hnode_eq i hi_lt, hnode_eq (i + 1) hi] at hx
    have h1 := hL_sorted.getElem_lt_getElem_iff.mp (hLj ▸ hx.1)
    have h2 := hL_sorted.getElem_lt_getElem_iff.mp (hLj ▸ hx.2); omega
  let val : ℕ → ℝ := fun i ↦ if hi : i + 1 < L.length then Classical.choose (hex_const i hi) else 0
  have hval_eq (i : ℕ) (hi : i + 1 < L.length) :
      ∀ θ ∈ Set.Ioo (node i) (node (i + 1)), f θ = val i := fun θ hθ ↦ by
    dsimp only [val]; rw [dite_eq_left hi]; exact Classical.choose_spec (hex_const i hi) θ hθ
  have hlim (i : ℕ) (hi : i + 1 < L.length) :
      Tendsto f (𝓝[>] (node i)) (𝓝 (val i)) ∧ Tendsto f (𝓝[<] (node (i + 1))) (𝓝 (val i)) := by
    have hlt := hstrict (by omega) hi (Nat.lt_succ_self i)
    exact ⟨tendsto_const_nhds.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsGT hlt)
        fun θ hθ ↦ (hval_eq i hi θ hθ).symm),
      tendsto_const_nhds.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsLT hlt)
        fun θ hθ ↦ (hval_eq i hi θ hθ).symm)⟩
  refine ⟨L.length, node, val, hL_len, hstrict, fun x ↦ ?_, hnode0, hnode_last, hval_eq, hlim,
    ?_, ?_⟩
  · rw [← hL_mem x, List.mem_iff_getElem]
    exact ⟨fun ⟨i, hi, h⟩ ↦ ⟨i, hi, hnode_eq i hi ▸ h⟩,
      fun ⟨i, hi, h⟩ ↦ ⟨i, hi, (hnode_eq i hi).symm ▸ h⟩⟩
  · exact ((hnode0 ▸ (hlim 0 (by omega)).1).comp
      (by simpa only [neg_zero] using tendsto_neg_nhdsLT 0)).congr fun t ↦ hf_even t
  · have hlt : Tendsto f (𝓝[<] Real.pi) (𝓝 (val (L.length - 2))) := by
      have h1 := (hlim (L.length - 2) (by omega)).2
      rwa [show L.length - 2 + 1 = L.length - 1 by omega, hnode_last] at h1
    refine (hlt.comp tendsto_two_pi_sub_nhdsGT_pi).congr fun t ↦ ?_
    dsimp only [Function.comp_def]
    rw [show 2 * Real.pi - t = -(t - 2 * Real.pi) by ring, hf_even _, ← hf_per _]; simp

private lemma exists_partition_cell {len : ℕ} {node : ℕ → ℝ} (hlen : 2 ≤ len)
    (h0 : node 0 = 0) (hlast : node (len - 1) = Real.pi) {θ : ℝ}
    (hθ0 : 0 < θ) (hθπ : θ < Real.pi) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ len - 1 ∧ node (j - 1) < θ ∧ θ ≤ node j := by
  classical
  have hex : ∃ j : ℕ, j < len ∧ θ ≤ node j := ⟨len - 1, by omega, hlast ▸ hθπ.le⟩
  set j := Nat.find hex with hj_def
  have hj_spec := hj_def ▸ Nat.find_spec hex
  have hj_pos : 1 ≤ j := by
    by_contra hj0; linarith [h0 ▸ show θ ≤ node 0 by simpa [show j = 0 by omega] using hj_spec.2]
  have hprev_lt : node (j - 1) < θ := by
    by_contra hle; push Not at hle; exact Nat.find_min hex (by omega) ⟨by omega, hle⟩
  exact ⟨j, hj_pos, by omega, hprev_lt, hj_spec.2⟩

/-- **Vacuity lemma for the literal minus-sign condition**: any even, `2π`-periodic, zero-mean
step function satisfying `f(θ) = (1/2) (f(θ+) - f(θ-))` at every discontinuity vanishes
identically on `ℝ`. -/
theorem even_step_literal_mid_diff_eq_zero {f : ℝ → ℝ}
    (hf_even : Function.Even f) (hf_per : Function.Periodic f (2 * Real.pi))
    (hf_step : ∃ s : Finset ℝ, (∀ b ∈ s, 0 < b ∧ b < Real.pi) ∧
      ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ Real.pi → (∀ x ∈ Set.Ioo a b, x ∉ s) →
        ∃ c : ℝ, ∀ θ ∈ Set.Ioo a b, f θ = c)
    (hf_zero : ∫ θ in -Real.pi..Real.pi, f θ = 0)
    (hf_lit : ∀ θ : ℝ, ¬ ContinuousAt f θ → ∃ l r : ℝ,
      Tendsto f (𝓝[<] θ) (𝓝 l) ∧ Tendsto f (𝓝[>] θ) (𝓝 r) ∧ f θ = (r - l) / 2) :
    ∀ θ : ℝ, f θ = 0 := by
  classical
  rcases hf_step with ⟨s, hs, hf_const⟩
  obtain ⟨len, node, val, hlen, _, hnode_mem, hnode0, hnode_last, hval_eq, hlim, _, _⟩ :=
    sorted_partition_on_pi hf_even hf_per hs hf_const
  have hdisc_zero (θ : ℝ) (hdisc : ¬ ContinuousAt f θ) :
      f θ = 0 ∧ ∃ c : ℝ, Tendsto f (𝓝[<] θ) (𝓝 c) ∧ Tendsto f (𝓝[>] θ) (𝓝 c) := by
    have hdisc_neg : ¬ ContinuousAt f (-θ) := fun hc ↦ hdisc <| by
      simpa only [show (f ∘ Neg.neg) = f from funext hf_even] using hc.comp continuousAt_neg
    obtain ⟨l, r, hl, hr, hmid⟩ := hf_lit θ hdisc
    obtain ⟨l', r', hl', hr', hmid'⟩ := hf_lit (-θ) hdisc_neg
    have hlr : l = r := by
      have h1 := tendsto_nhds_unique hl' ((hr.comp (tendsto_neg_nhdsLT θ)).congr hf_even)
      have h2 := tendsto_nhds_unique hr' ((hl.comp (tendsto_neg_nhdsGT θ)).congr hf_even)
      linarith [show (r - l) / 2 = (l - r) / 2 by rw [← hmid, ← hf_even θ, hmid', h1, h2]]
    exact ⟨by linarith, l, hl, hlr ▸ hr⟩
  have hval_adj (i : ℕ) (hi : i + 2 < len) : val i = val (i + 1) := by
    obtain ⟨c, hcl, hcr⟩ := if hc : ContinuousAt f (node (i + 1)) then
      ⟨f (node (i + 1)), hc.continuousWithinAt.tendsto, hc.continuousWithinAt.tendsto⟩ else
      (hdisc_zero _ hc).2
    linarith [tendsto_nhds_unique (hlim i (by omega)).2 hcl,
      tendsto_nhds_unique (hlim (i + 1) hi).1 hcr]
  have hval_all (i : ℕ) (hi : i + 1 < len) : val i = val 0 := by
    induction i with | zero => rfl | succ k ih => exact (hval_adj k hi).symm.trans (ih (by omega))
  let badPos : Finset ℝ := insert 0 (insert Real.pi s)
  let bad : Finset ℝ := badPos ∪ badPos.image Neg.neg
  have h_off_bad : ∀ θ ∈ Set.Icc (-Real.pi) Real.pi, θ ∉ bad → f θ = val 0 := by
    have hpos_case {x : ℝ} (hx : x ∈ Set.Ioo 0 Real.pi) (hx_not : x ∉ s) : f x = val 0 := by
      obtain ⟨j, _, _, hprev_lt, hle⟩ := exists_partition_cell hlen hnode0 hnode_last hx.1 hx.2
      have hlt : x < node j := lt_of_le_of_ne hle fun heq ↦ by
        rcases (hnode_mem x).mp ⟨j, by omega, heq.symm⟩ with h0 | hpi | hxs <;>
          first | linarith [hx.1, hx.2] | exact hx_not hxs
      rw [hval_eq (j - 1) (by omega) x ⟨hprev_lt, by rwa [show (j - 1) + 1 = j by omega]⟩,
        hval_all (j - 1) (by omega)]
    intro θ hθ hnb
    have h0 : θ ≠ 0 := fun h ↦ hnb (by simp [bad, badPos, h])
    have hpi : θ ≠ Real.pi := fun h ↦ hnb (by simp [bad, badPos, h])
    have hnpi : θ ≠ -Real.pi := fun h ↦ hnb (by simp [bad, badPos, h])
    rcases lt_or_gt_of_ne h0 with hneg | hpos
    · rw [← hf_even θ]
      exact hpos_case ⟨by linarith, lt_of_le_of_ne (by linarith [hθ.1]) fun h ↦ hnpi (by linarith)⟩
        fun h ↦ hnb (Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨-θ, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h), by ring⟩))
    · exact hpos_case ⟨hpos, lt_of_le_of_ne hθ.2 hpi⟩ fun h ↦
        hnb (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)))
  have hval0 : val 0 = 0 := by
    have hae : ∀ᵐ θ : ℝ, θ ∈ Set.uIoc (-Real.pi) Real.pi → f θ = val 0 := by
      filter_upwards [show ∀ᵐ θ : ℝ, θ ∉ (bad : Set ℝ) by
        rw [ae_iff]; exact measure_mono_null (fun _ h ↦ by simpa using h)
          (bad.finite_toSet.measure_zero volume)] with θ hnb hmem
      rw [Set.uIoc_of_le (by linarith [Real.pi_pos])] at hmem
      exact h_off_bad θ ⟨hmem.1.le, hmem.2⟩ hnb
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const, smul_eq_mul]
      at hf_zero
    exact (mul_eq_zero.mp (by linarith : 2 * Real.pi * val 0 = 0)).resolve_left (by positivity)
  intro θ; by_cases hcont : ContinuousAt f θ
  · by_contra hne
    obtain ⟨δ, _, hball⟩ := Metric.continuousAt_iff.mp hcont (|f θ|) (abs_pos.mpr hne)
    have hhit_fin : {x ∈ Set.Ioo (θ - δ) (θ + δ) | wrapPi x ∈ (bad : Set ℝ)}.Finite := by
      let zs := Finset.Icc ⌊(θ - δ + Real.pi) / (2 * Real.pi)⌋ ⌊(θ + δ + Real.pi) / (2 * Real.pi)⌋
      refine (zs.finite_toSet.biUnion fun z _ ↦
        bad.finite_toSet.image (fun y ↦ y + (z : ℝ) * (2 * Real.pi))).subset fun x hx ↦ ?_
      simp only [Set.mem_ofPred_eq] at hx
      let z : ℤ := ⌊(x + Real.pi) / (2 * Real.pi)⌋
      exact Set.mem_iUnion₂.mpr ⟨z, Finset.mem_Icc.mpr
        ⟨Int.floor_mono (div_le_div_of_nonneg_right (by linarith [hx.1.1]) (by positivity)),
         Int.floor_mono (div_le_div_of_nonneg_right (by linarith [hx.1.2]) (by positivity))⟩,
        wrapPi x, hx.2, by dsimp only [wrapPi, z]; ring⟩
    obtain ⟨x, hx_Ioo, hx_nhit⟩ :=
      ((Set.Ioo_infinite (by linarith : θ - δ < θ + δ)).sdiff hhit_fin).nonempty
    have hfw0 : f (wrapPi x) = 0 := (h_off_bad (wrapPi x) ⟨(wrapPi_mem_Ico x).1,
      (wrapPi_mem_Ico x).2.le⟩ fun h ↦ hx_nhit ⟨hx_Ioo, h⟩).trans hval0
    have hfx0 : f x = 0 := by
      let k : ℤ := ⌊(x + Real.pi) / (2 * Real.pi)⌋
      rw [show x = wrapPi x + (k : ℝ) * (2 * Real.pi) by dsimp only [wrapPi, k]; ring]
      simpa only [zsmul_eq_mul, hfw0] using hf_per.zsmul k (wrapPi x)
    have hb := hball (x := x)
      (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hx_Ioo.1], by linarith [hx_Ioo.2]⟩)
    rw [hfx0, Real.dist_eq, zero_sub, abs_neg] at hb; exact lt_irrefl _ hb
  · exact (hdisc_zero θ hcont).1

private lemma sum_Icc_sub_succ (val : ℕ → ℝ) (a b : ℕ) (hab : a ≤ b) :
    ∑ j ∈ Finset.Icc (a + 1) b, (val (j - 1) - val j) = val a - val b := by
  induction b with
  | zero => rw [show a = 0 by omega]; simp
  | succ m ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · rw [Finset.sum_Icc_succ_top (by omega), ih (by omega)]; simp only [Nat.add_sub_cancel]; ring

/-- Every zero-mean function `f` satisfying `IsEvenPeriodicMidpointStep f` is a finite linear
combination of `normBasicEvenStep b` (`0 < b < π`) everywhere on `ℝ`. -/
theorem exists_finset_normBasicEvenStep_eq_of_isEvenPeriodicMidpointStep {f : ℝ → ℝ}
    (hf : IsEvenPeriodicMidpointStep f) (hf_zero : ∫ θ in -Real.pi..Real.pi, f θ = 0) :
    ∃ (s : Finset ℝ) (c : ℝ → ℝ),
      (∀ b ∈ s, 0 < b ∧ b < Real.pi) ∧ ∀ θ : ℝ, f θ = ∑ b ∈ s, c b * normBasicEvenStep b θ := by
  classical
  rcases hf with ⟨hf_even, hf_per, ⟨s, hs, hf_const⟩, hf_mid⟩
  obtain ⟨len, node, val, hlen, hstrict, _, hnode0, hnode_last, hval_eq, hlim, hlim_zero_lt,
    hlim_pi_gt⟩ := sorted_partition_on_pi hf_even hf_per hs hf_const
  set r : ℕ := len - 2
  have hf0 : f 0 = val 0 := by
    obtain ⟨l, r0, hl, hr0, _⟩ := hf_mid 0
    linarith [tendsto_nhds_unique hl hlim_zero_lt,
      tendsto_nhds_unique hr0 (hnode0 ▸ (hlim 0 (by omega)).1)]
  have hf_pi : f Real.pi = val r := by
    obtain ⟨l, r0, hl, hr0, _⟩ := hf_mid Real.pi
    have h1 := (hlim r (by omega)).2; rw [show r + 1 = len - 1 by omega, hnode_last] at h1
    linarith [tendsto_nhds_unique hr0 hlim_pi_gt, tendsto_nhds_unique hl h1]
  have hf_node (j : ℕ) (hj1 : 1 ≤ j) (hjr : j ≤ r) : f (node j) = (val (j - 1) + val j) / 2 := by
    obtain ⟨l, r0, hl, hr0, hmid⟩ := hf_mid (node j)
    have h1 := (hlim (j - 1) (by omega)).2; rw [show (j - 1) + 1 = j by omega] at h1
    rw [hmid, tendsto_nhds_unique hl h1, tendsto_nhds_unique hr0 (hlim j (by omega)).1]
  have sum_off_node (j : ℕ) (hj1 : 1 ≤ j) (hjr : j ≤ r + 1) (θ : ℝ) (hθ : θ ∈ Set.Icc 0 Real.pi)
      (hlo : ∀ k ∈ Finset.Icc 1 (j - 1), node k < θ) (hhi : ∀ k ∈ Finset.Icc j r, θ < node k) :
      val r + ∑ k ∈ Finset.Icc 1 r, (val (k - 1) - val k) * basicEvenStep (node k) θ =
        val (j - 1) := by
    have hθ_abs : |θ| ≤ Real.pi := abs_le.mpr ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    have hθ_nn : |θ| = θ := abs_of_nonneg hθ.1
    have hsplit : Finset.Icc 1 r = Finset.Icc 1 (j - 1) ∪ Finset.Icc j r := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hd : Disjoint (Finset.Icc 1 (j - 1)) (Finset.Icc j r) := Finset.disjoint_left.mpr
      fun k h1 h2 ↦ by simp only [Finset.mem_Icc] at h1 h2; omega
    have hleft : ∑ k ∈ Finset.Icc 1 (j - 1), (val (k - 1) - val k) *
        basicEvenStep (node k) θ = 0 := Finset.sum_eq_zero fun k hk ↦ by
      rw [basicEvenStep_eq_zero_of_lt_abs hθ_abs (by rw [hθ_nn]; exact hlo k hk), mul_zero]
    have hright : ∑ k ∈ Finset.Icc j r, (val (k - 1) - val k) * basicEvenStep (node k) θ =
        val (j - 1) - val r := by
      rw [Finset.sum_congr rfl fun k hk ↦ by
          rw [basicEvenStep_eq_one_of_abs_lt hθ_abs (by rw [hθ_nn]; exact hhi k hk), mul_one],
        show Finset.Icc j r = Finset.Icc ((j - 1) + 1) r by rw [Nat.sub_add_cancel hj1],
        sum_Icc_sub_succ val (j - 1) r (by omega)]
    rw [hsplit, Finset.sum_union hd, hleft, zero_add, hright]; ring
  have hf_Icc (θ : ℝ) (hθ : θ ∈ Set.Icc 0 Real.pi) :
      f θ = val r + ∑ j ∈ Finset.Icc 1 r, (val (j - 1) - val j) * basicEvenStep (node j) θ := by
    have hθ_abs : |θ| ≤ Real.pi := abs_le.mpr ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    have hθ_nn : |θ| = θ := abs_of_nonneg hθ.1
    rcases eq_or_lt_of_le hθ.1 with rfl | hθ_pos
    · rw [hf0, sum_off_node 1 le_rfl (by omega) 0 hθ (fun _ hk ↦ by simp at hk) fun k hk ↦ by
        have hk' := Finset.mem_Icc.mp hk; rw [← hnode0]
        exact hstrict (by omega) (by omega) (by omega)]
    · rcases eq_or_lt_of_le hθ.2 with rfl | hθ_lt_pi
      · refine hf_pi.trans (sum_off_node (r + 1) (by omega) le_rfl Real.pi hθ ?_ ?_).symm
        · intro k hk; have hk' := Finset.mem_Icc.mp hk
          rw [← hnode_last]; exact hstrict (by omega) (by omega) (by omega)
        · intro k hk; simp only [Finset.mem_Icc] at hk; omega
      · obtain ⟨j, hj1, hj_le, hprev_lt, hθ_le⟩ :=
          exists_partition_cell hlen hnode0 hnode_last hθ_pos hθ_lt_pi
        rcases eq_or_lt_of_le hθ_le with hθ_eq | hθ_lt
        · have hj_le_r : j ≤ r := by
            by_contra hgt
            have hpi : θ = Real.pi := by rw [hθ_eq, show j = len - 1 by omega, hnode_last]
            linarith
          have hsplit : Finset.Icc 1 r = Finset.Ico 1 j ∪ insert j (Finset.Ioc j r) := by
            ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico, Finset.mem_insert,
              Finset.mem_Ioc]; omega
          have hd : Disjoint (Finset.Ico 1 j) (insert j (Finset.Ioc j r)) :=
            Finset.disjoint_left.mpr fun k h1 h2 ↦ by
              simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_Ioc] at h1 h2; omega
          have hleft : ∑ k ∈ Finset.Ico 1 j, (val (k - 1) - val k) *
              basicEvenStep (node k) (node j) = 0 := Finset.sum_eq_zero fun k hk ↦ by
            have hk' := Finset.mem_Ico.mp hk
            have hlt : node k < |node j| := by
              rw [← hθ_eq, hθ_nn, hθ_eq]; exact hstrict (by omega) (by omega) hk'.2
            rw [basicEvenStep_eq_zero_of_lt_abs (by rwa [← hθ_eq]) hlt, mul_zero]
          have hright : ∑ k ∈ Finset.Ioc j r, (val (k - 1) - val k) *
              basicEvenStep (node k) (node j) = val j - val r := by
            rw [show Finset.Ioc j r = Finset.Icc (j + 1) r by
                ext k; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega,
              Finset.sum_congr rfl fun k hk ↦ ?_, sum_Icc_sub_succ val j r hj_le_r]
            have hk' := Finset.mem_Icc.mp hk
            have hlt : |node j| < node k := by
              rw [← hθ_eq, hθ_nn, hθ_eq]; exact hstrict (by omega) (by omega) hk'.1
            rw [basicEvenStep_eq_one_of_abs_lt (by rwa [← hθ_eq]) hlt, mul_one]
          have hmid_val : (val (j - 1) - val j) * basicEvenStep (node j) (node j) =
              (val (j - 1) - val j) / 2 := by
            rw [basicEvenStep_eq_half_of_abs_eq (by rwa [← hθ_eq]) (by rw [← hθ_eq, hθ_nn])]; ring
          rw [hθ_eq, hf_node j hj1 hj_le_r, hsplit, Finset.sum_union hd,
            Finset.sum_insert (by simp), hleft, zero_add, hmid_val, hright]; ring
        · rw [hval_eq (j - 1) (by omega) θ ⟨hprev_lt, by rwa [show (j - 1) + 1 = j by omega]⟩]
          refine (sum_off_node j hj1 (by omega) θ hθ (fun k hk ↦ ?_) (fun k hk ↦ ?_)).symm
          · have hk' := Finset.mem_Icc.mp hk; rcases eq_or_lt_of_le hk'.2 with rfl | hlt
            exacts [hprev_lt, (hstrict (by omega) (by omega) hlt).trans hprev_lt]
          · have hk' := Finset.mem_Icc.mp hk; rcases eq_or_lt_of_le hk'.1 with rfl | hlt
            exacts [hθ_lt, hθ_lt.trans (hstrict (by omega) (by omega) hlt)]
  let h : ℝ → ℝ :=
    fun θ ↦ val r + ∑ j ∈ Finset.Icc 1 r, (val (j - 1) - val j) * basicEvenStep (node j) θ
  have hf_eq_h (θ : ℝ) : f θ = h θ := by
    have h_per : Function.Periodic h (2 * Real.pi) := fun x ↦ by
      dsimp only [h]; congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [periodic_basicEvenStep]
    have hwrap : f (wrapPi θ) = h (wrapPi θ) := by
      rcases le_total (wrapPi θ) 0 with hx0 | hx0
      · rw [← hf_even (wrapPi θ), show h (wrapPi θ) = h (-(wrapPi θ)) by
          dsimp only [h]; congr 1
          exact Finset.sum_congr rfl fun j _ ↦ by rw [even_basicEvenStep (node j)]]
        exact hf_Icc (-(wrapPi θ)) ⟨by linarith, by linarith [(wrapPi_mem_Ico θ).1]⟩
      · exact hf_Icc (wrapPi θ) ⟨hx0, (wrapPi_mem_Ico θ).2.le⟩
    let k : ℤ := ⌊(θ + Real.pi) / (2 * Real.pi)⌋
    rw [show θ = wrapPi θ + (k : ℝ) * (2 * Real.pi) by dsimp only [wrapPi, k]; ring]
    simpa only [zsmul_eq_mul] using
      ((hf_per.zsmul k (wrapPi θ)).trans hwrap).trans (h_per.zsmul k (wrapPi θ)).symm
  have hLj_bounds (j : ℕ) (hj : j ∈ Finset.Icc 1 r) : 0 < node j ∧ node j < Real.pi := by
    have := Finset.mem_Icc.mp hj
    exact ⟨hnode0 ▸ hstrict (by omega) (by omega) (by omega),
      hnode_last ▸ hstrict (by omega) (by omega) (by omega)⟩
  have hval_r : val r = -∑ j ∈ Finset.Icc 1 r, (val (j - 1) - val j) * (node j / Real.pi) := by
    have hi_fn : ∀ j ∈ Finset.Icc 1 r, IntervalIntegrable
        (fun θ ↦ (val (j - 1) - val j) * basicEvenStep (node j) θ) volume (-Real.pi) Real.pi :=
      fun j hj ↦ (intervalIntegrable_basicEvenStep
        (hLj_bounds j hj).1.le (hLj_bounds j hj).2.le).const_mul _
    have hi_sum : IntervalIntegrable (fun θ ↦ ∑ j ∈ Finset.Icc 1 r,
        (val (j - 1) - val j) * basicEvenStep (node j) θ) volume (-Real.pi) Real.pi := by
      rw [show (fun θ ↦ ∑ j ∈ Finset.Icc 1 r, (val (j - 1) - val j) * basicEvenStep (node j) θ) =
          ∑ j ∈ Finset.Icc 1 r, fun θ ↦ (val (j - 1) - val j) * basicEvenStep (node j) θ by
        ext θ; simp]
      exact IntervalIntegrable.sum (Finset.Icc 1 r) hi_fn
    have h0 := (intervalIntegral.integral_congr fun θ _ ↦ hf_eq_h θ).symm.trans hf_zero
    dsimp only [h] at h0
    rw [intervalIntegral.integral_add intervalIntegrable_const hi_sum,
      intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_finsetSum hi_fn,
      Finset.sum_congr rfl fun j hj ↦ by
        rw [intervalIntegral.integral_const_mul,
          integral_basicEvenStep (hLj_bounds j hj).1.le (hLj_bounds j hj).2.le]] at h0
    have h1 := congrArg (· / (2 * Real.pi)) (by linarith : 2 * Real.pi * val r =
      -∑ j ∈ Finset.Icc 1 r, (val (j - 1) - val j) * (2 * node j))
    simp only [mul_div_cancel_left₀ _ (by positivity : (2 * Real.pi : ℝ) ≠ 0)] at h1
    rw [h1, neg_div, Finset.sum_div]
    exact congrArg Neg.neg (Finset.sum_congr rfl fun j _ ↦ by field_simp [Real.pi_ne_zero])
  have hf_norm_idx (θ : ℝ) :
      f θ = ∑ j ∈ Finset.Icc 1 r, (val (j - 1) - val j) * normBasicEvenStep (node j) θ := by
    rw [hf_eq_h θ]; dsimp only [h]; rw [hval_r, neg_add_eq_sub, sub_eq_iff_eq_add]
    simp_rw [normBasicEvenStep_def, mul_sub, Finset.sum_sub_distrib]; ring
  let c : ℝ → ℝ := fun b ↦ ∑ j ∈ Finset.Icc 1 r, if node j = b then val (j - 1) - val j else 0
  have hinj : Set.InjOn node ↑(Finset.Icc 1 r) := fun j₁ hj₁ j₂ hj₂ heq ↦ by
    have h1 := (Finset.mem_Icc.mp hj₁).2; have h2 := (Finset.mem_Icc.mp hj₂).2
    rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
    exacts [absurd heq (hstrict (by omega) (by omega) hlt).ne, rfl,
      absurd heq.symm (hstrict (by omega) (by omega) hgt).ne]
  refine ⟨(Finset.Icc 1 r).image node, c, fun b hb ↦ ?_, fun θ ↦ ?_⟩
  · rcases Finset.mem_image.mp hb with ⟨j, hj, rfl⟩; exact hLj_bounds j hj
  · rw [Finset.sum_image hinj, hf_norm_idx θ]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hcj : c (node j) = val (j - 1) - val j := by
      dsimp only [c]
      rw [Finset.sum_eq_single j (fun k hk hne ↦ ite_eq_right fun h ↦ hne (hinj hk hj h))
        (fun h ↦ absurd hj h), ite_eq_left rfl]
    rw [hcj]

/-- Any zero-mean function satisfying `IsEvenPeriodicMidpointStep` is interval integrable on
`[-π, π]`. -/
theorem intervalIntegrable_of_isEvenPeriodicMidpointStep {f : ℝ → ℝ}
    (hf : IsEvenPeriodicMidpointStep f) (hf_zero : ∫ θ in -Real.pi..Real.pi, f θ = 0) :
    IntervalIntegrable f volume (-Real.pi) Real.pi := by
  obtain ⟨s, c, hs, hdecomp⟩ :=
    exists_finset_normBasicEvenStep_eq_of_isEvenPeriodicMidpointStep hf hf_zero
  rw [show f = ∑ b ∈ s, fun θ ↦ c b * normBasicEvenStep b θ by ext θ; simp [hdecomp]]
  exact IntervalIntegrable.sum s fun b hb ↦
    (intervalIntegrable_normBasicEvenStep (hs b hb).1.le (hs b hb).2.le).const_mul _

/-- **Repaired Theorem 8 (Even step-function Arithmetic Fourier Transform)**: for any even,
`2π`-periodic step function `f` with zero mean on `[-π, π]` satisfying `f(θ) = (1/2) (f(θ-) +
f(θ+))` at every `θ`, the Davenport AFT partial sums converge to `fourierCosCoeffTwoPi f n`. -/
theorem theorem8_even_step_aft {f : ℝ → ℝ}
    (hf : IsEvenPeriodicMidpointStep f) (hf_zero : ∫ θ in -Real.pi..Real.pi, f θ = 0)
    (n : ℕ+) :
    Tendsto
      (fun K : ℕ ↦ ∑ k ∈ Finset.Icc 1 K,
        ((ArithmeticFunction.moebius k : ℝ) / ((k : ℝ) * (n : ℝ))) *
          ∑ m ∈ Finset.range (k * (n : ℕ)),
            f (2 * Real.pi * (m : ℝ) / ((k : ℝ) * (n : ℝ))))
      Filter.atTop (𝓝 (fourierCosCoeffTwoPi f n)) := by
  classical
  obtain ⟨s, c, hs, hdecomp⟩ :=
    exists_finset_normBasicEvenStep_eq_of_isEvenPeriodicMidpointStep hf hf_zero
  have hsum_lim : Tendsto (fun K : ℕ ↦ ∑ b ∈ s, c b * ∑ k ∈ Finset.Icc 1 K,
        ((ArithmeticFunction.moebius k : ℝ) / ((k : ℝ) * (n : ℝ))) *
          ∑ m ∈ Finset.range (k * (n : ℕ)),
            normBasicEvenStep b (2 * Real.pi * (m : ℝ) / ((k : ℝ) * (n : ℝ))))
      Filter.atTop (𝓝 (∑ b ∈ s, c b * fourierCosCoeffTwoPi (normBasicEvenStep b) n)) := by
    clear hdecomp; induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      have ha_mem := Finset.mem_insert_self a s
      have ha_lim := (theorem8_basicEvenStep (hs a ha_mem).1 (hs a ha_mem).2 n).const_mul (c a)
      rw [← fourierCosCoeffTwoPi_normBasicEvenStep (hs a ha_mem).1.le (hs a ha_mem).2.le n]
        at ha_lim
      exact ha_lim.add (ih fun b hb ↦ hs b (Finset.mem_insert_of_mem hb))
  have h_lhs (K : ℕ) : (∑ b ∈ s, c b * ∑ k ∈ Finset.Icc 1 K,
        ((ArithmeticFunction.moebius k : ℝ) / ((k : ℝ) * (n : ℝ))) *
          ∑ m ∈ Finset.range (k * (n : ℕ)),
            normBasicEvenStep b (2 * Real.pi * (m : ℝ) / ((k : ℝ) * (n : ℝ)))) =
      ∑ k ∈ Finset.Icc 1 K, ((ArithmeticFunction.moebius k : ℝ) / ((k : ℝ) * (n : ℝ))) *
        ∑ m ∈ Finset.range (k * (n : ℕ)), f (2 * Real.pi * (m : ℝ) / ((k : ℝ) * (n : ℝ))) := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ ↦ by
      simp_rw [mul_left_comm (c _)]; rw [← Finset.mul_sum, hdecomp]
  have h_rhs :
      ∑ b ∈ s, c b * fourierCosCoeffTwoPi (normBasicEvenStep b) n = fourierCosCoeffTwoPi f n := by
    have hf_cos : (fun θ ↦ f θ * Real.cos (((n : ℕ) : ℝ) * θ)) =
        fun θ ↦ ∑ b ∈ s, c b * (normBasicEvenStep b θ * Real.cos (((n : ℕ) : ℝ) * θ)) := by
      ext θ; rw [hdecomp θ, Finset.sum_mul]; exact Finset.sum_congr rfl fun b _ ↦ by ring
    rw [fourierCosCoeffTwoPi_def, hf_cos, intervalIntegral.integral_finsetSum fun b hb ↦
        (normBasicEvenStep_mul_cos_intervalIntegrable (hs b hb).1.le
          (hs b hb).2.le n).const_mul _,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ ↦ by
      rw [intervalIntegral.integral_const_mul, fourierCosCoeffTwoPi_def]; ring
  simp_rw [h_lhs] at hsum_lim; rwa [h_rhs] at hsum_lim

/-- Non-vacuity witness for `theorem8_even_step_aft` on `normBasicEvenStep (π / 3)`: verifies
`IsEvenPeriodicMidpointStep`, zero mean on `[-π, π]`, exact Fourier cosine coefficients
`(2 / (n * π)) * sin (n * π / 3)`, and AFT convergence (at `n = 1`, `√3 / π`). -/
theorem normBasicEvenStep_pi_div_three_witness :
    IsEvenPeriodicMidpointStep (normBasicEvenStep (Real.pi / 3)) ∧
      (∫ θ in -Real.pi..Real.pi, normBasicEvenStep (Real.pi / 3) θ = 0) ∧
      (∀ n : ℕ+,
        fourierCosCoeffTwoPi (normBasicEvenStep (Real.pi / 3)) n =
          (2 / ((n : ℝ) * Real.pi)) * Real.sin ((n : ℝ) * (Real.pi / 3)) ∧
        Tendsto
          (fun K : ℕ ↦ ∑ k ∈ Finset.Icc 1 K,
            ((ArithmeticFunction.moebius k : ℝ) / ((k : ℝ) * (n : ℝ))) *
              ∑ m ∈ Finset.range (k * (n : ℕ)),
                normBasicEvenStep (Real.pi / 3)
                  (2 * Real.pi * (m : ℝ) / ((k : ℝ) * (n : ℝ))))
          Filter.atTop (𝓝 (fourierCosCoeffTwoPi (normBasicEvenStep (Real.pi / 3)) n))) ∧
      fourierCosCoeffTwoPi (normBasicEvenStep (Real.pi / 3)) 1 = Real.sqrt 3 / Real.pi := by
  have hb0 : (0 : ℝ) < Real.pi / 3 := by positivity
  have hbπ : Real.pi / 3 < Real.pi := by linarith [Real.pi_pos]
  have his := normBasicEvenStep_isEvenPeriodicMidpointStep hb0 hbπ
  have hzero := integral_normBasicEvenStep_zero hb0.le hbπ.le
  have h1 := fourierCosCoeffTwoPi_normBasicEvenStep hb0.le hbπ.le 1
  simp only [PNat.val_ofNat, Nat.cast_one, one_mul, Real.sin_pi_div_three] at h1
  exact ⟨his, hzero, fun n ↦ ⟨fourierCosCoeffTwoPi_normBasicEvenStep hb0.le hbπ.le n,
    theorem8_even_step_aft his hzero n⟩, by rw [h1]; ring⟩

/-- Explicit counterexample showing `normBasicEvenStep (π / 3)` violates the literal minus-sign
discontinuity condition `f(θ) = (1/2) (f(θ+) - f(θ-))` of Theorem 8 `(ii)` (`main.tex` line 770)
at `θ = π / 3` (where `f(π/3) = 1/6 ≠ -1/2 = (f(π/3+) - f(π/3-))/2`) as well as globally. -/
theorem normBasicEvenStep_pi_div_three_not_literal_mid_diff :
    ¬ (∀ θ : ℝ, ¬ ContinuousAt (normBasicEvenStep (Real.pi / 3)) θ → ∃ l r : ℝ,
      Tendsto (normBasicEvenStep (Real.pi / 3)) (𝓝[<] θ) (𝓝 l) ∧
        Tendsto (normBasicEvenStep (Real.pi / 3)) (𝓝[>] θ) (𝓝 r) ∧
        normBasicEvenStep (Real.pi / 3) θ = (r - l) / 2) ∧
      (∃ l r : ℝ, ¬ ContinuousAt (normBasicEvenStep (Real.pi / 3)) (Real.pi / 3) ∧
        Tendsto (normBasicEvenStep (Real.pi / 3)) (𝓝[<] (Real.pi / 3)) (𝓝 l) ∧
        Tendsto (normBasicEvenStep (Real.pi / 3)) (𝓝[>] (Real.pi / 3)) (𝓝 r) ∧
        normBasicEvenStep (Real.pi / 3) (Real.pi / 3) ≠ (r - l) / 2) := by
  have hb0 : (0 : ℝ) < Real.pi / 3 := by positivity
  have hbπ : Real.pi / 3 < Real.pi := by linarith [Real.pi_pos]
  obtain ⟨s, hs, hf_const⟩ := (normBasicEvenStep_isEvenPeriodicMidpointStep hb0 hbπ).2.2.1
  have hl : Tendsto (normBasicEvenStep (Real.pi / 3)) (𝓝[<] (Real.pi / 3))
      (𝓝 (1 - (Real.pi / 3) / Real.pi)) := by
    obtain ⟨hl', _⟩ := basicEvenStep_midpoint_pos_jump hb0 hbπ
      (wrapPi_eq_self_of_mem_Ico ⟨by linarith, hbπ⟩)
    exact (hl'.sub_const _).congr fun x ↦ (normBasicEvenStep_def _ x).symm
  have hr : Tendsto (normBasicEvenStep (Real.pi / 3)) (𝓝[>] (Real.pi / 3))
      (𝓝 (0 - (Real.pi / 3) / Real.pi)) := by
    obtain ⟨_, hr', _⟩ := basicEvenStep_midpoint_pos_jump hb0 hbπ
      (wrapPi_eq_self_of_mem_Ico ⟨by linarith, hbπ⟩)
    exact (hr'.sub_const _).congr fun x ↦ (normBasicEvenStep_def _ x).symm
  have hval_at :
      normBasicEvenStep (Real.pi / 3) (Real.pi / 3) = 1 / 2 - (Real.pi / 3) / Real.pi := by
    rw [normBasicEvenStep_def,
      basicEvenStep_eq_half_of_abs_eq (abs_le.mpr ⟨by linarith, hbπ.le⟩) (abs_of_pos hb0)]
  have hdisc : ¬ ContinuousAt (normBasicEvenStep (Real.pi / 3)) (Real.pi / 3) := fun hc ↦ by
    have h1 := tendsto_nhds_unique (hc.tendsto.mono_left nhdsWithin_le_nhds) hl
    have h2 := tendsto_nhds_unique (hc.tendsto.mono_left nhdsWithin_le_nhds) hr
    linarith
  refine ⟨fun hlit ↦ ?_, ⟨1 - (Real.pi / 3) / Real.pi, 0 - (Real.pi / 3) / Real.pi, hdisc, hl, hr,
    by rw [hval_at]; field_simp [Real.pi_ne_zero]; norm_num⟩⟩
  have hz := even_step_literal_mid_diff_eq_zero (even_normBasicEvenStep _)
    (periodic_normBasicEvenStep _) ⟨s, hs, hf_const⟩
    (integral_normBasicEvenStep_zero hb0.le hbπ.le) hlit 0
  rw [normBasicEvenStep_def, basicEvenStep_eq_one_of_abs_lt (by simpa using Real.pi_pos.le)
    (by simpa using hb0)] at hz
  have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp at hz
  linarith [Real.pi_pos]

/-! ### Section 9: Tufts–Sadasiv Delay-Line Filter Bank AFT -/

/-- The `k`-th delay-line filter output `s_k(t) = k⁻¹ ∑_{m=0}^{k-1} F(t - m / k)`. -/
@[expose] noncomputable def delayLineFilter (F : ℝ → ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  (k : ℝ)⁻¹ * ∑ m ∈ Finset.range k, F (t - (m : ℝ) / (k : ℝ))

/-- Definitional unfolding of `delayLineFilter`. -/
theorem delayLineFilter_def (F : ℝ → ℝ) (k : ℕ) (t : ℝ) :
    delayLineFilter F k t = (k : ℝ)⁻¹ * ∑ m ∈ Finset.range k, F (t - (m : ℝ) / (k : ℝ)) := rfl

/-- At `k = 0`, `delayLineFilter` vanishes. -/
@[simp, grind =]
theorem delayLineFilter_zero (F : ℝ → ℝ) (t : ℝ) : delayLineFilter F 0 t = 0 := by
  simp [delayLineFilter_def]

/-- For a `1`-periodic signal `F`, `delayLineFilter F k t` equals `samplingAvg F k t`. -/
theorem delayLineFilter_eq_samplingAvg {F : ℝ → ℝ} (hper : Function.Periodic F 1)
    (k : ℕ) (t : ℝ) : delayLineFilter F k t = samplingAvg F k t := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    have hsplit : Finset.range k = insert 0 (Finset.Ico 1 k) := by
      ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [delayLineFilter_def, samplingAvg_eq_range hper k t, hsplit, Finset.sum_insert (by simp),
      Finset.sum_insert (by simp)]
    simp only [Nat.cast_zero, zero_div, sub_zero, add_zero]; congr 2
    refine Finset.sum_bij (fun m _ ↦ k - m)
      (fun m hm ↦ by simp only [Finset.mem_Ico] at hm ⊢; omega)
      (fun _ ha _ hb h ↦ by simp only [Finset.mem_Ico] at ha hb; omega)
      (fun m hm ↦ by simp only [Finset.mem_Ico] at hm; exact ⟨k - m,
        Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩)
      fun m hm ↦ by
        simp only [Finset.mem_Ico] at hm
        rw [show t - (m : ℝ) / (k : ℝ) = (t + ((k - m : ℕ) : ℝ) / (k : ℝ)) - 1 by
          rw [Nat.cast_sub hm.2.le]; field_simp [hk0]; ring]
        simpa only [sub_add_cancel] using (hper ((t + ((k - m : ℕ) : ℝ) / (k : ℝ)) - 1)).symm

/-- The `n`-th cosine-phase harmonic mode `A n * cos(2π n t + θ n)`. -/
@[expose] noncomputable def harmonicMode (A θ : ℕ → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  A n * Real.cos (2 * Real.pi * (n : ℝ) * t + θ n)

/-- Definitional unfolding of `harmonicMode`. -/
theorem harmonicMode_def (A θ : ℕ → ℝ) (n : ℕ) (t : ℝ) :
    harmonicMode A θ n t = A n * Real.cos (2 * Real.pi * (n : ℝ) * t + θ n) := rfl

/-- Finite-harmonic zero-mean `1`-periodic signal `F(t) = ∑_{n=1}^N A_n cos(2π n t + θ_n)`. -/
@[expose] noncomputable def harmonicSignal (N : ℕ) (A θ : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, harmonicMode A θ n t

/-- Definitional unfolding of `harmonicSignal`. -/
theorem harmonicSignal_def (N : ℕ) (A θ : ℕ → ℝ) (t : ℝ) :
    harmonicSignal N A θ t = ∑ n ∈ Finset.Icc 1 N, harmonicMode A θ n t := rfl

/-- Each harmonic mode `harmonicMode A θ n` is `1`-periodic. -/
theorem periodic_harmonicMode (A θ : ℕ → ℝ) (n : ℕ) :
    Function.Periodic (harmonicMode A θ n) 1 := fun t ↦ by
  dsimp only [harmonicMode]
  rw [show 2 * Real.pi * (n : ℝ) * (t + 1) + θ n =
      (2 * Real.pi * (n : ℝ) * t + θ n) + (n : ℕ) * (2 * Real.pi) by ring,
    Real.cos_add_nat_mul_two_pi]

/-- Every finite-harmonic signal `harmonicSignal N A θ` is `1`-periodic. -/
theorem periodic_harmonicSignal (N : ℕ) (A θ : ℕ → ℝ) :
    Function.Periodic (harmonicSignal N A θ) 1 := fun t ↦
  Finset.sum_congr rfl fun n _ ↦ periodic_harmonicMode A θ n t

private lemma cos_eq_re_exp (x : ℝ) : Real.cos x = (Complex.exp ((x : ℂ) * Complex.I)).re := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, Complex.ofReal_im,
    Complex.I_im]; ring

/-- Delay-line filter action on a single harmonic mode via `lemma1_sum_roots_of_unity_range`:
`delayLineFilter (harmonicMode A θ n) k t = if k ∣ n then harmonicMode A θ n t else 0` (`k ≥ 1`). -/
theorem delayLineFilter_harmonicMode (A θ : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) (t : ℝ) :
    delayLineFilter (harmonicMode A θ n) k t = if k ∣ n then harmonicMode A θ n t else 0 := by
  rw [delayLineFilter_def]; simp_rw [harmonicMode_def]
  let z : ℂ := Complex.exp (((2 * Real.pi * (n : ℝ) * t + θ n : ℝ) : ℂ) * Complex.I)
  have hcos_re (m : ℕ) : Real.cos (2 * Real.pi * (n : ℝ) * (t - (m : ℝ) / (k : ℝ)) + θ n) =
      (z * Complex.exp
        (Complex.I * ((-(n : ℤ)) : ℂ) * (2 * Real.pi * (m : ℂ) / (k : ℂ)))).re := by
    rw [cos_eq_re_exp, ← Complex.exp_add]; congr 2; push_cast; ring
  have hsum_cos : (∑ m ∈ Finset.range k,
        Real.cos (2 * Real.pi * (n : ℝ) * (t - (m : ℝ) / (k : ℝ)) + θ n)) =
      (z * ∑ m ∈ Finset.range k, Complex.exp
        (Complex.I * ((-(n : ℤ)) : ℂ) * (2 * Real.pi * (m : ℂ) / (k : ℂ)))).re := by
    simp_rw [hcos_re, Finset.mul_sum, ← Complex.re_sum]
  have hroots := lemma1_sum_roots_of_unity_range hk (-(n : ℤ))
  have hz_re : z.re = Real.cos (2 * Real.pi * (n : ℝ) * t + θ n) := (cos_eq_re_exp _).symm
  rw [show (k : ℝ)⁻¹ * ∑ m ∈ Finset.range k,
        A n * Real.cos (2 * Real.pi * (n : ℝ) * (t - (m : ℝ) / (k : ℝ)) + θ n) =
      (k : ℝ)⁻¹ * A n * ∑ m ∈ Finset.range k,
        Real.cos (2 * Real.pi * (n : ℝ) * (t - (m : ℝ) / (k : ℝ)) + θ n) by
    rw [← Finset.mul_sum]; ring, hsum_cos]
  simp only [Int.cast_neg, Int.cast_natCast] at hroots ⊢
  simp only [hroots, dvd_neg, Int.ofNat_dvd]
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  split_ifs with hkn
  · simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero]
    rw [hz_re]; field_simp [hk0]
  · simp

/-- Delay-line filter action on a finite-harmonic signal `harmonicSignal N A θ`. -/
theorem delayLineFilter_harmonicSignal (N : ℕ) (A θ : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    delayLineFilter (harmonicSignal N A θ) k t =
      ∑ n ∈ Finset.Icc 1 N, if k ∣ n then harmonicMode A θ n t else 0 := by
  rw [delayLineFilter_def, show (∑ m ∈ Finset.range k, harmonicSignal N A θ
      (t - (m : ℝ) / (k : ℝ))) = ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.range k,
      harmonicMode A θ n (t - (m : ℝ) / (k : ℝ)) by simp only [harmonicSignal_def]; exact sum_comm,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun n _ ↦ by
    rw [← delayLineFilter_def, delayLineFilter_harmonicMode A θ hk n t]

/-- **Equation (21)**: for `harmonicSignal N A θ`, all delay-line outputs with `k > N` vanish. -/
theorem delayLineFilter_harmonicSignal_eq_zero_of_gt (N : ℕ) (A θ : ℕ → ℝ)
    {k : ℕ} (hk : N < k) (t : ℝ) : delayLineFilter (harmonicSignal N A θ) k t = 0 := by
  rw [delayLineFilter_harmonicSignal N A θ (by omega) t]
  exact Finset.sum_eq_zero fun n hn ↦ by
    have h := Finset.mem_Icc.mp hn; simp [Nat.not_dvd_of_pos_of_lt h.1 (h.2.trans_lt hk)]

private def pnatIcc (N : ℕ) : Finset ℕ+ :=
  (Finset.Icc 1 N).attach.map
    ({ toFun := fun m ↦ ⟨m.1, (Finset.mem_Icc.mp m.2).1⟩,
       inj' := fun _ _ h ↦ Subtype.ext (congrArg PNat.val h) } : ↥(Finset.Icc 1 N) ↪ ℕ+)

private lemma mem_pnatIcc_iff {N : ℕ} {k : ℕ+} : k ∈ pnatIcc N ↔ (k : ℕ) ≤ N := by
  simp only [pnatIcc, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists, Finset.mem_Icc]
  exact ⟨fun ⟨_, ⟨_, hmN⟩, hmk⟩ ↦ hmk ▸ hmN, fun hkN ↦ ⟨k, ⟨k.2, hkN⟩, Subtype.ext rfl⟩⟩

/-- **Tufts–Sadasiv finite-harmonic AFT (`HasSum` form)**: for any `1 ≤ n ≤ N`, the `n`-th
harmonic mode is recovered by `HasSum (fun k : ℕ+ ↦ μ(k) * delayLineFilter F (k * n) t)`. -/
theorem section9_tufts_sadasiv_aft_hasSum (N : ℕ) (A θ : ℕ → ℝ)
    {n : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N) (t : ℝ) :
    HasSum (fun k : ℕ+ ↦ (ArithmeticFunction.moebius (k : ℕ) : ℝ) *
        delayLineFilter (harmonicSignal N A θ) ((k : ℕ) * n) t)
      (A n * Real.cos (2 * Real.pi * (n : ℝ) * t + θ n)) := by
  let c : ℕ+ → ℂ := fun m ↦ if (m : ℕ) ≤ N then ((harmonicMode A θ (m : ℕ) t : ℝ) : ℂ) else 0
  let b : ℕ+ → ℂ := fun m ↦ ((delayLineFilter (harmonicSignal N A θ) (m : ℕ) t : ℝ) : ℂ)
  have hc_sum : Summable (fun k : ℕ+ ↦ (k : ℝ) * ‖c k‖) :=
    summable_of_ne_finset_zero (s := pnatIcc N) fun k hk ↦ by simp [c, mem_pnatIcc_iff.not.mp hk]
  have hb : ∀ m : ℕ+, HasSum (fun k : ℕ+ ↦ c (k * m)) (b m) := fun m ↦ by
    have hsum_eq : ∑ k ∈ pnatIcc N, c (k * m) = b m := by
      dsimp only [b]
      rw [delayLineFilter_harmonicSignal N A θ (k := (m : ℕ)) m.2 t, Complex.ofReal_sum]
      refine Finset.sum_bij_ne_zero (fun k _ _ ↦ ((k * m : ℕ+) : ℕ))
        (fun k _ hk ↦ Finset.mem_Icc.mpr ⟨(k * m).2, by
          by_contra h; exact hk (by dsimp only [c]; rw [ite_eq_right h])⟩)
        (fun _ _ _ _ _ _ h ↦ PNat.coe_injective (Nat.eq_of_mul_eq_mul_right m.2 h))
        (fun j hj hj_ne ↦ by
          obtain ⟨q, hq⟩ : (m : ℕ) ∣ j := by by_contra h; exact hj_ne (by simp [h])
          have hq_pos : 0 < q := by
            by_contra hq0; have := (Finset.mem_Icc.mp hj).1
            rw [show q = 0 by omega, mul_zero] at hq; omega
          have hqm : ((⟨q, hq_pos⟩ * m : ℕ+) : ℕ) = j := by change q * (m : ℕ) = j; linarith
          refine ⟨⟨q, hq_pos⟩, mem_pnatIcc_iff.mpr ((Nat.le_mul_of_pos_left q m.2).trans
            (hq ▸ (Finset.mem_Icc.mp hj).2)), fun hc0 ↦ hj_ne ?_, hqm⟩
          have h0 : (harmonicMode A θ j t : ℂ) = 0 := by
            simpa only [c, hqm, (Finset.mem_Icc.mp hj).2, ite_eq_left] using hc0
          simp [Complex.ofReal_eq_zero.mp h0])
        fun k _ hk ↦ by
          have hle : ((k * m : ℕ+) : ℕ) ≤ N := by
            by_contra h; exact hk (by dsimp only [c]; rw [ite_eq_right h])
          dsimp only [c]; rw [ite_eq_left hle, ite_eq_left ⟨(k : ℕ), by
            change (k : ℕ) * (m : ℕ) = _; ring⟩]
    rw [← hsum_eq]; refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
    have hkm : ¬ ((k * m : ℕ+) : ℕ) ≤ N := not_le.mpr
      ((lt_of_not_ge (mem_pnatIcc_iff.not.mp hk)).trans_le (Nat.le_mul_of_pos_right (k : ℕ) m.2))
    dsimp only [c]; rw [ite_eq_right hkm]
  have hre := Complex.reCLM.hasSum (theorem1_moebius_inversion hc_sum hb ⟨n, hn1⟩)
  simp only [Complex.reCLM_apply] at hre
  have hc_val : (c ⟨n, hn1⟩).re = A n * Real.cos (2 * Real.pi * (n : ℝ) * t + θ n) := by
    dsimp only [c]
    rw [ite_eq_left (by simpa using hnN), Complex.ofReal_re, harmonicMode_def]; rfl
  rw [hc_val] at hre
  exact hre.congr_fun fun k ↦ by
    dsimp only [b]; rw [← Complex.ofReal_intCast, ← Complex.ofReal_mul, Complex.ofReal_re]; rfl

/-- **Tufts–Sadasiv finite-harmonic AFT (finite-sum form)**: because `delayLineFilter F (k * n)`
vanishes for all `k > N`, the Möbius series reduces to a finite sum over `1 ≤ k ≤ N`. -/
theorem section9_tufts_sadasiv_aft_finset (N : ℕ) (A θ : ℕ → ℝ)
    {n : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N) (t : ℝ) :
    A n * Real.cos (2 * Real.pi * (n : ℝ) * t + θ n) =
      ∑ k ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius k : ℝ) *
        delayLineFilter (harmonicSignal N A θ) (k * n) t := by
  have hhas := section9_tufts_sadasiv_aft_hasSum N A θ hn1 hnN t
  rw [hhas.unique (hasSum_sum_of_ne_finset_zero fun k hk ↦ by
    have hk_gt : N < (k : ℕ) := lt_of_not_ge (mem_pnatIcc_iff.not.mp hk)
    rw [delayLineFilter_harmonicSignal_eq_zero_of_gt N A θ
      (by have := Nat.le_mul_of_pos_right (k : ℕ) hn1; omega) t, mul_zero])]
  exact Finset.sum_bij (fun k _ ↦ (k : ℕ))
    (fun k hk ↦ Finset.mem_Icc.mpr ⟨k.2, mem_pnatIcc_iff.mp hk⟩)
    (fun _ _ _ _ h ↦ PNat.coe_injective h)
    (fun k hk ↦ ⟨⟨k, (Finset.mem_Icc.mp hk).1⟩, mem_pnatIcc_iff.mpr (Finset.mem_Icc.mp hk).2, rfl⟩)
    fun _ _ ↦ rfl

/-- Concrete `N = 2` non-vacuity witness for the Tufts–Sadasiv delay-line filter AFT on
`F(t) = cos(2π t) + 2 cos(4π t + π/3)`. -/
theorem section9_tufts_sadasiv_two_harmonic_witness (t : ℝ) :
    let A : ℕ → ℝ := fun n ↦ if n = 1 then 1 else if n = 2 then 2 else 0
    let θ : ℕ → ℝ := fun n ↦ if n = 2 then Real.pi / 3 else 0
    let F := harmonicSignal 2 A θ
    F t = Real.cos (2 * Real.pi * t) + 2 * Real.cos (4 * Real.pi * t + Real.pi / 3) ∧
      (∀ k : ℕ, 3 ≤ k → delayLineFilter F k t = 0) ∧
      delayLineFilter F 1 t - delayLineFilter F 2 t = Real.cos (2 * Real.pi * t) ∧
      delayLineFilter F 2 t = 2 * Real.cos (4 * Real.pi * t + Real.pi / 3) ∧
      HasSum (fun k : ℕ+ ↦ (ArithmeticFunction.moebius (k : ℕ) : ℝ) *
        delayLineFilter F ((k : ℕ) * 1) t) (Real.cos (2 * Real.pi * t)) ∧
      HasSum (fun k : ℕ+ ↦ (ArithmeticFunction.moebius (k : ℕ) : ℝ) *
        delayLineFilter F ((k : ℕ) * 2) t) (2 * Real.cos (4 * Real.pi * t + Real.pi / 3)) := by
  intro A θ F; have h4 : 2 * Real.pi * 2 * t = 4 * Real.pi * t := by ring
  have hs12 : (Finset.Icc 1 2 : Finset ℕ) = {1, 2} := by decide
  have hgt : ∀ k : ℕ, 3 ≤ k → delayLineFilter F k t = 0 := fun k hk ↦
    delayLineFilter_harmonicSignal_eq_zero_of_gt 2 A θ (by omega) t
  refine ⟨?_, hgt, ?_, ?_, ?_, ?_⟩
  · dsimp only [F, harmonicSignal, harmonicMode]
    rw [hs12, Finset.sum_pair (by decide)]; simp [A, θ, h4]
  · have h := section9_tufts_sadasiv_aft_finset 2 A θ (n := 1) le_rfl (by decide) t
    rw [hs12, Finset.sum_pair (by decide), ArithmeticFunction.moebius_apply_one,
      ArithmeticFunction.moebius_apply_prime Nat.prime_two] at h
    simpa [A, θ, ← sub_eq_add_neg] using h.symm
  · have h := section9_tufts_sadasiv_aft_finset 2 A θ (n := 2) (by decide) le_rfl t
    rw [hs12, Finset.sum_pair (by decide), ArithmeticFunction.moebius_apply_one,
      hgt 4 (by decide)] at h; simpa [A, θ, h4] using h.symm
  · simpa [A, θ] using section9_tufts_sadasiv_aft_hasSum 2 A θ (n := 1) le_rfl (by decide) t
  · simpa [A, θ, h4] using section9_tufts_sadasiv_aft_hasSum 2 A θ (n := 2) (by decide) le_rfl t

end Papers.arxiv_2012_06963
