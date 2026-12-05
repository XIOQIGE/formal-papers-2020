module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joel L. Schiff, "The Arithmetic Fourier
   Transform", arXiv:2012.06963, https://arxiv.org/abs/2012.06963v1. Original paper copyright (c)
   2020 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Equidistribution.RiemannIntegrable
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Equidistant Sampling Averages, Roots of Unity, and Quadratic Error Bounds

This module formalizes the sampling-average preliminaries and Section 4 error bounds of
Joel L. Schiff, "The Arithmetic Fourier Transform" (`main.tex`,
lines 281–302 and 391–398, `arXiv:2012.06963`), in Lean with standard axioms:

1. **Equidistant sampling averages**: defines `samplingAvg` and `samplingAvgC`, proves
   $1$-periodicity, and establishes equivalence with the zero-indexed `Finset.range` average.
2. **Roots-of-unity orthogonality**: proves
   $\sum_{m=1}^n e^{2\pi i j m / n} = n \mathbf{1}_{n \mid j}$
   (`lemma1_sum_roots_of_unity`, with positive-integer and `Finset.range` specializations).
3. **Riemann-integrable sampling limit**: proves convergence of $s_n(x)$ to $\int_0^1 f(t)\,dt$
   for every $1$-periodic Riemann-integrable function on $[0, 1]$ via Darboux step bracketing
   (`tendsto_samplingAvg_of_isRiemannIntegrableOn`,
   `tendsto_samplingAvgC_of_isRiemannIntegrableOnComplex`).
4. **Quadratic trapezoidal bound**: proves the uniform $O(C / n^2)$ bound (with sharp constant
   $C / (12 n^2)$) for $1$-periodic functions with $C$-Lipschitz derivative
   (`proposition1_samplingAvg_error_sharp`, `proposition1_samplingAvg_error`).

## Main declarations

- `Papers.arxiv_2012_06963.samplingAvg`, `Papers.arxiv_2012_06963.samplingAvgC`,
  `Papers.arxiv_2012_06963.samplingAvg_def`, `Papers.arxiv_2012_06963.samplingAvgC_def`,
  `Papers.arxiv_2012_06963.periodic_samplingAvg`,
  `Papers.arxiv_2012_06963.samplingAvg_eq_range`: equidistant sampling averages.
- `Papers.arxiv_2012_06963.lemma1_sum_roots_of_unity`,
  `Papers.arxiv_2012_06963.lemma1_sum_roots_of_unity_nat`,
  `Papers.arxiv_2012_06963.lemma1_sum_roots_of_unity_range`: roots-of-unity orthogonality sum.
- `Papers.arxiv_2012_06963.tendsto_samplingAvg_of_isRiemannIntegrableOn`,
  `Papers.arxiv_2012_06963.tendsto_samplingAvgC_of_isRiemannIntegrableOnComplex`: sampling
  convergence for Riemann-integrable $1$-periodic functions.
- `Papers.arxiv_2012_06963.proposition1_samplingAvg_error_sharp`,
  `Papers.arxiv_2012_06963.proposition1_samplingAvg_error`: uniform quadratic sampling error
  bound for $1$-periodic functions with Lipschitz derivative.

## Source correspondence

- `main.tex` (`arXiv:2012.06963`):
  - Section 4, eq. (3) and limit (lines 281–289): `samplingAvg`, `samplingAvgC`,
    `periodic_samplingAvg`, `samplingAvg_eq_range`, `tendsto_samplingAvg_of_isRiemannIntegrableOn`.
  - Section 4, Proposition 1 (lines 294–302): `proposition1_samplingAvg_error_sharp`,
    `proposition1_samplingAvg_error`.
  - Section 4, Lemma 1 (lines 391–398): `lemma1_sum_roots_of_unity`,
    `lemma1_sum_roots_of_unity_nat`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2012_06963

open Complex Filter Finset MeasureTheory Metric Real Topology

/-! ### Equidistant Sampling Averages and Roots of Unity -/

/-- The equidistant sampling average of `f : ℝ → ℝ` at resolution `n` and base point `x`. -/
noncomputable def samplingAvg (f : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ m ∈ Finset.Icc 1 n, f (x + (m : ℝ) / (n : ℝ))

/-- Definitional unfolding of `samplingAvg`. -/
theorem samplingAvg_def (f : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    samplingAvg f n x = (n : ℝ)⁻¹ * ∑ m ∈ Finset.Icc 1 n, f (x + (m : ℝ) / (n : ℝ)) :=
  rfl

/-- The complex-valued equidistant sampling average of `f : ℝ → ℂ` at resolution `n` and base
point `x`. -/
noncomputable def samplingAvgC (f : ℝ → ℂ) (n : ℕ) (x : ℝ) : ℂ :=
  (n : ℂ)⁻¹ * ∑ m ∈ Finset.Icc 1 n, f (x + (m : ℝ) / (n : ℝ))

/-- Definitional unfolding of `samplingAvgC`. -/
theorem samplingAvgC_def (f : ℝ → ℂ) (n : ℕ) (x : ℝ) :
    samplingAvgC f n x = (n : ℂ)⁻¹ * ∑ m ∈ Finset.Icc 1 n, f (x + (m : ℝ) / (n : ℝ)) :=
  rfl

/-- At `n = 0`, `samplingAvg` vanishes. -/
@[simp, grind =]
theorem samplingAvg_zero (f : ℝ → ℝ) (x : ℝ) : samplingAvg f 0 x = 0 := by
  simp [samplingAvg_def]

/-- At `n = 0`, `samplingAvgC` vanishes. -/
@[simp, grind =]
theorem samplingAvgC_zero (f : ℝ → ℂ) (x : ℝ) : samplingAvgC f 0 x = 0 := by
  simp [samplingAvgC_def]

/-- Compatibility between `samplingAvg` and `samplingAvgC` under real-to-complex coercion. -/
theorem samplingAvgC_ofReal (f : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    samplingAvgC (fun t ↦ (f t : ℂ)) n x = (samplingAvg f n x : ℂ) := by
  simp [samplingAvgC_def, samplingAvg_def]

/-- Sampling averages of a `1`-periodic real function are `1`-periodic. -/
theorem periodic_samplingAvg {f : ℝ → ℝ} (hf : Function.Periodic f 1) (n : ℕ) :
    Function.Periodic (samplingAvg f n) 1 := fun x ↦ by
  simp only [samplingAvg_def]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [add_right_comm]
  exact hf (x + (m : ℝ) / (n : ℝ))

/-- Sampling averages of a `1`-periodic complex function are `1`-periodic. -/
theorem periodic_samplingAvgC {f : ℝ → ℂ} (hf : Function.Periodic f 1) (n : ℕ) :
    Function.Periodic (samplingAvgC f n) 1 := fun x ↦ by
  simp only [samplingAvgC_def]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [add_right_comm]
  exact hf (x + (m : ℝ) / (n : ℝ))

/-- For a `1`-periodic real function, the `1..n` sampling average equals the `0..n-1` range
average. -/
theorem samplingAvg_eq_range {f : ℝ → ℝ} (hf : Function.Periodic f 1) (n : ℕ) (x : ℝ) :
    samplingAvg f n x = (n : ℝ)⁻¹ * ∑ m ∈ Finset.range n, f (x + (m : ℝ) / (n : ℝ)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [samplingAvg_def]
  · rw [samplingAvg_def]
    congr 1
    have hsplit1 : Finset.Icc 1 n = insert n (Finset.Ico 1 n) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]
      omega
    have hsplit2 : Finset.range n = insert 0 (Finset.Ico 1 n) := by
      ext m
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [hsplit1, Finset.sum_insert (fun h ↦ by simp at h),
      hsplit2, Finset.sum_insert (fun h ↦ by simp at h)]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    rw [div_self hn0, hf x, Nat.cast_zero, zero_div, add_zero]

/-- For a `1`-periodic complex function, the `1..n` sampling average equals the `0..n-1` range
average. -/
theorem samplingAvgC_eq_range {f : ℝ → ℂ} (hf : Function.Periodic f 1) (n : ℕ) (x : ℝ) :
    samplingAvgC f n x = (n : ℂ)⁻¹ * ∑ m ∈ Finset.range n, f (x + (m : ℝ) / (n : ℝ)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [samplingAvgC_def]
  · rw [samplingAvgC_def]
    congr 1
    have hsplit1 : Finset.Icc 1 n = insert n (Finset.Ico 1 n) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]
      omega
    have hsplit2 : Finset.range n = insert 0 (Finset.Ico 1 n) := by
      ext m
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [hsplit1, Finset.sum_insert (fun h ↦ by simp at h),
      hsplit2, Finset.sum_insert (fun h ↦ by simp at h)]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    rw [div_self hn0, hf x, Nat.cast_zero, zero_div, add_zero]

/-- Orthogonality of $n$-th roots of unity summed over $1 \le m \le n$ for any integer
frequency $j \in \mathbb{Z}$. -/
theorem lemma1_sum_roots_of_unity {n : ℕ} (hn : 1 ≤ n) (j : ℤ) :
    ∑ m ∈ Finset.Icc 1 n,
        Complex.exp (Complex.I * (j : ℂ) * (2 * Real.pi * (m : ℂ) / (n : ℂ))) =
      if (n : ℤ) ∣ j then (n : ℂ) else 0 := by
  let ζ : ℂ := Complex.exp (Complex.I * (j : ℂ) * (2 * Real.pi / (n : ℂ)))
  have hterm (m : ℕ) :
      Complex.exp (Complex.I * (j : ℂ) * (2 * Real.pi * (m : ℂ) / (n : ℂ))) = ζ ^ m := by
    dsimp only [ζ]
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  simp_rw [hterm]
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hζn : ζ ^ n = 1 := by
    dsimp only [ζ]
    rw [← Complex.exp_nat_mul]
    have hexp : (n : ℂ) * (Complex.I * (j : ℂ) * (2 * Real.pi / (n : ℂ))) =
        (j : ℂ) * (2 * Real.pi * Complex.I) := by
      field_simp [hn0]
    rw [hexp]
    exact Complex.exp_int_mul_two_pi_mul_I j
  by_cases hdvd : (n : ℤ) ∣ j
  · rw [ite_eq_left hdvd]
    rcases hdvd with ⟨k, rfl⟩
    have hζ1 : ζ = 1 := by
      dsimp only [ζ]
      have hexp : Complex.I * (((n : ℤ) * k : ℤ) : ℂ) * (2 * Real.pi / (n : ℂ)) =
          (k : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        field_simp [hn0]
      rw [hexp]
      exact Complex.exp_int_mul_two_pi_mul_I k
    simp [hζ1]
  · rw [ite_eq_right hdvd]
    have hζ_ne1 : ζ ≠ 1 := by
      intro hζ1
      apply hdvd
      rw [Complex.exp_eq_one_iff] at hζ1
      obtain ⟨k, hk⟩ := hζ1
      have hk_eq : (j : ℂ) = (n : ℂ) * (k : ℂ) := by
        have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        have hi : Complex.I ≠ 0 := Complex.I_ne_zero
        have h1 : (j : ℂ) * (2 * Real.pi * Complex.I / (n : ℂ)) =
            (k : ℂ) * (2 * Real.pi * Complex.I) := by
          linear_combination hk
        have h2 : (j : ℂ) / (n : ℂ) = (k : ℂ) := by
          apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero hpi) hi)
          calc
            ((j : ℂ) / (n : ℂ)) * (2 * Real.pi * Complex.I) =
                (j : ℂ) * (2 * Real.pi * Complex.I / (n : ℂ)) := by ring
            _ = (k : ℂ) * (2 * Real.pi * Complex.I) := h1
        exact (div_eq_iff hn0).mp h2 |>.trans (mul_comm _ _)
      refine ⟨k, ?_⟩
      exact_mod_cast hk_eq
    have hshift : ∑ m ∈ Finset.Icc 1 n, ζ ^ m = ζ * ∑ m ∈ Finset.range n, ζ ^ m := by
      rw [Finset.mul_sum]
      refine Finset.sum_nbij (fun m ↦ m - 1) ?_ ?_ ?_ ?_
      · intro m hm
        simp only [Finset.mem_Icc, Finset.mem_range] at hm ⊢
        omega
      · intro a ha b hb hab
        simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb
        dsimp only at hab
        omega
      · intro k hk
        simp only [Finset.mem_coe, Finset.mem_range] at hk
        exact ⟨k + 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
          by dsimp only; omega⟩
      · intro m hm
        simp only [Finset.mem_Icc] at hm
        rw [← pow_succ', Nat.sub_add_cancel hm.1]
    rw [hshift, geom_sum_eq hζ_ne1, hζn, sub_self, zero_div, mul_zero]

/-- Natural-number specialization of the roots-of-unity orthogonality sum. -/
theorem lemma1_sum_roots_of_unity_nat {n : ℕ} (hn : 1 ≤ n) (j : ℕ) :
    ∑ m ∈ Finset.Icc 1 n,
        Complex.exp (Complex.I * (j : ℂ) * (2 * Real.pi * (m : ℂ) / (n : ℂ))) =
      if n ∣ j then (n : ℂ) else 0 := by
  have h := lemma1_sum_roots_of_unity hn (j : ℤ)
  have hdvd : (n : ℤ) ∣ (j : ℤ) ↔ n ∣ j := Int.ofNat_dvd
  simpa only [hdvd, Int.cast_natCast] using h

/-- Zero-indexed `Finset.range` variant of the roots-of-unity orthogonality sum. -/
theorem lemma1_sum_roots_of_unity_range {n : ℕ} (hn : 1 ≤ n) (j : ℤ) :
    ∑ m ∈ Finset.range n,
        Complex.exp (Complex.I * (j : ℂ) * (2 * Real.pi * (m : ℂ) / (n : ℂ))) =
      if (n : ℤ) ∣ j then (n : ℂ) else 0 := by
  have hsplit1 : Finset.Icc 1 n = insert n (Finset.Ico 1 n) := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]
    omega
  have hsplit2 : Finset.range n = insert 0 (Finset.Ico 1 n) := by
    ext m
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  have htop :
      Complex.exp (Complex.I * (j : ℂ) * (2 * Real.pi * (n : ℂ) / (n : ℂ))) =
        Complex.exp (Complex.I * (j : ℂ) * (2 * Real.pi * ((0 : ℕ) : ℂ) / (n : ℂ))) := by
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hmul : Complex.I * (j : ℂ) * (2 * Real.pi * (n : ℂ) / (n : ℂ)) =
        (j : ℂ) * (2 * Real.pi * Complex.I) := by
      field_simp [hn0]
    rw [hmul, Complex.exp_int_mul_two_pi_mul_I]
    simp
  rw [← lemma1_sum_roots_of_unity hn j, hsplit1, hsplit2,
    Finset.sum_insert (fun h ↦ by simp at h), Finset.sum_insert (fun h ↦ by simp at h), htop]

/-! ### Riemann-Integrable Sampling Limit -/

private lemma integral_shift_eq_zero_one {f : ℝ → ℝ} (hper : Function.Periodic f 1) (x : ℝ) :
    ∫ t in x..(x + 1), f t = ∫ t in (0 : ℝ)..1, f t :=
  hper.intervalIntegral_add_eq x 0 |>.trans (by simp)

private lemma card_filter_Icc_Ioc_sub_le {n : ℕ} (hn : 1 ≤ n) (x u v : ℝ)
    (hxu : x ≤ u) (huv : u ≤ v) (hvx : v ≤ x + 1) :
    |((((Finset.Icc 1 n).filter fun m : ℕ ↦
        u < x + (m : ℝ) / (n : ℝ) ∧ x + (m : ℝ) / (n : ℝ) ≤ v).card : ℝ)) -
      (n : ℝ) * (v - u)| ≤ 1 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let A : ℝ := (n : ℝ) * (u - x)
  let B : ℝ := (n : ℝ) * (v - x)
  have hA0 : 0 ≤ A := mul_nonneg hn_pos.le (sub_nonneg.mpr hxu)
  have hAB : A ≤ B := mul_le_mul_of_nonneg_left (sub_le_sub_right huv x) hn_pos.le
  have hB0 : 0 ≤ B := hA0.trans hAB
  have hBn : B ≤ n := by
    dsimp only [B]
    nlinarith
  have hset :
      ((Finset.Icc 1 n).filter fun m : ℕ ↦
          u < x + (m : ℝ) / (n : ℝ) ∧ x + (m : ℝ) / (n : ℝ) ≤ v) =
        Finset.Icc (⌊A⌋₊ + 1) ⌊B⌋₊ := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc]
    have hlt : u < x + (m : ℝ) / (n : ℝ) ↔ ⌊A⌋₊ + 1 ≤ m := by
      have h1 : u < x + (m : ℝ) / (n : ℝ) ↔ A < (m : ℝ) := by
        dsimp only [A]
        have hsub : u - x < (m : ℝ) / (n : ℝ) ↔ u < x + (m : ℝ) / (n : ℝ) := sub_lt_iff_lt_add'
        rw [← hsub, lt_div_iff₀ hn_pos, mul_comm]
      rw [h1, ← Nat.floor_lt hA0]
      omega
    have hle : x + (m : ℝ) / (n : ℝ) ≤ v ↔ m ≤ ⌊B⌋₊ := by
      have h1 : x + (m : ℝ) / (n : ℝ) ≤ v ↔ (m : ℝ) ≤ B := by
        dsimp only [B]
        constructor
        · intro h
          have h2 : (m : ℝ) / (n : ℝ) ≤ v - x := by linarith
          exact (div_le_iff₀ hn_pos).mp h2 |>.trans_eq (mul_comm _ _)
        · intro h
          have h2 : (m : ℝ) ≤ (v - x) * (n : ℝ) := h.trans_eq (mul_comm _ _)
          linarith [(div_le_iff₀ hn_pos).mpr h2]
      rw [h1, Nat.le_floor_iff hB0]
    constructor
    · rintro ⟨_, h1, h2⟩
      exact ⟨hlt.mp h1, hle.mp h2⟩
    · rintro ⟨h1, h2⟩
      have hm1 : 1 ≤ m := by omega
      have hfln : ⌊B⌋₊ ≤ n := by
        exact_mod_cast (Nat.floor_le hB0).trans hBn
      have hmn : m ≤ n := h2.trans hfln
      exact ⟨⟨hm1, hmn⟩, hlt.mpr h1, hle.mpr h2⟩
  rw [hset, Nat.card_Icc]
  have hfl : ⌊A⌋₊ ≤ ⌊B⌋₊ := Nat.floor_mono hAB
  have hcast : ((⌊B⌋₊ + 1 - (⌊A⌋₊ + 1) : ℕ) : ℝ) = (⌊B⌋₊ : ℝ) - (⌊A⌋₊ : ℝ) := by
    have : ⌊B⌋₊ + 1 - (⌊A⌋₊ + 1) = ⌊B⌋₊ - ⌊A⌋₊ := by omega
    rw [this, Nat.cast_sub hfl]
  rw [hcast]
  have hA1 : A - 1 < (⌊A⌋₊ : ℝ) := Nat.sub_one_lt_floor A
  have hA2 : (⌊A⌋₊ : ℝ) ≤ A := Nat.floor_le hA0
  have hB1 : B - 1 < (⌊B⌋₊ : ℝ) := Nat.sub_one_lt_floor B
  have hB2 : (⌊B⌋₊ : ℝ) ≤ B := Nat.floor_le hB0
  have hBA : B - A = (n : ℝ) * (v - u) := by
    dsimp only [A, B]
    ring
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

private lemma card_sdiff_eq_int_le_one {n : ℕ} (hn : 1 ≤ n) (x c : ℝ)
    (S T : Finset ℕ) (hdiff : ∀ m ∈ T, m ∉ S → x + (m : ℝ) / (n : ℝ) = c) :
    (T \ S).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun m₁ hm₁ m₂ hm₂ ↦ ?_
  rw [Finset.mem_sdiff] at hm₁ hm₂
  have heq1 := hdiff m₁ hm₁.1 hm₁.2
  have heq2 := hdiff m₂ hm₂.1 hm₂.2
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hreal : (m₁ : ℝ) = (m₂ : ℝ) := by
    have : (m₁ : ℝ) / (n : ℝ) = (m₂ : ℝ) / (n : ℝ) := by linarith
    exact mul_right_cancel₀ hn0 ((div_eq_div_iff hn0 hn0).mp this)
  exact_mod_cast hreal

private lemma abs_card_filter_fract_Ioc_sub_le {n : ℕ} (hn : 1 ≤ n) (x a b : ℝ)
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    |((((Finset.Icc 1 n).filter fun m : ℕ ↦
        a < Int.fract (x + (m : ℝ) / (n : ℝ)) ∧
          Int.fract (x + (m : ℝ) / (n : ℝ)) ≤ b).card : ℝ)) -
      (n : ℝ) * (b - a)| ≤ 3 := by
  let S : Finset ℕ := (Finset.Icc 1 n).filter fun m : ℕ ↦
    a < Int.fract (x + (m : ℝ) / (n : ℝ)) ∧ Int.fract (x + (m : ℝ) / (n : ℝ)) ≤ b
  let k₀ : ℤ := ⌊x⌋
  let r : ℝ := Int.fract x
  have hxr : x = (k₀ : ℝ) + r := (Int.floor_add_fract x).symm
  have hr0 : 0 ≤ r := Int.fract_nonneg x
  have hr1 : r < 1 := Int.fract_lt_one x
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hrange {m : ℕ} (hm : m ∈ Finset.Icc 1 n) :
      (k₀ : ℝ) < x + (m : ℝ) / (n : ℝ) ∧ x + (m : ℝ) / (n : ℝ) < (k₀ : ℝ) + 2 := by
    rw [Finset.mem_Icc] at hm
    have hm1 : (0 : ℝ) < (m : ℝ) / (n : ℝ) := div_pos (Nat.cast_pos.mpr hm.1) hn_pos
    have hmn : (m : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (Nat.cast_le.mpr hm.2)
    exact ⟨by linarith, by linarith⟩
  have hfloor_cases {m : ℕ} (hm : m ∈ Finset.Icc 1 n) :
      ⌊x + (m : ℝ) / (n : ℝ)⌋ = k₀ ∨ ⌊x + (m : ℝ) / (n : ℝ)⌋ = k₀ + 1 := by
    obtain ⟨hlo, hhi⟩ := hrange hm
    have hfl_ge : k₀ ≤ ⌊x + (m : ℝ) / (n : ℝ)⌋ := Int.le_floor.mpr hlo.le
    have hfl_lt : ⌊x + (m : ℝ) / (n : ℝ)⌋ < k₀ + 2 := Int.floor_lt.mpr (by push_cast; linarith)
    omega
  by_cases hra : r ≤ a
  · let T : Finset ℕ := (Finset.Icc 1 n).filter fun m : ℕ ↦
      (k₀ : ℝ) + a < x + (m : ℝ) / (n : ℝ) ∧ x + (m : ℝ) / (n : ℝ) ≤ (k₀ : ℝ) + b
    have hST : S ⊆ T := fun m hm ↦ by
      rw [Finset.mem_filter] at hm ⊢
      refine ⟨hm.1, ?_⟩
      rcases hfloor_cases hm.1 with hfl | hfl
      · have := hm.2
        rw [Int.fract, hfl] at this
        exact ⟨by linarith [this.1], by linarith [this.2]⟩
      · exfalso
        have hgt : (k₀ : ℝ) + 1 + a < x + (m : ℝ) / (n : ℝ) := by
          have := hm.2.1
          rw [Int.fract, hfl] at this
          push_cast at this
          linarith
        have hmn : (m : ℝ) / (n : ℝ) ≤ 1 :=
          (div_le_one hn_pos).mpr (Nat.cast_le.mpr (Finset.mem_Icc.mp hm.1).2)
        linarith
    have hdiff_pt : ∀ m ∈ T, m ∉ S → x + (m : ℝ) / (n : ℝ) = (k₀ : ℝ) + 1 := by
      intro m hmT hmS
      rw [Finset.mem_filter] at hmT
      by_contra hne
      have hlt : x + (m : ℝ) / (n : ℝ) < (k₀ : ℝ) + 1 :=
        lt_of_le_of_ne (by linarith [hmT.2.2]) hne
      have hge : (k₀ : ℝ) ≤ x + (m : ℝ) / (n : ℝ) := by linarith [hmT.2.1]
      have hfl : ⌊x + (m : ℝ) / (n : ℝ)⌋ = k₀ := Int.floor_eq_iff.mpr ⟨hge, hlt⟩
      apply hmS
      rw [Finset.mem_filter]
      refine ⟨hmT.1, ?_⟩
      rw [Int.fract, hfl]
      exact ⟨by linarith [hmT.2.1], by linarith [hmT.2.2]⟩
    have hcard_sdiff : (T \ S).card ≤ 1 :=
      card_sdiff_eq_int_le_one hn x ((k₀ : ℝ) + 1) S T hdiff_pt
    have hT_le : T.card ≤ S.card + 1 := by
      have hsub : T ⊆ (T \ S) ∪ S := fun m hm ↦ by
        by_cases h : m ∈ S <;> simp [hm, h]
      have := Finset.card_le_card hsub
      have hunion := Finset.card_union_le (T \ S) S
      omega
    have hS_le : S.card ≤ T.card := Finset.card_le_card hST
    have hST_abs : |(S.card : ℝ) - (T.card : ℝ)| ≤ 1 := by
      rw [abs_le]
      exact ⟨by linarith [show (T.card : ℝ) ≤ (S.card : ℝ) + 1 by exact_mod_cast hT_le],
        by linarith [show (S.card : ℝ) ≤ (T.card : ℝ) by exact_mod_cast hS_le]⟩
    have hT_bd := card_filter_Icc_Ioc_sub_le hn x ((k₀ : ℝ) + a) ((k₀ : ℝ) + b)
      (by linarith) (by linarith) (by linarith)
    have heq_len : (n : ℝ) * (((k₀ : ℝ) + b) - ((k₀ : ℝ) + a)) = (n : ℝ) * (b - a) := by ring
    rw [heq_len] at hT_bd
    calc
      |(S.card : ℝ) - (n : ℝ) * (b - a)|
        ≤ |(S.card : ℝ) - (T.card : ℝ)| + |(T.card : ℝ) - (n : ℝ) * (b - a)| :=
          abs_sub_le _ _ _
      _ ≤ 1 + 1 := add_le_add hST_abs hT_bd
      _ ≤ 3 := by norm_num
  · push Not at hra
    by_cases hbr : b ≤ r
    · let T : Finset ℕ := (Finset.Icc 1 n).filter fun m : ℕ ↦
        (k₀ : ℝ) + 1 + a < x + (m : ℝ) / (n : ℝ) ∧ x + (m : ℝ) / (n : ℝ) ≤ (k₀ : ℝ) + 1 + b
      have hST : S = T := by
        ext m
        simp only [S, T, Finset.mem_filter]
        constructor
        · rintro ⟨hm, hmab⟩
          refine ⟨hm, ?_⟩
          rcases hfloor_cases hm with hfl | hfl
          · exfalso
            have hle : x + (m : ℝ) / (n : ℝ) ≤ (k₀ : ℝ) + b := by
              have := hmab.2
              rw [Int.fract, hfl] at this
              linarith
            have hm1 : (0 : ℝ) < (m : ℝ) / (n : ℝ) :=
              div_pos (Nat.cast_pos.mpr (Finset.mem_Icc.mp hm).1) hn_pos
            linarith
          · have := hmab
            rw [Int.fract, hfl] at this
            push_cast at this
            exact ⟨by linarith [this.1], by linarith [this.2]⟩
        · rintro ⟨hm, hmab⟩
          refine ⟨hm, ?_⟩
          have hge : (k₀ : ℝ) + 1 ≤ x + (m : ℝ) / (n : ℝ) := by linarith [hmab.1]
          have hlt : x + (m : ℝ) / (n : ℝ) < (k₀ : ℝ) + 1 + 1 := by
            linarith [(hrange hm).2]
          have hfl : ⌊x + (m : ℝ) / (n : ℝ)⌋ = k₀ + 1 := by
            refine Int.floor_eq_iff.mpr ⟨?_, ?_⟩ <;> push_cast <;> linarith
          rw [Int.fract, hfl]
          push_cast
          exact ⟨by linarith [hmab.1], by linarith [hmab.2]⟩
      change |(S.card : ℝ) - (n : ℝ) * (b - a)| ≤ 3
      rw [hST]
      have hT_bd := card_filter_Icc_Ioc_sub_le hn x ((k₀ : ℝ) + 1 + a) ((k₀ : ℝ) + 1 + b)
        (by linarith) (by linarith) (by linarith)
      have heq_len : (n : ℝ) * (((k₀ : ℝ) + 1 + b) - ((k₀ : ℝ) + 1 + a)) = (n : ℝ) * (b - a) := by
        ring
      rw [heq_len] at hT_bd
      linarith
    · push Not at hbr
      let T₁ : Finset ℕ := (Finset.Icc 1 n).filter fun m : ℕ ↦
        x < x + (m : ℝ) / (n : ℝ) ∧ x + (m : ℝ) / (n : ℝ) ≤ (k₀ : ℝ) + b
      let T₂ : Finset ℕ := (Finset.Icc 1 n).filter fun m : ℕ ↦
        (k₀ : ℝ) + 1 + a < x + (m : ℝ) / (n : ℝ) ∧ x + (m : ℝ) / (n : ℝ) ≤ x + 1
      have hdisj : Disjoint T₁ T₂ := by
        rw [Finset.disjoint_left]
        intro m hm1 hm2
        rw [Finset.mem_filter] at hm1 hm2
        linarith [hm1.2.2, hm2.2.1]
      have hST : S ⊆ T₁ ∪ T₂ := fun m hm ↦ by
        rw [Finset.mem_filter] at hm
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
        have hm1 : (0 : ℝ) < (m : ℝ) / (n : ℝ) :=
          div_pos (Nat.cast_pos.mpr (Finset.mem_Icc.mp hm.1).1) hn_pos
        have hmn : (m : ℝ) / (n : ℝ) ≤ 1 :=
          (div_le_one hn_pos).mpr (Nat.cast_le.mpr (Finset.mem_Icc.mp hm.1).2)
        rcases hfloor_cases hm.1 with hfl | hfl
        · left
          refine ⟨hm.1, by linarith, ?_⟩
          have := hm.2.2
          rw [Int.fract, hfl] at this
          linarith
        · right
          refine ⟨hm.1, ?_, by linarith⟩
          have := hm.2.1
          rw [Int.fract, hfl] at this
          push_cast at this
          linarith
      have hdiff_pt : ∀ m ∈ T₁ ∪ T₂, m ∉ S → x + (m : ℝ) / (n : ℝ) = (k₀ : ℝ) + 1 := by
        intro m hmU hmS
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at hmU
        rcases hmU with hm1 | hm2
        · by_contra hne
          have hlt : x + (m : ℝ) / (n : ℝ) < (k₀ : ℝ) + 1 :=
            lt_of_le_of_ne (by linarith [hm1.2.2]) hne
          have hge : (k₀ : ℝ) ≤ x + (m : ℝ) / (n : ℝ) := by linarith [hm1.2.1]
          have hfl : ⌊x + (m : ℝ) / (n : ℝ)⌋ = k₀ := Int.floor_eq_iff.mpr ⟨hge, hlt⟩
          apply hmS
          rw [Finset.mem_filter]
          refine ⟨hm1.1, ?_⟩
          rw [Int.fract, hfl]
          exact ⟨by linarith [hm1.2.1], by linarith [hm1.2.2]⟩
        · exfalso
          apply hmS
          rw [Finset.mem_filter]
          refine ⟨hm2.1, ?_⟩
          have hge : (k₀ : ℝ) + 1 ≤ x + (m : ℝ) / (n : ℝ) := by linarith [hm2.2.1]
          have hlt : x + (m : ℝ) / (n : ℝ) < (k₀ : ℝ) + 1 + 1 := by linarith [(hrange hm2.1).2]
          have hfl : ⌊x + (m : ℝ) / (n : ℝ)⌋ = k₀ + 1 := by
            refine Int.floor_eq_iff.mpr ⟨?_, ?_⟩ <;> push_cast <;> linarith
          rw [Int.fract, hfl]
          push_cast
          exact ⟨by linarith [hm2.2.1], by linarith [hm2.2.2]⟩
      have hcard_sdiff : ((T₁ ∪ T₂) \ S).card ≤ 1 :=
        card_sdiff_eq_int_le_one hn x ((k₀ : ℝ) + 1) S (T₁ ∪ T₂) hdiff_pt
      have hU_le : (T₁ ∪ T₂).card ≤ S.card + 1 := by
        have hsub : T₁ ∪ T₂ ⊆ ((T₁ ∪ T₂) \ S) ∪ S := fun m hm ↦ by
          by_cases h : m ∈ S
          · exact Finset.mem_union_right _ h
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hm, h⟩)
        have := Finset.card_le_card hsub
        have hunion := Finset.card_union_le ((T₁ ∪ T₂) \ S) S
        omega
      have hS_le : S.card ≤ (T₁ ∪ T₂).card := Finset.card_le_card hST
      have hSU_abs : |(S.card : ℝ) - ((T₁ ∪ T₂).card : ℝ)| ≤ 1 := by
        rw [abs_le]
        exact ⟨by linarith [show ((T₁ ∪ T₂).card : ℝ) ≤ (S.card : ℝ) + 1 by exact_mod_cast hU_le],
          by linarith [show (S.card : ℝ) ≤ ((T₁ ∪ T₂).card : ℝ) by exact_mod_cast hS_le]⟩
      have hT1_bd := card_filter_Icc_Ioc_sub_le hn x x ((k₀ : ℝ) + b)
        le_rfl (by linarith) (by linarith)
      have hT2_bd := card_filter_Icc_Ioc_sub_le hn x ((k₀ : ℝ) + 1 + a) (x + 1)
        (by linarith) (by linarith) le_rfl
      have hU_card : ((T₁ ∪ T₂).card : ℝ) = (T₁.card : ℝ) + (T₂.card : ℝ) := by
        exact_mod_cast Finset.card_union_of_disjoint hdisj
      have hlen : (n : ℝ) * ((k₀ : ℝ) + b - x) + (n : ℝ) * (x + 1 - ((k₀ : ℝ) + 1 + a)) =
          (n : ℝ) * (b - a) := by
        ring
      have htri : |((T₁ ∪ T₂).card : ℝ) - (n : ℝ) * (b - a)| ≤
          |(T₁.card : ℝ) - (n : ℝ) * ((k₀ : ℝ) + b - x)| +
            |(T₂.card : ℝ) - (n : ℝ) * (x + 1 - ((k₀ : ℝ) + 1 + a))| := by
        rw [hU_card, ← hlen, show (T₁.card : ℝ) + (T₂.card : ℝ) -
            ((n : ℝ) * ((k₀ : ℝ) + b - x) + (n : ℝ) * (x + 1 - ((k₀ : ℝ) + 1 + a))) =
            ((T₁.card : ℝ) - (n : ℝ) * ((k₀ : ℝ) + b - x)) +
              ((T₂.card : ℝ) - (n : ℝ) * (x + 1 - ((k₀ : ℝ) + 1 + a))) by ring]
        exact abs_add_le _ _
      calc
        |(S.card : ℝ) - (n : ℝ) * (b - a)|
          ≤ |(S.card : ℝ) - ((T₁ ∪ T₂).card : ℝ)| + |((T₁ ∪ T₂).card : ℝ) - (n : ℝ) * (b - a)| :=
            abs_sub_le _ _ _
        _ ≤ 1 + (|(T₁.card : ℝ) - (n : ℝ) * ((k₀ : ℝ) + b - x)| +
              |(T₂.card : ℝ) - (n : ℝ) * (x + 1 - ((k₀ : ℝ) + 1 + a))|) :=
            add_le_add hSU_abs htri
        _ ≤ 1 + (1 + 1) := add_le_add le_rfl (add_le_add hT1_bd hT2_bd)
        _ = 3 := by norm_num

private noncomputable def retagBoxPartition {I : BoxIntegral.Box (Fin 1)}
    (π₀ : BoxIntegral.TaggedPrepartition I) (u : BoxIntegral.Box (Fin 1) → (Fin 1 → ℝ))
    (hu : ∀ J ∈ π₀, u J ∈ BoxIntegral.Box.Icc J) : BoxIntegral.TaggedPrepartition I := by
  classical
  exact ⟨π₀.toPrepartition, fun J ↦ if J ∈ π₀ then u J else I.upper, fun J ↦ by
    split_ifs with hJ
    · exact BoxIntegral.Box.le_iff_Icc.mp (π₀.le_of_mem' J hJ) (hu J hJ)
    · exact I.upper_mem_Icc⟩

private lemma retagBoxPartition_memBaseSet {I : BoxIntegral.Box (Fin 1)} {δ : ℝ} (hδ : 0 < δ)
    {r₀ : (Fin 1 → ℝ) → Set.Ioi (0 : ℝ)} (hr₀ : ∀ x, (r₀ x : ℝ) = δ)
    {π₀ : BoxIntegral.TaggedPrepartition I}
    (hπ₀ : π₀.IsSubordinate (fun _ ↦ ⟨δ / 2, half_pos hδ⟩))
    {u : BoxIntegral.Box (Fin 1) → (Fin 1 → ℝ)} (hu : ∀ J ∈ π₀, u J ∈ BoxIntegral.Box.Icc J) :
    BoxIntegral.IntegrationParams.Riemann.MemBaseSet I 0 r₀ (retagBoxPartition π₀ u hu) := by
  classical
  refine ⟨fun J hJ z hz ↦ ?_, fun _ J hJ ↦ ?_, fun h ↦ Bool.noConfusion h,
    fun h ↦ Bool.noConfusion h⟩
  · have hmem : J ∈ π₀ := hJ
    simp only [retagBoxPartition, ite_eq_left hmem, Metric.mem_closedBall, hr₀]
    have hz0 : dist z (π₀.tag J) ≤ δ / 2 := Metric.mem_closedBall.mp (hπ₀ J hJ hz)
    have ht0 : dist (u J) (π₀.tag J) ≤ δ / 2 := Metric.mem_closedBall.mp (hπ₀ J hJ (hu J hJ))
    linarith [dist_triangle_right z (u J) (π₀.tag J)]
  · have hmem : J ∈ π₀ := hJ
    simp only [retagBoxPartition, ite_eq_left hmem]
    exact hu J hJ

private lemma exists_darboux_step_sandwich_unit {f : ℝ → ℝ}
    (hf : MeasureTheory.IsRiemannIntegrableOn f 0 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ (π₀ : BoxIntegral.TaggedPrepartition (TauCeti.BoxIntegral.intervalBox 0 1 zero_lt_one))
      (m M : BoxIntegral.Box (Fin 1) → ℝ),
      π₀.IsPartition ∧
      (∀ t ∈ Set.Ioc (0 : ℝ) 1,
        (∑ J ∈ π₀.boxes, Set.indicator (Set.Ioc (J.lower 0) (J.upper 0)) (fun _ ↦ m J) t) ≤
            f t ∧
          f t ≤ ∑ J ∈ π₀.boxes,
            Set.indicator (Set.Ioc (J.lower 0) (J.upper 0)) (fun _ ↦ M J) t) ∧
      (∑ J ∈ π₀.boxes, (J.upper 0 - J.lower 0) * m J ≤ ∫ t in (0 : ℝ)..1, f t ∧
        ∫ t in (0 : ℝ)..1, f t ≤ ∑ J ∈ π₀.boxes, (J.upper 0 - J.lower 0) * M J) ∧
      ∑ J ∈ π₀.boxes, (J.upper 0 - J.lower 0) * (M J - m J) ≤ ε := by
  classical
  let I := TauCeti.BoxIntegral.intervalBox 0 1 zero_lt_one
  obtain ⟨C, _, hC⟩ := hf.exists_bound_Icc zero_lt_one
  obtain ⟨Y, hY⟩ := hf zero_lt_one
  obtain ⟨r, hr_cond, hr⟩ := BoxIntegral.hasIntegral_iff.mp hY (ε / 4) (by linarith)
  set δ : ℝ := (r 0 0 : ℝ)
  have hδ : 0 < δ := (r 0 0).2
  have hr₀_eq (x : Fin 1 → ℝ) : (r 0 x : ℝ) = δ := congr_arg Subtype.val (hr_cond 0 rfl x)
  obtain ⟨π₀, hπ₀_base, hπ₀p⟩ :=
    BoxIntegral.IntegrationParams.Riemann.exists_memBaseSet_isPartition I (le_refl I.distortion)
      (fun _ ↦ ⟨δ / 2, half_pos hδ⟩)
  set η : ℝ := ε / 4
  have hη : 0 < η := by positivity
  let m (J : BoxIntegral.Box (Fin 1)) : ℝ := sInf (f '' Set.Icc (J.lower 0) (J.upper 0))
  let M (J : BoxIntegral.Box (Fin 1)) : ℝ := sSup (f '' Set.Icc (J.lower 0) (J.upper 0))
  have hJ_ne (J : BoxIntegral.Box (Fin 1)) : (f '' Set.Icc (J.lower 0) (J.upper 0)).Nonempty :=
    ⟨f (J.upper 0), J.upper 0, ⟨(J.lower_lt_upper 0).le, le_rfl⟩, rfl⟩
  have h_pick_hi (J : BoxIntegral.Box (Fin 1)) :
      ∃ u ∈ BoxIntegral.Box.Icc J, J ∈ π₀ → M J - η < f (u 0) := by
    by_cases hJ : J ∈ π₀
    · obtain ⟨_, ⟨x, hx, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup (hJ_ne J) (sub_lt_self (M J) hη)
      exact ⟨fun _ ↦ x, ⟨fun i ↦ Fin.eq_zero i ▸ hx.1, fun i ↦ Fin.eq_zero i ▸ hx.2⟩,
        fun _ ↦ hlt⟩
    · exact ⟨J.upper, J.upper_mem_Icc, fun h ↦ absurd h hJ⟩
  have h_pick_lo (J : BoxIntegral.Box (Fin 1)) :
      ∃ v ∈ BoxIntegral.Box.Icc J, J ∈ π₀ → f (v 0) < m J + η := by
    by_cases hJ : J ∈ π₀
    · obtain ⟨_, ⟨x, hx, rfl⟩, hlt⟩ :=
        exists_lt_of_csInf_lt (hJ_ne J) (lt_add_of_pos_right (m J) hη)
      exact ⟨fun _ ↦ x, ⟨fun i ↦ Fin.eq_zero i ▸ hx.1, fun i ↦ Fin.eq_zero i ▸ hx.2⟩,
        fun _ ↦ hlt⟩
    · exact ⟨J.upper, J.upper_mem_Icc, fun h ↦ absurd h hJ⟩
  choose u hu_Icc hu_lt using h_pick_hi
  choose v hv_Icc hv_lt using h_pick_lo
  let πHi := retagBoxPartition π₀ u fun J _ ↦ hu_Icc J
  let πLo := retagBoxPartition π₀ v fun J _ ↦ hv_Icc J
  have hVolJ (J : BoxIntegral.Box (Fin 1)) :
      (MeasureTheory.volume : MeasureTheory.Measure (Fin 1 → ℝ)).real (J : Set (Fin 1 → ℝ)) =
        J.upper 0 - J.lower 0 := by
    rw [MeasureTheory.measureReal_def, J.volume_apply', Fin.prod_univ_one]
  have hSumVol : ∑ J ∈ π₀.boxes, (J.upper 0 - J.lower 0) = 1 := by
    calc
      ∑ J ∈ π₀.boxes, (J.upper 0 - J.lower 0)
        = ∑ J ∈ π₀.boxes, (MeasureTheory.volume : MeasureTheory.Measure (Fin 1 → ℝ)).real
            (J : Set (Fin 1 → ℝ)) := Finset.sum_congr rfl fun J _ ↦ (hVolJ J).symm
      _ = (MeasureTheory.volume : MeasureTheory.Measure (Fin 1 → ℝ)).real
            (I : Set (Fin 1 → ℝ)) := by
          rw [← π₀.toPrepartition.measure_iUnion_toReal MeasureTheory.volume, hπ₀p.iUnion_eq]
      _ = 1 := by rw [hVolJ I]; simp [I]
  have hDist :
      BoxIntegral.integralSum (fun x ↦ f (x 0)) BoxIntegral.BoxAdditiveMap.volume πHi -
        BoxIntegral.integralSum (fun x ↦ f (x 0)) BoxIntegral.BoxAdditiveMap.volume πLo ≤
        ε / 2 := by
    have h1 := hr 0 πHi
      (retagBoxPartition_memBaseSet hδ hr₀_eq hπ₀_base.isSubordinate _) hπ₀p
    have h2 := hr 0 πLo
      (retagBoxPartition_memBaseSet hδ hr₀_eq hπ₀_base.isSubordinate _) hπ₀p
    have htri := dist_triangle_right
      (BoxIntegral.integralSum (fun x ↦ f (x 0)) BoxIntegral.BoxAdditiveMap.volume πHi)
      (BoxIntegral.integralSum (fun x ↦ f (x 0)) BoxIntegral.BoxAdditiveMap.volume πLo) Y
    rw [Real.dist_eq] at htri
    linarith [le_abs_self
      (BoxIntegral.integralSum (fun x ↦ f (x 0)) BoxIntegral.BoxAdditiveMap.volume πHi -
        BoxIntegral.integralSum (fun x ↦ f (x 0)) BoxIntegral.BoxAdditiveMap.volume πLo),
      show 2 * η = ε / 2 by dsimp only [η]; ring]
  have hDiffEq : ∑ J ∈ π₀.boxes, (J.upper 0 - J.lower 0) * (f (u J 0) - f (v J 0)) =
      BoxIntegral.integralSum (fun x ↦ f (x 0)) BoxIntegral.BoxAdditiveMap.volume πHi -
        BoxIntegral.integralSum (fun x ↦ f (x 0)) BoxIntegral.BoxAdditiveMap.volume πLo := by
    simp only [BoxIntegral.integralSum, πHi, πLo, retagBoxPartition,
      BoxIntegral.BoxAdditiveMap.volume, BoxIntegral.BoxAdditiveMap.toSMul_apply,
      MeasureTheory.Measure.toBoxAdditive_apply, smul_eq_mul, ← Finset.sum_sub_distrib,
      ← mul_sub]
    exact Finset.sum_congr rfl fun J hJ ↦ by
      have hmem : J ∈ π₀ := hJ
      simp only [hVolJ J, ite_eq_left hmem]
  have hSumOsc : ∑ J ∈ π₀.boxes, (J.upper 0 - J.lower 0) * (M J - m J) ≤ ε := by
    calc
      ∑ J ∈ π₀.boxes, (J.upper 0 - J.lower 0) * (M J - m J)
        ≤ ∑ J ∈ π₀.boxes, (J.upper 0 - J.lower 0) * (f (u J 0) - f (v J 0) + 2 * η) :=
          Finset.sum_le_sum fun J hJ ↦ mul_le_mul_of_nonneg_left
            (by linarith [hu_lt J hJ, hv_lt J hJ]) (sub_nonneg.mpr (J.lower_lt_upper 0).le)
      _ = ∑ J ∈ π₀.boxes, (J.upper 0 - J.lower 0) * (f (u J 0) - f (v J 0)) +
            (∑ J ∈ π₀.boxes, (J.upper 0 - J.lower 0)) * (2 * η) := by
          simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
      _ ≤ ε / 2 + 1 * (2 * η) := by rw [hDiffEq, hSumVol]; linarith
      _ = ε := by dsimp only [η]; ring
  have hJ_memIcc (J : BoxIntegral.Box (Fin 1)) (hJ : J ∈ π₀) {x : ℝ}
      (hx : x ∈ Set.Icc (J.lower 0) (J.upper 0)) : x ∈ Set.Icc (0 : ℝ) 1 :=
    TauCeti.BoxIntegral.mem_Icc_intervalBox.mp
      (BoxIntegral.Box.le_iff_Icc.mp (π₀.le_of_mem' J hJ)
        ⟨fun i ↦ Fin.eq_zero i ▸ hx.1, fun i ↦ Fin.eq_zero i ▸ hx.2⟩)
  have hJ_bddAbove (J : BoxIntegral.Box (Fin 1)) (hJ : J ∈ π₀) :
      BddAbove (f '' Set.Icc (J.lower 0) (J.upper 0)) :=
    ⟨C, by rintro _ ⟨x, hx, rfl⟩; exact (le_abs_self _).trans (hC x (hJ_memIcc J hJ hx))⟩
  have hJ_bddBelow (J : BoxIntegral.Box (Fin 1)) (hJ : J ∈ π₀) :
      BddBelow (f '' Set.Icc (J.lower 0) (J.upper 0)) :=
    ⟨-C, by rintro _ ⟨x, hx, rfl⟩; linarith [neg_abs_le (f x), hC x (hJ_memIcc J hJ hx)]⟩
  let sLo : ℝ → ℝ :=
    fun x ↦ ∑ J ∈ π₀.boxes, Set.indicator (Set.Ioc (J.lower 0) (J.upper 0)) (fun _ ↦ m J) x
  let sHi : ℝ → ℝ :=
    fun x ↦ ∑ J ∈ π₀.boxes, Set.indicator (Set.Ioc (J.lower 0) (J.upper 0)) (fun _ ↦ M J) x
  have hDisjVal {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) :
      ∃ J₀ ∈ π₀.boxes, x ∈ Set.Ioc (J₀.lower 0) (J₀.upper 0) ∧ sLo x = m J₀ ∧ sHi x = M J₀ := by
    have hxI : (fun _ : Fin 1 ↦ x) ∈ (I : Set (Fin 1 → ℝ)) :=
      TauCeti.BoxIntegral.mem_intervalBox.mpr hx
    rw [← hπ₀p.iUnion_eq, BoxIntegral.Prepartition.mem_iUnion] at hxI
    obtain ⟨J₀, hJ₀, hxJ₀⟩ := hxI
    have hdisj (J : BoxIntegral.Box (Fin 1)) (hJ : J ∈ π₀.boxes) (hne : J ≠ J₀) :
        x ∉ Set.Ioc (J.lower 0) (J.upper 0) := fun hxJ ↦
      Set.disjoint_left.mp (π₀.pairwiseDisjoint hJ hJ₀ hne)
        (fun i ↦ Fin.eq_zero i ▸ hxJ) hxJ₀
    refine ⟨J₀, hJ₀, hxJ₀ 0, ?_, ?_⟩
    · dsimp only [sLo]
      rw [Finset.sum_eq_single J₀
        (fun J hJ hne ↦ Set.indicator_of_notMem (hdisj J hJ hne) _) (fun h ↦ absurd hJ₀ h)]
      exact Set.indicator_of_mem (hxJ₀ 0) _
    · dsimp only [sHi]
      rw [Finset.sum_eq_single J₀
        (fun J hJ hne ↦ Set.indicator_of_notMem (hdisj J hJ hne) _) (fun h ↦ absurd hJ₀ h)]
      exact Set.indicator_of_mem (hxJ₀ 0) _
  have hBracket : ∀ x ∈ Set.Ioc (0 : ℝ) 1, sLo x ≤ f x ∧ f x ≤ sHi x := fun x hx ↦ by
    obtain ⟨J₀, hJ₀, hxJ₀, hLo, hHi⟩ := hDisjVal hx
    rw [hLo, hHi]
    exact ⟨csInf_le (hJ_bddBelow J₀ hJ₀) ⟨x, Set.Ioc_subset_Icc_self hxJ₀, rfl⟩,
      le_csSup (hJ_bddAbove J₀ hJ₀) ⟨x, Set.Ioc_subset_Icc_self hxJ₀, rfl⟩⟩
  have hIntIndGlob (J : BoxIntegral.Box (Fin 1)) (c : ℝ) :
      MeasureTheory.Integrable
        (Set.indicator (Set.Ioc (J.lower 0) (J.upper 0)) (fun _ ↦ c))
        MeasureTheory.volume := by
    have hfin : MeasureTheory.volume (Set.Ioc (J.lower 0) (J.upper 0)) < ⊤ := by
      rw [Real.volume_Ioc]
      exact ENNReal.ofReal_lt_top
    exact (MeasureTheory.integrableOn_const (C := c) (hs := hfin.ne)).integrable_indicator
      measurableSet_Ioc
  have hIntLo : IntervalIntegrable sLo MeasureTheory.volume 0 1 :=
    (MeasureTheory.integrable_finsetSum π₀.boxes fun J _ ↦ hIntIndGlob J (m J)).intervalIntegrable
  have hIntHi : IntervalIntegrable sHi MeasureTheory.volume 0 1 :=
    (MeasureTheory.integrable_finsetSum π₀.boxes fun J _ ↦ hIntIndGlob J (M J)).intervalIntegrable
  have hIntIndVal (c : BoxIntegral.Box (Fin 1) → ℝ) :
      ∫ x in (0 : ℝ)..1,
          (∑ J ∈ π₀.boxes, Set.indicator (Set.Ioc (J.lower 0) (J.upper 0)) (fun _ ↦ c J) x) =
        ∑ J ∈ π₀.boxes, (J.upper 0 - J.lower 0) * c J := by
    rw [intervalIntegral.integral_of_le zero_le_one,
      MeasureTheory.integral_finsetSum π₀.boxes fun J _ ↦ (hIntIndGlob J (c J)).integrableOn]
    refine Finset.sum_congr rfl fun J hJ ↦ ?_
    have hsub : Set.Ioc (J.lower 0) (J.upper 0) ⊆ Set.Ioc (0 : ℝ) 1 := fun x hx ↦
      TauCeti.BoxIntegral.mem_intervalBox.mp (π₀.le_of_mem' J hJ (fun i ↦ Fin.eq_zero i ▸ hx))
    rw [MeasureTheory.setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_self_of_subset_right hsub, MeasureTheory.setIntegral_const, smul_eq_mul,
      MeasureTheory.measureReal_def, Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (J.lower_lt_upper 0).le)]
  have hLo_le : ∑ J ∈ π₀.boxes, (J.upper 0 - J.lower 0) * m J ≤ ∫ x in (0 : ℝ)..1, f x := by
    rw [← hIntIndVal m, intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_of_le zero_le_one]
    exact MeasureTheory.setIntegral_mono_on hIntLo.1 (hf.intervalIntegrable zero_le_one).1
      measurableSet_Ioc fun x hx ↦ (hBracket x hx).1
  have hHi_ge : ∫ x in (0 : ℝ)..1, f x ≤ ∑ J ∈ π₀.boxes, (J.upper 0 - J.lower 0) * M J := by
    rw [← hIntIndVal M, intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_of_le zero_le_one]
    exact MeasureTheory.setIntegral_mono_on (hf.intervalIntegrable zero_le_one).1 hIntHi.1
      measurableSet_Ioc fun x hx ↦ (hBracket x hx).2
  exact ⟨π₀, m, M, hπ₀p, hBracket, ⟨hLo_le, hHi_ge⟩, hSumOsc⟩

/-- For any `1`-periodic Riemann-integrable function `f : ℝ → ℝ` on `[0, 1]` and any base
point `x : ℝ`, the equidistant sampling averages `samplingAvg f n x` converge to
`∫ t in (0 : ℝ)..1, f t` as `n → ∞`. -/
theorem tendsto_samplingAvg_of_isRiemannIntegrableOn {f : ℝ → ℝ}
    (hper : Function.Periodic f 1) (hf : MeasureTheory.IsRiemannIntegrableOn f 0 1) (x : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ samplingAvg f n x) Filter.atTop
      (nhds (∫ t in (0 : ℝ)..1, f t)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨π₀, m, Mbox, _, hBracket, ⟨hLo_le, hHi_ge⟩, hSumOsc⟩ :=
    exists_darboux_step_sandwich_unit hf (ε := ε / 2) (half_pos hε)
  let sLo : ℝ → ℝ := fun t ↦
    ∑ J ∈ π₀.boxes, Set.indicator (Set.Ioc (J.lower 0) (J.upper 0)) (fun _ ↦ m J) t
  let sHi : ℝ → ℝ := fun t ↦
    ∑ J ∈ π₀.boxes, Set.indicator (Set.Ioc (J.lower 0) (J.upper 0)) (fun _ ↦ Mbox J) t
  let SLo : ℝ := ∑ J ∈ π₀.boxes, (J.upper 0 - J.lower 0) * m J
  let SHi : ℝ := ∑ J ∈ π₀.boxes, (J.upper 0 - J.lower 0) * Mbox J
  let C_step : ℝ := ∑ J ∈ π₀.boxes, 3 * (|m J| + |Mbox J|)
  have hC_step_nn : 0 ≤ C_step := Finset.sum_nonneg fun J _ ↦ by positivity
  have hStepAvg (c : BoxIntegral.Box (Fin 1) → ℝ) (n : ℕ) :
      (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n,
          (∑ J ∈ π₀.boxes, Set.indicator (Set.Ioc (J.lower 0) (J.upper 0)) (fun _ ↦ c J)
            (Int.fract (x + (k : ℝ) / (n : ℝ)))) =
        ∑ J ∈ π₀.boxes, c J *
          ((((Finset.Icc 1 n).filter fun k : ℕ ↦
            J.lower 0 < Int.fract (x + (k : ℝ) / (n : ℝ)) ∧
              Int.fract (x + (k : ℝ) / (n : ℝ)) ≤ J.upper 0).card : ℝ) / (n : ℝ)) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    have hsum : (∑ k ∈ Finset.Icc 1 n,
        Set.indicator (Set.Ioc (J.lower 0) (J.upper 0)) (fun _ ↦ c J)
          (Int.fract (x + (k : ℝ) / (n : ℝ)))) =
        c J * (((Finset.Icc 1 n).filter fun k : ℕ ↦
          J.lower 0 < Int.fract (x + (k : ℝ) / (n : ℝ)) ∧
            Int.fract (x + (k : ℝ) / (n : ℝ)) ≤ J.upper 0).card : ℝ) := by
      simp_rw [Set.indicator_apply, Set.mem_Ioc]
      rw [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, Finset.sum_const_zero, add_zero,
        mul_comm]
    rw [hsum]
    ring
  have hStepErr (c : BoxIntegral.Box (Fin 1) → ℝ) {n : ℕ} (hn : 1 ≤ n) :
      |(n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n,
          (∑ J ∈ π₀.boxes, Set.indicator (Set.Ioc (J.lower 0) (J.upper 0)) (fun _ ↦ c J)
            (Int.fract (x + (k : ℝ) / (n : ℝ)))) -
        ∑ J ∈ π₀.boxes, (J.upper 0 - J.lower 0) * c J| ≤
        (∑ J ∈ π₀.boxes, 3 * |c J|) / (n : ℝ) := by
    rw [hStepAvg, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun J hJ ↦ ?_
    have hleI := BoxIntegral.Box.le_iff_bounds.mp (π₀.le_of_mem' J hJ)
    have h0a : (0 : ℝ) ≤ J.lower 0 := by
      simpa only [TauCeti.BoxIntegral.intervalBox_lower] using hleI.1 0
    have hab : J.lower 0 < J.upper 0 := J.lower_lt_upper 0
    have hb1 : J.upper 0 ≤ 1 := by
      simpa only [TauCeti.BoxIntegral.intervalBox_upper] using hleI.2 0
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hcard := abs_card_filter_fract_Ioc_sub_le hn x (J.lower 0) (J.upper 0) h0a hab hb1
    have heq :
        c J * ((((Finset.Icc 1 n).filter fun k : ℕ ↦
            J.lower 0 < Int.fract (x + (k : ℝ) / (n : ℝ)) ∧
              Int.fract (x + (k : ℝ) / (n : ℝ)) ≤ J.upper 0).card : ℝ) / (n : ℝ)) -
          (J.upper 0 - J.lower 0) * c J =
        c J * (((((Finset.Icc 1 n).filter fun k : ℕ ↦
            J.lower 0 < Int.fract (x + (k : ℝ) / (n : ℝ)) ∧
              Int.fract (x + (k : ℝ) / (n : ℝ)) ≤ J.upper 0).card : ℝ) -
          (n : ℝ) * (J.upper 0 - J.lower 0)) / (n : ℝ)) := by
      field_simp [hn_pos.ne']
    rw [heq, abs_mul, abs_div, abs_of_pos hn_pos]
    exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hcard hn_pos.le)
      (abs_nonneg _)).trans_eq (by ring)
  have hzero_count {n : ℕ} (hn : 1 ≤ n) :
      ((Finset.Icc 1 n).filter fun k : ℕ ↦ Int.fract (x + (k : ℝ) / (n : ℝ)) = 0).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun k₁ hk₁ k₂ hk₂ ↦ ?_
    rw [Finset.mem_filter, Finset.mem_Icc] at hk₁ hk₂
    have hfl1 := Int.fract_eq_zero_iff.mp hk₁.2
    have hfl2 := Int.fract_eq_zero_iff.mp hk₂.2
    obtain ⟨z₁, hz₁⟩ := hfl1
    obtain ⟨z₂, hz₂⟩ := hfl2
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hz12 : (z₁ : ℝ) = (z₂ : ℝ) := by
      have hlo1 : x < (z₁ : ℝ) := by
        have := div_pos (Nat.cast_pos.mpr hk₁.1.1) hn_pos
        linarith
      have hhi1 : (z₁ : ℝ) ≤ x + 1 := by
        have := (div_le_one hn_pos).mpr (Nat.cast_le.mpr hk₁.1.2)
        linarith
      have hlo2 : x < (z₂ : ℝ) := by
        have := div_pos (Nat.cast_pos.mpr hk₂.1.1) hn_pos
        linarith
      have hhi2 : (z₂ : ℝ) ≤ x + 1 := by
        have := (div_le_one hn_pos).mpr (Nat.cast_le.mpr hk₂.1.2)
        linarith
      have hlt : |((z₁ - z₂ : ℤ) : ℝ)| < 1 := by
        push_cast
        exact abs_lt.mpr ⟨by linarith, by linarith⟩
      have hz_lt : |z₁ - z₂| < 1 := by exact_mod_cast hlt
      rw [abs_lt] at hz_lt
      have : z₁ = z₂ := by omega
      exact_mod_cast this
    have hk_div : (k₁ : ℝ) / (n : ℝ) = (k₂ : ℝ) / (n : ℝ) := by linarith
    exact_mod_cast mul_right_cancel₀ hn_pos.ne'
      ((div_eq_div_iff hn_pos.ne' hn_pos.ne').mp hk_div)
  have hf_eq (k n : ℕ) : f (x + (k : ℝ) / (n : ℝ)) = f (Int.fract (x + (k : ℝ) / (n : ℝ))) := by
    conv_lhs => rw [← Int.fract_add_floor (x + (k : ℝ) / (n : ℝ))]
    simpa only [zsmul_eq_mul, mul_one] using
      hper.zsmul ⌊x + (k : ℝ) / (n : ℝ)⌋ (Int.fract (x + (k : ℝ) / (n : ℝ)))
  have hsLo0 : sLo 0 = 0 := Finset.sum_eq_zero fun J hJ ↦
    Set.indicator_of_notMem (fun hxJ ↦ by
      have h0a : (0 : ℝ) ≤ J.lower 0 := by
        simpa only [TauCeti.BoxIntegral.intervalBox_lower] using
          (BoxIntegral.Box.le_iff_bounds.mp (π₀.le_of_mem' J hJ)).1 0
      linarith [hxJ.1]) _
  have hsHi0 : sHi 0 = 0 := Finset.sum_eq_zero fun J hJ ↦
    Set.indicator_of_notMem (fun hxJ ↦ by
      have h0a : (0 : ℝ) ≤ J.lower 0 := by
        simpa only [TauCeti.BoxIntegral.intervalBox_lower] using
          (BoxIntegral.Box.le_iff_bounds.mp (π₀.le_of_mem' J hJ)).1 0
      linarith [hxJ.1]) _
  let avgLo : ℕ → ℝ := fun n ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n,
    sLo (Int.fract (x + (k : ℝ) / (n : ℝ)))
  let avgHi : ℕ → ℝ := fun n ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n,
    sHi (Int.fract (x + (k : ℝ) / (n : ℝ)))
  have havg_bd {n : ℕ} (hn : 1 ≤ n) :
      avgLo n - |f 0| / (n : ℝ) ≤ samplingAvg f n x ∧
        samplingAvg f n x ≤ avgHi n + |f 0| / (n : ℝ) := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have herr0 :
        (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n,
            (if Int.fract (x + (k : ℝ) / (n : ℝ)) = 0 then |f 0| else 0) ≤
          |f 0| / (n : ℝ) := by
      rw [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, Finset.sum_const_zero, add_zero]
      have hcard1 : (((Finset.Icc 1 n).filter
          fun k : ℕ ↦ Int.fract (x + (k : ℝ) / (n : ℝ)) = 0).card : ℝ) ≤ 1 := by
        exact_mod_cast hzero_count hn
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (by nlinarith [abs_nonneg (f 0)]) (inv_nonneg.mpr hn_pos.le)
    have hptLo (k : ℕ) :
        sLo (Int.fract (x + (k : ℝ) / (n : ℝ))) -
            (if Int.fract (x + (k : ℝ) / (n : ℝ)) = 0 then |f 0| else 0) ≤
          f (Int.fract (x + (k : ℝ) / (n : ℝ))) := by
      by_cases h0 : Int.fract (x + (k : ℝ) / (n : ℝ)) = 0
      · simp only [h0, ↓reduceIte, hsLo0, zero_sub]
        exact neg_abs_le (f 0)
      · have hpos : 0 < Int.fract (x + (k : ℝ) / (n : ℝ)) :=
          lt_of_le_of_ne (Int.fract_nonneg _) (Ne.symm h0)
        have hmem : Int.fract (x + (k : ℝ) / (n : ℝ)) ∈ Set.Ioc (0 : ℝ) 1 :=
          ⟨hpos, (Int.fract_lt_one _).le⟩
        simp only [h0, ↓reduceIte, sub_zero]
        exact (hBracket _ hmem).1
    have hptHi (k : ℕ) :
        f (Int.fract (x + (k : ℝ) / (n : ℝ))) ≤
          sHi (Int.fract (x + (k : ℝ) / (n : ℝ))) +
            (if Int.fract (x + (k : ℝ) / (n : ℝ)) = 0 then |f 0| else 0) := by
      by_cases h0 : Int.fract (x + (k : ℝ) / (n : ℝ)) = 0
      · simp only [h0, ↓reduceIte, hsHi0, zero_add]
        exact le_abs_self (f 0)
      · have hpos : 0 < Int.fract (x + (k : ℝ) / (n : ℝ)) :=
          lt_of_le_of_ne (Int.fract_nonneg _) (Ne.symm h0)
        have hmem : Int.fract (x + (k : ℝ) / (n : ℝ)) ∈ Set.Ioc (0 : ℝ) 1 :=
          ⟨hpos, (Int.fract_lt_one _).le⟩
        simp only [h0, ↓reduceIte, add_zero]
        exact (hBracket _ hmem).2
    have hLo := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (s := Finset.Icc 1 n) fun k _ ↦ hptLo k)
      (inv_nonneg.mpr hn_pos.le)
    have hHi := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (s := Finset.Icc 1 n) fun k _ ↦ hptHi k)
      (inv_nonneg.mpr hn_pos.le)
    rw [Finset.sum_sub_distrib, mul_sub] at hLo
    rw [Finset.sum_add_distrib, mul_add] at hHi
    have hsamp_eq : samplingAvg f n x =
        (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, f (Int.fract (x + (k : ℝ) / (n : ℝ))) := by
      rw [samplingAvg_def]
      congr 1
      exact Finset.sum_congr rfl fun k _ ↦ hf_eq k n
    rw [← hsamp_eq] at hLo hHi
    change avgLo n - (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n,
      (if Int.fract (x + (k : ℝ) / (n : ℝ)) = 0 then |f 0| else 0) ≤ samplingAvg f n x at hLo
    change samplingAvg f n x ≤ avgHi n + (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n,
      (if Int.fract (x + (k : ℝ) / (n : ℝ)) = 0 then |f 0| else 0) at hHi
    exact ⟨by linarith, by linarith⟩
  let K_tot : ℝ := C_step + |f 0|
  have hK_nn : 0 ≤ K_tot := add_nonneg hC_step_nn (abs_nonneg _)
  obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt (div_pos (half_pos hε) (by linarith : 0 < K_tot + 1))
  refine ⟨N₀ + 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hK_lt : C_step / (n : ℝ) + |f 0| / (n : ℝ) < ε / 2 := by
    have h1 : (1 : ℝ) / (n : ℝ) ≤ 1 / ((N₀ : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hn)
    have h2 : K_tot / (n : ℝ) ≤ (K_tot + 1) * (1 / ((N₀ : ℝ) + 1)) := by
      rw [div_eq_mul_inv, ← one_div]
      exact mul_le_mul (by linarith) h1 (by positivity) (by positivity)
    have h3 : (K_tot + 1) * (1 / ((N₀ : ℝ) + 1)) < ε / 2 := by
      have := (lt_div_iff₀' (by linarith : 0 < K_tot + 1)).mp hN₀
      linarith
    have h4 : K_tot / (n : ℝ) = C_step / (n : ℝ) + |f 0| / (n : ℝ) := add_div _ _ _
    linarith
  have hLo_err : |avgLo n - SLo| ≤ (∑ J ∈ π₀.boxes, 3 * |m J|) / (n : ℝ) := hStepErr m hn1
  have hHi_err : |avgHi n - SHi| ≤ (∑ J ∈ π₀.boxes, 3 * |Mbox J|) / (n : ℝ) := hStepErr Mbox hn1
  have hm_le : (∑ J ∈ π₀.boxes, 3 * |m J|) ≤ C_step :=
    Finset.sum_le_sum fun J _ ↦ by linarith [abs_nonneg (Mbox J)]
  have hM_le : (∑ J ∈ π₀.boxes, 3 * |Mbox J|) ≤ C_step :=
    Finset.sum_le_sum fun J _ ↦ by linarith [abs_nonneg (m J)]
  have hLo_err' : |avgLo n - SLo| ≤ C_step / (n : ℝ) :=
    hLo_err.trans (div_le_div_of_nonneg_right hm_le hn_pos.le)
  have hHi_err' : |avgHi n - SHi| ≤ C_step / (n : ℝ) :=
    hHi_err.trans (div_le_div_of_nonneg_right hM_le hn_pos.le)
  have hDiffOsc : SHi - SLo ≤ ε / 2 := by
    dsimp only [SLo, SHi]
    rw [← Finset.sum_sub_distrib]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun J _ ↦ by ring)) hSumOsc
  have hLo_int : SLo ≤ ∫ t in (0 : ℝ)..1, f t := hLo_le
  have hHi_int : ∫ t in (0 : ℝ)..1, f t ≤ SHi := hHi_ge
  obtain ⟨hlow, hhigh⟩ := havg_bd hn1
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [(abs_le.mp hLo_err').1], by linarith [(abs_le.mp hHi_err').2]⟩

/-- Complex version of the Riemann-integrable sampling limit: for a `1`-periodic function
`f : ℝ → ℂ` that is complex Riemann integrable on `[0, 1]`, `samplingAvgC f n x` converges to
`∫ t in (0 : ℝ)..1, f t` as `n → ∞`. -/
theorem tendsto_samplingAvgC_of_isRiemannIntegrableOnComplex {f : ℝ → ℂ}
    (hper : Function.Periodic f 1) (hf : MeasureTheory.IsRiemannIntegrableOnComplex f 0 1)
    (x : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ samplingAvgC f n x) Filter.atTop
      (nhds (∫ t in (0 : ℝ)..1, f t)) := by
  have hre_per : Function.Periodic (fun t ↦ (f t).re) 1 := fun t ↦ by simp [hper t]
  have him_per : Function.Periodic (fun t ↦ (f t).im) 1 := fun t ↦ by simp [hper t]
  have hre := tendsto_samplingAvg_of_isRiemannIntegrableOn hre_per hf.re x
  have him := tendsto_samplingAvg_of_isRiemannIntegrableOn him_per hf.im x
  rw [← hf.integral_re zero_le_one] at hre
  rw [← hf.integral_im zero_le_one] at him
  have hre_eq (n : ℕ) : (samplingAvgC f n x).re = samplingAvg (fun t ↦ (f t).re) n x := by
    simp [samplingAvgC_def, samplingAvg_def, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
      Complex.re_sum]
  have him_eq (n : ℕ) : (samplingAvgC f n x).im = samplingAvg (fun t ↦ (f t).im) n x := by
    simp [samplingAvgC_def, samplingAvg_def, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
      Complex.im_sum]
  simp_rw [← hre_eq] at hre
  simp_rw [← him_eq] at him
  have hsum := hre.ofReal.add (him.ofReal.mul_const Complex.I)
  simpa only [Complex.re_add_im] using hsum

/-! ### Quadratic Trapezoidal Bound for Lipschitz Derivatives -/

/-- If `deriv f` is `C`-Lipschitz (`0 ≤ C`), then `deriv f` is continuous. -/
theorem continuous_deriv_of_lipschitz {f : ℝ → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hLip : ∀ x y : ℝ, |deriv f x - deriv f y| ≤ C * |x - y|) :
    Continuous (deriv f) := by
  have hLipWith : LipschitzWith (Real.toNNReal C) (deriv f) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal C hC]
    exact hLip x y
  exact hLipWith.continuous

private lemma trapezoidal_interval_error_le {f : ℝ → ℝ}
    (hf : Differentiable ℝ f) {C : ℝ} (hC : 0 ≤ C)
    (hLip : ∀ x y : ℝ, |deriv f x - deriv f y| ≤ C * |x - y|) {a b : ℝ} (hab : a ≤ b) :
    |(∫ t in a..b, f t) - ((b - a) / 2) * (f a + f b)| ≤ C * (b - a) ^ 3 / 12 := by
  have hcont_f : Continuous f := hf.continuous
  have hcont_df : Continuous (deriv f) := continuous_deriv_of_lipschitz hC hLip
  let mid : ℝ := (a + b) / 2
  let v : ℝ → ℝ := fun t ↦ t - mid
  have hv_deriv : ∀ t ∈ Set.uIcc a b, HasDerivAt v 1 t := fun t _ ↦
    (hasDerivAt_id t).sub_const mid
  have hf_deriv : ∀ t ∈ Set.uIcc a b, HasDerivAt f (deriv f t) t := fun t _ ↦
    (hf t).hasDerivAt
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    hv_deriv hf_deriv (continuousOn_const.intervalIntegrable) (hcont_df.intervalIntegrable a b)
  have hbdry : v b * f b - v a * f a = ((b - a) / 2) * (f a + f b) := by
    dsimp only [v, mid]
    ring
  have h_lin_zero : ∫ t in a..b, v t = 0 := by
    have hderiv_sq : ∀ t ∈ Set.uIcc a b, HasDerivAt (fun s : ℝ ↦ (s - mid) ^ 2 / 2) (v t) t := by
      intro t _
      have h1 : HasDerivAt (fun s : ℝ ↦ s - mid) 1 t := (hasDerivAt_id t).sub_const mid
      have h2 := h1.pow 2
      refine (h2.div_const 2).congr_deriv ?_
      dsimp only [v]
      norm_num
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_sq
      ((continuous_id.sub continuous_const).intervalIntegrable a b)]
    dsimp only [mid]
    ring
  have hint_err :
      (∫ t in a..b, f t) - ((b - a) / 2) * (f a + f b) =
        - ∫ t in a..b, v t * (deriv f t - deriv f mid) := by
    have hsub :
        ∫ t in a..b, v t * (deriv f t - deriv f mid) =
          ∫ t in a..b, v t * deriv f t := by
      have h1 : IntervalIntegrable (fun t ↦ v t * deriv f t) volume a b :=
        ((continuous_id.sub continuous_const).mul hcont_df).intervalIntegrable a b
      have h2 : IntervalIntegrable (fun t ↦ v t * deriv f mid) volume a b :=
        ((continuous_id.sub continuous_const).mul continuous_const).intervalIntegrable a b
      simp_rw [mul_sub]
      rw [intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_mul_const, h_lin_zero,
        zero_mul, sub_zero]
    rw [hsub]
    simp only [one_mul] at hibp
    rw [hbdry] at hibp
    linarith
  have hsq_int : ∫ t in a..b, (v t) ^ 2 = (b - a) ^ 3 / 12 := by
    have hderiv_cube :
        ∀ t ∈ Set.uIcc a b, HasDerivAt (fun s : ℝ ↦ (s - mid) ^ 3 / 3) ((v t) ^ 2) t := by
      intro t _
      have h1 : HasDerivAt (fun s : ℝ ↦ s - mid) 1 t := (hasDerivAt_id t).sub_const mid
      have h2 := h1.pow 3
      refine (h2.div_const 3).congr_deriv ?_
      dsimp only [v]
      norm_num
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_cube
      (((continuous_id.sub continuous_const).pow 2).intervalIntegrable a b)]
    dsimp only [mid]
    ring
  rw [hint_err, abs_neg]
  have hnorm := intervalIntegral.norm_integral_le_integral_norm
    (μ := MeasureTheory.volume) (f := fun t ↦ v t * (deriv f t - deriv f mid)) (a := a) (b := b)
  simp only [Real.norm_eq_abs] at hnorm
  have hpt : ∀ t ∈ Set.Icc a b, |v t * (deriv f t - deriv f mid)| ≤ C * (v t) ^ 2 := fun t _ ↦ by
    rw [abs_mul]
    calc
      |v t| * |deriv f t - deriv f mid| ≤ |v t| * (C * |t - mid|) :=
        mul_le_mul_of_nonneg_left (hLip t mid) (abs_nonneg _)
      _ = C * (v t) ^ 2 := by
        dsimp only [v]
        rw [← sq_abs]
        ring
  have hmono :
      ∫ t in a..b, |v t * (deriv f t - deriv f mid)| ≤ ∫ t in a..b, C * (v t) ^ 2 := by
    refine intervalIntegral.integral_mono_on hab ?_ ?_ hpt
    · exact (((continuous_id.sub continuous_const).mul
        (hcont_df.sub continuous_const)).abs).intervalIntegrable a b
    · exact (continuous_const.mul ((continuous_id.sub continuous_const).pow 2)).intervalIntegrable
        a b
  calc
    |∫ t in a..b, v t * (deriv f t - deriv f mid)|
      ≤ ∫ t in a..b, |v t * (deriv f t - deriv f mid)| := hnorm hab
    _ ≤ ∫ t in a..b, C * (v t) ^ 2 := hmono
    _ = C * ∫ t in a..b, (v t) ^ 2 := intervalIntegral.integral_const_mul _ _
    _ = C * (b - a) ^ 3 / 12 := by rw [hsq_int]; ring

/-- Shift equivalence between `Finset.range n` sums of `g (m + 1)` and `Finset.Icc 1 n` sums of
`g m`. -/
theorem sum_range_succ_eq_sum_Icc {E : Type*} [AddCommMonoid E] (g : ℕ → E) (n : ℕ) :
    ∑ m ∈ Finset.range n, g (m + 1) = ∑ m ∈ Finset.Icc 1 n, g m := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, Finset.sum_Icc_succ_top (Nat.succ_pos k), ih]

/-- Uniform quadratic sampling error bound: if `f : ℝ → ℝ` is `1`-periodic, differentiable, and
`deriv f` is `C`-Lipschitz (`0 ≤ C`), then
`|(∫ t in 0..1, f t) - samplingAvg f n x| ≤ C / (12 * n^2)` for every `n ≥ 1` and `x : ℝ`. -/
theorem proposition1_samplingAvg_error_sharp {f : ℝ → ℝ}
    (hper : Function.Periodic f 1) (hf : Differentiable ℝ f) {C : ℝ} (hC : 0 ≤ C)
    (hLip : ∀ x y : ℝ, |deriv f x - deriv f y| ≤ C * |x - y|)
    {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    |(∫ t in (0 : ℝ)..1, f t) - samplingAvg f n x| ≤ C / (12 * (n : ℝ) ^ 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let pt : ℕ → ℝ := fun m ↦ x + (m : ℝ) / (n : ℝ)
  have hint_shift : ∫ t in (0 : ℝ)..1, f t = ∫ t in pt 0..pt n, f t := by
    have hpt0 : pt 0 = x := by simp [pt]
    have hptn : pt n = x + 1 := by
      dsimp only [pt]
      rw [div_self hn_pos.ne']
    rw [hpt0, hptn]
    exact (integral_shift_eq_zero_one hper x).symm
  have hint_split : ∑ m ∈ Finset.range n, ∫ t in pt m..pt (m + 1), f t = ∫ t in pt 0..pt n, f t :=
    intervalIntegral.sum_integral_adjacent_intervals fun m _ ↦
      hf.continuous.intervalIntegrable (pt m) (pt (m + 1))
  have hsamp_trap :
      ∑ m ∈ Finset.range n, ((pt (m + 1) - pt m) / 2) * (f (pt m) + f (pt (m + 1))) =
        samplingAvg f n x := by
    have hstep (m : ℕ) : pt (m + 1) - pt m = (n : ℝ)⁻¹ := by
      dsimp only [pt]
      push_cast
      field_simp [hn_pos.ne']
      ring
    simp_rw [hstep, ← Finset.mul_sum]
    have hsum_pair :
        ∑ m ∈ Finset.range n, (f (pt m) + f (pt (m + 1))) =
          ∑ m ∈ Finset.range n, f (pt m) + ∑ m ∈ Finset.range n, f (pt (m + 1)) :=
      Finset.sum_add_distrib
    have hsum_shift : ∑ m ∈ Finset.range n, f (pt (m + 1)) = ∑ m ∈ Finset.Icc 1 n, f (pt m) :=
      sum_range_succ_eq_sum_Icc (fun m ↦ f (pt m)) n
    have hsum_range : ∑ m ∈ Finset.range n, f (pt m) = ∑ m ∈ Finset.Icc 1 n, f (pt m) := by
      have h1 : samplingAvg f n x = (n : ℝ)⁻¹ * ∑ m ∈ Finset.Icc 1 n, f (pt m) := rfl
      have h2 := samplingAvg_eq_range hper n x
      rw [h1] at h2
      exact (mul_left_cancel₀ (inv_ne_zero hn_pos.ne') h2).symm
    rw [hsum_pair, hsum_shift, hsum_range, samplingAvg_def]
    dsimp only [pt]
    ring
  rw [hint_shift, ← hint_split, ← hsamp_trap, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    ∑ m ∈ Finset.range n,
        |(∫ t in pt m..pt (m + 1), f t) -
          ((pt (m + 1) - pt m) / 2) * (f (pt m) + f (pt (m + 1)))|
      ≤ ∑ m ∈ Finset.range n, C * (pt (m + 1) - pt m) ^ 3 / 12 := by
        refine Finset.sum_le_sum fun m _ ↦ ?_
        have hle : pt m ≤ pt (m + 1) := by
          dsimp only [pt]
          gcongr
          linarith
        exact trapezoidal_interval_error_le hf hC hLip hle
    _ = ∑ _m ∈ Finset.range n, C * ((n : ℝ)⁻¹) ^ 3 / 12 := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        have hstep : pt (m + 1) - pt m = (n : ℝ)⁻¹ := by
          dsimp only [pt]
          push_cast
          field_simp [hn_pos.ne']
          ring
        rw [hstep]
    _ = C / (12 * (n : ℝ) ^ 2) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp [hn_pos.ne']

/-- Uniform quadratic sampling error bound for `1`-periodic functions with `C`-Lipschitz
derivative: `|(∫ t in 0..1, f t) - samplingAvg f n x| ≤ C / n^2` for all `n ≥ 1` and `x : ℝ`. -/
theorem proposition1_samplingAvg_error {f : ℝ → ℝ}
    (hper : Function.Periodic f 1) (hf : Differentiable ℝ f) {C : ℝ} (hC : 0 ≤ C)
    (hLip : ∀ x y : ℝ, |deriv f x - deriv f y| ≤ C * |x - y|)
    {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    |(∫ t in (0 : ℝ)..1, f t) - samplingAvg f n x| ≤ C / (n : ℝ) ^ 2 := by
  refine (proposition1_samplingAvg_error_sharp hper hf hC hLip hn x).trans ?_
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  exact div_le_div_of_nonneg_left hC (by positivity) (by nlinarith [sq_nonneg (n : ℝ)])

end Papers.arxiv_2012_06963
