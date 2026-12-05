module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joel L. Schiff, "The Arithmetic Fourier
   Transform", arXiv:2012.06963, https://arxiv.org/abs/2012.06963v1. Original paper copyright (c)
   2020 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_06963.Sampling
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.UniformSpace.UniformConvergence

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Wintner's Arithmetic Fourier Transform and Bruns's Formula

This module formalizes Section 3 and the main Arithmetic Fourier Transform theorem of Section 4 of
Joel L. Schiff, "The Arithmetic Fourier Transform" (`main.tex`,
lines 259–271 and 315–342, `arXiv:2012.06963`), in Lean with standard axioms:

1. **Fourier cosine and sine coefficients and AFT modes**: defines `fourierCosCoeff`,
   `fourierSinCoeff`, and `aftMode` via `samplingAvg`.
2. **Wintner's Arithmetic Fourier Transform theorem**: proves that for any $1$-periodic
   differentiable real function $f$ with $C$-Lipschitz derivative and zero mean on $[0, 1]$, the
   inner Möbius series $\sum_{k=1}^{\infty} \mu(k) s_{kn}(x)$ converges uniformly and
   absolutely to the $n$-th Fourier mode $a_n \cos(2\pi n x) + b_n \sin(2\pi n x)$
   (`aftMode_eq_fourier`), and the outer mode series converges uniformly and absolutely back to
   $f(x)$ (`theorem2_wintner_aft`).
3. **Bruns's cosine and Wintner's sine formulas**: evaluates `theorem2_wintner_aft` at $x = 0$ and
   $x = 1/(4n)$ (`bruns_cosine_aft`, `wintner_sine_aft`), and instantiates all hypotheses on the
   non-degenerate witness $x \mapsto \cos(2\pi x)$ (`cosTwoPi_wintner_aft_witness`).

## Main declarations

- `Papers.arxiv_2012_06963.fourierCosCoeff`, `Papers.arxiv_2012_06963.fourierCosCoeff_def`,
  `Papers.arxiv_2012_06963.fourierSinCoeff`, `Papers.arxiv_2012_06963.fourierSinCoeff_def`:
  Fourier cosine and sine coefficients of $1$-periodic functions.
- `Papers.arxiv_2012_06963.aftMode`, `Papers.arxiv_2012_06963.aftMode_def`:
  the $n$-th AFT harmonic mode $\sum_{k=1}^{\infty} \mu(k) s_{kn}(x)$.
- `Papers.arxiv_2012_06963.aftMode_eq_fourier`,
  `Papers.arxiv_2012_06963.theorem2_wintner_aft`: Wintner's Arithmetic Fourier Transform theorem.
- `Papers.arxiv_2012_06963.bruns_cosine_aft`,
  `Papers.arxiv_2012_06963.wintner_sine_aft`: Bruns's cosine formula and Wintner's sine formula.
- `Papers.arxiv_2012_06963.cosTwoPi_periodic`,
  `Papers.arxiv_2012_06963.cosTwoPi_deriv_lipschitz`,
  `Papers.arxiv_2012_06963.cosTwoPi_integral_zero`,
  `Papers.arxiv_2012_06963.cosTwoPi_wintner_aft_witness`: non-degenerate witness on
  $x \mapsto \cos(2\pi x)$.

## Source correspondence

- `main.tex` (`arXiv:2012.06963`):
  - Section 3, eq. (2) (lines 259–271): `bruns_cosine_aft`.
  - Section 4, Theorem 2, eqs. (4)–(6), and sine formula (lines 315–342): `fourierCosCoeff`,
    `fourierSinCoeff`, `aftMode`, `theorem2_wintner_aft`, `bruns_cosine_aft`, `wintner_sine_aft`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2012_06963

open Complex Filter Finset MeasureTheory Metric Real Topology
open scoped ArithmeticFunction.Moebius

/-! ### Fourier Coefficients and Wintner's AFT Modes -/

/-- The `n`-th Fourier cosine coefficient `2 ∫_0^1 f(t) cos(2π n t) dt`. -/
noncomputable def fourierCosCoeff (f : ℝ → ℝ) (n : ℕ) : ℝ :=
  2 * ∫ t in (0 : ℝ)..1, f t * Real.cos (2 * Real.pi * (n : ℝ) * t)

/-- Definitional unfolding of `fourierCosCoeff`. -/
theorem fourierCosCoeff_def (f : ℝ → ℝ) (n : ℕ) :
    fourierCosCoeff f n = 2 * ∫ t in (0 : ℝ)..1, f t * Real.cos (2 * Real.pi * (n : ℝ) * t) :=
  rfl

/-- The `n`-th Fourier sine coefficient `2 ∫_0^1 f(t) sin(2π n t) dt`. -/
noncomputable def fourierSinCoeff (f : ℝ → ℝ) (n : ℕ) : ℝ :=
  2 * ∫ t in (0 : ℝ)..1, f t * Real.sin (2 * Real.pi * (n : ℝ) * t)

/-- Definitional unfolding of `fourierSinCoeff`. -/
theorem fourierSinCoeff_def (f : ℝ → ℝ) (n : ℕ) :
    fourierSinCoeff f n = 2 * ∫ t in (0 : ℝ)..1, f t * Real.sin (2 * Real.pi * (n : ℝ) * t) :=
  rfl

/-- The `n`-th Arithmetic Fourier Transform harmonic mode
`∑' k : ℕ+, μ(k) * samplingAvg f (k * n) x`. -/
noncomputable def aftMode (f : ℝ → ℝ) (n : ℕ+) (x : ℝ) : ℝ :=
  ∑' k : ℕ+, (ArithmeticFunction.moebius (k : ℕ) : ℝ) *
    samplingAvg f ((k : ℕ) * (n : ℕ)) x

/-- Definitional unfolding of `aftMode`. -/
theorem aftMode_def (f : ℝ → ℝ) (n : ℕ+) (x : ℝ) :
    aftMode f n x = ∑' k : ℕ+, (ArithmeticFunction.moebius (k : ℕ) : ℝ) *
      samplingAvg f ((k : ℕ) * (n : ℕ)) x :=
  rfl

/-! ### Fourier Decay and Pointwise Series Convergence -/

private lemma periodic_deriv_of_periodic {f : ℝ → ℝ}
    (hper : Function.Periodic f 1) (hf : Differentiable ℝ f) :
    Function.Periodic (deriv f) 1 := fun x ↦ by
  have hfun : (fun t : ℝ ↦ f (t + 1)) = f := funext hper
  have h1 : HasDerivAt (fun t : ℝ ↦ f (t + 1)) (deriv f (x + 1)) x := by
    have hcomp := (hf (x + 1)).hasDerivAt.comp x ((hasDerivAt_id x).add_const 1)
    simpa only [Function.comp_def, id_eq, mul_one] using hcomp
  have h2 : deriv (fun t : ℝ ↦ f (t + 1)) x = deriv f x := by rw [hfun]
  rw [h1.deriv] at h2
  exact h2

private noncomputable def circleLift (f : ℝ → ℝ) (hper : Function.Periodic f 1)
    (hf : Continuous f) : C(AddCircle (1 : ℝ), ℂ) where
  toFun := AddCircle.liftIoc 1 0 (fun t : ℝ ↦ (f t : ℂ))
  continuous_toFun := AddCircle.liftIoc_zero_continuous
    (by
      have h10 : f 0 = f 1 := by simpa using (hper 0).symm
      rw [h10])
    (Complex.continuous_ofReal.comp hf).continuousOn

private lemma circleLift_coe {f : ℝ → ℝ} (hper : Function.Periodic f 1) (hf : Continuous f)
    (t : ℝ) : circleLift f hper hf (t : AddCircle (1 : ℝ)) = (f t : ℂ) := by
  have h10 : f 0 = f 1 := by simpa using (hper 0).symm
  have h1 : (fun s : ℝ ↦ (f s : ℂ)) 0 = (fun s : ℝ ↦ (f s : ℂ)) (0 + 1) := by
    dsimp only
    rw [zero_add, h10]
  dsimp only [circleLift, ContinuousMap.coe_mk]
  rw [← AddCircle.coe_fract t, AddCircle.liftIoc_eq_liftIco h1,
    AddCircle.liftIco_zero_coe_apply ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩]
  congr 1
  conv_rhs => rw [← Int.fract_add_floor t]
  simpa only [zsmul_eq_mul, mul_one] using (hper.zsmul ⌊t⌋ (Int.fract t)).symm

private lemma fourierCoeff_circleLift_eq_on {f : ℝ → ℝ} (hper : Function.Periodic f 1)
    (hf : Continuous f) (m : ℤ) :
    fourierCoeff (circleLift f hper hf) m =
      fourierCoeffOn (a := (0 : ℝ)) (b := (1 : ℝ)) zero_lt_one (fun t : ℝ ↦ (f t : ℂ)) m := by
  rw [fourierCoeff_eq_intervalIntegral _ m 0,
    fourierCoeffOn_eq_integral (f := fun t : ℝ ↦ (f t : ℂ)) m zero_lt_one]
  simp only [zero_add, sub_zero, one_div, inv_one, one_smul]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [circleLift_coe]
  simp only [smul_eq_mul, fourier_coe_apply, sub_zero]

private lemma fourierCoeff_circleLift_zero {f : ℝ → ℝ} (hper : Function.Periodic f 1)
    (hf : Continuous f) (hzero : ∫ t in (0 : ℝ)..1, f t = 0) :
    fourierCoeff (circleLift f hper hf) 0 = 0 := by
  rw [fourierCoeff_eq_intervalIntegral _ 0 0, zero_add, one_div, inv_one, one_smul]
  have hint :
      ∫ t in (0 : ℝ)..1,
          fourier (T := (1 : ℝ)) (-0) (t : AddCircle (1 : ℝ)) •
            circleLift f hper hf (t : AddCircle (1 : ℝ)) =
        ∫ t in (0 : ℝ)..1, (f t : ℂ) := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp [circleLift_coe]
  rw [hint, intervalIntegral.integral_ofReal, hzero, Complex.ofReal_zero]

private lemma norm_fourierCoeff_circleLift_le {f : ℝ → ℝ}
    (hper : Function.Periodic f 1) (hf : Differentiable ℝ f) {C : ℝ} (hC : 0 ≤ C)
    (hLip : ∀ x y : ℝ, |deriv f x - deriv f y| ≤ C * |x - y|) {m : ℤ} (hm : m ≠ 0) :
    ‖fourierCoeff (circleLift f hper hf.continuous) m‖ ≤ C / (8 * Real.pi * (m : ℝ) ^ 2) := by
  rw [fourierCoeff_circleLift_eq_on]
  have hcont_df : Continuous (deriv f) := continuous_deriv_of_lipschitz hC hLip
  have hper_df : Function.Periodic (deriv f) 1 := periodic_deriv_of_periodic hper hf
  let fc : ℝ → ℂ := fun t ↦ (f t : ℂ)
  let fc' : ℝ → ℂ := fun t ↦ ((deriv f t : ℝ) : ℂ)
  have hfc_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt fc (fc' t) t := fun t _ ↦
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hf t).hasDerivAt
  have hfc'_int : IntervalIntegrable fc' volume 0 1 :=
    (Complex.continuous_ofReal.comp hcont_df).intervalIntegrable 0 1
  have hibp := fourierCoeffOn_of_hasDerivAt zero_lt_one hm hfc_deriv hfc'_int
  have hbdry : fc 1 - fc 0 = 0 := by
    dsimp only [fc]
    have h10 : f 1 = f 0 := by simpa using hper 0
    rw [h10, sub_self]
  rw [hbdry, mul_zero, zero_sub, Complex.ofReal_one, Complex.ofReal_zero, sub_zero, one_mul,
    one_div] at hibp
  have hshift_bd : ‖fourierCoeffOn zero_lt_one fc' m‖ ≤ C / (4 * |(m : ℝ)|) := by
    let h : ℝ := 1 / 2 / (-m : ℤ)
    have hper_int :
        Function.Periodic (fun t : ℝ ↦ fourier (T := (1 : ℝ)) (-m) (t : AddCircle (1 : ℝ)) * fc' t)
          1 := fun t ↦ by
      dsimp only [fc']
      have h1 : ((t + 1 : ℝ) : AddCircle (1 : ℝ)) = (t : AddCircle (1 : ℝ)) :=
        AddCircle.coe_add_period 1 t
      rw [h1, hper_df t]
    have h_int_shift :
        ∫ t in (0 : ℝ)..1, fourier (T := (1 : ℝ)) (-m) (t : AddCircle (1 : ℝ)) * fc' t =
          - ∫ t in (0 : ℝ)..1,
              fourier (T := (1 : ℝ)) (-m) (t : AddCircle (1 : ℝ)) * fc' (t + h) := by
      have hper_eq := hper_int.intervalIntegral_add_eq h 0
      simp only [zero_add] at hper_eq
      rw [← hper_eq]
      have hcomp :
          ∫ t in (0 : ℝ)..1,
              fourier (T := (1 : ℝ)) (-m) ((t + h : ℝ) : AddCircle (1 : ℝ)) * fc' (t + h) =
            ∫ t in h..(h + 1),
              fourier (T := (1 : ℝ)) (-m) (t : AddCircle (1 : ℝ)) * fc' t := by
        simpa only [add_comm _ h, add_zero] using intervalIntegral.integral_comp_add_left
          (fun t ↦ fourier (T := (1 : ℝ)) (-m) (t : AddCircle (1 : ℝ)) * fc' t) h
          (a := (0 : ℝ)) (b := (1 : ℝ))
      rw [← hcomp, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      have hneg := fourier_add_half_inv_index (T := (1 : ℝ)) (neg_ne_zero.mpr hm) zero_lt_one
        (t : AddCircle (1 : ℝ))
      have hcast : ((t + h : ℝ) : AddCircle (1 : ℝ)) =
          (t : AddCircle (1 : ℝ)) + ((1 / 2 / (-m : ℤ) : ℝ) : AddCircle (1 : ℝ)) := rfl
      rw [hcast, hneg, neg_mul]
    have h2eq :
        (2 : ℂ) * fourierCoeffOn zero_lt_one fc' m =
          ∫ t in (0 : ℝ)..1,
            fourier (T := (1 : ℝ)) (-m) (t : AddCircle (1 : ℝ)) * (fc' t - fc' (t + h)) := by
      rw [fourierCoeffOn_eq_integral, sub_zero, one_div, inv_one, one_smul]
      simp only [smul_eq_mul]
      have hint1 : IntervalIntegrable
          (fun t : ℝ ↦ fourier (T := (1 : ℝ)) (-m) (t : AddCircle (1 : ℝ)) * fc' t) volume 0 1 :=
        Continuous.intervalIntegrable (by fun_prop) 0 1
      have hint2 : IntervalIntegrable
          (fun t : ℝ ↦ fourier (T := (1 : ℝ)) (-m) (t : AddCircle (1 : ℝ)) * fc' (t + h))
          volume 0 1 :=
        Continuous.intervalIntegrable (by fun_prop) 0 1
      have hsum :
          (2 : ℂ) * ∫ t in (0 : ℝ)..1,
              fourier (T := (1 : ℝ)) (-m) (t : AddCircle (1 : ℝ)) * fc' t =
            (∫ t in (0 : ℝ)..1, fourier (T := (1 : ℝ)) (-m) (t : AddCircle (1 : ℝ)) * fc' t) -
              ∫ t in (0 : ℝ)..1,
                fourier (T := (1 : ℝ)) (-m) (t : AddCircle (1 : ℝ)) * fc' (t + h) := by
        rw [h_int_shift]
        ring
      rw [hsum, ← intervalIntegral.integral_sub hint1 hint2]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      ring
    have hm_abs_pos : 0 < |(m : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hm)
    have hh_abs : |h| = 1 / (2 * |(m : ℝ)|) := by
      dsimp only [h]
      rw [abs_div, abs_div, abs_one, abs_of_pos two_pos, Int.cast_neg, abs_neg, div_div]
    have hnorm2 : ‖(2 : ℂ) * fourierCoeffOn zero_lt_one fc' m‖ ≤ C / (2 * |(m : ℝ)|) := by
      rw [h2eq]
      have hconst := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
        (f := fun t : ℝ ↦
          fourier (T := (1 : ℝ)) (-m) (t : AddCircle (1 : ℝ)) * (fc' t - fc' (t + h)))
        (C := C / (2 * |(m : ℝ)|)) fun t _ ↦ ?_
      · simpa only [sub_zero, abs_one, mul_one] using hconst
      · rw [norm_mul, fourier_apply, Circle.norm_coe, one_mul]
        dsimp only [fc']
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        calc
          |deriv f t - deriv f (t + h)| ≤ C * |t - (t + h)| := hLip t (t + h)
          _ = C * |h| := by rw [show t - (t + h) = -h by ring, abs_neg]
          _ = C / (2 * |(m : ℝ)|) := by rw [hh_abs, mul_one_div]
    rw [norm_mul, Complex.norm_ofNat] at hnorm2
    calc
      ‖fourierCoeffOn zero_lt_one fc' m‖
        = (2 * ‖fourierCoeffOn zero_lt_one fc' m‖) / 2 := by ring
      _ ≤ (C / (2 * |(m : ℝ)|)) / 2 := div_le_div_of_nonneg_right hnorm2 (by norm_num)
      _ = C / (4 * |(m : ℝ)|) := by ring
  have hm_abs_pos : 0 < |(m : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hm)
  rw [hibp, norm_mul, norm_neg, norm_inv, norm_mul, norm_mul, norm_mul, norm_neg,
    Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I,
    mul_one, Complex.norm_intCast]
  calc
    (2 * Real.pi * |(m : ℝ)|)⁻¹ * ‖fourierCoeffOn zero_lt_one fc' m‖
      ≤ (2 * Real.pi * |(m : ℝ)|)⁻¹ * (C / (4 * |(m : ℝ)|)) :=
        mul_le_mul_of_nonneg_left hshift_bd (by positivity)
    _ = C / (8 * Real.pi * (m : ℝ) ^ 2) := by
        rw [← sq_abs (m : ℝ)]
        ring

private lemma summable_inv_sq_pnat : Summable (fun k : ℕ+ ↦ ((k : ℝ) ^ 2)⁻¹) := by
  have h1 : Summable (fun k : ℕ ↦ ((k : ℝ) ^ 2)⁻¹) := by
    simpa only [one_div] using Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)
  exact h1.comp_injective PNat.coe_injective

private lemma summable_fourierCoeff_circleLift {f : ℝ → ℝ}
    (hper : Function.Periodic f 1) (hf : Differentiable ℝ f) {C : ℝ} (hC : 0 ≤ C)
    (hLip : ∀ x y : ℝ, |deriv f x - deriv f y| ≤ C * |x - y|) :
    Summable (fourierCoeff (circleLift f hper hf.continuous)) := by
  refine Summable.of_norm ?_
  rw [summable_int_iff_summable_nat_and_neg]
  have hnat0 : Summable (fun m : ℕ ↦ ((m : ℝ) ^ 2)⁻¹) := by
    simpa only [one_div] using Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)
  have hnat : Summable (fun m : ℕ ↦ (C / (8 * Real.pi)) * ((m : ℝ) ^ 2)⁻¹) :=
    hnat0.mul_left (C / (8 * Real.pi))
  constructor
  · rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      ((summable_nat_add_iff 1).mpr hnat)
    have hbd := norm_fourierCoeff_circleLift_le hper hf hC hLip
      (Int.natCast_ne_zero.mpr (Nat.succ_ne_zero m))
    refine hbd.trans_eq ?_
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    push_cast [Nat.cast_succ]
    field_simp [Real.pi_ne_zero, hm1.ne']
  · rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      ((summable_nat_add_iff 1).mpr hnat)
    have hbd := norm_fourierCoeff_circleLift_le hper hf hC hLip
      (neg_ne_zero.mpr (Int.natCast_ne_zero.mpr (Nat.succ_ne_zero m)))
    refine hbd.trans_eq ?_
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    push_cast [Int.cast_neg, neg_sq, Nat.cast_succ]
    field_simp [Real.pi_ne_zero, hm1.ne']

private lemma exp_neg_ofReal_mul_I (r : ℝ) :
    Complex.exp (-((r : ℝ) : ℂ) * Complex.I) =
      (Real.cos r : ℂ) - (Real.sin r : ℂ) * Complex.I := by
  rw [show -((r : ℝ) : ℂ) * Complex.I = ((-r : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  push_cast
  ring

private lemma ofReal_fourierCosCoeff_eq {f : ℝ → ℝ} (hper : Function.Periodic f 1)
    (hf : Continuous f) (m : ℕ) :
    (fourierCosCoeff f m : ℂ) =
      fourierCoeff (circleLift f hper hf) (m : ℤ) +
        fourierCoeff (circleLift f hper hf) (-(m : ℤ)) := by
  rw [fourierCoeff_circleLift_eq_on, fourierCoeff_circleLift_eq_on,
    fourierCoeffOn_eq_integral, fourierCoeffOn_eq_integral]
  simp only [sub_zero, one_div, inv_one, one_smul, smul_eq_mul, neg_neg]
  rw [← intervalIntegral.integral_add
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
    (Continuous.intervalIntegrable (by fun_prop) 0 1)]
  have heq :
      (fun t : ℝ ↦
        fourier (T := (1 - 0 : ℝ)) (-(m : ℤ)) (t : AddCircle (1 - 0 : ℝ)) * (f t : ℂ) +
          fourier (T := (1 - 0 : ℝ)) (m : ℤ) (t : AddCircle (1 - 0 : ℝ)) * (f t : ℂ)) =
        fun t : ℝ ↦ ((2 * (f t * Real.cos (2 * Real.pi * (m : ℝ) * t)) : ℝ) : ℂ) := by
    ext t
    rw [fourier_coe_apply, fourier_coe_apply, sub_zero]
    have h1 : 2 * (Real.pi : ℂ) * Complex.I * ((-(m : ℤ) : ℤ) : ℂ) * (t : ℂ) / (1 : ℝ) =
        -((2 * Real.pi * (m : ℝ) * t : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    have h2 : 2 * (Real.pi : ℂ) * Complex.I * ((m : ℤ) : ℂ) * (t : ℂ) / (1 : ℝ) =
        ((2 * Real.pi * (m : ℝ) * t : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [h1, h2, exp_neg_ofReal_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring
  rw [heq, intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul,
    fourierCosCoeff_def]

private lemma ofReal_fourierSinCoeff_eq {f : ℝ → ℝ} (hper : Function.Periodic f 1)
    (hf : Continuous f) (m : ℕ) :
    (fourierSinCoeff f m : ℂ) =
      Complex.I * (fourierCoeff (circleLift f hper hf) (m : ℤ) -
        fourierCoeff (circleLift f hper hf) (-(m : ℤ))) := by
  rw [fourierCoeff_circleLift_eq_on, fourierCoeff_circleLift_eq_on,
    fourierCoeffOn_eq_integral, fourierCoeffOn_eq_integral]
  simp only [sub_zero, one_div, inv_one, one_smul, smul_eq_mul, neg_neg]
  rw [← intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
    (Continuous.intervalIntegrable (by fun_prop) 0 1),
    ← intervalIntegral.integral_const_mul]
  have heq :
      (fun t : ℝ ↦
        Complex.I * (fourier (T := (1 - 0 : ℝ)) (-(m : ℤ)) (t : AddCircle (1 - 0 : ℝ)) * (f t : ℂ) -
          fourier (T := (1 - 0 : ℝ)) (m : ℤ) (t : AddCircle (1 - 0 : ℝ)) * (f t : ℂ))) =
        fun t : ℝ ↦ ((2 * (f t * Real.sin (2 * Real.pi * (m : ℝ) * t)) : ℝ) : ℂ) := by
    ext t
    rw [fourier_coe_apply, fourier_coe_apply, sub_zero]
    have h1 : 2 * (Real.pi : ℂ) * Complex.I * ((-(m : ℤ) : ℤ) : ℂ) * (t : ℂ) / (1 : ℝ) =
        -((2 * Real.pi * (m : ℝ) * t : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    have h2 : 2 * (Real.pi : ℂ) * Complex.I * ((m : ℤ) : ℂ) * (t : ℂ) / (1 : ℝ) =
        ((2 * Real.pi * (m : ℝ) * t : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [h1, h2, exp_neg_ofReal_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_ofNat]
    linear_combination -2 * (f t : ℂ) * (Real.sin (2 * Real.pi * (m : ℝ) * t) : ℂ) * Complex.I_sq
  rw [heq, intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul,
    fourierSinCoeff_def]

private lemma fourier_pair_eq_trig {f : ℝ → ℝ} (hper : Function.Periodic f 1)
    (hf : Continuous f) (m : ℕ+) (x : ℝ) :
    fourierCoeff (circleLift f hper hf) (m : ℤ) •
          fourier (T := (1 : ℝ)) (m : ℤ) (x : AddCircle (1 : ℝ)) +
        fourierCoeff (circleLift f hper hf) (-(m : ℤ)) •
          fourier (T := (1 : ℝ)) (-(m : ℤ)) (x : AddCircle (1 : ℝ)) =
      ((fourierCosCoeff f (m : ℕ) * Real.cos (2 * Real.pi * (m : ℝ) * x) +
        fourierSinCoeff f (m : ℕ) * Real.sin (2 * Real.pi * (m : ℝ) * x) : ℝ) : ℂ) := by
  let c₁ := fourierCoeff (circleLift f hper hf) (m : ℤ)
  let c₂ := fourierCoeff (circleLift f hper hf) (-(m : ℤ))
  have hcos : (fourierCosCoeff f (m : ℕ) : ℂ) = c₁ + c₂ := ofReal_fourierCosCoeff_eq hper hf m
  have hsin : (fourierSinCoeff f (m : ℕ) : ℂ) = Complex.I * (c₁ - c₂) :=
    ofReal_fourierSinCoeff_eq hper hf m
  have h1 : fourier (T := (1 : ℝ)) (m : ℤ) (x : AddCircle (1 : ℝ)) =
      (Real.cos (2 * Real.pi * (m : ℝ) * x) : ℂ) +
        (Real.sin (2 * Real.pi * (m : ℝ) * x) : ℂ) * Complex.I := by
    rw [fourier_coe_apply]
    have hexp : 2 * (Real.pi : ℂ) * Complex.I * ((m : ℤ) : ℂ) * (x : ℂ) / (1 : ℝ) =
        ((2 * Real.pi * (m : ℝ) * x : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hexp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have h2 : fourier (T := (1 : ℝ)) (-(m : ℤ)) (x : AddCircle (1 : ℝ)) =
      (Real.cos (2 * Real.pi * (m : ℝ) * x) : ℂ) -
        (Real.sin (2 * Real.pi * (m : ℝ) * x) : ℂ) * Complex.I := by
    rw [fourier_coe_apply]
    have hexp : 2 * (Real.pi : ℂ) * Complex.I * ((-(m : ℤ) : ℤ) : ℂ) * (x : ℂ) / (1 : ℝ) =
        -((2 * Real.pi * (m : ℝ) * x : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hexp, exp_neg_ofReal_mul_I]
  simp only [smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul]
  rw [hcos, hsin, h1, h2]
  change c₁ * _ + c₂ * _ = _
  ring

private lemma hasSum_pnat_add_neg_of_hasSum_int {E : Type*} [NormedAddCommGroup E]
    [CompleteSpace E] {g : ℤ → E} {L : E} (hg : Summable g) (hg0 : g 0 = 0)
    (hsum : HasSum g L) :
    HasSum (fun m : ℕ+ ↦ g (m : ℤ) + g (-(m : ℤ))) L := by
  have hpos : Summable (fun m : ℕ+ ↦ g (m : ℤ)) :=
    hg.comp_injective (fun a b h ↦ PNat.coe_injective (Int.ofNat.inj h))
  have hneg : Summable (fun m : ℕ+ ↦ g (-(m : ℤ))) :=
    hg.comp_injective (fun a b h ↦ by
      have hab : (a : ℤ) = (b : ℤ) := neg_inj.mp h
      exact PNat.coe_injective (Int.ofNat.inj hab))
  have hboth : HasSum (fun m : ℕ+ ↦ g (m : ℤ) + g (-(m : ℤ)))
      ((∑' m : ℕ+, g (m : ℤ)) + ∑' m : ℕ+, g (-(m : ℤ))) :=
    hpos.hasSum.add hneg.hasSum
  suffices htsum : (∑' m : ℕ+, g (m : ℤ)) + ∑' m : ℕ+, g (-(m : ℤ)) = L by
    rwa [htsum] at hboth
  let s : ℕ+ ⊕ ℕ+ → ℤ := Sum.elim (fun m ↦ (m : ℤ)) (fun m ↦ -(m : ℤ))
  have hs_inj : Function.Injective s := by
    rintro (a | a) (b | b) hab
    · exact congrArg Sum.inl (PNat.coe_injective (Int.ofNat.inj hab))
    · exfalso
      have ha : 0 < (a : ℕ) := a.2
      have hb : 0 < (b : ℕ) := b.2
      dsimp only [s, Sum.elim] at hab
      omega
    · exfalso
      have ha : 0 < (a : ℕ) := a.2
      have hb : 0 < (b : ℕ) := b.2
      dsimp only [s, Sum.elim] at hab
      omega
    · exact congrArg Sum.inr (PNat.coe_injective (Int.ofNat.inj (neg_inj.mp hab)))
  have hsupp : ∀ z : ℤ, z ∉ Set.range s → g z = 0 := by
    intro z hz
    rcases Int.lt_trichotomy z 0 with hzlt | rfl | hzgt
    · exfalso
      apply hz
      have hpos_z : 0 < -z := by omega
      have htoNat : (((-z).toNat : ℕ) : ℤ) = -z := Int.toNat_of_nonneg hpos_z.le
      have hn0 : 0 < (-z).toNat := Int.lt_toNat.mpr hpos_z
      refine ⟨Sum.inr ⟨(-z).toNat, hn0⟩, ?_⟩
      change -((((-z).toNat : ℕ) : ℤ)) = z
      rw [htoNat, neg_neg]
    · exact hg0
    · exfalso
      apply hz
      have htoNat : ((z.toNat : ℕ) : ℤ) = z := Int.toNat_of_nonneg hzgt.le
      have hn0 : 0 < z.toNat := Int.lt_toNat.mpr hzgt
      refine ⟨Sum.inl ⟨z.toNat, hn0⟩, ?_⟩
      dsimp only [s, Sum.elim]
      exact htoNat
  have hs_sum : HasSum (fun x : ℕ+ ⊕ ℕ+ ↦ g (s x)) L :=
    (Function.Injective.hasSum_iff hs_inj hsupp).mpr (by simpa only [Function.comp_def] using hsum)
  have hsum_lr : HasSum (fun x : ℕ+ ⊕ ℕ+ ↦ g (s x))
      ((∑' m : ℕ+, g (m : ℤ)) + ∑' m : ℕ+, g (-(m : ℤ))) :=
    hpos.hasSum.sum hneg.hasSum
  exact hsum_lr.unique hs_sum

private lemma hasSum_trig_series_of_lip {f : ℝ → ℝ}
    (hper : Function.Periodic f 1) (hf : Differentiable ℝ f) {C : ℝ} (hC : 0 ≤ C)
    (hLip : ∀ x y : ℝ, |deriv f x - deriv f y| ≤ C * |x - y|)
    (hzero : ∫ t in (0 : ℝ)..1, f t = 0) (x : ℝ) :
    HasSum (fun m : ℕ+ ↦
      fourierCosCoeff f (m : ℕ) * Real.cos (2 * Real.pi * (m : ℝ) * x) +
        fourierSinCoeff f (m : ℕ) * Real.sin (2 * Real.pi * (m : ℝ) * x)) (f x) := by
  let F := circleLift f hper hf.continuous
  have hsum_F := summable_fourierCoeff_circleLift hper hf hC hLip
  have hpt := has_pointwise_sum_fourier_series_of_summable hsum_F (x : AddCircle (1 : ℝ))
  rw [circleLift_coe] at hpt
  have hg_sum : Summable (fun m : ℤ ↦
      fourierCoeff F m • fourier (T := (1 : ℝ)) m (x : AddCircle (1 : ℝ))) :=
    hpt.summable
  have hg0 :
      fourierCoeff F 0 • fourier (T := (1 : ℝ)) (0 : ℤ) (x : AddCircle (1 : ℝ)) = 0 := by
    rw [fourierCoeff_circleLift_zero hper hf.continuous hzero, zero_smul]
  have hpnat := hasSum_pnat_add_neg_of_hasSum_int hg_sum hg0 hpt
  have heq :
      (fun m : ℕ+ ↦
        fourierCoeff F (m : ℤ) • fourier (T := (1 : ℝ)) (m : ℤ) (x : AddCircle (1 : ℝ)) +
          fourierCoeff F (-(m : ℤ)) •
            fourier (T := (1 : ℝ)) (-(m : ℤ)) (x : AddCircle (1 : ℝ))) =
      fun m : ℕ+ ↦
        ((fourierCosCoeff f (m : ℕ) * Real.cos (2 * Real.pi * (m : ℝ) * x) +
          fourierSinCoeff f (m : ℕ) * Real.sin (2 * Real.pi * (m : ℝ) * x) : ℝ) : ℂ) := by
    ext m
    exact fourier_pair_eq_trig hper hf.continuous m x
  rw [heq] at hpnat
  simpa only [Complex.reCLM_apply, Complex.ofReal_re] using Complex.reCLM.hasSum hpnat

private lemma avg_cos_roots_of_unity {N : ℕ} (hN : 1 ≤ N) (m : ℕ) (x : ℝ) :
    (N : ℝ)⁻¹ * ∑ p ∈ Finset.Icc 1 N, Real.cos (2 * Real.pi * (m : ℝ) * (x + (p : ℝ) / (N : ℝ))) =
      if N ∣ m then Real.cos (2 * Real.pi * (m : ℝ) * x) else 0 := by
  have hC :
      (N : ℂ)⁻¹ * ∑ p ∈ Finset.Icc 1 N,
          Complex.exp (Complex.I * (m : ℂ) * (2 * Real.pi * ((x + (p : ℝ) / (N : ℝ) : ℝ) : ℂ))) =
        if (N : ℤ) ∣ (m : ℤ) then
          Complex.exp (Complex.I * (m : ℂ) * (2 * Real.pi * (x : ℂ)))
        else 0 := by
    have hfac :
        ∑ p ∈ Finset.Icc 1 N,
            Complex.exp (Complex.I * (m : ℂ) *
              (2 * Real.pi * ((x + (p : ℝ) / (N : ℝ) : ℝ) : ℂ))) =
          Complex.exp (Complex.I * (m : ℂ) * (2 * Real.pi * (x : ℂ))) *
            ∑ p ∈ Finset.Icc 1 N,
              Complex.exp (Complex.I * (m : ℂ) * (2 * Real.pi * (p : ℂ) / (N : ℂ))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hroot :
        ∑ p ∈ Finset.Icc 1 N,
            Complex.exp (Complex.I * (m : ℂ) * (2 * Real.pi * (p : ℂ) / (N : ℂ))) =
          if (N : ℤ) ∣ (m : ℤ) then (N : ℂ) else 0 := by
      simpa using lemma1_sum_roots_of_unity hN (m : ℤ)
    rw [hfac, hroot]
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    by_cases h : (N : ℤ) ∣ (m : ℤ)
    · simp only [h, ↓reduceIte]; field_simp [hN0]
    · simp only [h, ↓reduceIte, mul_zero]
  have hre := congrArg Complex.re hC
  have hlhs :
      ((N : ℂ)⁻¹ * ∑ p ∈ Finset.Icc 1 N,
          Complex.exp (Complex.I * (m : ℂ) *
            (2 * Real.pi * ((x + (p : ℝ) / (N : ℝ) : ℝ) : ℂ)))).re =
        (N : ℝ)⁻¹ * ∑ p ∈ Finset.Icc 1 N,
          Real.cos (2 * Real.pi * (m : ℝ) * (x + (p : ℝ) / (N : ℝ))) := by
    rw [show (N : ℂ)⁻¹ = (((N : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul,
      Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hexp : Complex.I * (m : ℂ) * (2 * Real.pi * ((x + (p : ℝ) / (N : ℝ) : ℝ) : ℂ)) =
        ((2 * Real.pi * (m : ℝ) * (x + (p : ℝ) / (N : ℝ)) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hexp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  have hrhs :
      (if (N : ℤ) ∣ (m : ℤ) then
          Complex.exp (Complex.I * (m : ℂ) * (2 * Real.pi * (x : ℂ)))
        else 0).re =
        if N ∣ m then Real.cos (2 * Real.pi * (m : ℝ) * x) else 0 := by
    have hdvd : (N : ℤ) ∣ (m : ℤ) ↔ N ∣ m := Int.ofNat_dvd
    by_cases h : N ∣ m
    · rw [ite_eq_left (hdvd.mpr h), ite_eq_left h]
      have hexp : Complex.I * (m : ℂ) * (2 * Real.pi * (x : ℂ)) =
          ((2 * Real.pi * (m : ℝ) * x : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [hexp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      ring
    · rw [ite_eq_right (mt hdvd.mp h), ite_eq_right h, Complex.zero_re]
  rw [hlhs, hrhs] at hre
  exact hre

private lemma avg_sin_roots_of_unity {N : ℕ} (hN : 1 ≤ N) (m : ℕ) (x : ℝ) :
    (N : ℝ)⁻¹ * ∑ p ∈ Finset.Icc 1 N, Real.sin (2 * Real.pi * (m : ℝ) * (x + (p : ℝ) / (N : ℝ))) =
      if N ∣ m then Real.sin (2 * Real.pi * (m : ℝ) * x) else 0 := by
  have hC :
      (N : ℂ)⁻¹ * ∑ p ∈ Finset.Icc 1 N,
          Complex.exp (Complex.I * (m : ℂ) * (2 * Real.pi * ((x + (p : ℝ) / (N : ℝ) : ℝ) : ℂ))) =
        if (N : ℤ) ∣ (m : ℤ) then
          Complex.exp (Complex.I * (m : ℂ) * (2 * Real.pi * (x : ℂ)))
        else 0 := by
    have hfac :
        ∑ p ∈ Finset.Icc 1 N,
            Complex.exp (Complex.I * (m : ℂ) *
              (2 * Real.pi * ((x + (p : ℝ) / (N : ℝ) : ℝ) : ℂ))) =
          Complex.exp (Complex.I * (m : ℂ) * (2 * Real.pi * (x : ℂ))) *
            ∑ p ∈ Finset.Icc 1 N,
              Complex.exp (Complex.I * (m : ℂ) * (2 * Real.pi * (p : ℂ) / (N : ℂ))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hroot :
        ∑ p ∈ Finset.Icc 1 N,
            Complex.exp (Complex.I * (m : ℂ) * (2 * Real.pi * (p : ℂ) / (N : ℂ))) =
          if (N : ℤ) ∣ (m : ℤ) then (N : ℂ) else 0 := by
      simpa using lemma1_sum_roots_of_unity hN (m : ℤ)
    rw [hfac, hroot]
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    by_cases h : (N : ℤ) ∣ (m : ℤ)
    · simp only [h, ↓reduceIte]; field_simp [hN0]
    · simp only [h, ↓reduceIte, mul_zero]
  have him := congrArg Complex.im hC
  have hlhs :
      ((N : ℂ)⁻¹ * ∑ p ∈ Finset.Icc 1 N,
          Complex.exp (Complex.I * (m : ℂ) *
            (2 * Real.pi * ((x + (p : ℝ) / (N : ℝ) : ℝ) : ℂ)))).im =
        (N : ℝ)⁻¹ * ∑ p ∈ Finset.Icc 1 N,
          Real.sin (2 * Real.pi * (m : ℝ) * (x + (p : ℝ) / (N : ℝ))) := by
    rw [show (N : ℂ)⁻¹ = (((N : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.im_ofReal_mul,
      Complex.im_sum]
    congr 1
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hexp : Complex.I * (m : ℂ) * (2 * Real.pi * ((x + (p : ℝ) / (N : ℝ) : ℝ) : ℂ)) =
        ((2 * Real.pi * (m : ℝ) * (x + (p : ℝ) / (N : ℝ)) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hexp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  have hrhs :
      (if (N : ℤ) ∣ (m : ℤ) then
          Complex.exp (Complex.I * (m : ℂ) * (2 * Real.pi * (x : ℂ)))
        else 0).im =
        if N ∣ m then Real.sin (2 * Real.pi * (m : ℝ) * x) else 0 := by
    have hdvd : (N : ℤ) ∣ (m : ℤ) ↔ N ∣ m := Int.ofNat_dvd
    by_cases h : N ∣ m
    · rw [ite_eq_left (hdvd.mpr h), ite_eq_left h]
      have hexp : Complex.I * (m : ℂ) * (2 * Real.pi * (x : ℂ)) =
          ((2 * Real.pi * (m : ℝ) * x : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [hexp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      ring
    · rw [ite_eq_right (mt hdvd.mp h), ite_eq_right h, Complex.zero_im]
  rw [hlhs, hrhs] at him
  exact him

private lemma hasSum_samplingAvg_trig {f : ℝ → ℝ}
    (hper : Function.Periodic f 1) (hf : Differentiable ℝ f) {C : ℝ} (hC : 0 ≤ C)
    (hLip : ∀ x y : ℝ, |deriv f x - deriv f y| ≤ C * |x - y|)
    (hzero : ∫ t in (0 : ℝ)..1, f t = 0) (N : ℕ+) (x : ℝ) :
    HasSum (fun r : ℕ+ ↦
      fourierCosCoeff f ((r : ℕ) * (N : ℕ)) *
          Real.cos (2 * Real.pi * (((r : ℕ) * (N : ℕ) : ℕ) : ℝ) * x) +
        fourierSinCoeff f ((r : ℕ) * (N : ℕ)) *
          Real.sin (2 * Real.pi * (((r : ℕ) * (N : ℕ) : ℕ) : ℝ) * x))
      (samplingAvg f (N : ℕ) x) := by
  let T (m : ℕ) (t : ℝ) : ℝ :=
    fourierCosCoeff f m * Real.cos (2 * Real.pi * (m : ℝ) * t) +
      fourierSinCoeff f m * Real.sin (2 * Real.pi * (m : ℝ) * t)
  have hpt (p : ℕ) : HasSum (fun m : ℕ+ ↦ T (m : ℕ) (x + (p : ℝ) / ((N : ℕ) : ℝ)))
      (f (x + (p : ℝ) / ((N : ℕ) : ℝ))) :=
    hasSum_trig_series_of_lip hper hf hC hLip hzero (x + (p : ℝ) / ((N : ℕ) : ℝ))
  have hfin : HasSum (fun m : ℕ+ ↦
      ∑ p ∈ Finset.Icc 1 (N : ℕ), T (m : ℕ) (x + (p : ℝ) / ((N : ℕ) : ℝ)))
      (∑ p ∈ Finset.Icc 1 (N : ℕ), f (x + (p : ℝ) / ((N : ℕ) : ℝ))) :=
    hasSum_sum fun p _ ↦ hpt p
  have hscaled : HasSum (fun m : ℕ+ ↦
        ((N : ℕ) : ℝ)⁻¹ * ∑ p ∈ Finset.Icc 1 (N : ℕ),
          T (m : ℕ) (x + (p : ℝ) / ((N : ℕ) : ℝ)))
      (samplingAvg f (N : ℕ) x) := by
    simpa only [samplingAvg_def] using hfin.mul_left (((N : ℕ) : ℝ)⁻¹)
  have hterm_eq (m : ℕ+) :
      ((N : ℕ) : ℝ)⁻¹ * ∑ p ∈ Finset.Icc 1 (N : ℕ),
          T (m : ℕ) (x + (p : ℝ) / ((N : ℕ) : ℝ)) =
        if (N : ℕ) ∣ (m : ℕ) then T (m : ℕ) x else 0 := by
    have hc :
        ((N : ℕ) : ℝ)⁻¹ * ∑ p ∈ Finset.Icc 1 (N : ℕ),
            Real.cos (2 * Real.pi * ((m : ℕ) : ℝ) * (x + (p : ℝ) / ((N : ℕ) : ℝ))) =
          if (N : ℕ) ∣ (m : ℕ) then Real.cos (2 * Real.pi * ((m : ℕ) : ℝ) * x) else 0 :=
      avg_cos_roots_of_unity N.2 (m : ℕ) x
    have hs :
        ((N : ℕ) : ℝ)⁻¹ * ∑ p ∈ Finset.Icc 1 (N : ℕ),
            Real.sin (2 * Real.pi * ((m : ℕ) : ℝ) * (x + (p : ℝ) / ((N : ℕ) : ℝ))) =
          if (N : ℕ) ∣ (m : ℕ) then Real.sin (2 * Real.pi * ((m : ℕ) : ℝ) * x) else 0 :=
      avg_sin_roots_of_unity N.2 (m : ℕ) x
    have hlin :
        ((N : ℕ) : ℝ)⁻¹ * ∑ p ∈ Finset.Icc 1 (N : ℕ),
            T (m : ℕ) (x + (p : ℝ) / ((N : ℕ) : ℝ)) =
          fourierCosCoeff f (m : ℕ) *
              (((N : ℕ) : ℝ)⁻¹ * ∑ p ∈ Finset.Icc 1 (N : ℕ),
                Real.cos (2 * Real.pi * ((m : ℕ) : ℝ) * (x + (p : ℝ) / ((N : ℕ) : ℝ)))) +
            fourierSinCoeff f (m : ℕ) *
              (((N : ℕ) : ℝ)⁻¹ * ∑ p ∈ Finset.Icc 1 (N : ℕ),
                Real.sin (2 * Real.pi * ((m : ℕ) : ℝ) * (x + (p : ℝ) / ((N : ℕ) : ℝ)))) := by
      dsimp only [T]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, mul_add]
      ring
    rw [hlin, hc, hs]
    dsimp only [T]
    split_ifs <;> simp
  simp_rw [hterm_eq] at hscaled
  let ι : ℕ+ → ℕ+ := fun r ↦ r * N
  have hι_inj : Function.Injective ι := fun r₁ r₂ hr ↦ by
    have : (r₁ : ℕ) * (N : ℕ) = (r₂ : ℕ) * (N : ℕ) := congrArg PNat.val hr
    exact PNat.coe_injective (Nat.eq_of_mul_eq_mul_right N.2 this)
  have hsupp : ∀ m : ℕ+, m ∉ Set.range ι →
      (if (N : ℕ) ∣ (m : ℕ) then T (m : ℕ) x else 0) = 0 := by
    intro m hm
    rw [ite_eq_right]
    rintro ⟨r, hr⟩
    exfalso
    apply hm
    rcases eq_or_ne r 0 with rfl | hr0
    · simp at hr
    · let rpos : ℕ+ := ⟨r, Nat.pos_of_ne_zero hr0⟩
      refine ⟨rpos, Subtype.ext ?_⟩
      change ((rpos * N : ℕ+) : ℕ) = (m : ℕ)
      rw [PNat.mul_coe]
      change r * (N : ℕ) = (m : ℕ)
      rw [mul_comm, ← hr]
  have hcomp := (Function.Injective.hasSum_iff hι_inj hsupp).mpr hscaled
  dsimp only [Function.comp_def] at hcomp
  refine hcomp.congr_fun fun r ↦ ?_
  have hdvd : (N : ℕ) ∣ (r : ℕ) * (N : ℕ) := ⟨(r : ℕ), mul_comm _ _⟩
  simp only [ι, PNat.mul_coe, hdvd, ↓reduceIte, Nat.cast_mul, T]

private lemma abs_fourierCosCoeff_le {f : ℝ → ℝ}
    (hper : Function.Periodic f 1) (hf : Differentiable ℝ f) {C : ℝ} (hC : 0 ≤ C)
    (hLip : ∀ x y : ℝ, |deriv f x - deriv f y| ≤ C * |x - y|) (m : ℕ+) :
    |fourierCosCoeff f (m : ℕ)| ≤ C / (4 * Real.pi * (m : ℝ) ^ 2) := by
  have heq := ofReal_fourierCosCoeff_eq hper hf.continuous (m : ℕ)
  have h1 := norm_fourierCoeff_circleLift_le hper hf hC hLip (m := (m : ℤ))
    (Int.natCast_ne_zero.mpr m.2.ne')
  have h2 := norm_fourierCoeff_circleLift_le hper hf hC hLip (m := -(m : ℤ))
    (neg_ne_zero.mpr (Int.natCast_ne_zero.mpr m.2.ne'))
  push_cast at h1 h2
  have hnorm : |fourierCosCoeff f (m : ℕ)| = ‖(fourierCosCoeff f (m : ℕ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm, heq]
  calc
    ‖fourierCoeff (circleLift f hper hf.continuous) (m : ℤ) +
        fourierCoeff (circleLift f hper hf.continuous) (-(m : ℤ))‖
      ≤ ‖fourierCoeff (circleLift f hper hf.continuous) (m : ℤ)‖ +
          ‖fourierCoeff (circleLift f hper hf.continuous) (-(m : ℤ))‖ := norm_add_le _ _
    _ ≤ C / (8 * Real.pi * (m : ℝ) ^ 2) + C / (8 * Real.pi * (-(m : ℝ)) ^ 2) :=
        add_le_add h1 h2
    _ = C / (4 * Real.pi * (m : ℝ) ^ 2) := by ring

private lemma abs_fourierSinCoeff_le {f : ℝ → ℝ}
    (hper : Function.Periodic f 1) (hf : Differentiable ℝ f) {C : ℝ} (hC : 0 ≤ C)
    (hLip : ∀ x y : ℝ, |deriv f x - deriv f y| ≤ C * |x - y|) (m : ℕ+) :
    |fourierSinCoeff f (m : ℕ)| ≤ C / (4 * Real.pi * (m : ℝ) ^ 2) := by
  have heq := ofReal_fourierSinCoeff_eq hper hf.continuous (m : ℕ)
  have h1 := norm_fourierCoeff_circleLift_le hper hf hC hLip (m := (m : ℤ))
    (Int.natCast_ne_zero.mpr m.2.ne')
  have h2 := norm_fourierCoeff_circleLift_le hper hf hC hLip (m := -(m : ℤ))
    (neg_ne_zero.mpr (Int.natCast_ne_zero.mpr m.2.ne'))
  push_cast at h1 h2
  have hnorm : |fourierSinCoeff f (m : ℕ)| = ‖(fourierSinCoeff f (m : ℕ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm, heq, norm_mul, Complex.norm_I, one_mul]
  calc
    ‖fourierCoeff (circleLift f hper hf.continuous) (m : ℤ) -
        fourierCoeff (circleLift f hper hf.continuous) (-(m : ℤ))‖
      ≤ ‖fourierCoeff (circleLift f hper hf.continuous) (m : ℤ)‖ +
          ‖fourierCoeff (circleLift f hper hf.continuous) (-(m : ℤ))‖ := norm_sub_le _ _
    _ ≤ C / (8 * Real.pi * (m : ℝ) ^ 2) + C / (8 * Real.pi * (-(m : ℝ)) ^ 2) :=
        add_le_add h1 h2
    _ = C / (4 * Real.pi * (m : ℝ) ^ 2) := by ring

private lemma sum_moebius_divisors_pnat (j : ℕ+) :
    ∑ d ∈ (j : ℕ).divisors, (ArithmeticFunction.moebius d : ℝ) = if j = 1 then 1 else 0 := by
  have h_m := congrFun (congrArg DFunLike.coe ArithmeticFunction.moebius_mul_coe_zeta) (j : ℕ)
  rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h_m
  have hreal : (∑ d ∈ (j : ℕ).divisors, (ArithmeticFunction.moebius d : ℝ)) =
      ((if (j : ℕ) = 1 then (1 : ℤ) else 0 : ℤ) : ℝ) := by
    exact_mod_cast h_m
  rw [hreal]
  have h1 : (j : ℕ) = 1 ↔ j = 1 := ⟨fun h ↦ PNat.coe_injective h, fun h ↦ congrArg PNat.val h⟩
  simp only [h1]
  split_ifs <;> simp

/-- For a `1`-periodic differentiable function `f : ℝ → ℝ` with `C`-Lipschitz derivative and mean
zero on `[0, 1]`, the `n`-th AFT harmonic mode `aftMode f n x` equals the `n`-th trigonometric
Fourier mode `a_n cos(2π n x) + b_n sin(2π n x)`. -/
theorem aftMode_eq_fourier {f : ℝ → ℝ}
    (hper : Function.Periodic f 1) (hf : Differentiable ℝ f) {C : ℝ} (hC : 0 ≤ C)
    (hLip : ∀ x y : ℝ, |deriv f x - deriv f y| ≤ C * |x - y|)
    (hzero : ∫ t in (0 : ℝ)..1, f t = 0) (n : ℕ+) (x : ℝ) :
    aftMode f n x =
      fourierCosCoeff f (n : ℕ) * Real.cos (2 * Real.pi * (n : ℝ) * x) +
        fourierSinCoeff f (n : ℕ) * Real.sin (2 * Real.pi * (n : ℝ) * x) := by
  let T (m : ℕ+) : ℝ :=
    fourierCosCoeff f (m : ℕ) * Real.cos (2 * Real.pi * (m : ℝ) * x) +
      fourierSinCoeff f (m : ℕ) * Real.sin (2 * Real.pi * (m : ℝ) * x)
  have hT_bd (m : ℕ+) : |T m| ≤ (C / (2 * Real.pi)) * ((m : ℝ) ^ 2)⁻¹ := by
    have hc := abs_fourierCosCoeff_le hper hf hC hLip m
    have hs := abs_fourierSinCoeff_le hper hf hC hLip m
    calc
      |T m| ≤ |fourierCosCoeff f (m : ℕ) * Real.cos (2 * Real.pi * (m : ℝ) * x)| +
          |fourierSinCoeff f (m : ℕ) * Real.sin (2 * Real.pi * (m : ℝ) * x)| := abs_add_le _ _
      _ = |fourierCosCoeff f (m : ℕ)| * |Real.cos (2 * Real.pi * (m : ℝ) * x)| +
          |fourierSinCoeff f (m : ℕ)| * |Real.sin (2 * Real.pi * (m : ℝ) * x)| := by
          rw [abs_mul, abs_mul]
      _ ≤ (C / (4 * Real.pi * (m : ℝ) ^ 2)) * 1 + (C / (4 * Real.pi * (m : ℝ) ^ 2)) * 1 :=
          add_le_add
            (mul_le_mul hc (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity))
            (mul_le_mul hs (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity))
      _ = (C / (2 * Real.pi)) * ((m : ℝ) ^ 2)⁻¹ := by ring
  let g : ℕ+ × ℕ+ → ℝ := fun p ↦ (ArithmeticFunction.moebius (p.1 : ℕ) : ℝ) * T (p.2 * p.1 * n)
  have hmaj_sum : Summable (fun p : ℕ+ × ℕ+ ↦
      (C / (2 * Real.pi)) * (((p.1 : ℝ) ^ 2)⁻¹ * ((p.2 : ℝ) ^ 2)⁻¹)) :=
    (summable_inv_sq_pnat.mul_of_nonneg summable_inv_sq_pnat
      (fun _ ↦ by positivity) (fun _ ↦ by positivity)).mul_left (C / (2 * Real.pi))
  have hg_sum : Summable g := by
    refine Summable.of_norm_bounded hmaj_sum fun p ↦ ?_
    rw [Real.norm_eq_abs]
    dsimp only [g]
    rw [abs_mul]
    have hμ : |(ArithmeticFunction.moebius (p.1 : ℕ) : ℝ)| ≤ 1 := by
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := (p.1 : ℕ)))
    have hT_p : |T (p.2 * p.1 * n)| ≤
        (C / (2 * Real.pi)) * (((p.1 : ℝ) ^ 2)⁻¹ * ((p.2 : ℝ) ^ 2)⁻¹) := by
      refine (hT_bd (p.2 * p.1 * n)).trans ?_
      have hC2pi : 0 ≤ C / (2 * Real.pi) := by positivity
      refine mul_le_mul_of_nonneg_left ?_ hC2pi
      have hp1 : (0 : ℝ) ≤ (p.1 : ℝ) := Nat.cast_nonneg _
      have hp2 : (0 : ℝ) ≤ (p.2 : ℝ) := Nat.cast_nonneg _
      have hp1_1 : (1 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast p.1.2
      have hp2_1 : (1 : ℝ) ≤ (p.2 : ℝ) := by exact_mod_cast p.2.2
      have hn_1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast n.2
      have hprod_le : (p.1 : ℝ) * (p.2 : ℝ) ≤ ((p.2 * p.1 * n : ℕ+) : ℝ) := by
        simp only [PNat.mul_coe, Nat.cast_mul]
        nlinarith [mul_nonneg hp1 hp2]
      have hmul_le : ((p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2) ≤ ((p.2 * p.1 * n : ℕ+) : ℝ) ^ 2 := by
        calc
          (p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2 = ((p.1 : ℝ) * (p.2 : ℝ)) ^ 2 := by ring
          _ ≤ ((p.2 * p.1 * n : ℕ+) : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hprod_le 2
      rw [← mul_inv]
      exact inv_anti₀ (by positivity) hmul_le
    calc
      |(ArithmeticFunction.moebius (p.1 : ℕ) : ℝ)| * |T (p.2 * p.1 * n)|
        ≤ 1 * ((C / (2 * Real.pi)) * (((p.1 : ℝ) ^ 2)⁻¹ * ((p.2 : ℝ) ^ 2)⁻¹)) :=
          mul_le_mul hμ hT_p (abs_nonneg _) zero_le_one
      _ = (C / (2 * Real.pi)) * (((p.1 : ℝ) ^ 2)⁻¹ * ((p.2 : ℝ) ^ 2)⁻¹) := one_mul _
  have hlhs : ∑' p : ℕ+ × ℕ+, g p = aftMode f n x := by
    rw [hg_sum.tsum_prod' (fun b ↦ hg_sum.comp_injective (Prod.mk_right_injective b)), aftMode_def]
    refine tsum_congr fun k ↦ ?_
    have hk : HasSum (fun r : ℕ+ ↦ T (r * (k * n))) (samplingAvg f ((k * n : ℕ+) : ℕ) x) := by
      have h0 := hasSum_samplingAvg_trig hper hf hC hLip hzero (k * n) x
      simpa only [T, PNat.mul_coe, Nat.cast_mul] using h0
    have hk' := (hk.mul_left (ArithmeticFunction.moebius (k : ℕ) : ℝ)).tsum_eq
    simpa only [g, PNat.mul_coe, mul_assoc] using hk'
  have hrhs : ∑' p : ℕ+ × ℕ+, g p = T n := by
    let prodMap : ℕ+ × ℕ+ → ℕ+ := fun p ↦ p.1 * p.2
    have hfib := (hg_sum.hasSum.tsum_fiberwise prodMap).tsum_eq
    rw [← hfib]
    have hfib_val (j : ℕ+) :
        (∑' p : prodMap ⁻¹' {j}, g p.1) = if j = 1 then T n else 0 := by
      let fibFin : Finset (prodMap ⁻¹' {j}) :=
        ((j : ℕ).divisors.attach).image fun d ↦
          ⟨(⟨d.1, Nat.pos_of_mem_divisors d.2⟩,
            ⟨(j : ℕ) / d.1, Nat.div_pos (Nat.divisor_le d.2) (Nat.pos_of_mem_divisors d.2)⟩),
            by
              change prodMap _ = j
              exact Subtype.ext (by
                change d.1 * ((j : ℕ) / d.1) = (j : ℕ)
                exact Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors d.2))⟩
      have huniv : (Set.univ : Set (prodMap ⁻¹' {j})) = (fibFin : Set _) := by
        ext p
        obtain ⟨⟨a, b⟩, hab⟩ := p
        simp only [Set.mem_univ, Finset.mem_coe, Finset.mem_image, Finset.mem_attach,
          true_and, Subtype.exists, true_iff, fibFin]
        have hab_nat : (a : ℕ) * (b : ℕ) = (j : ℕ) :=
          congrArg PNat.val (Set.mem_singleton_iff.mp hab)
        refine ⟨a, Nat.mem_divisors.mpr ⟨⟨b, hab_nat.symm⟩, j.2.ne'⟩, ?_⟩
        refine Subtype.ext (Prod.ext (Subtype.ext rfl) (Subtype.ext ?_))
        change (j : ℕ) / (a : ℕ) = (b : ℕ)
        rw [← hab_nat]
        exact Nat.mul_div_cancel_left (b : ℕ) a.2
      rw [tsum_eq_sum (s := fibFin) (fun p hp ↦ absurd (by
        rw [← Finset.mem_coe, ← huniv]
        exact Set.mem_univ p) hp)]
      have hsum_eq :
          ∑ p ∈ fibFin, g p.1 =
            ∑ d ∈ (j : ℕ).divisors, (ArithmeticFunction.moebius d : ℝ) * T (j * n) := by
        refine Finset.sum_bij (fun p _ ↦ (p.1.1 : ℕ)) ?_ ?_ ?_ ?_
        · intro p _
          obtain ⟨⟨a, b⟩, hab⟩ := p
          have hab_nat : (a : ℕ) * (b : ℕ) = (j : ℕ) :=
            congrArg PNat.val (Set.mem_singleton_iff.mp hab)
          exact Nat.mem_divisors.mpr ⟨⟨b, hab_nat.symm⟩, j.2.ne'⟩
        · intro p₁ _ p₂ _ ha
          obtain ⟨⟨a₁, b₁⟩, h₁⟩ := p₁
          obtain ⟨⟨a₂, b₂⟩, h₂⟩ := p₂
          dsimp only at ha
          have ha' : a₁ = a₂ := PNat.coe_injective ha
          have h1' : (a₁ : ℕ) * (b₁ : ℕ) = (j : ℕ) :=
            congrArg PNat.val (Set.mem_singleton_iff.mp h₁)
          have h2' : (a₂ : ℕ) * (b₂ : ℕ) = (j : ℕ) :=
            congrArg PNat.val (Set.mem_singleton_iff.mp h₂)
          have hmul : (a₁ : ℕ) * (b₁ : ℕ) = (a₁ : ℕ) * (b₂ : ℕ) := by
            rw [h1', ← h2', ha]
          exact Subtype.ext (Prod.ext ha' (PNat.coe_injective
            (Nat.eq_of_mul_eq_mul_left a₁.2 hmul)))
        · intro d hd
          refine ⟨⟨(⟨d, Nat.pos_of_mem_divisors hd⟩,
            ⟨(j : ℕ) / d, Nat.div_pos (Nat.divisor_le hd) (Nat.pos_of_mem_divisors hd)⟩),
            by
              change prodMap _ = j
              exact Subtype.ext (by
                change d * ((j : ℕ) / d) = (j : ℕ)
                exact Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd))⟩,
            Finset.mem_image.mpr ⟨⟨d, hd⟩, Finset.mem_attach _ _, rfl⟩, rfl⟩
        · intro p _
          obtain ⟨⟨a, b⟩, hab⟩ := p
          have hab' : b * a = j := Subtype.ext (by
            have h0 : (a : ℕ) * (b : ℕ) = (j : ℕ) :=
              congrArg PNat.val (Set.mem_singleton_iff.mp hab)
            change (b : ℕ) * (a : ℕ) = (j : ℕ)
            linarith)
          simp only [g, hab']
      rw [hsum_eq, ← Finset.sum_mul, sum_moebius_divisors_pnat]
      split_ifs with hj1
      · subst hj1
        simp
      · simp
    simp_rw [hfib_val]
    rw [tsum_ite_eq]
  rw [← hlhs, hrhs]

private lemma tendstoUniformly_Icc_of_hasSum_of_bound {g : ℕ → ℝ → ℝ} {S : ℝ → ℝ}
    {M : ℕ+ → ℝ} (hM : Summable M)
    (hbd : ∀ (k : ℕ+) (x : ℝ), |g (k : ℕ) x| ≤ M k)
    (hsum : ∀ x : ℝ, HasSum (fun k : ℕ+ ↦ g (k : ℕ) x) (S x)) :
    TendstoUniformly (fun K : ℕ ↦ fun x : ℝ ↦ ∑ k ∈ Finset.Icc 1 K, g k x) S Filter.atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have hM_nat : Summable (fun k : ℕ ↦ M ⟨k + 1, Nat.succ_pos k⟩) :=
    hM.comp_injective (fun a b h ↦ by
      have : a + 1 = b + 1 := congrArg PNat.val h
      omega)
  have htail_lim : Filter.Tendsto (fun K : ℕ ↦ ∑' j : ℕ, M ⟨j + K + 1, by omega⟩)
      Filter.atTop (nhds 0) := by
    have h0 := hM_nat.hasSum.tendsto_sum_nat
    have heq (K : ℕ) :
        ∑' j : ℕ, M ⟨j + K + 1, by omega⟩ =
          (∑' k : ℕ, M ⟨k + 1, Nat.succ_pos k⟩) -
            ∑ k ∈ Finset.range K, M ⟨k + 1, Nat.succ_pos k⟩ := by
      have hadd := hM_nat.sum_add_tsum_nat_add K
      have hshift : (∑' j : ℕ, M ⟨j + K + 1, by omega⟩) =
          ∑' j : ℕ, M ⟨(j + K) + 1, Nat.succ_pos _⟩ := by
        congr 1
      rw [hshift]
      linarith
    simp_rw [heq]
    have hconst : Filter.Tendsto
        (fun _ : ℕ ↦ ∑' k : ℕ, M ⟨k + 1, Nat.succ_pos k⟩)
        Filter.atTop (nhds (∑' k : ℕ, M ⟨k + 1, Nat.succ_pos k⟩)) :=
      tendsto_const_nhds
    simpa only [sub_self] using hconst.sub h0
  obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp htail_lim ε hε
  refine Filter.eventually_atTop.mpr ⟨K₀, fun K hK x ↦ ?_⟩
  have hsum_nat : HasSum (fun k : ℕ ↦ g (k + 1) x) (S x) := by
    let e : ℕ ≃ ℕ+ :=
      { toFun := fun k ↦ ⟨k + 1, Nat.succ_pos k⟩
        invFun := fun k ↦ (k : ℕ) - 1
        left_inv := fun k ↦ by simp
        right_inv := fun k ↦ Subtype.ext (Nat.sub_add_cancel (Nat.succ_le_of_lt k.2)) }
    exact (Equiv.hasSum_iff e).mpr (hsum x)
  have hdiff_tail :
      S x - ∑ k ∈ Finset.Icc 1 K, g k x = ∑' j : ℕ, g (j + K + 1) x := by
    have hsplit := hsum_nat.summable.sum_add_tsum_nat_add K
    rw [hsum_nat.tsum_eq] at hsplit
    have hIcc : ∑ k ∈ Finset.range K, g (k + 1) x = ∑ k ∈ Finset.Icc 1 K, g k x :=
      sum_range_succ_eq_sum_Icc (fun k ↦ g k x) K
    rw [hIcc] at hsplit
    linarith
  have hsum_tail_g : Summable (fun j : ℕ ↦ g (j + K + 1) x) :=
    (summable_nat_add_iff K).mpr hsum_nat.summable
  have hsum_tail_M : Summable (fun j : ℕ ↦ M ⟨j + K + 1, by omega⟩) := by
    simpa only [Nat.add_assoc] using (summable_nat_add_iff K).mpr hM_nat
  have hnorm_le : |S x - ∑ k ∈ Finset.Icc 1 K, g k x| ≤ ∑' j : ℕ, M ⟨j + K + 1, by omega⟩ := by
    rw [hdiff_tail, ← Real.norm_eq_abs]
    refine (norm_tsum_le_tsum_norm hsum_tail_g.norm).trans ?_
    refine hsum_tail_g.norm.tsum_le_tsum (fun j ↦ ?_) hsum_tail_M
    rw [Real.norm_eq_abs]
    exact hbd ⟨j + K + 1, by omega⟩ x
  have hM_nn (j : ℕ) : 0 ≤ M ⟨j + K + 1, by omega⟩ :=
    (abs_nonneg (g (j + K + 1) x)).trans (hbd ⟨j + K + 1, by omega⟩ x)
  have htail_lt : ∑' j : ℕ, M ⟨j + K + 1, by omega⟩ < ε := by
    have hd := hK₀ K hK
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg hM_nn)] at hd
    exact hd
  rw [Real.dist_eq]
  exact hnorm_le.trans_lt htail_lt

/-- Wintner's Arithmetic Fourier Transform theorem: for a `1`-periodic differentiable real
function `f : ℝ → ℝ` whose derivative is `C`-Lipschitz (`0 ≤ C`) and whose mean on `[0, 1]`
vanishes,
1. For each `n : ℕ+`, the inner Möbius-sampling series `∑_{k=1}^∞ μ(k) s_{kn}(x)` converges
   uniformly and absolutely on `ℝ` to `aftMode f n x`;
2. `aftMode f n x = fourierCosCoeff f n * cos(2π n x) + fourierSinCoeff f n * sin(2π n x)`;
3. The outer series `∑_{n=1}^∞ aftMode f n x` converges uniformly and absolutely on `ℝ` to
   `f x`. -/
theorem theorem2_wintner_aft {f : ℝ → ℝ}
    (hper : Function.Periodic f 1) (hf : Differentiable ℝ f) {C : ℝ} (hC : 0 ≤ C)
    (hLip : ∀ x y : ℝ, |deriv f x - deriv f y| ≤ C * |x - y|)
    (hzero : ∫ t in (0 : ℝ)..1, f t = 0) :
    (∀ n : ℕ+,
      (∃ M : ℕ+ → ℝ, Summable M ∧
        ∀ (k : ℕ+) (x : ℝ),
          |(ArithmeticFunction.moebius (k : ℕ) : ℝ) *
              samplingAvg f ((k : ℕ) * (n : ℕ)) x| ≤ M k) ∧
      (∀ x : ℝ, HasSum (fun k : ℕ+ ↦
        (ArithmeticFunction.moebius (k : ℕ) : ℝ) * samplingAvg f ((k : ℕ) * (n : ℕ)) x)
        (aftMode f n x)) ∧
      TendstoUniformly (fun K : ℕ ↦ fun x : ℝ ↦
        ∑ k ∈ Finset.Icc 1 K,
          (ArithmeticFunction.moebius k : ℝ) * samplingAvg f (k * (n : ℕ)) x)
        (aftMode f n) Filter.atTop) ∧
    (∀ (n : ℕ+) (x : ℝ), aftMode f n x =
      fourierCosCoeff f (n : ℕ) * Real.cos (2 * Real.pi * (n : ℝ) * x) +
        fourierSinCoeff f (n : ℕ) * Real.sin (2 * Real.pi * (n : ℝ) * x)) ∧
    ((∃ M : ℕ+ → ℝ, Summable M ∧ ∀ (n : ℕ+) (x : ℝ), |aftMode f n x| ≤ M n) ∧
      (∀ x : ℝ, HasSum (fun n : ℕ+ ↦ aftMode f n x) (f x)) ∧
      TendstoUniformly (fun N : ℕ ↦ fun x : ℝ ↦ ∑ n ∈ Finset.Icc 1 N,
        ∑' k : ℕ+, (ArithmeticFunction.moebius (k : ℕ) : ℝ) * samplingAvg f ((k : ℕ) * n) x)
        f Filter.atTop) := by
  have hmode : ∀ (n : ℕ+) (x : ℝ), aftMode f n x =
      fourierCosCoeff f (n : ℕ) * Real.cos (2 * Real.pi * (n : ℝ) * x) +
        fourierSinCoeff f (n : ℕ) * Real.sin (2 * Real.pi * (n : ℝ) * x) :=
    aftMode_eq_fourier hper hf hC hLip hzero
  have hinner (n : ℕ+) :
      (∃ M : ℕ+ → ℝ, Summable M ∧
        ∀ (k : ℕ+) (x : ℝ),
          |(ArithmeticFunction.moebius (k : ℕ) : ℝ) *
              samplingAvg f ((k : ℕ) * (n : ℕ)) x| ≤ M k) ∧
      (∀ x : ℝ, HasSum (fun k : ℕ+ ↦
        (ArithmeticFunction.moebius (k : ℕ) : ℝ) * samplingAvg f ((k : ℕ) * (n : ℕ)) x)
        (aftMode f n x)) ∧
      TendstoUniformly (fun K : ℕ ↦ fun x : ℝ ↦
        ∑ k ∈ Finset.Icc 1 K,
          (ArithmeticFunction.moebius k : ℝ) * samplingAvg f (k * (n : ℕ)) x)
        (aftMode f n) Filter.atTop := by
    let M_in : ℕ+ → ℝ := fun k ↦ (C / (12 * (n : ℝ) ^ 2)) * ((k : ℝ) ^ 2)⁻¹
    have hM_in : Summable M_in := summable_inv_sq_pnat.mul_left (C / (12 * (n : ℝ) ^ 2))
    have hbd_in (k : ℕ+) (x : ℝ) :
        |(ArithmeticFunction.moebius (k : ℕ) : ℝ) * samplingAvg f ((k : ℕ) * (n : ℕ)) x| ≤
          M_in k := by
      have hμ : |(ArithmeticFunction.moebius (k : ℕ) : ℝ)| ≤ 1 := by
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := (k : ℕ)))
      have hkn : 1 ≤ (k : ℕ) * (n : ℕ) := Nat.mul_pos k.2 n.2
      have hprop := proposition1_samplingAvg_error_sharp hper hf hC hLip hkn x
      rw [hzero, zero_sub, abs_neg] at hprop
      rw [abs_mul]
      calc
        |(ArithmeticFunction.moebius (k : ℕ) : ℝ)| * |samplingAvg f ((k : ℕ) * (n : ℕ)) x|
          ≤ 1 * (C / (12 * (((k : ℕ) * (n : ℕ) : ℕ) : ℝ) ^ 2)) :=
            mul_le_mul hμ hprop (abs_nonneg _) zero_le_one
        _ = M_in k := by
            dsimp only [M_in]
            push_cast
            ring
    have hsum_in (x : ℝ) : HasSum (fun k : ℕ+ ↦
        (ArithmeticFunction.moebius (k : ℕ) : ℝ) * samplingAvg f ((k : ℕ) * (n : ℕ)) x)
        (aftMode f n x) := by
      have hsumm : Summable (fun k : ℕ+ ↦
          (ArithmeticFunction.moebius (k : ℕ) : ℝ) * samplingAvg f ((k : ℕ) * (n : ℕ)) x) :=
        Summable.of_norm_bounded hM_in (fun k ↦ by simpa [Real.norm_eq_abs] using hbd_in k x)
      rw [aftMode_def]
      exact hsumm.hasSum
    have hunif_in : TendstoUniformly (fun K : ℕ ↦ fun x : ℝ ↦
        ∑ k ∈ Finset.Icc 1 K,
          (ArithmeticFunction.moebius k : ℝ) * samplingAvg f (k * (n : ℕ)) x)
        (aftMode f n) Filter.atTop :=
      tendstoUniformly_Icc_of_hasSum_of_bound
        (g := fun k x ↦ (ArithmeticFunction.moebius k : ℝ) * samplingAvg f (k * (n : ℕ)) x)
        hM_in hbd_in hsum_in
    exact ⟨⟨M_in, hM_in, hbd_in⟩, hsum_in, hunif_in⟩
  let M_out : ℕ+ → ℝ := fun n ↦ (C / (2 * Real.pi)) * ((n : ℝ) ^ 2)⁻¹
  have hM_out : Summable M_out := summable_inv_sq_pnat.mul_left (C / (2 * Real.pi))
  have hbd_out (n : ℕ+) (x : ℝ) : |aftMode f n x| ≤ M_out n := by
    rw [hmode n x]
    have hc := abs_fourierCosCoeff_le hper hf hC hLip n
    have hs := abs_fourierSinCoeff_le hper hf hC hLip n
    calc
      |fourierCosCoeff f (n : ℕ) * Real.cos (2 * Real.pi * (n : ℝ) * x) +
          fourierSinCoeff f (n : ℕ) * Real.sin (2 * Real.pi * (n : ℝ) * x)|
        ≤ |fourierCosCoeff f (n : ℕ) * Real.cos (2 * Real.pi * (n : ℝ) * x)| +
            |fourierSinCoeff f (n : ℕ) * Real.sin (2 * Real.pi * (n : ℝ) * x)| := abs_add_le _ _
      _ = |fourierCosCoeff f (n : ℕ)| * |Real.cos (2 * Real.pi * (n : ℝ) * x)| +
            |fourierSinCoeff f (n : ℕ)| * |Real.sin (2 * Real.pi * (n : ℝ) * x)| := by
          rw [abs_mul, abs_mul]
      _ ≤ (C / (4 * Real.pi * (n : ℝ) ^ 2)) * 1 + (C / (4 * Real.pi * (n : ℝ) ^ 2)) * 1 :=
          add_le_add
            (mul_le_mul hc (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity))
            (mul_le_mul hs (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity))
      _ = M_out n := by dsimp only [M_out]; ring
  have hsum_out (x : ℝ) : HasSum (fun n : ℕ+ ↦ aftMode f n x) (f x) := by
    have htrig := hasSum_trig_series_of_lip hper hf hC hLip hzero x
    exact htrig.congr_fun fun n ↦ hmode n x
  have hunif_out : TendstoUniformly (fun N : ℕ ↦ fun x : ℝ ↦ ∑ n ∈ Finset.Icc 1 N,
      ∑' k : ℕ+, (ArithmeticFunction.moebius (k : ℕ) : ℝ) * samplingAvg f ((k : ℕ) * n) x)
      f Filter.atTop :=
    tendstoUniformly_Icc_of_hasSum_of_bound (g := fun n x ↦
      ∑' k : ℕ+, (ArithmeticFunction.moebius (k : ℕ) : ℝ) * samplingAvg f ((k : ℕ) * n) x)
      hM_out (fun n x ↦ hbd_out n x) hsum_out
  exact ⟨hinner, hmode, ⟨⟨M_out, hM_out, hbd_out⟩, hsum_out, hunif_out⟩⟩

/-- Bruns's cosine Arithmetic Fourier Transform formula: evaluating at `x = 0` gives
`∑_{k=1}^∞ μ(k) s_{kn}(0) = fourierCosCoeff f n`. -/
theorem bruns_cosine_aft {f : ℝ → ℝ}
    (hper : Function.Periodic f 1) (hf : Differentiable ℝ f) {C : ℝ} (hC : 0 ≤ C)
    (hLip : ∀ x y : ℝ, |deriv f x - deriv f y| ≤ C * |x - y|)
    (hzero : ∫ t in (0 : ℝ)..1, f t = 0) (n : ℕ+) :
    HasSum (fun k : ℕ+ ↦
      (ArithmeticFunction.moebius (k : ℕ) : ℝ) * samplingAvg f ((k : ℕ) * (n : ℕ)) 0)
      (fourierCosCoeff f (n : ℕ)) := by
  have hthm := theorem2_wintner_aft hper hf hC hLip hzero
  have hmode := hthm.2.1 n 0
  simp only [mul_zero, Real.cos_zero, mul_one, Real.sin_zero, add_zero] at hmode
  have hs := (hthm.1 n).2.1 0
  rwa [hmode] at hs

/-- Wintner's sine Arithmetic Fourier Transform formula: evaluating at `x = 1 / (4 * n)` gives
`∑_{k=1}^∞ μ(k) s_{kn}(1 / (4n)) = fourierSinCoeff f n`. -/
theorem wintner_sine_aft {f : ℝ → ℝ}
    (hper : Function.Periodic f 1) (hf : Differentiable ℝ f) {C : ℝ} (hC : 0 ≤ C)
    (hLip : ∀ x y : ℝ, |deriv f x - deriv f y| ≤ C * |x - y|)
    (hzero : ∫ t in (0 : ℝ)..1, f t = 0) (n : ℕ+) :
    HasSum (fun k : ℕ+ ↦
      (ArithmeticFunction.moebius (k : ℕ) : ℝ) *
        samplingAvg f ((k : ℕ) * (n : ℕ)) (1 / (4 * (n : ℝ))))
      (fourierSinCoeff f (n : ℕ)) := by
  have hthm := theorem2_wintner_aft hper hf hC hLip hzero
  have hmode := hthm.2.1 n (1 / (4 * (n : ℝ)))
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.2.ne'
  have harg : 2 * Real.pi * (n : ℝ) * (1 / (4 * (n : ℝ))) = Real.pi / 2 := by
    field_simp [hn0]
    ring
  rw [harg, Real.cos_pi_div_two, mul_zero, Real.sin_pi_div_two, mul_one, zero_add] at hmode
  have hs := (hthm.1 n).2.1 (1 / (4 * (n : ℝ)))
  rwa [hmode] at hs

/-! ### Non-Degenerate Witness: `x ↦ cos (2 * π * x)` -/

/-- The pure first-harmonic cosine `x ↦ cos (2 * π * x)` is `1`-periodic. -/
theorem cosTwoPi_periodic : Function.Periodic (fun x : ℝ ↦ Real.cos (2 * Real.pi * x)) 1 :=
  fun x ↦ by
    dsimp only
    rw [show 2 * Real.pi * (x + 1) = 2 * Real.pi * x + 2 * Real.pi by ring]
    exact Real.cos_add_two_pi _

/-- The derivative of `x ↦ cos (2 * π * x)` is globally `(2 * π)^2`-Lipschitz. -/
theorem cosTwoPi_deriv_lipschitz :
    ∀ x y : ℝ,
      |deriv (fun t : ℝ ↦ Real.cos (2 * Real.pi * t)) x -
        deriv (fun t : ℝ ↦ Real.cos (2 * Real.pi * t)) y| ≤
        (2 * Real.pi) ^ 2 * |x - y| := by
  have hd (t : ℝ) : deriv (fun s : ℝ ↦ Real.cos (2 * Real.pi * s)) t =
      -2 * Real.pi * Real.sin (2 * Real.pi * t) := by
    have h1 : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * s) (2 * Real.pi) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.cos (2 * Real.pi * s))
        (-Real.sin (2 * Real.pi * t) * (2 * Real.pi)) t := (Real.hasDerivAt_cos _).comp t h1
    rw [h2.deriv]
    ring
  intro x y
  rw [hd x, hd y]
  have hsin : |Real.sin (2 * Real.pi * x) - Real.sin (2 * Real.pi * y)| ≤
      |2 * Real.pi * x - 2 * Real.pi * y| := by
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
      Real.lipschitzWith_sin.dist_le_mul (2 * Real.pi * x) (2 * Real.pi * y)
  have hpi : 0 ≤ 2 * Real.pi := by positivity
  calc
    |-2 * Real.pi * Real.sin (2 * Real.pi * x) - (-2 * Real.pi * Real.sin (2 * Real.pi * y))|
      = 2 * Real.pi * |Real.sin (2 * Real.pi * x) - Real.sin (2 * Real.pi * y)| := by
          rw [show -2 * Real.pi * Real.sin (2 * Real.pi * x) -
              (-2 * Real.pi * Real.sin (2 * Real.pi * y)) =
              -(2 * Real.pi) * (Real.sin (2 * Real.pi * x) - Real.sin (2 * Real.pi * y)) by ring,
            abs_mul, abs_neg, abs_of_nonneg hpi]
    _ ≤ 2 * Real.pi * |2 * Real.pi * x - 2 * Real.pi * y| := mul_le_mul_of_nonneg_left hsin hpi
    _ = (2 * Real.pi) ^ 2 * |x - y| := by
          rw [show 2 * Real.pi * x - 2 * Real.pi * y = (2 * Real.pi) * (x - y) by ring,
            abs_mul, abs_of_nonneg hpi]
          ring

/-- The mean of `x ↦ cos (2 * π * x)` over `[0, 1]` vanishes. -/
theorem cosTwoPi_integral_zero : ∫ t in (0 : ℝ)..1, Real.cos (2 * Real.pi * t) = 0 := by
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ (2 * Real.pi)⁻¹ * Real.sin (2 * Real.pi * s))
        (Real.cos (2 * Real.pi * t)) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * s) (2 * Real.pi) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
    have h2 := ((Real.hasDerivAt_sin (2 * Real.pi * t)).comp t h1).const_mul (2 * Real.pi)⁻¹
    refine h2.congr_deriv ?_
    have hpi0 : 2 * Real.pi ≠ 0 := by positivity
    field_simp [hpi0]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) 0 1)]
  simp

/-- Non-degenerate witness verification: the first AFT mode of `x ↦ cos (2 * π * x)` equals
`cos (2 * π * x)` and Bruns's cosine formula sums to `fourierCosCoeff ... 1 = 1`. -/
theorem cosTwoPi_wintner_aft_witness :
    fourierCosCoeff (fun t : ℝ ↦ Real.cos (2 * Real.pi * t)) 1 = 1 ∧
      (∀ x : ℝ, aftMode (fun t : ℝ ↦ Real.cos (2 * Real.pi * t)) 1 x =
        Real.cos (2 * Real.pi * x)) ∧
      HasSum (fun k : ℕ+ ↦
        (ArithmeticFunction.moebius (k : ℕ) : ℝ) *
          samplingAvg (fun t : ℝ ↦ Real.cos (2 * Real.pi * t)) (k : ℕ) 0) 1 := by
  have hdiff : Differentiable ℝ (fun t : ℝ ↦ Real.cos (2 * Real.pi * t)) := by fun_prop
  have ha1 : fourierCosCoeff (fun t : ℝ ↦ Real.cos (2 * Real.pi * t)) 1 = 1 := by
    rw [fourierCosCoeff_def]
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ s / 2 + Real.sin (4 * Real.pi * s) / (8 * Real.pi))
          (Real.cos (2 * Real.pi * t) * Real.cos (2 * Real.pi * (1 : ℕ) * t)) t := fun t _ ↦ by
      have hlin : HasDerivAt (fun s : ℝ ↦ 4 * Real.pi * s) (4 * Real.pi) t := by
        simpa using (hasDerivAt_id t).const_mul (4 * Real.pi)
      have hsin := ((Real.hasDerivAt_sin (4 * Real.pi * t)).comp t hlin).div_const (8 * Real.pi)
      have htot := ((hasDerivAt_id t).div_const 2).add hsin
      refine htot.congr_deriv ?_
      have hpi0 : 8 * Real.pi ≠ 0 := by positivity
      have hcos2 : Real.cos (4 * Real.pi * t) = 2 * (Real.cos (2 * Real.pi * t)) ^ 2 - 1 := by
        rw [show 4 * Real.pi * t = 2 * (2 * Real.pi * t) by ring, Real.cos_two_mul]
      rw [Nat.cast_one, mul_one]
      field_simp [hpi0]
      rw [hcos2]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) 0 1)]
    simp [show (4 * Real.pi * 1 : ℝ) = 2 * (2 * Real.pi) by ring, Real.sin_two_mul]
  have hb1 : fourierSinCoeff (fun t : ℝ ↦ Real.cos (2 * Real.pi * t)) 1 = 0 := by
    rw [fourierSinCoeff_def]
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ -(Real.cos (2 * Real.pi * s)) ^ 2 / (4 * Real.pi))
          (Real.cos (2 * Real.pi * t) * Real.sin (2 * Real.pi * (1 : ℕ) * t)) t := fun t _ ↦ by
      have hlin : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * s) (2 * Real.pi) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
      have hcos := (Real.hasDerivAt_cos (2 * Real.pi * t)).comp t hlin
      have hsq := ((hcos.pow 2).neg).div_const (4 * Real.pi)
      refine hsq.congr_deriv ?_
      have hpi0 : 4 * Real.pi ≠ 0 := by positivity
      rw [Nat.cast_one, mul_one]
      norm_num
      field_simp [hpi0]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) 0 1)]
    simp
  have hthm := theorem2_wintner_aft cosTwoPi_periodic hdiff (by positivity)
    cosTwoPi_deriv_lipschitz cosTwoPi_integral_zero
  have hmode (x : ℝ) : aftMode (fun t : ℝ ↦ Real.cos (2 * Real.pi * t)) 1 x =
      Real.cos (2 * Real.pi * x) := by
    have hm := hthm.2.1 1 x
    simp only [PNat.val_ofNat, Nat.cast_one, mul_one] at hm
    rw [ha1, hb1] at hm
    simpa only [one_mul, zero_mul, add_zero] using hm
  have hbruns := bruns_cosine_aft cosTwoPi_periodic hdiff (by positivity)
    cosTwoPi_deriv_lipschitz cosTwoPi_integral_zero 1
  simp only [PNat.val_ofNat, mul_one] at hbruns
  rw [ha1] at hbruns
  exact ⟨ha1, hmode, hbruns⟩

end Papers.arxiv_2012_06963
