module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dirk Hennig, "Localised time-periodic
   solutions of discrete nonlinear Klein-Gordon systems with convex on-site potentials",
   arXiv:2011.09738 (v1), https://arxiv.org/abs/2011.09738v1. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2011_09738.SobolevWaveOp
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Counterexamples to Overbroad Claims in arXiv:2011.09738v1

This module formalizes three rigorous counterexamples on genuine carriers under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), refuting overbroad assertions in Dirk
Hennig, *Localised time-periodic solutions of discrete nonlinear Klein-Gordon systems with convex
on-site potentials* (`arXiv:2011.09738v1`):

1. **Linear (harmonic) potential rigidity (`counterexample_harmonic_potential`)**: For
   `V(x) = (1 / 2) * x ^ 2` (`harmonicPotential`, which satisfies Condition **A**), whenever
   `κ ≥ 0` and `Ω ^ 2 > 1 + 4 * κ`, every classical `T`-periodic (`T = 2 * π / Ω`) solution in
   `H^2([0, T]; ℓ^2)` with zero time average is identically zero (`∀ n t, q n t = 0`), refuting
   the claim (`main.tex:139-147`) that Condition **A** alone suffices without genuine nonlinearity.
2. **High-frequency rigidity for nonlinear potentials (`counterexample_high_frequency`)**: For
   any potential `V` satisfying Condition **A** with upper convexity bound `K_high` (including
   strictly nonlinear potentials such as `saturableConvexPotential` with `K_low = 1`, `K_high = 2`),
   whenever `κ ≥ 0` and `Ω ^ 2 > K_high + 4 * κ`, every classical `T`-periodic `H^2([0, T]; ℓ^2)`
   solution with zero time average is identically zero (`∀ n t, q n t = 0`), refuting
   `main.tex:139-147` in the high-frequency regime `Ω ^ 2 > K_high + 4 * κ`.
3. **Failure of compact embedding `X^2 ⋐ X^0` (`counterexample_noncompact_embedding`)**: The
   spatial translates `shiftMode Ω N n t = if n = N then Real.sin (Ω * t) else 0` form a bounded
   sequence in `X^2` (with uniform squared `X^2` norm `(1 + Ω ^ 2 + Ω ^ 4) / 2`) whose pairwise
   `X^0` distance squared equals `1` for all `N ≠ N'`, having no Cauchy subsequence in `X^0` and
   refuting `main.tex:209, 330-338`.

All declarations live strictly inside `namespace Papers.arxiv_2011_09738`.
-/

namespace Papers.arxiv_2011_09738

open Real Filter Topology ENNReal MeasureTheory Set intervalIntegral

noncomputable section

public section

/-! ### 1. Wirtinger's Inequality on `[0, 2π / Ω]` -/

private lemma continuous_memLp_Ioc {a b : ℝ} {g : ℝ → ℂ} (hg : Continuous g) :
    MemLp g 2 (volume.restrict (Ioc a b)) := by
  have hmeas : AEStronglyMeasurable g (volume.restrict (Ioc a b)) := hg.aestronglyMeasurable
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg.continuousOn
  refine MemLp.of_bound hmeas C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact hC x (Ioc_subset_Icc_self hx)

private lemma fourierCoeffOn_real_zero_of_integral_zero {T : ℝ} (hT : 0 < T)
    {f : ℝ → ℝ} (hmean : ∫ t in (0 : ℝ)..T, f t = 0) :
    fourierCoeffOn hT (fun t : ℝ => (f t : ℂ)) 0 = 0 := by
  rw [fourierCoeffOn_eq_integral]
  simp only [neg_zero, fourier_zero, one_smul, sub_zero]
  rw [intervalIntegral.integral_ofReal, hmean, Complex.ofReal_zero, smul_zero]

private lemma fourierCoeffOn_real_deriv_norm {T : ℝ} (hT : 0 < T)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hper : f T = f 0) {m : ℤ} (hm : m ≠ 0) :
    ‖fourierCoeffOn hT (fun t : ℝ => (f t : ℂ)) m‖ =
      (T / (2 * Real.pi * |(m : ℝ)|)) *
        ‖fourierCoeffOn hT (fun t : ℝ => ((deriv f t : ℝ) : ℂ)) m‖ := by
  have hf_diff : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hf'_cont : Continuous (deriv f) := (ContDiff.deriv' (n := 0) hf).continuous
  have hg_hasDeriv : ∀ t : ℝ, t ∈ uIcc 0 T →
      HasDerivAt (fun x : ℝ => (f x : ℂ)) ((deriv f t : ℝ) : ℂ) t := by
    intro t _
    exact (hf_diff.differentiableAt.hasDerivAt).ofReal_comp
  have hg'_int : IntervalIntegrable (fun t : ℝ => ((deriv f t : ℝ) : ℂ)) volume 0 T :=
    (Complex.continuous_ofReal.comp hf'_cont).intervalIntegrable 0 T
  rw [fourierCoeffOn_of_hasDerivAt hT hm hg_hasDeriv hg'_int]
  simp only [hper, sub_self, mul_zero, zero_sub, Complex.ofReal_zero, sub_zero]
  rw [norm_mul, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hT.le,
    norm_div, norm_one]
  have hdenom : ‖(-2 * (Real.pi : ℂ) * Complex.I * (m : ℂ))‖ = 2 * Real.pi * |(m : ℝ)| := by
    have heq : (-2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) =
        ((-2 : ℝ) : ℂ) * ((Real.pi : ℝ) : ℂ) * Complex.I * ((m : ℝ) : ℂ) := by
      push_cast
      ring
    rw [heq, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Complex.norm_real, Complex.norm_I, mul_one]
    have h2 : ‖(-2 : ℝ)‖ = 2 := by norm_num
    rw [h2, Real.norm_of_nonneg Real.pi_pos.le, Real.norm_eq_abs]
  rw [hdenom]
  ring

/-- **Wirtinger's inequality** on `[0, 2π / Ω]`: every `C^1` `(2π / Ω)`-periodic real function `f`
with zero mean satisfies `Ω ^ 2 * ∫_0^{2π / Ω} f(t)^2 dt ≤ ∫_0^{2π / Ω} f'(t)^2 dt`. -/
theorem wirtinger_inequality_periodic {Ω : ℝ} (hΩ : 0 < Ω) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hper : f (2 * Real.pi / Ω) = f 0)
    (hmean : ∫ t in (0 : ℝ)..(2 * Real.pi / Ω), f t = 0) :
    Ω ^ 2 * ∫ t in (0 : ℝ)..(2 * Real.pi / Ω), (f t) ^ 2 ≤
      ∫ t in (0 : ℝ)..(2 * Real.pi / Ω), (deriv f t) ^ 2 := by
  set T : ℝ := 2 * Real.pi / Ω
  have hT : 0 < T := by positivity
  have hf_cont : Continuous f := hf.continuous
  have hf'_cont : Continuous (deriv f) := (ContDiff.deriv' (n := 0) hf).continuous
  let g : ℝ → ℂ := fun t => (f t : ℂ)
  let g' : ℝ → ℂ := fun t => ((deriv f t : ℝ) : ℂ)
  have hg_L2 : MemLp g 2 (volume.restrict (Ioc 0 T)) :=
    continuous_memLp_Ioc (Complex.continuous_ofReal.comp hf_cont)
  have hg'_L2 : MemLp g' 2 (volume.restrict (Ioc 0 T)) :=
    continuous_memLp_Ioc (Complex.continuous_ofReal.comp hf'_cont)
  have hparseval_g := hasSum_sq_fourierCoeffOn hT hg_L2
  have hparseval_g' := hasSum_sq_fourierCoeffOn hT hg'_L2
  have hzero : fourierCoeffOn hT g 0 = 0 := fourierCoeffOn_real_zero_of_integral_zero hT hmean
  have hterm : ∀ m : ℤ,
      Ω ^ 2 * ‖fourierCoeffOn hT g m‖ ^ 2 ≤ ‖fourierCoeffOn hT g' m‖ ^ 2 := by
    intro m
    rcases eq_or_ne m 0 with rfl | hm
    · simp [hzero]
    · rw [fourierCoeffOn_real_deriv_norm hT hf hper hm]
      have hm_ge : (1 : ℝ) ≤ |(m : ℝ)| := by
        have hm_int : (1 : ℤ) ≤ |m| := Int.one_le_abs hm
        exact_mod_cast hm_int
      have hfactor : Ω * (T / (2 * Real.pi * |(m : ℝ)|)) = 1 / |(m : ℝ)| := by
        dsimp [T]
        field_simp [hΩ.ne', Real.pi_pos.ne']
      have hmul_sq :
          Ω ^ 2 * ((T / (2 * Real.pi * |(m : ℝ)|)) * ‖fourierCoeffOn hT g' m‖) ^ 2 =
            (1 / |(m : ℝ)|) ^ 2 * ‖fourierCoeffOn hT g' m‖ ^ 2 := by
        calc
          Ω ^ 2 * ((T / (2 * Real.pi * |(m : ℝ)|)) * ‖fourierCoeffOn hT g' m‖) ^ 2
              = (Ω * (T / (2 * Real.pi * |(m : ℝ)|))) ^ 2 * ‖fourierCoeffOn hT g' m‖ ^ 2 := by
                ring
          _ = (1 / |(m : ℝ)|) ^ 2 * ‖fourierCoeffOn hT g' m‖ ^ 2 := by rw [hfactor]
      rw [hmul_sq]
      have hinv_le : (1 / |(m : ℝ)|) ^ 2 ≤ 1 := by
        have hpos : 0 < |(m : ℝ)| := lt_of_lt_of_le zero_lt_one hm_ge
        have h1 : 1 / |(m : ℝ)| ≤ 1 := (div_le_one hpos).mpr hm_ge
        nlinarith [div_nonneg zero_le_one hpos.le]
      nlinarith [sq_nonneg ‖fourierCoeffOn hT g' m‖]
  have hsum_le :
      Ω ^ 2 * ∑' m : ℤ, ‖fourierCoeffOn hT g m‖ ^ 2 ≤
        ∑' m : ℤ, ‖fourierCoeffOn hT g' m‖ ^ 2 := by
    rw [← tsum_mul_left]
    exact (hparseval_g.summable.mul_left (Ω ^ 2)).tsum_le_tsum hterm hparseval_g'.summable
  rw [hparseval_g.tsum_eq, hparseval_g'.tsum_eq] at hsum_le
  simp only [sub_zero, smul_eq_mul, g, g', Complex.norm_real, Real.norm_eq_abs, sq_abs] at hsum_le
  have hmulT := mul_le_mul_of_nonneg_left hsum_le hT.le
  have hcancel1 : T * (Ω ^ 2 * (T⁻¹ * ∫ x in (0 : ℝ)..T, (f x) ^ 2)) =
      Ω ^ 2 * ∫ x in (0 : ℝ)..T, (f x) ^ 2 := by
    field_simp [hT.ne']
  have hcancel2 : T * (T⁻¹ * ∫ x in (0 : ℝ)..T, (deriv f x) ^ 2) =
      ∫ x in (0 : ℝ)..T, (deriv f x) ^ 2 := by
    field_simp [hT.ne']
  linarith

/-! ### 2. Temporal Integration by Parts and Discrete Lattice Summation by Parts -/

/-- Temporal integration by parts on `[0, T]` for `C^2` `T`-periodic functions:
`∫_0^T (- f(t) f''(t)) dt = ∫_0^T f'(t)^2 dt`. -/
theorem integral_neg_mul_second_deriv_eq_integral_deriv_sq {T : ℝ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hper : Function.Periodic f T) :
    ∫ t in (0 : ℝ)..T, -(f t * deriv (deriv f) t) = ∫ t in (0 : ℝ)..T, (deriv f t) ^ 2 := by
  have hf_diff : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hf'_c1 : ContDiff ℝ 1 (deriv f) := ContDiff.deriv' (n := 1) hf
  have hf'_diff : Differentiable ℝ (deriv f) := hf'_c1.differentiable (by norm_num)
  have hf''_cont : Continuous (deriv (deriv f)) := (ContDiff.deriv' (n := 0) hf'_c1).continuous
  have hderiv_prod : ∀ t : ℝ, t ∈ uIcc 0 T →
      HasDerivAt (fun x : ℝ => f x * deriv f x)
        ((deriv f t) ^ 2 + f t * deriv (deriv f) t) t := by
    intro t _
    convert (hf_diff.differentiableAt.hasDerivAt).mul (hf'_diff.differentiableAt.hasDerivAt) using 1
    ring
  have hint_prod :
      IntervalIntegrable (fun t : ℝ => (deriv f t) ^ 2 + f t * deriv (deriv f) t) volume 0 T :=
    ((hf'_diff.continuous.pow 2).add (hf_diff.continuous.mul hf''_cont)).intervalIntegrable 0 T
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_prod hint_prod
  have hper0 : f T = f 0 := by simpa using hper 0
  have hper'0 : deriv f T = deriv f 0 := by
    have hcomp : HasDerivAt (fun x : ℝ => f (x + T)) (deriv f (0 + T) * 1) 0 :=
      (hf_diff.differentiableAt.hasDerivAt).comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).add_const T)
    have hfn : (fun x : ℝ => f (x + T)) = f := funext hper
    rw [hfn] at hcomp
    have huniq := hcomp.unique hf_diff.differentiableAt.hasDerivAt
    simpa using huniq
  rw [hper0, hper'0, sub_self] at hftc
  have hint1 : IntervalIntegrable (fun t : ℝ => (deriv f t) ^ 2) volume 0 T :=
    (hf'_diff.continuous.pow 2).intervalIntegrable 0 T
  have hint2 : IntervalIntegrable (fun t : ℝ => f t * deriv (deriv f) t) volume 0 T :=
    (hf_diff.continuous.mul hf''_cont).intervalIntegrable 0 T
  rw [intervalIntegral.integral_add hint1 hint2] at hftc
  rw [intervalIntegral.integral_neg]
  linarith

private lemma discreteLaplacian_mul_identity (u : ℤ → ℝ) (n : ℤ) :
    u n * discreteLaplacian u n =
      -(1 / 2 : ℝ) * ((u (n + 1) - u n) ^ 2 + (u n - u (n - 1)) ^ 2) +
        (1 / 2 : ℝ) * ((u (n + 1)) ^ 2 - (u n) ^ 2) -
        (1 / 2 : ℝ) * ((u n) ^ 2 - (u (n - 1)) ^ 2) := by
  simp only [discreteLaplacian_apply]
  ring

private lemma tsum_integral_discreteLaplacian_bound {T : ℝ} (hT : 0 < T)
    {q : ℤ → ℝ → ℝ} (hq_cont : ∀ n : ℤ, Continuous (q n))
    (hq_l2 : Summable (fun n : ℤ => ∫ t in (0 : ℝ)..T, (q n t) ^ 2)) :
    Summable (fun n : ℤ => ∫ t in (0 : ℝ)..T, q n t * discreteLaplacian (fun m => q m t) n) ∧
      -(4 : ℝ) * ∑' n : ℤ, ∫ t in (0 : ℝ)..T, (q n t) ^ 2 ≤
        ∑' n : ℤ, ∫ t in (0 : ℝ)..T, q n t * discreteLaplacian (fun m => q m t) n := by
  let I : ℤ → ℝ := fun n => ∫ t in (0 : ℝ)..T, (q n t) ^ 2
  let J : ℤ → ℝ := fun n => ∫ t in (0 : ℝ)..T, (q (n + 1) t - q n t) ^ 2
  have hI_nn : ∀ n : ℤ, 0 ≤ I n := fun n =>
    intervalIntegral.integral_nonneg hT.le (fun t _ => sq_nonneg _)
  have hJ_nn : ∀ n : ℤ, 0 ≤ J n := fun n =>
    intervalIntegral.integral_nonneg hT.le (fun t _ => sq_nonneg _)
  have hJ_le : ∀ n : ℤ, J n ≤ 2 * I (n + 1) + 2 * I n := by
    intro n
    have hint1 : IntervalIntegrable (fun t : ℝ => 2 * (q (n + 1) t) ^ 2) volume 0 T :=
      (((hq_cont (n + 1)).pow 2).const_mul 2).intervalIntegrable 0 T
    have hint2 : IntervalIntegrable (fun t : ℝ => 2 * (q n t) ^ 2) volume 0 T :=
      (((hq_cont n).pow 2).const_mul 2).intervalIntegrable 0 T
    have hint_lhs : IntervalIntegrable (fun t : ℝ => (q (n + 1) t - q n t) ^ 2) volume 0 T :=
      (((hq_cont (n + 1)).sub (hq_cont n)).pow 2).intervalIntegrable 0 T
    have hmono := intervalIntegral.integral_mono_on hT.le hint_lhs (hint1.add hint2) (fun t _ => by
      nlinarith [sq_nonneg (q (n + 1) t + q n t)])
    have hlin :
        (∫ t in (0 : ℝ)..T, (2 * (q (n + 1) t) ^ 2 + 2 * (q n t) ^ 2)) =
          2 * I (n + 1) + 2 * I n := by
      rw [intervalIntegral.integral_add hint1 hint2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    linarith
  have hI_plus : Summable (fun n : ℤ => I (n + 1)) :=
    (Equiv.addRight (1 : ℤ)).summable_iff.mpr hq_l2
  have hI_minus : Summable (fun n : ℤ => I (n - 1)) :=
    (Equiv.subRight (1 : ℤ)).summable_iff.mpr hq_l2
  have hJ_sum : Summable J :=
    Summable.of_nonneg_of_le hJ_nn hJ_le ((hI_plus.mul_left 2).add (hq_l2.mul_left 2))
  have hJ_minus_sum : Summable (fun n : ℤ => J (n - 1)) :=
    (Equiv.subRight (1 : ℤ)).summable_iff.mpr hJ_sum
  have hterm_eq : ∀ n : ℤ,
      (∫ t in (0 : ℝ)..T, q n t * discreteLaplacian (fun m => q m t) n) =
        -(1 / 2 : ℝ) * (J n + J (n - 1)) +
          (1 / 2 : ℝ) * (I (n + 1) - I n) -
          (1 / 2 : ℝ) * (I n - I (n - 1)) := by
    intro n
    have h1 : IntervalIntegrable (fun t : ℝ => (q (n + 1) t - q n t) ^ 2) volume 0 T :=
      (((hq_cont (n + 1)).sub (hq_cont n)).pow 2).intervalIntegrable 0 T
    have h2 : IntervalIntegrable (fun t : ℝ => (q n t - q (n - 1) t) ^ 2) volume 0 T :=
      (((hq_cont n).sub (hq_cont (n - 1))).pow 2).intervalIntegrable 0 T
    have h3 : IntervalIntegrable (fun t : ℝ => (q (n + 1) t) ^ 2) volume 0 T :=
      ((hq_cont (n + 1)).pow 2).intervalIntegrable 0 T
    have h4 : IntervalIntegrable (fun t : ℝ => (q n t) ^ 2) volume 0 T :=
      ((hq_cont n).pow 2).intervalIntegrable 0 T
    have h5 : IntervalIntegrable (fun t : ℝ => (q (n - 1) t) ^ 2) volume 0 T :=
      ((hq_cont (n - 1)).pow 2).intervalIntegrable 0 T
    have hfn :
        (fun t : ℝ => q n t * discreteLaplacian (fun m => q m t) n) =
          fun t : ℝ =>
            -(1 / 2 : ℝ) * ((q (n + 1) t - q n t) ^ 2 + (q n t - q (n - 1) t) ^ 2) +
              (1 / 2 : ℝ) * ((q (n + 1) t) ^ 2 - (q n t) ^ 2) -
              (1 / 2 : ℝ) * ((q n t) ^ 2 - (q (n - 1) t) ^ 2) := by
      ext t
      exact discreteLaplacian_mul_identity (fun m => q m t) n
    rw [hfn]
    have ha := (h1.add h2).const_mul (-(1 / 2 : ℝ))
    have hb := (h3.sub h4).const_mul (1 / 2 : ℝ)
    have hc := (h4.sub h5).const_mul (1 / 2 : ℝ)
    rw [intervalIntegral.integral_sub (ha.add hb) hc,
      intervalIntegral.integral_add ha hb,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add h1 h2,
      intervalIntegral.integral_sub h3 h4,
      intervalIntegral.integral_sub h4 h5]
    dsimp [I, J]
    have hsub1 : (n - 1 + 1 : ℤ) = n := by omega
    rw [hsub1]
  have hsum_rhs :
      Summable (fun n : ℤ =>
        -(1 / 2 : ℝ) * (J n + J (n - 1)) +
          (1 / 2 : ℝ) * (I (n + 1) - I n) -
          (1 / 2 : ℝ) * (I n - I (n - 1))) :=
    (((hJ_sum.add hJ_minus_sum).mul_left (-(1 / 2 : ℝ))).add
      ((hI_plus.sub hq_l2).mul_left (1 / 2 : ℝ))).sub
      ((hq_l2.sub hI_minus).mul_left (1 / 2 : ℝ))
  have hsum_lhs :
      Summable (fun n : ℤ => ∫ t in (0 : ℝ)..T, q n t * discreteLaplacian (fun m => q m t) n) :=
    (summable_congr hterm_eq).mpr hsum_rhs
  refine ⟨hsum_lhs, ?_⟩
  rw [tsum_congr hterm_eq]
  rw [Summable.tsum_sub
      (((hJ_sum.add hJ_minus_sum).mul_left (-(1 / 2 : ℝ))).add
        ((hI_plus.sub hq_l2).mul_left (1 / 2 : ℝ)))
      ((hq_l2.sub hI_minus).mul_left (1 / 2 : ℝ)),
    Summable.tsum_add
      ((hJ_sum.add hJ_minus_sum).mul_left (-(1 / 2 : ℝ)))
      ((hI_plus.sub hq_l2).mul_left (1 / 2 : ℝ)),
    tsum_mul_left, tsum_mul_left, tsum_mul_left,
    Summable.tsum_add hJ_sum hJ_minus_sum,
    Summable.tsum_sub hI_plus hq_l2,
    Summable.tsum_sub hq_l2 hI_minus]
  have hshift_I_plus : ∑' n : ℤ, I (n + 1) = ∑' n : ℤ, I n :=
    (Equiv.addRight (1 : ℤ)).tsum_eq I
  have hshift_I_minus : ∑' n : ℤ, I (n - 1) = ∑' n : ℤ, I n :=
    (Equiv.subRight (1 : ℤ)).tsum_eq I
  have hshift_J_minus : ∑' n : ℤ, J (n - 1) = ∑' n : ℤ, J n :=
    (Equiv.subRight (1 : ℤ)).tsum_eq J
  rw [hshift_I_plus, hshift_I_minus, hshift_J_minus]
  have hJ_bound : ∑' n : ℤ, J n ≤ 4 * ∑' n : ℤ, I n := by
    have h1 := hJ_sum.tsum_le_tsum hJ_le ((hI_plus.mul_left 2).add (hq_l2.mul_left 2))
    rw [Summable.tsum_add (hI_plus.mul_left 2) (hq_l2.mul_left 2),
      tsum_mul_left, tsum_mul_left, hshift_I_plus] at h1
    linarith
  dsimp [I] at hJ_bound ⊢
  linarith

private lemma two_pi_div_two_pi_div (x : ℝ) : 2 * Real.pi / (2 * Real.pi / x) = x := by
  by_cases hx : x = 0
  · subst hx; simp
  · field_simp [Real.pi_pos.ne', hx]

private lemma periodic_lift_continuous {T : ℝ} {f : ℝ → ℝ} (hf : Continuous f)
    (hp : Function.Periodic f T) : Continuous hp.lift :=
  (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.mpr <| by
    rwa [show hp.lift ∘ QuotientAddGroup.mk = f from funext hp.lift_coe]

private lemma integrable_of_continuous_periodMeasure {Ω : ℝ} (hΩ : 0 < Ω)
    {φ : AddCircle (period Ω) → ℝ} (hφ : Continuous φ) : Integrable φ (periodMeasure Ω) := by
  have : Fact (0 < period Ω) := ⟨period_pos hΩ⟩
  rw [periodMeasure_eq_haarAddCircle hΩ]
  exact hφ.integrable_of_hasCompactSupport (.of_compactSpace _)

private lemma integral_periodMeasure_eq_intervalIntegral {Ω : ℝ} (hΩ : 0 < Ω) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (g : AddCircle (period Ω) → E) :
    ∫ t : AddCircle (period Ω), g t ∂periodMeasure Ω =
      (1 / period Ω) • ∫ t in (0 : ℝ)..period Ω, g (t : AddCircle (period Ω)) := by
  have : Fact (0 < period Ω) := ⟨period_pos hΩ⟩
  rw [periodMeasure_eq_haarAddCircle hΩ, AddCircle.integral_haarAddCircle, one_div]
  congr 1
  simpa using (AddCircle.intervalIntegral_preimage (period Ω) 0 g).symm

/-- A `T`-periodic trajectory `q : ℤ → ℝ → ℝ` belonging to the zero-mean periodic Sobolev space
`H^2([0, T]; ℓ^2)` (`main.tex:140-142, 171-185`): `0 < T`, each coordinate `q n` is `C^1` and
`T`-periodic, and `q` represents an element `u : ZeroMeanPeriodicH2 (2 * Real.pi / T)` (so
`q`, its weak first derivative `Dq`, and its weak second derivative `D^2 q` lie in
`X^0 = L^2_{per}((0, T); ℓ^2)_0`). -/
def IsZeroMeanPeriodicH2State (T : ℝ) (q : ℤ → ℝ → ℝ) : Prop :=
  0 < T ∧
  (∀ n : ℤ, ContDiff ℝ 1 (q n)) ∧
  (∀ n : ℤ, Function.Periodic (q n) T) ∧
  ∃ u : ZeroMeanPeriodicH2 (2 * Real.pi / T),
    ∀ n : ℤ, ∀ hper : Function.Periodic (q n) (period (2 * Real.pi / T)),
      (fun t : AddCircle (period (2 * Real.pi / T)) => (u.val.1 t) n) =ᵐ[
        periodMeasure (2 * Real.pi / T)] hper.lift

/-- Positivity of the period `T` for a state satisfying `IsZeroMeanPeriodicH2State T q`. -/
lemma IsZeroMeanPeriodicH2State.pos {T : ℝ} {q : ℤ → ℝ → ℝ}
    (h : IsZeroMeanPeriodicH2State T q) : 0 < T :=
  h.1

/-- `C^1` regularity of each coordinate `q n` for a state satisfying `IsZeroMeanPeriodicH2State`. -/
lemma IsZeroMeanPeriodicH2State.contDiff1 {T : ℝ} {q : ℤ → ℝ → ℝ}
    (h : IsZeroMeanPeriodicH2State T q) (n : ℤ) : ContDiff ℝ 1 (q n) :=
  h.2.1 n

/-- `T`-periodicity of each coordinate `q n` for a state satisfying `IsZeroMeanPeriodicH2State`. -/
lemma IsZeroMeanPeriodicH2State.periodic {T : ℝ} {q : ℤ → ℝ → ℝ}
    (h : IsZeroMeanPeriodicH2State T q) (n : ℤ) : Function.Periodic (q n) T :=
  h.2.2.1 n

private lemma exists_h2_cast {Ω Ω' : ℝ} (hEq : Ω' = Ω) {q : ℤ → ℝ → ℝ}
    (h : ∃ u : ZeroMeanPeriodicH2 Ω',
      ∀ n : ℤ, ∀ hp : Function.Periodic (q n) (period Ω'),
        (fun t : AddCircle (period Ω') => (u.val.1 t) n) =ᵐ[periodMeasure Ω'] hp.lift) :
    ∃ u : ZeroMeanPeriodicH2 Ω,
      ∀ n : ℤ, ∀ hp : Function.Periodic (q n) (period Ω),
        (fun t : AddCircle (period Ω) => (u.val.1 t) n) =ᵐ[periodMeasure Ω] hp.lift := by
  subst hEq
  exact h

/-- Existence of a `ZeroMeanPeriodicH2 Ω` representative for a `(2π / Ω)`-periodic `H^2` state. -/
lemma IsZeroMeanPeriodicH2State.exists_h2 {Ω : ℝ} (hΩ : 0 < Ω) {q : ℤ → ℝ → ℝ}
    (h : IsZeroMeanPeriodicH2State (2 * Real.pi / Ω) q) :
    ∃ u : ZeroMeanPeriodicH2 Ω,
      ∀ n : ℤ, ∀ hp : Function.Periodic (q n) (period Ω),
        (fun t : AddCircle (period Ω) => (u.val.1 t) n) =ᵐ[periodMeasure Ω] hp.lift :=
  exists_h2_cast (by field_simp [Real.pi_pos.ne', hΩ.ne']) h.2.2.2

/-- Construct `IsZeroMeanPeriodicH2State (2 * Real.pi / Ω) q` from a `ZeroMeanPeriodicH2 Ω`
representative whose `L^2` coordinates agree a.e. with the periodic lifts of `q n`. -/
lemma isZeroMeanPeriodicH2State_of_h2 {Ω : ℝ} (hΩ : 0 < Ω) (u : ZeroMeanPeriodicH2 Ω)
    {q : ℤ → ℝ → ℝ} (hc1 : ∀ n : ℤ, ContDiff ℝ 1 (q n))
    (hper : ∀ n : ℤ, Function.Periodic (q n) (2 * Real.pi / Ω))
    (hae : ∀ n : ℤ,
      (fun t : AddCircle (period Ω) => (u.val.1 t) n) =ᵐ[periodMeasure Ω] (hper n).lift) :
    IsZeroMeanPeriodicH2State (2 * Real.pi / Ω) q := by
  refine ⟨by positivity, hc1, hper, ?_⟩
  have hEq : Ω = 2 * Real.pi / (2 * Real.pi / Ω) := by
    field_simp [Real.pi_pos.ne', hΩ.ne']
  exact exists_h2_cast hEq ⟨u, fun n _ => hae n⟩

/-- Zero time average `∫_0^T q_n(t) dt = 0` for every coordinate of `IsZeroMeanPeriodicH2State`. -/
lemma IsZeroMeanPeriodicH2State.zero_mean {T : ℝ} {q : ℤ → ℝ → ℝ}
    (h : IsZeroMeanPeriodicH2State T q) (n : ℤ) :
    ∫ t in (0 : ℝ)..T, q n t = 0 := by
  have hT : 0 < T := h.pos
  set Ω : ℝ := 2 * Real.pi / T
  have hΩ : 0 < Ω := by positivity
  have hper_eq : period Ω = T := two_pi_div_two_pi_div T
  obtain ⟨u, hu⟩ := h.2.2.2
  have hp : Function.Periodic (q n) (period Ω) := by
    rw [hper_eq]
    exact h.periodic n
  have hzm : ∫ t : AddCircle (period Ω), (u.val.1 t) n ∂periodMeasure Ω = 0 :=
    (mem_zeroMeanSubmodule_iff hΩ u.val.1).mp u.val.2 n
  rw [integral_congr_ae (hu n hp), integral_periodMeasure_eq_intervalIntegral hΩ, smul_eq_mul,
    mul_eq_zero] at hzm
  have hval := hzm.resolve_left (one_div_ne_zero (period_pos hΩ).ne')
  simp_rw [Function.Periodic.lift_coe] at hval
  rwa [hper_eq] at hval

/-- Square-summability of coordinate `L^2([0, T])` energies for `IsZeroMeanPeriodicH2State`. -/
lemma IsZeroMeanPeriodicH2State.summable_integral_sq {T : ℝ} {q : ℤ → ℝ → ℝ}
    (h : IsZeroMeanPeriodicH2State T q) :
    Summable (fun n : ℤ => ∫ t in (0 : ℝ)..T, (q n t) ^ 2) := by
  have hT : 0 < T := h.pos
  set Ω : ℝ := 2 * Real.pi / T
  have hΩ : 0 < Ω := by positivity
  have hper_eq : period Ω = T := two_pi_div_two_pi_div T
  obtain ⟨u, hu⟩ := h.2.2.2
  let hp : ∀ n : ℤ, Function.Periodic (q n) (period Ω) := fun n => by
    rw [hper_eq]
    exact h.periodic n
  have hint_lift : ∀ n : ℤ,
      Integrable (fun t : AddCircle (period Ω) => ((hp n).lift t) ^ 2) (periodMeasure Ω) :=
    fun n => integrable_of_continuous_periodMeasure hΩ
      ((periodic_lift_continuous (h.contDiff1 n).continuous (hp n)).pow 2)
  have hae_sq : ∀ n : ℤ,
      (fun t : AddCircle (period Ω) => ((u.val.1 t) n) ^ 2) =ᵐ[periodMeasure Ω]
        (fun t : AddCircle (period Ω) => ((hp n).lift t) ^ 2) := fun n =>
    (hu n (hp n)).mono fun _ ht => congrArg (· ^ 2) ht
  have hint_u : ∀ n : ℤ,
      Integrable (fun t : AddCircle (period Ω) => ((u.val.1 t) n) ^ 2) (periodMeasure Ω) :=
    fun n => (hint_lift n).congr (hae_sq n).symm
  have hsum_le : ∀ s : Finset ℤ,
      ∑ n ∈ s, ∫ t : AddCircle (period Ω), ((hp n).lift t) ^ 2 ∂periodMeasure Ω ≤
        ‖u.val.1‖ ^ 2 := by
    intro s
    have hcongr :
        ∑ n ∈ s, ∫ t : AddCircle (period Ω), ((hp n).lift t) ^ 2 ∂periodMeasure Ω =
          ∑ n ∈ s, ∫ t : AddCircle (period Ω), ((u.val.1 t) n) ^ 2 ∂periodMeasure Ω := by
      refine Finset.sum_congr rfl fun n _ => ?_
      exact (integral_congr_ae (hae_sq n)).symm
    rw [hcongr, ← integral_finsetSum s (fun n _ => hint_u n)]
    have hmono :
        ∫ t : AddCircle (period Ω), (∑ n ∈ s, ((u.val.1 t) n) ^ 2) ∂periodMeasure Ω ≤
          ∫ t : AddCircle (period Ω), ‖u.val.1 t‖ ^ 2 ∂periodMeasure Ω := by
      refine integral_mono (integrable_finsetSum s fun n _ => hint_u n)
        ((Lp.memLp u.val.1).norm.integrable_sq) fun t => ?_
      have hp2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
      have hs := (lp.memℓp (u.val.1 t)).summable hp2
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] at hs
      have hnorm := lp.norm_rpow_eq_tsum hp2 (u.val.1 t)
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] at hnorm
      rw [hnorm]
      exact hs.sum_le_tsum s (fun _ _ => sq_nonneg _)
    refine hmono.trans_eq ?_
    change normX0Sq Ω u.val = ‖u.val.1‖ ^ 2
    exact normX0Sq_eq_norm_sq Ω u.val
  have hsum_circle :
      Summable (fun n : ℤ =>
        ∫ t : AddCircle (period Ω), ((hp n).lift t) ^ 2 ∂periodMeasure Ω) :=
    summable_of_sum_le (fun _ => integral_nonneg fun _ => sq_nonneg _) hsum_le
  refine (hsum_circle.mul_left (period Ω)).congr fun n => ?_
  rw [integral_periodMeasure_eq_intervalIntegral hΩ, smul_eq_mul]
  simp_rw [Function.Periodic.lift_coe]
  rw [hper_eq]
  field_simp [hT.ne']

/-- Scalar multiplication closure for `IsZeroMeanPeriodicH2State`. -/
lemma IsZeroMeanPeriodicH2State.const_mul {T : ℝ} {q : ℤ → ℝ → ℝ}
    (h : IsZeroMeanPeriodicH2State T q) (c : ℝ) :
    IsZeroMeanPeriodicH2State T (fun n t => c * q n t) := by
  refine ⟨h.pos, fun n => contDiff_const.mul (h.contDiff1 n),
    fun n t => by simp [(h.periodic n) t], ?_⟩
  obtain ⟨u, hu⟩ := h.2.2.2
  refine ⟨c • u, fun n hper => ?_⟩
  have hper_eq : period (2 * Real.pi / T) = T := two_pi_div_two_pi_div T
  have hp : Function.Periodic (q n) (period (2 * Real.pi / T)) := by
    rw [hper_eq]
    exact h.periodic n
  have hlift : hper.lift = fun t => c * hp.lift t := by
    ext t
    obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective t
    simp only [Function.Periodic.lift_coe]
  rw [hlift]
  filter_upwards [Lp.coeFn_smul c u.val.1, hu n hp] with t hsmul hq
  change ((c • u.val).1 t) n = c * hp.lift t
  have hval : (c • u.val).1 = c • u.val.1 := Submodule.coe_smul c u.val
  rw [hval, hsmul, Pi.smul_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hq]

private lemma periodic_deriv {T : ℝ} {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hper : Function.Periodic f T) : Function.Periodic (deriv f) T := fun t => by
  have hc : HasDerivAt (fun x : ℝ => f (x + T)) (deriv f (t + T) * 1) t :=
    hf.differentiableAt.hasDerivAt.comp t ((hasDerivAt_id t).add_const T)
  rw [show (fun x : ℝ => f (x + T)) = f from funext hper] at hc
  simpa using hc.unique hf.differentiableAt.hasDerivAt

private lemma integral_deriv_periodic_zero {T : ℝ} {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hper : Function.Periodic f T) : ∫ t in (0 : ℝ)..T, deriv f t = 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => (hf.differentiable (by norm_num)).differentiableAt.hasDerivAt)
    ((ContDiff.deriv' (n := 0) hf).continuous.intervalIntegrable 0 T)]
  simpa using sub_eq_zero.mpr (by simpa using hper 0)

private lemma integrable_continuous_smul_periodicL2 {Ω : ℝ} (hΩ : 0 < Ω)
    (φ : AddCircle (period Ω) → ℝ) (hφ : Continuous φ) (u : ZeroMeanPeriodicL2 Ω) :
    Integrable (fun t => φ t • u.1 t) (periodMeasure Ω) := by
  have : Fact (0 < period Ω) := ⟨period_pos hΩ⟩
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hφ.continuousOn
  exact (periodicL2_integrable hΩ u.1).bdd_smul C hφ.aestronglyMeasurable
    (Eventually.of_forall fun t => hC t (Set.mem_univ t))

private lemma periodicL2_coord_integral_eq {Ω : ℝ} (hΩ : 0 < Ω) (v : ZeroMeanPeriodicL2 Ω)
    (n : ℤ) (f : ℝ → ℝ) (hf_per : Function.Periodic f (period Ω))
    (hae : (fun t : AddCircle (period Ω) => (v.1 t) n) =ᵐ[periodMeasure Ω] hf_per.lift)
    (φ : AddCircle (period Ω) → ℝ) (hφ : Continuous φ) :
    (1 / period Ω) * ∫ t in (0 : ℝ)..period Ω, φ (t : AddCircle (period Ω)) * f t =
      (∫ t : AddCircle (period Ω), φ t • v.1 t ∂periodMeasure Ω) n := by
  symm
  change (lp.evalCLM ℝ (fun _ : ℤ => ℝ) 2 n)
    (∫ t : AddCircle (period Ω), φ t • v.1 t ∂periodMeasure Ω) = _
  rw [← ContinuousLinearMap.integral_comp_comm _
      (integrable_continuous_smul_periodicL2 hΩ φ hφ v),
    integral_congr_ae (hae.mono fun t ht => by
      change (φ t • v.1 t) n = φ t * hf_per.lift t
      rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
      exact congrArg (φ t * ·) ht),
    integral_periodMeasure_eq_intervalIntegral hΩ, smul_eq_mul]
  simp_rw [Function.Periodic.lift_coe]

private def liftPeriodicSeq (Ω : ℝ) (f : ℤ → ℝ → ℝ)
    (hf_per : ∀ n : ℤ, Function.Periodic (f n) (period Ω))
    (hf_pt : ∀ t : ℝ, Summable fun n : ℤ => (f n t) ^ 2)
    (t : AddCircle (period Ω)) : L2Seq :=
  ⟨fun n => (hf_per n).lift t, by
    obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective t
    change Memℓp (fun n : ℤ => f n s) 2
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    simpa [Real.norm_eq_abs] using hf_pt s⟩

private lemma lintegral_tsum_sq_lt_top {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [BorelSpace α] {μ : Measure α} (g : ℤ → α → ℝ) (hc : ∀ n, Continuous (g n))
    (hi : ∀ n, Integrable (fun x => (g n x) ^ 2) μ)
    (hs : Summable fun n => ∫ x, (g n x) ^ 2 ∂μ) :
    ∫⁻ x : α, ∑' n : ℤ, ENNReal.ofReal ((g n x) ^ 2) ∂μ < ⊤ := by
  rw [lintegral_tsum (f := fun n x => ENNReal.ofReal ((g n x) ^ 2)) fun n =>
    (ENNReal.continuous_ofReal.comp ((hc n).pow 2) :
      Continuous fun x => ENNReal.ofReal ((g n x) ^ 2)).aemeasurable]
  simp_rw [fun n : ℤ => (ofReal_integral_eq_lintegral_ofReal (hi n)
    (Eventually.of_forall fun _ => sq_nonneg _)).symm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => integral_nonneg fun _ => sq_nonneg _) hs]
  exact ENNReal.ofReal_lt_top

private lemma memLp_liftPeriodicSeq {Ω : ℝ} (hΩ : 0 < Ω) (f : ℤ → ℝ → ℝ)
    (hf_cont : ∀ n : ℤ, Continuous (f n))
    (hf_per : ∀ n : ℤ, Function.Periodic (f n) (period Ω))
    (hf_pt : ∀ t : ℝ, Summable fun n : ℤ => (f n t) ^ 2)
    (hf_l2 : Summable fun n : ℤ => ∫ t in (0 : ℝ)..period Ω, (f n t) ^ 2) :
    MemLp (liftPeriodicSeq Ω f hf_per hf_pt) 2 (periodMeasure Ω) := by
  have : Fact (0 < period Ω) := ⟨period_pos hΩ⟩
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let g := liftPeriodicSeq Ω f hf_per hf_pt
  have hm : AEStronglyMeasurable g (periodMeasure Ω) := aestronglyMeasurable_of_tendsto_ae atTop
    (fun N : ℕ => (by
      have hc : ∀ n : ℤ, Continuous (fun t : AddCircle (period Ω) =>
          (lp.single 2 n ((hf_per n).lift t) : L2Seq)) := fun n =>
        (lp.isometry_single (E := fun _ : ℤ => ℝ) (p := 2) n).continuous.comp
          (periodic_lift_continuous (hf_cont n) (hf_per n))
      fun_prop : Continuous fun t : AddCircle (period Ω) => ∑ n ∈ Finset.Icc (-(N : ℤ))
        (N : ℤ), lp.single 2 n ((hf_per n).lift t)).aestronglyMeasurable)
    (Eventually.of_forall fun t => (lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (g t)).comp
      (tendsto_atTop_atTop.mpr fun s => ⟨s.sup Int.natAbs, fun N hN n hn => Finset.mem_Icc.mpr ⟨by
        have := (Finset.le_sup hn).trans hN; omega, by
        have := (Finset.le_sup hn).trans hN; omega⟩⟩ :
        Tendsto (fun N : ℕ => Finset.Icc (-(N : ℤ)) (N : ℤ)) atTop atTop))
  rw [memLp_two_iff_integrable_sq_norm hm]
  refine ⟨hm.norm.pow 2, ?_⟩
  have hp2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  change ∫⁻ t : AddCircle (period Ω), ‖‖g t‖ ^ 2‖ₑ ∂periodMeasure Ω < ⊤
  have hgn : (fun t : AddCircle (period Ω) => ‖‖g t‖ ^ 2‖ₑ) =
      fun t => ∑' n : ℤ, ENNReal.ofReal (((hf_per n).lift t) ^ 2) := funext fun t => by
    have hsq := lp.norm_rpow_eq_tsum hp2 (g t)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] at hsq
    rw [eNorm_eq_ofReal (sq_nonneg _), hsq]
    exact ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _)
      (by simpa [Real.norm_eq_abs] using (lp.memℓp (g t)).summable hp2)
  rw [hgn]
  exact lintegral_tsum_sq_lt_top (fun n => (hf_per n).lift)
    (fun n => periodic_lift_continuous (hf_cont n) (hf_per n))
    (fun n => integrable_of_continuous_periodMeasure hΩ
      ((periodic_lift_continuous (hf_cont n) (hf_per n)).pow 2))
    ((hf_l2.mul_left (1 / period Ω)).congr fun n => by
      rw [integral_periodMeasure_eq_intervalIntegral hΩ, smul_eq_mul]
      simp_rw [Function.Periodic.lift_coe])

private def liftPeriodicL2 {Ω : ℝ} (hΩ : 0 < Ω) (f : ℤ → ℝ → ℝ)
    (hf_cont : ∀ n : ℤ, Continuous (f n))
    (hf_per : ∀ n : ℤ, Function.Periodic (f n) (period Ω))
    (hf_pt : ∀ t : ℝ, Summable fun n : ℤ => (f n t) ^ 2)
    (hf_l2 : Summable fun n : ℤ => ∫ t in (0 : ℝ)..period Ω, (f n t) ^ 2)
    (hf_mean : ∀ n : ℤ, ∫ t in (0 : ℝ)..period Ω, f n t = 0) : ZeroMeanPeriodicL2 Ω :=
  let hm := memLp_liftPeriodicSeq hΩ f hf_cont hf_per hf_pt hf_l2
  ⟨MemLp.toLp _ hm, (mem_zeroMeanSubmodule_iff hΩ _).mpr fun n => by
    rw [integral_congr_ae ((MemLp.coeFn_toLp hm).mono fun t ht => by
        change (MemLp.toLp _ hm t) n = (hf_per n).lift t; rw [ht]; rfl),
      integral_periodMeasure_eq_intervalIntegral hΩ, smul_eq_mul]
    simp_rw [Function.Periodic.lift_coe]
    rw [hf_mean n, mul_zero]⟩

private lemma liftPeriodicL2_ae {Ω : ℝ} (hΩ : 0 < Ω) (f : ℤ → ℝ → ℝ)
    (hf_cont : ∀ n : ℤ, Continuous (f n))
    (hf_per : ∀ n : ℤ, Function.Periodic (f n) (period Ω))
    (hf_pt : ∀ t : ℝ, Summable fun n : ℤ => (f n t) ^ 2)
    (hf_l2 : Summable fun n : ℤ => ∫ t in (0 : ℝ)..period Ω, (f n t) ^ 2)
    (hf_mean : ∀ n : ℤ, ∫ t in (0 : ℝ)..period Ω, f n t = 0) (n : ℤ) :
    (fun t : AddCircle (period Ω) =>
      ((liftPeriodicL2 hΩ f hf_cont hf_per hf_pt hf_l2 hf_mean).1 t) n) =ᵐ[periodMeasure Ω]
      (hf_per n).lift :=
  (MemLp.coeFn_toLp (memLp_liftPeriodicSeq hΩ f hf_cont hf_per hf_pt hf_l2)).mono fun _ ht =>
    congrArg (fun x : L2Seq => x n) ht

private lemma liftPeriodicL2_fourier {Ω : ℝ} (hΩ : 0 < Ω) (f : ℤ → ℝ → ℝ)
    (hf_cont : ∀ n : ℤ, Continuous (f n))
    (hf_per : ∀ n : ℤ, Function.Periodic (f n) (period Ω))
    (hf_pt : ∀ t : ℝ, Summable fun n : ℤ => (f n t) ^ 2)
    (hf_l2 : Summable fun n : ℤ => ∫ t in (0 : ℝ)..period Ω, (f n t) ^ 2)
    (hf_mean : ∀ n : ℤ, ∫ t in (0 : ℝ)..period Ω, f n t = 0) (m : ℕ+) (n : ℤ) :
    fourierAnalysis Ω (liftPeriodicL2 hΩ f hf_cont hf_per hf_pt hf_l2 hf_mean) (Sum.inl m) n =
      (1 / period Ω) *
        ∫ t in (0 : ℝ)..period Ω, cosBasis Ω m (t : AddCircle (period Ω)) * f n t ∧
    fourierAnalysis Ω (liftPeriodicL2 hΩ f hf_cont hf_per hf_pt hf_l2 hf_mean) (Sum.inr m) n =
      (1 / period Ω) *
        ∫ t in (0 : ℝ)..period Ω, sinBasis Ω m (t : AddCircle (period Ω)) * f n t := by
  have hae := liftPeriodicL2_ae hΩ f hf_cont hf_per hf_pt hf_l2 hf_mean n
  refine ⟨?_, ?_⟩
  · rw [fourierAnalysis_inl hΩ]
    exact (periodicL2_coord_integral_eq hΩ _ n (f n) (hf_per n) hae _
      (continuous_cosBasis Ω m)).symm
  · rw [fourierAnalysis_inr hΩ]
    exact (periodicL2_coord_integral_eq hΩ _ n (f n) (hf_per n) hae _
      (continuous_sinBasis Ω m)).symm

private lemma hasDerivAt_cosBasis_coe {Ω : ℝ} (hΩ : 0 < Ω) (m : ℕ+) (t : ℝ) :
    HasDerivAt (fun s : ℝ => cosBasis Ω m (s : AddCircle (period Ω)))
      (-(Ω * (m : ℝ)) * sinBasis Ω m (t : AddCircle (period Ω))) t := by
  have hd : DifferentiableAt ℝ (fun s : ℝ => cosBasis Ω m (s : AddCircle (period Ω))) t := by
    rw [show (fun s : ℝ => cosBasis Ω m (s : AddCircle (period Ω))) =
      fun s => Real.sqrt 2 * Real.cos (Ω * (m : ℝ) * s) from funext (cosBasis_coe hΩ m)]
    fun_prop
  simpa [deriv_cosBasis_coe hΩ m t] using hd.hasDerivAt

private lemma hasDerivAt_sinBasis_coe {Ω : ℝ} (hΩ : 0 < Ω) (m : ℕ+) (t : ℝ) :
    HasDerivAt (fun s : ℝ => sinBasis Ω m (s : AddCircle (period Ω)))
      ((Ω * (m : ℝ)) * cosBasis Ω m (t : AddCircle (period Ω))) t := by
  have hd : DifferentiableAt ℝ (fun s : ℝ => sinBasis Ω m (s : AddCircle (period Ω))) t := by
    rw [show (fun s : ℝ => sinBasis Ω m (s : AddCircle (period Ω))) =
      fun s => Real.sqrt 2 * Real.sin (Ω * (m : ℝ) * s) from funext (sinBasis_coe hΩ m)]
    fun_prop
  simpa [deriv_sinBasis_coe hΩ m t] using hd.hasDerivAt

private lemma ibp_basis_deriv {Ω : ℝ} (hΩ : 0 < Ω) {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hper : Function.Periodic f (period Ω)) (m : ℕ+) :
    (∫ t in (0 : ℝ)..period Ω, cosBasis Ω m (t : AddCircle (period Ω)) * deriv f t =
      (Ω * (m : ℝ)) *
        ∫ t in (0 : ℝ)..period Ω, sinBasis Ω m (t : AddCircle (period Ω)) * f t) ∧
    (∫ t in (0 : ℝ)..period Ω, sinBasis Ω m (t : AddCircle (period Ω)) * deriv f t =
      -(Ω * (m : ℝ)) *
        ∫ t in (0 : ℝ)..period Ω, cosBasis Ω m (t : AddCircle (period Ω)) * f t) := by
  set T : ℝ := period Ω
  have hibp : ∀ (φ ψ : AddCircle T → ℝ) (c : ℝ), Continuous ψ →
      (∀ x : ℝ, HasDerivAt (fun s : ℝ => φ (s : AddCircle T)) (c * ψ (x : AddCircle T)) x) →
      ∫ t in (0 : ℝ)..T, φ (t : AddCircle T) * deriv f t =
        -c * ∫ t in (0 : ℝ)..T, ψ (t : AddCircle T) * f t := fun φ ψ c hψ hd => by
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun x _ => hd x)
      (fun x _ => (hf.differentiable (by norm_num)).differentiableAt.hasDerivAt)
      ((continuous_const.mul (hψ.comp (AddCircle.continuous_mk' T))).intervalIntegrable 0 T)
      ((ContDiff.deriv' (n := 0) hf).continuous.intervalIntegrable 0 T)
    rw [AddCircle.coe_period T, AddCircle.coe_zero, show f T = f 0 by simpa using hper 0,
      sub_self, zero_sub, show (fun x : ℝ => (c * ψ (x : AddCircle T)) * f x) =
        fun x : ℝ => c * (ψ (x : AddCircle T) * f x) from funext fun x => mul_assoc _ _ _,
      intervalIntegral.integral_const_mul] at h
    linarith
  refine ⟨?_, hibp _ _ (Ω * (m : ℝ)) (continuous_cosBasis Ω m) (hasDerivAt_sinBasis_coe hΩ m)⟩
  simpa using hibp _ _ (-(Ω * (m : ℝ))) (continuous_sinBasis Ω m) (hasDerivAt_cosBasis_coe hΩ m)

/-- Lift a classical `C^2` periodic trajectory `q : ℤ → ℝ → ℝ` with zero time average and
pointwise/integrated `ℓ^2` summability up to second derivatives to
`IsZeroMeanPeriodicH2State (2 * Real.pi / Ω) q`. -/
lemma isZeroMeanPeriodicH2State_of_classical {Ω : ℝ} (hΩ : 0 < Ω) {q : ℤ → ℝ → ℝ}
    (hq_c2 : ∀ n : ℤ, ContDiff ℝ 2 (q n))
    (hq_per : ∀ n : ℤ, Function.Periodic (q n) (2 * Real.pi / Ω))
    (hq_mean : ∀ n : ℤ, ∫ t in (0 : ℝ)..(2 * Real.pi / Ω), q n t = 0)
    (hq_pt : ∀ t : ℝ, Summable (fun n : ℤ => (q n t) ^ 2))
    (hd_pt : ∀ t : ℝ, Summable (fun n : ℤ => (deriv (q n) t) ^ 2))
    (hdd_pt : ∀ t : ℝ, Summable (fun n : ℤ => (deriv (deriv (q n)) t) ^ 2))
    (hq_l2 : Summable (fun n : ℤ => ∫ t in (0 : ℝ)..(2 * Real.pi / Ω), (q n t) ^ 2))
    (hd_l2 : Summable (fun n : ℤ => ∫ t in (0 : ℝ)..(2 * Real.pi / Ω), (deriv (q n) t) ^ 2))
    (hdd_l2 : Summable (fun n : ℤ => ∫ t in (0 : ℝ)..(2 * Real.pi / Ω),
      (deriv (deriv (q n)) t) ^ 2)) :
    IsZeroMeanPeriodicH2State (2 * Real.pi / Ω) q := by
  have hq_cont : ∀ n : ℤ, Continuous (q n) := fun n => (hq_c2 n).continuous
  have hd_c1 : ∀ n : ℤ, ContDiff ℝ 1 (deriv (q n)) := fun n => ContDiff.deriv' (n := 1) (hq_c2 n)
  have hd_cont : ∀ n : ℤ, Continuous (deriv (q n)) := fun n => (hd_c1 n).continuous
  have hdd_cont : ∀ n : ℤ, Continuous (deriv (deriv (q n))) :=
    fun n => (ContDiff.deriv' (n := 0) (hd_c1 n)).continuous
  have hd_per : ∀ n : ℤ, Function.Periodic (deriv (q n)) (period Ω) :=
    fun n => periodic_deriv ((hq_c2 n).differentiable (by norm_num)) (hq_per n)
  have hdd_per : ∀ n : ℤ, Function.Periodic (deriv (deriv (q n))) (period Ω) :=
    fun n => periodic_deriv ((hd_c1 n).differentiable (by norm_num)) (hd_per n)
  have hd_mean : ∀ n : ℤ, ∫ t in (0 : ℝ)..period Ω, deriv (q n) t = 0 :=
    fun n => integral_deriv_periodic_zero ((hq_c2 n).of_le (by norm_num)) (hq_per n)
  have hdd_mean : ∀ n : ℤ, ∫ t in (0 : ℝ)..period Ω, deriv (deriv (q n)) t = 0 :=
    fun n => integral_deriv_periodic_zero (hd_c1 n) (hd_per n)
  let u0 := liftPeriodicL2 hΩ q hq_cont hq_per hq_pt hq_l2 hq_mean
  let u1 := liftPeriodicL2 hΩ (fun n => deriv (q n)) hd_cont hd_per hd_pt hd_l2 hd_mean
  let u2 :=
    liftPeriodicL2 hΩ (fun n => deriv (deriv (q n))) hdd_cont hdd_per hdd_pt hdd_l2 hdd_mean
  let u : ZeroMeanPeriodicH2 Ω :=
    { val := u0
      deriv1 := u1
      deriv2 := u2
      fourier_deriv1 := fun m => by
        refine ⟨lp.ext (funext fun n => ?_), lp.ext (funext fun n => ?_)⟩ <;>
        · have s0 := liftPeriodicL2_fourier hΩ q hq_cont hq_per hq_pt hq_l2 hq_mean m n
          have s1 := liftPeriodicL2_fourier hΩ (fun n => deriv (q n)) hd_cont hd_per hd_pt hd_l2
            hd_mean m n
          have hibp := ibp_basis_deriv hΩ ((hq_c2 n).of_le (by norm_num)) (hq_per n) m
          simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
          first | (rw [s1.1, s0.2, hibp.1]; ring)
                | (rw [s1.2, s0.1, hibp.2]; ring)
      fourier_deriv2 := fun m => by
        refine ⟨lp.ext (funext fun n => ?_), lp.ext (funext fun n => ?_)⟩ <;>
        · have s0 := liftPeriodicL2_fourier hΩ q hq_cont hq_per hq_pt hq_l2 hq_mean m n
          have s2 := liftPeriodicL2_fourier hΩ (fun n => deriv (deriv (q n))) hdd_cont hdd_per
            hdd_pt hdd_l2 hdd_mean m n
          have hibp1 := ibp_basis_deriv hΩ ((hq_c2 n).of_le (by norm_num)) (hq_per n) m
          have hibp2 := ibp_basis_deriv hΩ (hd_c1 n) (hd_per n) m
          simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
          first | (rw [s2.1, s0.1, hibp2.1, hibp1.2]; ring)
                | (rw [s2.2, s0.2, hibp2.2, hibp1.1]; ring) }
  exact isZeroMeanPeriodicH2State_of_h2 hΩ u (fun n => (hq_c2 n).of_le (by norm_num)) hq_per
    (liftPeriodicL2_ae hΩ q hq_cont hq_per hq_pt hq_l2 hq_mean)

/-- General high-frequency triviality theorem: for any potential `V` satisfying Condition **A**
with upper bound `x * V'(x) ≤ C_high * x ^ 2` and any `κ ≥ 0`, `Ω > 0` with
`Ω ^ 2 > C_high + 4 * κ`, every classical `T`-periodic `H^2([0, T]; ℓ^2)` solution with zero
time average vanishes identically. -/
theorem trivial_solution_of_linear_growth_bound {V : ℝ → ℝ} {K_low K_high : ℝ}
    (hA : PotentialConditionAWith V K_low K_high)
    {C_high κ Ω : ℝ} (hκ : 0 ≤ κ) (hΩ : 0 < Ω)
    (hV_bound : ∀ x : ℝ, x * deriv V x ≤ C_high * x ^ 2)
    (hfreq : C_high + 4 * κ < Ω ^ 2)
    {q : ℤ → ℝ → ℝ} (hq_sol : IsClassicalLatticeSolution V κ q)
    (hq_state : IsZeroMeanPeriodicH2State (2 * Real.pi / Ω) q) :
    ∀ (n : ℤ) (t : ℝ), q n t = 0 := by
  set T : ℝ := 2 * Real.pi / Ω
  have hT : 0 < T := hq_state.pos
  have hq_per : ∀ n : ℤ, Function.Periodic (q n) T := hq_state.periodic
  have hq_mean : ∀ n : ℤ, ∫ t in (0 : ℝ)..T, q n t = 0 := hq_state.zero_mean
  have hq_l2 : Summable (fun n : ℤ => ∫ t in (0 : ℝ)..T, (q n t) ^ 2) :=
    hq_state.summable_integral_sq
  have hq_semi := (isClassicalLatticeSolution_iff_semilinear hA κ q).mp hq_sol
  have hq_c2 : ∀ n : ℤ, ContDiff ℝ 2 (q n) := fun n => (hq_semi n).1
  have hq_cont : ∀ n : ℤ, Continuous (q n) := fun n => (hq_c2 n).continuous
  have hq_c1 : ∀ n : ℤ, ContDiff ℝ 1 (q n) := fun n => (hq_c2 n).of_le (by norm_num)
  have hlap := tsum_integral_discreteLaplacian_bound hT hq_cont hq_l2
  have hsite_ineq : ∀ n : ℤ,
      Ω ^ 2 * (∫ t in (0 : ℝ)..T, (q n t) ^ 2) ≤
        C_high * (∫ t in (0 : ℝ)..T, (q n t) ^ 2) -
          κ * (∫ t in (0 : ℝ)..T, q n t * discreteLaplacian (fun m => q m t) n) := by
    intro n
    have hw := wirtinger_inequality_periodic hΩ (hq_c1 n) (by simpa [T] using hq_per n 0)
      (hq_mean n)
    have hibp := integral_neg_mul_second_deriv_eq_integral_deriv_sq (hq_c2 n) (hq_per n)
    have hpde : ∀ t : ℝ,
        -(q n t * deriv (deriv (q n)) t) =
          q n t * deriv V (q n t) - κ * (q n t * discreteLaplacian (fun m => q m t) n) := by
      intro t
      have hode := (hq_semi n).2 t
      rw [hA.deriv_remainder_eq (q n t)] at hode
      have hdd : deriv (deriv (q n)) t =
          κ * discreteLaplacian (fun m => q m t) n - deriv V (q n t) := by linarith
      rw [hdd]
      ring
    have hint_V : IntervalIntegrable (fun t : ℝ => q n t * deriv V (q n t)) volume 0 T := by
      have hderivV_cont : Continuous (deriv V) :=
        (ContDiff.deriv' (n := 1) hA.contDiff).continuous
      exact ((hq_cont n).mul (hderivV_cont.comp (hq_cont n))).intervalIntegrable 0 T
    have hint_lap :
        IntervalIntegrable (fun t : ℝ => q n t * discreteLaplacian (fun m => q m t) n)
          volume 0 T := by
      have hlap_cont : Continuous (fun t : ℝ => discreteLaplacian (fun m => q m t) n) := by
        simp only [discreteLaplacian_apply]
        exact ((hq_cont (n + 1)).sub ((hq_cont n).const_mul 2)).add (hq_cont (n - 1))
      exact ((hq_cont n).mul hlap_cont).intervalIntegrable 0 T
    have hint_rhs :
        IntervalIntegrable (fun t : ℝ => C_high * (q n t) ^ 2) volume 0 T :=
      (((hq_cont n).pow 2).const_mul C_high).intervalIntegrable 0 T
    have hV_int_le :
        (∫ t in (0 : ℝ)..T, q n t * deriv V (q n t)) ≤
          C_high * (∫ t in (0 : ℝ)..T, (q n t) ^ 2) := by
      have hmono := intervalIntegral.integral_mono_on hT.le hint_V hint_rhs
        (fun t _ => hV_bound (q n t))
      rwa [intervalIntegral.integral_const_mul] at hmono
    have hcongr :
        (∫ t in (0 : ℝ)..T, -(q n t * deriv (deriv (q n)) t)) =
          ∫ t in (0 : ℝ)..T,
            (q n t * deriv V (q n t) - κ * (q n t * discreteLaplacian (fun m => q m t) n)) :=
      intervalIntegral.integral_congr (fun t _ => hpde t)
    rw [hcongr, intervalIntegral.integral_sub hint_V (hint_lap.const_mul κ),
      intervalIntegral.integral_const_mul] at hibp
    linarith
  have hsum_lhs : Summable (fun n : ℤ => Ω ^ 2 * (∫ t in (0 : ℝ)..T, (q n t) ^ 2)) :=
    hq_l2.mul_left (Ω ^ 2)
  have hsum_rhs :
      Summable (fun n : ℤ =>
        C_high * (∫ t in (0 : ℝ)..T, (q n t) ^ 2) -
          κ * (∫ t in (0 : ℝ)..T, q n t * discreteLaplacian (fun m => q m t) n)) :=
    (hq_l2.mul_left C_high).sub (hlap.1.mul_left κ)
  have htotal := hsum_lhs.tsum_le_tsum hsite_ineq hsum_rhs
  rw [Summable.tsum_sub (hq_l2.mul_left C_high) (hlap.1.mul_left κ),
    tsum_mul_left, tsum_mul_left, tsum_mul_left] at htotal
  set S : ℝ := ∑' n : ℤ, ∫ t in (0 : ℝ)..T, (q n t) ^ 2
  have hS_nn : 0 ≤ S := tsum_nonneg (fun n =>
    intervalIntegral.integral_nonneg hT.le (fun t _ => sq_nonneg _))
  have hκ_lap : -κ * ∑' n : ℤ, ∫ t in (0 : ℝ)..T, q n t * discreteLaplacian (fun m => q m t) n ≤
      4 * κ * S := by
    have h1 := mul_le_mul_of_nonneg_left hlap.2 hκ
    linarith
  have hS_zero : S = 0 := by
    nlinarith
  have hI_zero : ∀ n : ℤ, ∫ t in (0 : ℝ)..T, (q n t) ^ 2 = 0 := by
    intro n
    have hnn : 0 ≤ ∫ t in (0 : ℝ)..T, (q n t) ^ 2 :=
      intervalIntegral.integral_nonneg hT.le (fun t _ => sq_nonneg _)
    have hle : ∫ t in (0 : ℝ)..T, (q n t) ^ 2 ≤ S :=
      hq_l2.le_tsum n (fun m _ => intervalIntegral.integral_nonneg hT.le (fun t _ => sq_nonneg _))
    linarith
  intro n t
  obtain ⟨s, hs_mem, hshift⟩ := (hq_per n).exists_mem_Ico hT t 0
  rw [zero_add] at hs_mem
  rw [hshift]
  by_contra hns
  have hcont_at : ContinuousAt (q n) s := (hq_cont n).continuousAt
  have hnhds : ∀ᶠ x in 𝓝 s, q n x ≠ 0 := hcont_at.eventually_ne hns
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.eventually_nhds_iff.mp hnhds
  set b : ℝ := min (s + r) T
  have hsb : s < b := lt_min (by linarith) hs_mem.2
  have hpos_on : ∀ x : ℝ, x ∈ Ioo s b → 0 < (q n x) ^ 2 := by
    intro x hx
    have hdist : dist x s < r := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hx.1)]
      have : x < s + r := lt_of_lt_of_le hx.2 (min_le_left _ _)
      linarith
    exact sq_pos_of_ne_zero (hr_ball hdist)
  have hpos_int : 0 < ∫ x in s..b, (q n x) ^ 2 :=
    intervalIntegral.intervalIntegral_pos_of_pos_on
      (((hq_cont n).pow 2).intervalIntegrable s b) hpos_on hsb
  have hle_int : ∫ x in s..b, (q n x) ^ 2 ≤ ∫ x in (0 : ℝ)..T, (q n x) ^ 2 :=
    intervalIntegral.integral_mono_interval hs_mem.1 hsb.le (min_le_right _ _)
      (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (((hq_cont n).pow 2).intervalIntegrable 0 T)
  linarith [hI_zero n]

/-! ### 3. Counterexample 1 — Harmonic Potential Rigidity -/

lemma deriv_harmonicPotential (x : ℝ) : deriv harmonicPotential x = x := by
  have hfn : harmonicPotential = fun y : ℝ => (1 / 2 : ℝ) * y ^ 2 := rfl
  rw [hfn]
  convert ((hasDerivAt_pow 2 x).const_mul (1 / 2 : ℝ)).deriv using 1
  ring

/-- **Counterexample 1**: `harmonicPotential` (`V(x) = (1 / 2) * x ^ 2`) satisfies Condition **A**,
yet for every `κ ≥ 0` and `Ω > 0` with `Ω ^ 2 > 1 + 4 * κ`, every classical `(2π / Ω)`-periodic
`H^2([0, T]; ℓ^2)` solution with zero time average is identically zero. -/
theorem counterexample_harmonic_potential :
    PotentialConditionA harmonicPotential ∧
      ∀ {κ Ω : ℝ}, 0 ≤ κ → 0 < Ω → 1 + 4 * κ < Ω ^ 2 →
        ∀ {q : ℤ → ℝ → ℝ}, IsClassicalLatticeSolution harmonicPotential κ q →
          IsZeroMeanPeriodicH2State (2 * Real.pi / Ω) q →
          ∀ (n : ℤ) (t : ℝ), q n t = 0 := by
  refine ⟨harmonicPotential_conditionA, ?_⟩
  intro κ Ω hκ hΩ hfreq q hq_sol hq_state
  exact trivial_solution_of_linear_growth_bound harmonicPotential_conditionAWith hκ hΩ
    (fun x => by rw [deriv_harmonicPotential]; ring_nf; exact le_rfl) hfreq hq_sol hq_state

/-- Concrete parameter specialization of `counterexample_harmonic_potential` at `κ = 1`, `Ω = 3`:
`Ω ^ 2 = 9 > 5 = 1 + 4 * κ`, and every classical `(2π / 3)`-periodic `H^2([0, T]; ℓ^2)` solution
with zero time average vanishes identically. -/
theorem counterexample_harmonic_potential_concrete :
    PotentialConditionA harmonicPotential ∧
      (1 : ℝ) + 4 * 1 < 3 ^ 2 ∧
      ∀ {q : ℤ → ℝ → ℝ}, IsClassicalLatticeSolution harmonicPotential 1 q →
        IsZeroMeanPeriodicH2State (2 * Real.pi / 3) q →
        ∀ (n : ℤ) (t : ℝ), q n t = 0 := by
  refine ⟨harmonicPotential_conditionA, by norm_num, ?_⟩
  intro q hq_sol hq_state
  exact counterexample_harmonic_potential.2 (by norm_num) (by norm_num) (by norm_num)
    hq_sol hq_state

/-! ### 4. Counterexample 2 — High-Frequency Rigidity for Nonlinear Potentials -/

/-- **Counterexample 2**: For any potential `V` satisfying Condition **A** with upper convexity
bound `K_high` (`PotentialConditionAWith V K_low K_high`), whenever `κ ≥ 0` and
`Ω ^ 2 > K_high + 4 * κ`, every classical `(2π / Ω)`-periodic `H^2([0, T]; ℓ^2)` solution with
zero time average is identically zero, refuting `main.tex:139-147` in the regime
`Ω ^ 2 > K_high + 4 * κ`. -/
theorem counterexample_high_frequency {V : ℝ → ℝ} {K_low K_high : ℝ}
    (hA : PotentialConditionAWith V K_low K_high)
    {κ Ω : ℝ} (hκ : 0 ≤ κ) (hΩ : 0 < Ω) (hfreq : K_high + 4 * κ < Ω ^ 2)
    {q : ℤ → ℝ → ℝ} (hq_sol : IsClassicalLatticeSolution V κ q)
    (hq_state : IsZeroMeanPeriodicH2State (2 * Real.pi / Ω) q) :
    ∀ (n : ℤ) (t : ℝ), q n t = 0 :=
  trivial_solution_of_linear_growth_bound hA hκ hΩ
    (fun x => (hA.deriv_mul_self_bounds x).2) hfreq hq_sol hq_state

/-- Concrete nonlinear instantiation of `counterexample_high_frequency` on
`saturableConvexPotential` (`K_low = 1`, `K_high = 2`, strictly nonlinear with `W'(1) ≠ 0`) at
`κ = 1`, `Ω = 3` (`Ω ^ 2 = 9 > 6 = K_high + 4 * κ > 5 = 1 + 4 * κ`). -/
theorem counterexample_high_frequency_saturable :
    PotentialConditionA saturableConvexPotential ∧
      deriv (remainderPotential saturableConvexPotential) 1 ≠ 0 ∧
      (1 : ℝ) + 4 * 1 < 3 ^ 2 ∧
      ∀ {q : ℤ → ℝ → ℝ}, IsClassicalLatticeSolution saturableConvexPotential 1 q →
        IsZeroMeanPeriodicH2State (2 * Real.pi / 3) q →
        ∀ (n : ℤ) (t : ℝ), q n t = 0 := by
  refine ⟨saturableConvexPotential_conditionA,
    deriv_remainder_saturableConvexPotential_one_ne_zero, by norm_num, ?_⟩
  intro q hq_sol hq_state
  exact counterexample_high_frequency saturableConvexPotential_conditionAWith
    (by norm_num) (by norm_num) (by norm_num) hq_sol hq_state

/-! ### 5. Counterexample 3 — Failure of Compact Embedding `X^2 ⋐ X^0` -/

/-- Explicit sequence of single-site spatial translates `q^{(N)}_n(t) = δ_{n, N} sin(Ω t)`. -/
@[expose] def shiftMode (Ω : ℝ) (N : ℤ) (n : ℤ) (t : ℝ) : ℝ :=
  if n = N then Real.sin (Ω * t) else 0

lemma shiftMode_def (Ω : ℝ) (N : ℤ) :
    shiftMode Ω N = fun n t => if n = N then Real.sin (Ω * t) else 0 := rfl

@[simp]
lemma shiftMode_self (Ω : ℝ) (N : ℤ) (t : ℝ) :
    shiftMode Ω N N t = Real.sin (Ω * t) := by
  simp [shiftMode]

@[simp]
lemma shiftMode_of_ne (Ω : ℝ) {N n : ℤ} (h : n ≠ N) (t : ℝ) :
    shiftMode Ω N n t = 0 := by
  simp [shiftMode, h]

lemma deriv_shiftMode_self (Ω : ℝ) (N : ℤ) (t : ℝ) :
    deriv (shiftMode Ω N N) t = Ω * Real.cos (Ω * t) := by
  have hfn : shiftMode Ω N N = fun s : ℝ => Real.sin (Ω * s) := funext (shiftMode_self Ω N)
  rw [hfn]
  have hd : HasDerivAt (fun s : ℝ => Real.sin (Ω * s)) (Real.cos (Ω * t) * (Ω * 1)) t :=
    (Real.hasDerivAt_sin (Ω * t)).comp t ((hasDerivAt_id t).const_mul Ω)
  rw [hd.deriv]
  ring

lemma second_deriv_shiftMode_self (Ω : ℝ) (N : ℤ) (t : ℝ) :
    deriv (deriv (shiftMode Ω N N)) t = -Ω ^ 2 * Real.sin (Ω * t) := by
  have hfn : deriv (shiftMode Ω N N) = fun s : ℝ => Ω * Real.cos (Ω * s) :=
    funext (deriv_shiftMode_self Ω N)
  rw [hfn]
  have hd : HasDerivAt (fun s : ℝ => Ω * Real.cos (Ω * s))
      (Ω * (-Real.sin (Ω * t) * (Ω * 1))) t :=
    ((Real.hasDerivAt_cos (Ω * t)).comp t ((hasDerivAt_id t).const_mul Ω)).const_mul Ω
  rw [hd.deriv]
  ring

lemma deriv_shiftMode_of_ne (Ω : ℝ) {N n : ℤ} (h : n ≠ N) (t : ℝ) :
    deriv (shiftMode Ω N n) t = 0 := by
  have hfn : shiftMode Ω N n = fun _ : ℝ => (0 : ℝ) := funext (shiftMode_of_ne Ω h)
  rw [hfn]
  simp

lemma second_deriv_shiftMode_of_ne (Ω : ℝ) {N n : ℤ} (h : n ≠ N) (t : ℝ) :
    deriv (deriv (shiftMode Ω N n)) t = 0 := by
  have hfn : deriv (shiftMode Ω N n) = fun _ : ℝ => (0 : ℝ) :=
    funext (deriv_shiftMode_of_ne Ω h)
  rw [hfn]
  simp

lemma shiftMode_contDiff (Ω : ℝ) (N n : ℤ) :
    ContDiff ℝ (⊤ : ℕ∞) (shiftMode Ω N n) := by
  by_cases h : n = N
  · subst h
    have hfn : shiftMode Ω n n = fun s : ℝ => Real.sin (Ω * s) := funext (shiftMode_self Ω n)
    rw [hfn]
    exact Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  · have hfn : shiftMode Ω N n = fun _ : ℝ => (0 : ℝ) := funext (shiftMode_of_ne Ω h)
    rw [hfn]
    exact contDiff_const

lemma shiftMode_periodic {Ω : ℝ} (hΩ : 0 < Ω) (N n : ℤ) :
    Function.Periodic (shiftMode Ω N n) (2 * Real.pi / Ω) := by
  intro t
  by_cases h : n = N
  · subst h
    simp only [shiftMode_self]
    have harg : Ω * (t + 2 * Real.pi / Ω) = Ω * t + 2 * Real.pi := by
      field_simp [hΩ.ne']
    rw [harg, Real.sin_add_two_pi]
  · simp [shiftMode_of_ne Ω h]

private lemma integral_sin_mul_period {Ω : ℝ} (hΩ : 0 < Ω) :
    ∫ t in (0 : ℝ)..(2 * Real.pi / Ω), Real.sin (Ω * t) = 0 := by
  have hd : ∀ t : ℝ, t ∈ uIcc 0 (2 * Real.pi / Ω) →
      HasDerivAt (fun s : ℝ => -Real.cos (Ω * s) / Ω) (Real.sin (Ω * t)) t := by
    intro t _
    have h1 :=
      ((Real.hasDerivAt_cos (Ω * t)).comp t ((hasDerivAt_id t).const_mul Ω)).neg.div_const Ω
    convert h1 using 1
    · ext s; simp [neg_div]
    · field_simp [hΩ.ne']
  have hint : IntervalIntegrable (fun t : ℝ => Real.sin (Ω * t)) volume 0 (2 * Real.pi / Ω) :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  have harg : Ω * (2 * Real.pi / Ω) = 2 * Real.pi := by field_simp [hΩ.ne']
  rw [harg, Real.cos_two_pi]
  simp

private lemma integral_sin_sq_mul_period {Ω : ℝ} (hΩ : 0 < Ω) :
    ∫ t in (0 : ℝ)..(2 * Real.pi / Ω), (Real.sin (Ω * t)) ^ 2 = Real.pi / Ω := by
  have hd : ∀ t : ℝ, t ∈ uIcc 0 (2 * Real.pi / Ω) →
      HasDerivAt (fun s : ℝ => s / 2 - Real.sin (2 * Ω * s) / (4 * Ω))
        ((Real.sin (Ω * t)) ^ 2) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ => s / 2) (1 / 2 : ℝ) t := by
      simpa using (hasDerivAt_id t).div_const (2 : ℝ)
    have h2 : HasDerivAt (fun s : ℝ => Real.sin (2 * Ω * s) / (4 * Ω))
        ((Real.cos (2 * Ω * t) * (2 * Ω * 1)) / (4 * Ω)) t :=
      ((Real.hasDerivAt_sin (2 * Ω * t)).comp t ((hasDerivAt_id t).const_mul (2 * Ω))).div_const
        (4 * Ω)
    convert h1.sub h2 using 1
    have harg : 2 * Ω * t = 2 * (Ω * t) := by ring
    rw [harg, Real.cos_two_mul, Real.sin_sq]
    field_simp [hΩ.ne']
    ring
  have hint :
      IntervalIntegrable (fun t : ℝ => (Real.sin (Ω * t)) ^ 2) volume 0 (2 * Real.pi / Ω) :=
    ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow 2).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  have harg : 2 * Ω * (2 * Real.pi / Ω) = 2 * Real.pi + 2 * Real.pi := by
    field_simp [hΩ.ne']
    ring
  rw [harg, Real.sin_add_two_pi, Real.sin_two_pi]
  simp
  ring

private lemma integral_cos_sq_mul_period {Ω : ℝ} (hΩ : 0 < Ω) :
    ∫ t in (0 : ℝ)..(2 * Real.pi / Ω), (Real.cos (Ω * t)) ^ 2 = Real.pi / Ω := by
  have hfn :
      (fun t : ℝ => (Real.cos (Ω * t)) ^ 2) = fun t : ℝ => 1 - (Real.sin (Ω * t)) ^ 2 := by
    ext t
    linarith [Real.sin_sq_add_cos_sq (Ω * t)]
  rw [hfn]
  have hint1 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 (2 * Real.pi / Ω) :=
    intervalIntegrable_const
  have hint2 :
      IntervalIntegrable (fun t : ℝ => (Real.sin (Ω * t)) ^ 2) volume 0 (2 * Real.pi / Ω) :=
    ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow 2).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const,
    integral_sin_sq_mul_period hΩ]
  simp only [sub_zero, smul_eq_mul, mul_one]
  ring

lemma shiftMode_zero_mean {Ω : ℝ} (hΩ : 0 < Ω) (N n : ℤ) :
    ∫ t in (0 : ℝ)..(2 * Real.pi / Ω), shiftMode Ω N n t = 0 := by
  by_cases h : n = N
  · subst h
    have hfn : shiftMode Ω n n = fun s : ℝ => Real.sin (Ω * s) := funext (shiftMode_self Ω n)
    rw [hfn]
    exact integral_sin_mul_period hΩ
  · have hfn : shiftMode Ω N n = fun _ : ℝ => (0 : ℝ) := funext (shiftMode_of_ne Ω h)
    rw [hfn]
    simp

lemma shiftMode_isZeroMeanPeriodicH2State {Ω : ℝ} (hΩ : 0 < Ω) (N : ℤ) :
    IsZeroMeanPeriodicH2State (2 * Real.pi / Ω) (shiftMode Ω N) := by
  refine isZeroMeanPeriodicH2State_of_classical hΩ
    (fun n => (shiftMode_contDiff Ω N n).of_le (by norm_num))
    (shiftMode_periodic hΩ N) (shiftMode_zero_mean hΩ N) ?_ ?_ ?_ ?_ ?_ ?_
  · intro t
    refine summable_of_ne_finset_zero (s := {N}) (fun n hn => ?_)
    simp [shiftMode_of_ne Ω (Finset.notMem_singleton.mp hn)]
  · intro t
    refine summable_of_ne_finset_zero (s := {N}) (fun n hn => ?_)
    simp [deriv_shiftMode_of_ne Ω (Finset.notMem_singleton.mp hn)]
  · intro t
    refine summable_of_ne_finset_zero (s := {N}) (fun n hn => ?_)
    simp [second_deriv_shiftMode_of_ne Ω (Finset.notMem_singleton.mp hn)]
  · refine summable_of_ne_finset_zero (s := {N}) (fun n hn => ?_)
    have hfn : shiftMode Ω N n = fun _ : ℝ => (0 : ℝ) :=
      funext (shiftMode_of_ne Ω (Finset.notMem_singleton.mp hn))
    rw [hfn]
    simp
  · refine summable_of_ne_finset_zero (s := {N}) (fun n hn => ?_)
    have hfn : deriv (shiftMode Ω N n) = fun _ : ℝ => (0 : ℝ) :=
      funext (deriv_shiftMode_of_ne Ω (Finset.notMem_singleton.mp hn))
    rw [hfn]
    simp
  · refine summable_of_ne_finset_zero (s := {N}) (fun n hn => ?_)
    have hfn : deriv (deriv (shiftMode Ω N n)) = fun _ : ℝ => (0 : ℝ) :=
      funext (second_deriv_shiftMode_of_ne Ω (Finset.notMem_singleton.mp hn))
    rw [hfn]
    simp

/-- Squared `X^0` norm `(1 / T) * ∫_0^T ∑'_{n ∈ ℤ} q_n(t)^2 dt` (`main.tex:181`). -/
@[expose] def x0NormSq (T : ℝ) (q : ℤ → ℝ → ℝ) : ℝ :=
  (1 / T) * ∫ t in (0 : ℝ)..T, ∑' n : ℤ, (q n t) ^ 2

lemma x0NormSq_def (T : ℝ) (q : ℤ → ℝ → ℝ) :
    x0NormSq T q = (1 / T) * ∫ t in (0 : ℝ)..T, ∑' n : ℤ, (q n t) ^ 2 := rfl

/-- Squared `X^2` norm
`(1 / T) * ∫_0^T ∑'_{n ∈ ℤ} (q_n(t)^2 + q̇_n(t)^2 + q̈_n(t)^2) dt` (`main.tex:183-185`). -/
@[expose] def x2NormSq (T : ℝ) (q : ℤ → ℝ → ℝ) : ℝ :=
  (1 / T) * ∫ t in (0 : ℝ)..T, ∑' n : ℤ,
    ((q n t) ^ 2 + (deriv (q n) t) ^ 2 + (deriv (deriv (q n)) t) ^ 2)

lemma x2NormSq_def (T : ℝ) (q : ℤ → ℝ → ℝ) :
    x2NormSq T q = (1 / T) * ∫ t in (0 : ℝ)..T, ∑' n : ℤ,
      ((q n t) ^ 2 + (deriv (q n) t) ^ 2 + (deriv (deriv (q n)) t) ^ 2) := rfl

/-- Uniform `X^2` norm bound: every spatial translate `shiftMode Ω N` has squared `X^2` norm
`(1 + Ω ^ 2 + Ω ^ 4) / 2`, independent of `N : ℤ`. -/
theorem shiftMode_x2NormSq {Ω : ℝ} (hΩ : 0 < Ω) (N : ℤ) :
    x2NormSq (2 * Real.pi / Ω) (shiftMode Ω N) = (1 + Ω ^ 2 + Ω ^ 4) / 2 := by
  rw [x2NormSq_def]
  have htsum : ∀ t : ℝ,
      (∑' n : ℤ, ((shiftMode Ω N n t) ^ 2 + (deriv (shiftMode Ω N n) t) ^ 2 +
        (deriv (deriv (shiftMode Ω N n)) t) ^ 2)) =
        (1 + Ω ^ 4) * (Real.sin (Ω * t)) ^ 2 + Ω ^ 2 * (Real.cos (Ω * t)) ^ 2 := by
    intro t
    rw [tsum_eq_single N]
    · rw [shiftMode_self, deriv_shiftMode_self, second_deriv_shiftMode_self]
      ring
    · intro n hn
      rw [shiftMode_of_ne Ω hn, deriv_shiftMode_of_ne Ω hn, second_deriv_shiftMode_of_ne Ω hn]
      ring
  have hcongr :
      (∫ t in (0 : ℝ)..(2 * Real.pi / Ω),
        ∑' n : ℤ, ((shiftMode Ω N n t) ^ 2 + (deriv (shiftMode Ω N n) t) ^ 2 +
          (deriv (deriv (shiftMode Ω N n)) t) ^ 2)) =
        ∫ t in (0 : ℝ)..(2 * Real.pi / Ω),
          ((1 + Ω ^ 4) * (Real.sin (Ω * t)) ^ 2 + Ω ^ 2 * (Real.cos (Ω * t)) ^ 2) :=
    intervalIntegral.integral_congr (fun t _ => htsum t)
  rw [hcongr]
  have hint1 : IntervalIntegrable
      (fun t : ℝ => (1 + Ω ^ 4) * (Real.sin (Ω * t)) ^ 2) volume 0 (2 * Real.pi / Ω) :=
    (((Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow 2).const_mul
      (1 + Ω ^ 4)).intervalIntegrable _ _
  have hint2 : IntervalIntegrable
      (fun t : ℝ => Ω ^ 2 * (Real.cos (Ω * t)) ^ 2) volume 0 (2 * Real.pi / Ω) :=
    (((Real.continuous_cos.comp (continuous_const.mul continuous_id)).pow 2).const_mul
      (Ω ^ 2)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hint1 hint2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_sin_sq_mul_period hΩ, integral_cos_sq_mul_period hΩ]
  field_simp [hΩ.ne', Real.pi_pos.ne']
  ring

/-- Uniform `X^0` separation: for all distinct lattice sites `N ≠ N'`, the squared `X^0` distance
between `shiftMode Ω N` and `shiftMode Ω N'` equals `1`. -/
theorem shiftMode_diff_x0NormSq {Ω : ℝ} (hΩ : 0 < Ω) {N N' : ℤ} (hNN' : N ≠ N') :
    x0NormSq (2 * Real.pi / Ω) (fun n t => shiftMode Ω N n t - shiftMode Ω N' n t) = 1 := by
  rw [x0NormSq_def]
  have htsum : ∀ t : ℝ,
      (∑' n : ℤ, (shiftMode Ω N n t - shiftMode Ω N' n t) ^ 2) =
        2 * (Real.sin (Ω * t)) ^ 2 := by
    intro t
    rw [tsum_eq_sum (s := ({N, N'} : Finset ℤ))]
    · rw [Finset.sum_pair hNN', shiftMode_self, shiftMode_of_ne Ω hNN'.symm,
        shiftMode_of_ne Ω hNN', shiftMode_self]
      ring
    · intro n hn
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      rw [shiftMode_of_ne Ω hn.1, shiftMode_of_ne Ω hn.2]
      ring
  have hcongr :
      (∫ t in (0 : ℝ)..(2 * Real.pi / Ω),
        ∑' n : ℤ, (shiftMode Ω N n t - shiftMode Ω N' n t) ^ 2) =
        ∫ t in (0 : ℝ)..(2 * Real.pi / Ω), 2 * (Real.sin (Ω * t)) ^ 2 :=
    intervalIntegral.integral_congr (fun t _ => htsum t)
  rw [hcongr, intervalIntegral.integral_const_mul, integral_sin_sq_mul_period hΩ]
  field_simp [hΩ.ne', Real.pi_pos.ne']

/-- **Counterexample 3**: For every `Ω > 0`, the spatial translates `{shiftMode Ω N}_{N ∈ ℤ}`
form a bounded sequence in `X^2` (uniform squared `X^2` norm `(1 + Ω ^ 2 + Ω ^ 4) / 2`) whose
pairwise `X^0` distance squared is `1` for all `N ≠ N'`, so no injective subsequence is Cauchy in
`X^0`. In particular, `X^2` is NOT compactly embedded in `X^0` (`main.tex:209, 330-338`). -/
theorem counterexample_noncompact_embedding {Ω : ℝ} (hΩ : 0 < Ω) :
    (∀ N : ℤ, IsZeroMeanPeriodicH2State (2 * Real.pi / Ω) (shiftMode Ω N)) ∧
      (∀ N : ℤ, x2NormSq (2 * Real.pi / Ω) (shiftMode Ω N) = (1 + Ω ^ 2 + Ω ^ 4) / 2) ∧
      (∀ N N' : ℤ, N ≠ N' →
        x0NormSq (2 * Real.pi / Ω) (fun n t => shiftMode Ω N n t - shiftMode Ω N' n t) = 1) ∧
      (∀ φ : ℕ → ℤ, Function.Injective φ →
        ¬ ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ j k : ℕ, K ≤ j → K ≤ k →
          x0NormSq (2 * Real.pi / Ω)
            (fun n t => shiftMode Ω (φ j) n t - shiftMode Ω (φ k) n t) < ε ^ 2) := by
  refine ⟨shiftMode_isZeroMeanPeriodicH2State hΩ, shiftMode_x2NormSq hΩ,
    fun _ _ h => shiftMode_diff_x0NormSq hΩ h, ?_⟩
  intro φ hinj hcauchy
  obtain ⟨K, hK⟩ := hcauchy 1 zero_lt_one
  have hne : φ K ≠ φ (K + 1) := fun h => by
    have := hinj h
    omega
  have hdist := shiftMode_diff_x0NormSq hΩ hne
  have hlt := hK K (K + 1) le_rfl (Nat.le_succ K)
  linarith

/-! ### 6. Refutation of `Theorem (eq:As)` and Non-Vacuity of Standing Hypotheses -/

/-- Non-vacuity of the standing hypotheses of `Theorem (eq:As)` (`main.tex:75-105, 139-147`),
simultaneously with strict hardening (`1 ≤ K_low`), non-negative remainder sign (`main.tex:101`),
strict nonlinearity (`W'(1) ≠ 0`), positive coupling (`0 < κ`), and `1 + 4 * κ < Ω ^ 2`:
inhabited by `saturableConvexPotential`, `K_low = 1`, `K_high = 2`, `κ = 1`, `Ω = 3`. -/
theorem standing_hypotheses_nonvacuous :
    ∃ (V : ℝ → ℝ) (K_low K_high κ Ω : ℝ),
      PotentialConditionAWith V K_low K_high ∧
      1 ≤ K_low ∧
      (∀ x : ℝ, 0 ≤ remainderPotential V x ∧ 0 ≤ deriv V x * deriv (remainderPotential V) x) ∧
      (∃ x : ℝ, deriv (remainderPotential V) x ≠ 0) ∧
      0 < κ ∧ 0 < Ω ∧ 1 + 4 * κ < Ω ^ 2 :=
  ⟨saturableConvexPotential, 1, 2, 1, 3, saturableConvexPotential_conditionAWith,
    le_rfl,
    fun x => saturableConvexPotential_conditionAWith.remainder_nonneg_and_same_sign_of_one_le_K_low
      le_rfl x,
    ⟨1, deriv_remainder_saturableConvexPotential_one_ne_zero⟩,
    by norm_num, by norm_num, by norm_num⟩

/-- **Refutation of `Theorem (eq:As)` (`main.tex:139-147`)**:
Condition **A** together with `0 ≤ κ`, `0 < Ω`, and `1 + 4 * κ < Ω ^ 2` does NOT imply the
existence of a nonzero classical `(2π / Ω)`-periodic solution in `H^2([0, T]; ℓ^2)` with zero time
average (`counterexample_harmonic_potential_concrete`). -/
theorem main_theorem_refuted :
    ¬ (∀ (V : ℝ → ℝ) (κ Ω : ℝ),
      PotentialConditionA V → 0 ≤ κ → 0 < Ω → 1 + 4 * κ < Ω ^ 2 →
        ∃ q : ℤ → ℝ → ℝ,
          (∃ n : ℤ, ∃ t : ℝ, q n t ≠ 0) ∧
          IsClassicalLatticeSolution V κ q ∧
          IsZeroMeanPeriodicH2State (2 * Real.pi / Ω) q) := by
  intro hclaim
  obtain ⟨q, ⟨n, t, hne⟩, hsol, hstate⟩ :=
    hclaim harmonicPotential 1 3 harmonicPotential_conditionA (by norm_num) (by norm_num)
      (by norm_num)
  exact hne (counterexample_harmonic_potential_concrete.2.2 hsol hstate n t)

/-- **Strengthened Refutation of `Theorem (eq:As)` (`main.tex:75-105, 139-147`)**:
Even after strengthening Condition **A** with hardening (`1 ≤ K_low`), non-negative remainder
sign (`main.tex:101`), strict nonlinearity (`∃ x, W'(x) ≠ 0`), and strictly positive coupling
(`0 < κ`), the unrestricted existence claim in `Theorem (eq:As)` remains false in the
high-frequency regime `K_high + 4 * κ < Ω ^ 2` (`counterexample_high_frequency_saturable`). -/
theorem main_theorem_nonlinear_refuted :
    ¬ (∀ (V : ℝ → ℝ) (K_low K_high κ Ω : ℝ),
      PotentialConditionAWith V K_low K_high →
      1 ≤ K_low →
      (∀ x : ℝ, 0 ≤ remainderPotential V x ∧ 0 ≤ deriv V x * deriv (remainderPotential V) x) →
      (∃ x : ℝ, deriv (remainderPotential V) x ≠ 0) →
      0 < κ → 0 < Ω → 1 + 4 * κ < Ω ^ 2 →
        ∃ q : ℤ → ℝ → ℝ,
          (∃ n : ℤ, ∃ t : ℝ, q n t ≠ 0) ∧
          IsClassicalLatticeSolution V κ q ∧
          IsZeroMeanPeriodicH2State (2 * Real.pi / Ω) q) := by
  intro hclaim
  obtain ⟨q, ⟨n, t, hne⟩, hsol, hstate⟩ := hclaim saturableConvexPotential 1 2 1 3
    saturableConvexPotential_conditionAWith le_rfl
    (fun x => saturableConvexPotential_conditionAWith.remainder_nonneg_and_same_sign_of_one_le_K_low
      le_rfl x)
    ⟨1, deriv_remainder_saturableConvexPotential_one_ne_zero⟩
    (by norm_num) (by norm_num) (by norm_num)
  exact hne (counterexample_high_frequency_saturable.2.2.2 hsol hstate n t)

end

end

end Papers.arxiv_2011_09738
