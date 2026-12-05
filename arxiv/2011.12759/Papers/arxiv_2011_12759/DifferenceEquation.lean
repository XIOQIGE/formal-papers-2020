module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Murad Alim, "Difference equation for the
   Gromov-Witten potential of the resolved conifold", arXiv:2011.12759,
   https://arxiv.org/abs/2011.12759, DOI: https://doi.org/10.1016/j.geomphys.2022.104688.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ComplexPolylog
public import Papers.arxiv_2011_12759.Potential

/-!
# Difference Equation for the Gromov-Witten Potential of the Resolved Conifold

This module formalizes Section 3 of Murad Alim, *Difference equation for the Gromov-Witten
potential of the resolved conifold* (`arXiv:2011.12759`,
DOI `10.1016/j.geomphys.2022.104688`), proved unconditionally under standard Lean axioms:

1. Mode-wise Bernoulli operator identity translating
   `(e^w - 2 + e^{-w}) (w^{-2} - ∑_{g ≥ 1} (B_{2g} / (2g (2g-2)!)) w^{2g-2}) = 1` under
   `w ↦ i n λ` to each `[q^n]` Fourier mode of `\tilde{F}(λ, t)`.
2. **Theorem 1** (`conifold_difference_equation`): the symmetric second-difference equation
   `\tilde{F}(λ, t + λ / 2π) - 2 \tilde{F}(λ, t) + \tilde{F}(λ, t - λ / 2π) =
   ((1 / 2π) ∂_t)^2 \tilde{F}^0(t)`, together with its `-θ_q^2 \tilde{F}^0` and `-Li_1(q)` forms,
   complex specialization, and non-vanishing witness.
3. **Corollary 2** (`conifold_recursive_differential_equation`): extracting `[λ^{2g}]` for `g ≥ 1`
   gives the recursive differential equation
   `∑_{k = 0}^g (1 / (2g - 2k + 2)!) ((1 / 2π) ∂_t)^{2g - 2k + 2} \tilde{F}^k = 0`,
   the explicit formula determining `((1 / 2π) ∂_t)^2 \tilde{F}^g` from lower genera, uniqueness of
   the genus sequence `\tilde{F}^g` from `\tilde{F}^0` and zero constant terms, and the `g = 1`
   specialization.
4. **Analytic Corollary 2** (`conifold_analytic_recursive_differential_equation`): the
   complex-analytic upper-half-plane (`Im(t) > 0`) counterpart for
   `\tilde{F}^g(t) = c_g Li_{3 - 2g}(e^{2π i t})` with the genuine complex derivative
   `(1 / 2π) d/dt`, together with a non-triviality witness at `t = i`.

## Main declarations

* `Papers.arxiv_2011_12759.rescaleUnit_exp_sub_two_add_neg_exp`,
  `Papers.arxiv_2011_12759.exp_sub_two_add_neg_exp_mul_coeff_transpose_conifoldPotential`:
  mode-wise Bernoulli operator identities at `[q^n]`.
* `Papers.arxiv_2011_12759.conifold_difference_equation`,
  `Papers.arxiv_2011_12759.conifold_difference_equation_eq_neg_theta_sq`,
  `Papers.arxiv_2011_12759.conifold_difference_equation_eq_neg_li1`,
  `Papers.arxiv_2011_12759.conifold_difference_equation_complex`,
  `Papers.arxiv_2011_12759.conifold_difference_equation_rhs_ne_zero`:
  Theorem 1 and its equivalent forms and non-vacuity witness.
* `Papers.arxiv_2011_12759.coeff_two_mul_symmSecondDiff_evenGenus`,
  `Papers.arxiv_2011_12759.conifold_recursive_differential_equation`,
  `Papers.arxiv_2011_12759.conifold_recursive_differential_equation_complex`,
  `Papers.arxiv_2011_12759.conifold_second_deriv_recursion`,
  `Papers.arxiv_2011_12759.conifoldGenusPotential_unique_of_recursion`,
  `Papers.arxiv_2011_12759.conifold_second_deriv_one`:
  Corollary 2, recursive determination, uniqueness, and `g = 1` check.
* `Papers.arxiv_2011_12759.conifoldGenusAnalytic`,
  `Papers.arxiv_2011_12759.analyticScaledDeriv`,
  `Papers.arxiv_2011_12759.hasDerivAt_polylog_exp_two_pi_I`,
  `Papers.arxiv_2011_12759.iterated_analyticScaledDeriv_polylog_exp`,
  `Papers.arxiv_2011_12759.conifold_analytic_recursive_differential_equation`,
  `Papers.arxiv_2011_12759.conifold_analytic_recursive_differential_equation_at_I`:
  upper-half-plane complex-analytic Corollary 2 and `t = i` witness.

## Source correspondence

Source file: `main.tex` (`arXiv:2011.12759`):

* Section 3, Theorem 1 (, eq. (3.1), lines 175-179):
  `conifold_difference_equation`, `conifold_difference_equation_complex`.
* Section 3, eqs. (3.6)-(3.8) (lines 200-213):
  `rescaleUnit_exp_sub_two_add_neg_exp`,
  `exp_sub_two_add_neg_exp_mul_coeff_transpose_conifoldPotential`,
  `conifold_difference_equation_eq_neg_theta_sq`, `conifold_difference_equation_eq_neg_li1`.
* Section 3, Corollary 2 (eq. (3.9), lines 216-224):
  `coeff_two_mul_symmSecondDiff_evenGenus`, `conifold_recursive_differential_equation`,
  `conifold_recursive_differential_equation_complex`, `conifold_second_deriv_recursion`,
  `conifoldGenusPotential_unique_of_recursion`, `conifold_second_deriv_one`,
  `conifold_analytic_recursive_differential_equation`.

## Formalization Notes

None.
-/

public section

open scoped Nat PowerSeries

namespace Papers.arxiv_2011_12759

section ModeOperatorProof

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- Rescaling the formal operator `e^w - 2 + e^{-w}` by the unit `n • i` produces the `[q^n]`
symmetric second-difference multiplier `e^{i n λ} - 2 + e^{-i n λ}` in `A⸨λ⸩`. -/
theorem rescaleUnit_exp_sub_two_add_neg_exp {i : A} (hi : i ^ 2 = -1) {n : ℕ} (hn : 0 < n) :
    LaurentSeries.rescaleUnit (natMulIUnit A hi hn)
      (HahnSeries.ofPowerSeries ℤ A
        (PowerSeries.exp A - 2 + PowerSeries.rescale (-1) (PowerSeries.exp A))) =
      LaurentSeries.expLaurent A (n • i) - 2 + LaurentSeries.expLaurent A (n • (-i)) := by
  rw [LaurentSeries.rescaleUnit_ofPowerSeries, coe_natMulIUnit, map_add, map_sub, map_ofNat,
    PowerSeries.rescale_rescale, map_add, map_sub, map_ofNat, LaurentSeries.expLaurent_def,
    LaurentSeries.expLaurent_def]
  have hmul : (n • i) * (-1 : A) = n • (-i) := by
    rw [mul_neg_one, smul_neg]
  rw [show (-1 : A) * (n • i) = n • (-i) by rw [mul_comm, hmul]]

/-- Mode-wise Bernoulli operator identity: for every `n > 0`, multiplying the `[q^n]` mode of
`\tilde{F}^T(λ, q)` by `e^{i n λ} - 2 + e^{-i n λ}` collapses to the constant Laurent series
`-(1 / n)`. -/
theorem exp_sub_two_add_neg_exp_mul_coeff_transpose_conifoldPotential {i : A} (hi : i ^ 2 = -1)
    {n : ℕ} (hn : 0 < n) :
    (LaurentSeries.expLaurent A (n • i) - 2 + LaurentSeries.expLaurent A (n • (-i))) *
        PowerSeries.coeff n (LaurentSeries.laurentPowerTranspose A (conifoldPotential A)) =
      -HahnSeries.C (algebraMap ℚ A (1 / (n : ℚ))) := by
  rw [← rescaleUnit_exp_sub_two_add_neg_exp hi hn,
    coeff_transpose_conifoldPotential_eq_bernoulli hi hn, mul_comm, neg_mul, neg_mul, mul_assoc,
    ← map_mul (LaurentSeries.rescaleUnit (natMulIUnit A hi hn)),
    mul_comm (LaurentSeries.bernoulliSecondDiffLaurent A),
    LaurentSeries.exp_add_neg_exp_sub_two_mul_bernoulliSecondDiffLaurent, map_one, mul_one]

/-- Euler-derivative identity `θ_q^2 \tilde{F}^0 = Li_1(q)`. -/
theorem sq_eulerTheta_conifoldGenusPotential_zero :
    (PowerSeries.eulerTheta A ^ 2) (conifoldGenusPotential A 0) =
      PowerSeries.formalPolylog A 1 := by
  rw [conifoldGenusPotential_zero, PowerSeries.pow_two_eulerTheta_formalPolylog_three]

/-- Scaled `t`-derivative identity `((1 / 2π) ∂_t)^2 \tilde{F}^0 = -Li_1(q)`. -/
theorem sq_scaledDerivT_conifoldGenusPotential_zero {i : A} (hi : i ^ 2 = -1) :
    (scaledDerivT i ^ 2) (conifoldGenusPotential A 0) = -PowerSeries.formalPolylog A 1 := by
  rw [sq_scaledDerivT hi, sq_eulerTheta_conifoldGenusPotential_zero]

end ModeOperatorProof

section TheoremOne

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- The non-constant-map Gromov-Witten potential `\tilde{F}(λ, t)` of the resolved conifold
satisfies the symmetric difference equation
`\tilde{F}(λ, t + \check{λ}) - 2 \tilde{F}(λ, t) + \tilde{F}(λ, t - \check{λ}) =
((1 / 2π) ∂_t)^2 \tilde{F}^0(t)`. -/
theorem conifold_difference_equation {i : A} (hi : i ^ 2 = -1) :
    symmSecondDiff i (conifoldPotential A) =
      LaurentSeries.laurentPowerTranspose A
        (HahnSeries.C ((scaledDerivT i ^ 2) (conifoldGenusPotential A 0))) := by
  ext n
  rw [coeff_symmSecondDiff, sq_scaledDerivT_conifoldGenusPotential_zero hi,
    LaurentSeries.laurentPowerTranspose_C, PowerSeries.coeff_map, map_neg]
  cases n with
  | zero =>
    rw [coeff_zero_transpose_conifoldPotential, mul_zero, PowerSeries.coeff_zero_formalPolylog,
      neg_zero, map_zero]
  | succ n =>
    rw [exp_sub_two_add_neg_exp_mul_coeff_transpose_conifoldPotential hi (Nat.succ_pos n),
      PowerSeries.coeff_formalPolylog,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero n)), map_neg, zpow_neg_one, one_div]

/-- Equivalent `-θ_q^2 \tilde{F}^0` form of the resolved-conifold difference equation. -/
theorem conifold_difference_equation_eq_neg_theta_sq {i : A} (hi : i ^ 2 = -1) :
    symmSecondDiff i (conifoldPotential A) =
      LaurentSeries.laurentPowerTranspose A
        (HahnSeries.C (-((PowerSeries.eulerTheta A ^ 2) (conifoldGenusPotential A 0)))) := by
  rw [conifold_difference_equation hi, sq_scaledDerivT hi]

/-- Equivalent `-Li_1(q)` form of the resolved-conifold difference equation. -/
theorem conifold_difference_equation_eq_neg_li1 {i : A} (hi : i ^ 2 = -1) :
    symmSecondDiff i (conifoldPotential A) =
      LaurentSeries.laurentPowerTranspose A (HahnSeries.C (-PowerSeries.formalPolylog A 1)) := by
  rw [conifold_difference_equation hi, sq_scaledDerivT_conifoldGenusPotential_zero hi]

/-- Complex specialization of the resolved-conifold difference equation with `A = ℂ` and
`i = Complex.I`. -/
theorem conifold_difference_equation_complex :
    symmSecondDiff Complex.I (conifoldPotential ℂ) =
      LaurentSeries.laurentPowerTranspose ℂ
        (HahnSeries.C ((scaledDerivT Complex.I ^ 2) (conifoldGenusPotential ℂ 0))) :=
  conifold_difference_equation Complex.I_sq

/-- Non-vacuity witness for the difference equation: over any nontrivial `ℚ`-algebra `A`, the
right-hand side `((1 / 2π) ∂_t)^2 \tilde{F}^0` is nonzero. -/
theorem conifold_difference_equation_rhs_ne_zero [Nontrivial A] {i : A} (hi : i ^ 2 = -1) :
    LaurentSeries.laurentPowerTranspose A
      (HahnSeries.C ((scaledDerivT i ^ 2) (conifoldGenusPotential A 0))) ≠ 0 := by
  intro h
  have h1 := congrArg (fun F : (LaurentSeries A)⟦X⟧ ↦ (PowerSeries.coeff 1 F).coeff 0) h
  rw [sq_scaledDerivT_conifoldGenusPotential_zero hi, LaurentSeries.laurentPowerTranspose_C,
    PowerSeries.coeff_map, map_neg, PowerSeries.coeff_one_formalPolylog, map_neg, map_one,
    HahnSeries.coeff_neg, HahnSeries.coeff_one, map_zero, HahnSeries.coeff_zero] at h1
  simp at h1

end TheoremOne

section CorollaryTwo

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- Coefficient extraction of `[λ^{2g} q^n]` from `symmSecondDiff i (evenGenusLaurent f)` for any
genus sequence `f : ℕ → A⟦X⟧`. -/
theorem coeff_two_mul_symmSecondDiff_evenGenus (i : A) (f : ℕ → A⟦X⟧) (g n : ℕ) :
    (PowerSeries.coeff n (symmSecondDiff i (evenGenusLaurent f))).coeff (2 * (g : ℤ)) =
      2 * ∑ k ∈ Finset.range (g + 1),
        algebraMap ℚ A (((2 * g - 2 * k + 2)! : ℚ)⁻¹) *
          PowerSeries.coeff n ((scaledDerivT i ^ (2 * g - 2 * k + 2)) (f k)) := by
  rw [symmSecondDiff_def,
    LaurentSeries.coeff_symmSecondDiff_laurentPowerShift i (evenGenusLaurent f) (-2) (2 * (g : ℤ))
      (fun _ hk ↦ coeff_evenGenusLaurent_of_lt_neg_two f hk) n]
  have hbound : (2 * (g : ℤ) - -2).toNat / 2 = g + 1 := by omega
  rw [hbound]
  congr 1
  refine Finset.sum_nbij (fun m ↦ g + 1 - m) ?_ ?_ ?_ ?_
  · intro m hm
    rw [Finset.mem_Icc] at hm
    rw [Finset.mem_range]
    omega
  · intro m₁ hm₁ m₂ hm₂ hEq
    rw [Finset.mem_coe, Finset.mem_Icc] at hm₁ hm₂
    dsimp only at hEq
    omega
  · intro k hk
    rw [Finset.mem_coe, Finset.mem_range] at hk
    refine ⟨g + 1 - k, ?_, by dsimp only; omega⟩
    rw [Finset.mem_coe, Finset.mem_Icc]
    omega
  · intro m hm
    rw [Finset.mem_Icc] at hm
    have hm_eq : 2 * m = 2 * g - 2 * (g + 1 - m) + 2 := by omega
    have hdeg : 2 * (g : ℤ) - 2 * (m : ℤ) = 2 * ((g + 1 - m : ℕ) : ℤ) - 2 := by omega
    rw [hdeg, coeff_two_mul_sub_two_evenGenusLaurent, hm_eq, mul_assoc, pow_scaledDerivT,
      map_smul, smul_eq_mul]

private lemma algebraMap_two_mul_cancel {x : A} (h : (2 : A) * x = 0) : x = 0 := by
  have hq : algebraMap ℚ A (2⁻¹ : ℚ) * ((2 : A) * x) = 0 := by rw [h, mul_zero]
  rw [← mul_assoc, show (2 : A) = algebraMap ℚ A (2 : ℚ) by rw [map_ofNat], ← map_mul,
    inv_mul_cancel₀ (by norm_num : (2 : ℚ) ≠ 0), map_one, one_mul] at hq
  exact hq

/-- Recursive differential equation for every `g ≥ 1`: expanding the resolved-conifold difference
equation at `[λ^{2g}]` yields
`∑_{k = 0}^g (1 / (2g - 2k + 2)!) ((1 / 2π) ∂_t)^{2g - 2k + 2} \tilde{F}^k = 0`. -/
theorem conifold_recursive_differential_equation {i : A} (hi : i ^ 2 = -1) {g : ℕ} (hg : 1 ≤ g) :
    ∑ k ∈ Finset.range (g + 1),
      algebraMap ℚ A (((2 * g - 2 * k + 2)! : ℚ)⁻¹) •
        (scaledDerivT i ^ (2 * g - 2 * k + 2)) (conifoldGenusPotential A k) = 0 := by
  ext n
  rw [map_sum, map_zero]
  apply algebraMap_two_mul_cancel
  have hth := congrArg
    (fun F : (LaurentSeries A)⟦X⟧ ↦ (PowerSeries.coeff n F).coeff (2 * (g : ℤ)))
    (conifold_difference_equation hi)
  rw [conifoldPotential_def, coeff_two_mul_symmSecondDiff_evenGenus,
    LaurentSeries.coeff_coeff_laurentPowerTranspose, HahnSeries.C_apply,
    HahnSeries.coeff_single_of_ne (by omega : (2 * (g : ℤ)) ≠ 0), map_zero] at hth
  simpa only [map_smul, smul_eq_mul] using hth

/-- Complex specialization of the recursive differential equation with `A = ℂ` and
`i = Complex.I`. -/
theorem conifold_recursive_differential_equation_complex {g : ℕ} (hg : 1 ≤ g) :
    ∑ k ∈ Finset.range (g + 1),
      (((2 * g - 2 * k + 2)! : ℂ)⁻¹) •
        (scaledDerivT Complex.I ^ (2 * g - 2 * k + 2)) (conifoldGenusPotential ℂ k) = 0 := by
  simpa only [map_inv₀, map_natCast] using
    conifold_recursive_differential_equation (A := ℂ) Complex.I_sq hg

private lemma second_deriv_eq_of_recursion {i : A} {F : ℕ → A⟦X⟧} {g : ℕ}
    (hrec : ∑ k ∈ Finset.range (g + 1),
      algebraMap ℚ A (((2 * g - 2 * k + 2)! : ℚ)⁻¹) •
        (scaledDerivT i ^ (2 * g - 2 * k + 2)) (F k) = 0) :
    (scaledDerivT i ^ 2) (F g) =
      -(2 : A) • ∑ k ∈ Finset.range g,
        algebraMap ℚ A (((2 * g - 2 * k + 2)! : ℚ)⁻¹) •
          (scaledDerivT i ^ (2 * g - 2 * k + 2)) (F k) := by
  rw [Finset.sum_range_succ, show 2 * g - 2 * g + 2 = 2 by omega,
    show (2! : ℚ) = 2 by norm_num] at hrec
  have hiso : algebraMap ℚ A (2⁻¹ : ℚ) • (scaledDerivT i ^ 2) (F g) =
      -(∑ k ∈ Finset.range g,
        algebraMap ℚ A (((2 * g - 2 * k + 2)! : ℚ)⁻¹) •
          (scaledDerivT i ^ (2 * g - 2 * k + 2)) (F k)) :=
    eq_neg_of_add_eq_zero_right hrec
  have hmul := congrArg ((2 : A) • ·) hiso
  have h2 : (2 : A) * algebraMap ℚ A (2⁻¹ : ℚ) = 1 := by
    rw [show (2 : A) = algebraMap ℚ A (2 : ℚ) by rw [map_ofNat], ← map_mul,
      mul_inv_cancel₀ (by norm_num : (2 : ℚ) ≠ 0), map_one]
  rw [smul_smul, h2, one_smul, smul_neg, ← neg_smul] at hmul
  exact hmul

/-- Explicit recursive determination of `((1 / 2π) ∂_t)^2 \tilde{F}^g` from lower-genus potentials
`\tilde{F}^0, …, \tilde{F}^{g-1}` for every `g ≥ 1`. -/
theorem conifold_second_deriv_recursion {i : A} (hi : i ^ 2 = -1) {g : ℕ} (hg : 1 ≤ g) :
    (scaledDerivT i ^ 2) (conifoldGenusPotential A g) =
      -(2 : A) • ∑ k ∈ Finset.range g,
        algebraMap ℚ A (((2 * g - 2 * k + 2)! : ℚ)⁻¹) •
          (scaledDerivT i ^ (2 * g - 2 * k + 2)) (conifoldGenusPotential A k) :=
  second_deriv_eq_of_recursion (conifold_recursive_differential_equation hi hg)

/-- Uniqueness of the resolved-conifold genus potentials: any sequence `F : ℕ → A⟦X⟧` agreeing
with `\tilde{F}^0` at genus `0`, having zero constant terms for `g ≥ 1`, and satisfying the
all-genus recursive differential equation for all `g ≥ 1` coincides with
`conifoldGenusPotential A`. -/
theorem conifoldGenusPotential_unique_of_recursion {i : A} (hi : i ^ 2 = -1) {F : ℕ → A⟦X⟧}
    (h0 : F 0 = conifoldGenusPotential A 0)
    (hconst : ∀ g, 1 ≤ g → PowerSeries.constantCoeff (F g) = 0)
    (hrec : ∀ g, 1 ≤ g →
      ∑ k ∈ Finset.range (g + 1),
        algebraMap ℚ A (((2 * g - 2 * k + 2)! : ℚ)⁻¹) •
          (scaledDerivT i ^ (2 * g - 2 * k + 2)) (F k) = 0) :
    ∀ g, F g = conifoldGenusPotential A g := by
  intro g
  induction g using Nat.strong_induction_on with
  | ind g ih =>
    cases g with
    | zero => exact h0
    | succ g =>
      have hg : 1 ≤ g + 1 := Nat.succ_pos g
      apply sq_scaledDerivT_injective_of_constantCoeff_zero hi (hconst (g + 1) hg)
        (constantCoeff_conifoldGenusPotential (g + 1))
      rw [second_deriv_eq_of_recursion (hrec (g + 1) hg),
        conifold_second_deriv_recursion hi hg]
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [ih k (Finset.mem_range.mp hk)]

/-- Explicit genus-`1` specialization of the recursive differential equation:
`((1 / 2π) ∂_t)^2 \tilde{F}^1 = -(1 / 12) ((1 / 2π) ∂_t)^4 \tilde{F}^0`. -/
theorem conifold_second_deriv_one {i : A} (hi : i ^ 2 = -1) :
    (scaledDerivT i ^ 2) (conifoldGenusPotential A 1) =
      -algebraMap ℚ A (1 / 12 : ℚ) • (scaledDerivT i ^ 4) (conifoldGenusPotential A 0) := by
  rw [conifold_second_deriv_recursion hi le_rfl, Finset.sum_range_one,
    show 2 * 1 - 2 * 0 + 2 = 4 by rfl, smul_smul]
  congr 1
  rw [neg_mul, show (2 : A) = algebraMap ℚ A (2 : ℚ) by rw [map_ofNat], ← map_mul]
  congr 2
  norm_num [Nat.factorial]

end CorollaryTwo

section AnalyticCorollaryTwo

/-- Analytic genus-`g` resolved-conifold potential
`\tilde{F}^g(t) = c_g Li_{3 - 2g}(e^{2π i t})` on the upper half-plane `{t ∈ ℂ | 0 < t.im}`. -/
noncomputable def conifoldGenusAnalytic (g : ℕ) (t : ℂ) : ℂ :=
  conifoldGenusCoeff ℂ g *
    Complex.polylog ((3 - 2 * (g : ℤ) : ℤ) : ℂ) (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * t))

/-- Definitional expansion of `conifoldGenusAnalytic`. -/
theorem conifoldGenusAnalytic_def (g : ℕ) :
    conifoldGenusAnalytic g = fun t ↦
      conifoldGenusCoeff ℂ g *
        Complex.polylog ((3 - 2 * (g : ℤ) : ℤ) : ℂ)
          (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * t)) := by
  rfl

/-- Pointwise evaluation of `conifoldGenusAnalytic`. -/
@[simp, grind =]
theorem conifoldGenusAnalytic_apply (g : ℕ) (t : ℂ) :
    conifoldGenusAnalytic g t =
      conifoldGenusCoeff ℂ g *
        Complex.polylog ((3 - 2 * (g : ℤ) : ℤ) : ℂ)
          (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * t)) := by
  rfl

/-- Analytic scaled differential operator `(1 / 2π) ∂_t` acting on functions `ℂ → ℂ`. -/
noncomputable def analyticScaledDeriv (f : ℂ → ℂ) (t : ℂ) : ℂ :=
  (1 / (2 * (Real.pi : ℂ))) * deriv f t

/-- Definitional expansion of `analyticScaledDeriv`. -/
theorem analyticScaledDeriv_def (f : ℂ → ℂ) :
    analyticScaledDeriv f = fun t ↦ (1 / (2 * (Real.pi : ℂ))) * deriv f t := by
  rfl

/-- Pointwise evaluation of `analyticScaledDeriv`. -/
@[simp, grind =]
theorem analyticScaledDeriv_apply (f : ℂ → ℂ) (t : ℂ) :
    analyticScaledDeriv f t = (1 / (2 * (Real.pi : ℂ))) * deriv f t := by
  rfl

private lemma two_pi_I_mul_re_neg {t : ℂ} (ht : 0 < t.im) :
    (2 * (Real.pi : ℂ) * Complex.I * t).re < 0 := by
  have hre : (2 * (Real.pi : ℂ) * Complex.I * t).re = -(2 * Real.pi * t.im) := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [hre]
  linarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos) ht]

/-- Complex differentiation law `d/dt Li_s(e^{2π i t}) = 2π i Li_{s - 1}(e^{2π i t})` on the
open upper half-plane `0 < t.im`. -/
theorem hasDerivAt_polylog_exp_two_pi_I (s : ℂ) {t : ℂ} (ht : 0 < t.im) :
    HasDerivAt
      (fun z ↦ Complex.polylog s (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z)))
      (2 * (Real.pi : ℂ) * Complex.I *
        Complex.polylog (s - 1) (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * t)))
      t := by
  have houter := Complex.hasDerivAt_polylog_exp s (two_pi_I_mul_re_neg ht)
  have hinner : HasDerivAt (fun z : ℂ ↦ 2 * (Real.pi : ℂ) * Complex.I * z)
      (2 * (Real.pi : ℂ) * Complex.I) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * (Real.pi : ℂ) * Complex.I)
  simpa [Function.comp_def, mul_comm] using houter.comp t hinner

/-- Iterated action of `(1 / 2π) ∂_t` on `t ↦ Li_s(e^{2π i t})` on the open upper half-plane
`0 < t.im`: `((1 / 2π) ∂_t)^m Li_s(e^{2π i t}) = i^m Li_{s - m}(e^{2π i t})`. -/
theorem iterated_analyticScaledDeriv_polylog_exp (s : ℂ) (m : ℕ) {t : ℂ} (ht : 0 < t.im) :
    (analyticScaledDeriv^[m])
      (fun z ↦ Complex.polylog s (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z))) t =
      Complex.I ^ m *
        Complex.polylog (s - (m : ℂ)) (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * t)) := by
  induction m generalizing t with
  | zero =>
    simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', analyticScaledDeriv_apply]
    have hev :
        (analyticScaledDeriv^[m])
          (fun z ↦ Complex.polylog s (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z))) =ᶠ[nhds t]
        fun z ↦ Complex.I ^ m *
          Complex.polylog (s - (m : ℂ)) (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z)) := by
      have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
      filter_upwards [hopen.mem_nhds ht] with z hz
      exact ih hz
    rw [hev.deriv_eq,
      ((hasDerivAt_polylog_exp_two_pi_I (s - (m : ℂ)) ht).const_mul (Complex.I ^ m)).deriv]
    have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    rw [show s - (m : ℂ) - 1 = s - ((m + 1 : ℕ) : ℂ) by push_cast; ring, pow_succ]
    field_simp [h2pi]

private lemma iterated_analyticScaledDeriv_const_mul (c : ℂ) (m : ℕ) (f : ℂ → ℂ) :
    (analyticScaledDeriv^[m]) (fun z ↦ c * f z) = fun t ↦ c * (analyticScaledDeriv^[m]) f t := by
  induction m with
  | zero =>
    rfl
  | succ m ih =>
    ext t
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply', analyticScaledDeriv_apply,
      analyticScaledDeriv_apply, deriv_const_mul_field]
    ring

/-- Iterated action of `(1 / 2π) ∂_t` on `conifoldGenusAnalytic k` for `0 < t.im`. -/
theorem iterated_analyticScaledDeriv_conifoldGenusAnalytic (k m : ℕ) {t : ℂ} (ht : 0 < t.im) :
    (analyticScaledDeriv^[m]) (conifoldGenusAnalytic k) t =
      conifoldGenusCoeff ℂ k * Complex.I ^ m *
        Complex.polylog (((3 - 2 * (k : ℤ) : ℤ) : ℂ) - (m : ℂ))
          (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * t)) := by
  rw [conifoldGenusAnalytic_def, iterated_analyticScaledDeriv_const_mul]
  dsimp only
  rw [iterated_analyticScaledDeriv_polylog_exp _ m ht]
  ring

/-- Complex-analytic upper-half-plane recursive differential equation: for every `g ≥ 1` and every
`t ∈ ℂ` with `0 < t.im`,
`∑_{k = 0}^g (1 / (2g - 2k + 2)!) ((1 / 2π) ∂_t)^{2g - 2k + 2} \tilde{F}^k(t) = 0`. -/
theorem conifold_analytic_recursive_differential_equation {g : ℕ} (hg : 1 ≤ g) {t : ℂ}
    (ht : 0 < t.im) :
    ∑ k ∈ Finset.range (g + 1),
      (((2 * g - 2 * k + 2)! : ℂ)⁻¹) *
        (analyticScaledDeriv^[2 * g - 2 * k + 2]) (conifoldGenusAnalytic k) t = 0 := by
  have hscalar :
      ∑ k ∈ Finset.range (g + 1),
        (((2 * g - 2 * k + 2)! : ℂ)⁻¹) *
          (conifoldGenusCoeff ℂ k * Complex.I ^ (2 * g - 2 * k + 2)) = 0 := by
    have h1 := congrArg (PowerSeries.coeff 1) (conifold_recursive_differential_equation_complex hg)
    rw [map_sum, map_zero] at h1
    refine (Finset.sum_congr rfl fun k _ ↦ ?_).symm.trans h1
    rw [map_smul, smul_eq_mul, coeff_pow_scaledDerivT, coeff_conifoldGenusPotential,
      ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 one_ne_zero)]
    simp [mul_comm]
  have hfactor :
      ∑ k ∈ Finset.range (g + 1),
        (((2 * g - 2 * k + 2)! : ℂ)⁻¹) *
          (analyticScaledDeriv^[2 * g - 2 * k + 2]) (conifoldGenusAnalytic k) t =
        (∑ k ∈ Finset.range (g + 1),
          (((2 * g - 2 * k + 2)! : ℂ)⁻¹) *
            (conifoldGenusCoeff ℂ k * Complex.I ^ (2 * g - 2 * k + 2))) *
          Complex.polylog (1 - 2 * (g : ℂ)) (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * t)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkg : k ≤ g := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [iterated_analyticScaledDeriv_conifoldGenusAnalytic k _ ht]
    have hidx : ((3 - 2 * (k : ℤ) : ℤ) : ℂ) - ((2 * g - 2 * k + 2 : ℕ) : ℂ) =
        1 - 2 * (g : ℂ) := by
      have hnat : ((2 * g - 2 * k + 2 : ℕ) : ℂ) = 2 * (g : ℂ) - 2 * (k : ℂ) + 2 := by
        rw [Nat.cast_add, Nat.cast_sub (by omega : 2 * k ≤ 2 * g)]
        push_cast
        ring
      rw [hnat]
      push_cast
      ring
    rw [hidx]
    ring
  rw [hfactor, hscalar, zero_mul]

/-- Non-vacuity witness at `t = i` (`0 < Complex.I.im`): the analytic recursive differential
equation holds at `t = i`. -/
theorem conifold_analytic_recursive_differential_equation_at_I {g : ℕ} (hg : 1 ≤ g) :
    ∑ k ∈ Finset.range (g + 1),
      (((2 * g - 2 * k + 2)! : ℂ)⁻¹) *
        (analyticScaledDeriv^[2 * g - 2 * k + 2]) (conifoldGenusAnalytic k) Complex.I = 0 :=
  conifold_analytic_recursive_differential_equation hg (by simp)

/-- Non-triviality witness at `t = i`: the `k = 1` derivative term
`((1 / 2π) ∂_t)^2 \tilde{F}^1(i)` appearing in the `g = 1` analytic recursion is nonzero. -/
theorem iterated_analyticScaledDeriv_two_conifoldGenusAnalytic_one_at_I_ne_zero :
    (analyticScaledDeriv^[2]) (conifoldGenusAnalytic 1) Complex.I ≠ 0 := by
  rw [iterated_analyticScaledDeriv_conifoldGenusAnalytic 1 2 (by simp), conifoldGenusCoeff_one,
    Complex.I_sq]
  have hexp : 2 * (Real.pi : ℂ) * Complex.I * Complex.I = (-2 * Real.pi : ℝ) := by
    calc
      2 * (Real.pi : ℂ) * Complex.I * Complex.I
          = 2 * (Real.pi : ℂ) * Complex.I ^ 2 := by ring
      _ = -(2 * (Real.pi : ℂ)) := by rw [Complex.I_sq]; ring
      _ = (-2 * Real.pi : ℝ) := by push_cast; ring
  have hnorm : ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * Complex.I)‖ < 1 := by
    rw [hexp, Complex.norm_exp_ofReal, Real.exp_lt_one_iff]
    linarith [Real.pi_pos]
  have hs : ((3 - 2 * ((1 : ℕ) : ℤ) : ℤ) : ℂ) - ((2 : ℕ) : ℂ) = (-1 : ℂ) := by
    push_cast
    norm_num
  rw [hs, Complex.polylog_neg_one_eq hnorm]
  have hcoeff : algebraMap ℚ ℂ (1 / 12 : ℚ) * (-1 : ℂ) ≠ 0 := by norm_num
  have hden : 1 - Complex.exp (2 * (Real.pi : ℂ) * Complex.I * Complex.I) ≠ 0 := by
    intro h0
    have h1 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * Complex.I) = 1 :=
      (sub_eq_zero.mp h0).symm
    rw [h1, norm_one] at hnorm
    exact lt_irrefl 1 hnorm
  exact mul_ne_zero hcoeff (div_ne_zero (Complex.exp_ne_zero _) (pow_ne_zero 2 hden))

end AnalyticCorollaryTwo

end Papers.arxiv_2011_12759
