module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashish Verma, Ravi Dwivedi, Vivek Sahai,
   "Some extended hypergeometric matrix functions and their fractional calculus",
   arXiv:2011.00772, https://arxiv.org/abs/2011.00772. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2011_00772.Defs

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Analytic Properties of Matrix Powers, Gamma, Extended Beta, and Binomial Series

Analytic foundations for Verma–Dwivedi–Sahai (arXiv:2011.00772):
- Algebraic and functional-calculus laws for `matrixPow`, `matrixPochhammer`, `matrixGamma`, and
  `matrixGammaInv`, plus commutation preservation.
- Exponential decay `‖exp (-r • X)‖ ≤ C * exp (-α * r)` for positive stable complex matrices `X`
  via Gelfand's spectral-radius formula, yielding uniform boundedness and interval integrability of
  `extMatrixBetaIntegrand` on `(0, 1)`.
- Matrix binomial series `(1 - w)^(-A) = ∑_{k=0}^∞ (A)_k w^k / k!` for `‖w‖ < 1` (eq. (3.6)).
- Integral representations of the extended Gauss (`extGaussHyp`, eq. (2.14)) and Kummer
  (`extKummerHyp`) hypergeometric matrix functions.

## Main declarations

* `exp_smul_eq_analyticCalc`, `matrixPow_eq_analyticCalc`, `matrixPow_add_of_commute`,
  `matrixPow_mul_pos_real`, `matrixPow_mul_of_re_pos`, `matrixPow_nat_add`.
* `IsPositiveStable.exists_exp_neg_decay`, `IsPositiveStable.exists_bound_extMatrixBetaIntegrand`,
  `IsPositiveStable.intervalIntegrable_extMatrixBetaIntegrand`.
* `IsPositiveStable.matrixGamma_mul_inv`, `IsPositiveStable.matrixGammaInv_mul`,
  `IsPositiveStable.matrixPochhammer_eq_gamma`, `matrixGamma_smul_one`, `matrixGammaInv_smul_one`.
* `norm_matrixPochhammer_le`, `summable_norm_matrixPochhammer_mul_pow`,
  `hasSum_matrixPochhammer_mul_pow`.
* `extGaussHyp_eq_integral`, `extKummerHyp_eq_integral`.

## Source correspondence

Corresponds to `main.tex` (arXiv:2011.00772):
- Section 2.
- Section 3: `hasSum_matrixPochhammer_mul_pow`.

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

open Complex Filter MeasureTheory Set Topology
open scoped Matrix.Norms.L2Operator
open PaperLib

namespace Papers.arxiv_2011_00772

section AlgebraAndCommute

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma norm_one_le_matrix : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := by
  rw [Matrix.cstar_norm_def, map_one]
  exact ContinuousLinearMap.norm_id_le

private lemma exp_add_of_commute_matrix {A B : Matrix n n ℂ} (hAB : Commute A B) :
    NormedSpace.exp (A + B) = NormedSpace.exp A * NormedSpace.exp B := by
  have : NormedAlgebra ℚ (Matrix n n ℂ) := NormedAlgebra.restrictScalars ℚ ℂ (Matrix n n ℂ)
  exact NormedSpace.exp_add_of_commute hAB

private lemma exp_nsmul_matrix (k : ℕ) (A : Matrix n n ℂ) :
    NormedSpace.exp (k • A) = NormedSpace.exp A ^ k := by
  have : NormedAlgebra ℚ (Matrix n n ℂ) := NormedAlgebra.restrictScalars ℚ ℂ (Matrix n n ℂ)
  exact NormedSpace.exp_nsmul k A

private lemma norm_exp_le_exp_norm_matrix (A : Matrix n n ℂ) :
    ‖NormedSpace.exp A‖ ≤ Real.exp ‖A‖ := by
  have : NormedAlgebra ℚ (Matrix n n ℂ) := NormedAlgebra.restrictScalars ℚ ℂ (Matrix n n ℂ)
  exact TauCeti.norm_exp_le_exp_norm norm_one_le_matrix A

private lemma continuous_exp_matrix :
    Continuous (fun A : Matrix n n ℂ ↦ NormedSpace.exp A) := by
  have : NormedAlgebra ℚ (Matrix n n ℂ) := NormedAlgebra.restrictScalars ℚ ℂ (Matrix n n ℂ)
  exact NormedSpace.exp_continuous

/-- Left multiplication by a fixed matrix commutes with Bochner integration. -/
theorem integral_matrix_mul_left {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (M : Matrix n n ℂ) {f : α → Matrix n n ℂ} (hf : Integrable f μ) :
    M * ∫ a, f a ∂μ = ∫ a, M * f a ∂μ :=
  ((ContinuousLinearMap.mul ℂ (Matrix n n ℂ) M).integral_comp_comm hf).symm

/-- Right multiplication by a fixed matrix commutes with Bochner integration. -/
theorem integral_matrix_mul_right {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (M : Matrix n n ℂ) {f : α → Matrix n n ℂ} (hf : Integrable f μ) :
    (∫ a, f a ∂μ) * M = ∫ a, f a * M ∂μ :=
  ((ContinuousLinearMap.mul ℂ (Matrix n n ℂ)).flip M |>.integral_comp_comm hf).symm

/-- Left multiplication by a fixed matrix commutes with interval integration. -/
theorem intervalIntegral_matrix_mul_left {a b : ℝ} (M : Matrix n n ℂ) {f : ℝ → Matrix n n ℂ}
    (hf : IntervalIntegrable f volume a b) :
    M * ∫ t in a..b, f t = ∫ t in a..b, M * f t :=
  ((ContinuousLinearMap.mul ℂ (Matrix n n ℂ) M).intervalIntegral_comp_comm hf).symm

/-- Right multiplication by a fixed matrix commutes with interval integration. -/
theorem intervalIntegral_matrix_mul_right {a b : ℝ} (M : Matrix n n ℂ) {f : ℝ → Matrix n n ℂ}
    (hf : IntervalIntegrable f volume a b) :
    (∫ t in a..b, f t) * M = ∫ t in a..b, f t * M :=
  (((ContinuousLinearMap.mul ℂ (Matrix n n ℂ)).flip M).intervalIntegral_comp_comm hf).symm

@[simp]
theorem matrixPow_zero (z : ℂ) : matrixPow z (0 : Matrix n n ℂ) = 1 := by
  simp [matrixPow_def]

@[simp]
theorem matrixPow_one_left (A : Matrix n n ℂ) : matrixPow 1 A = 1 := by
  simp [matrixPow_def]

theorem matrixPow_add_of_commute {A B : Matrix n n ℂ} (hAB : Commute A B) (z : ℂ) :
    matrixPow z (A + B) = matrixPow z A * matrixPow z B := by
  rw [matrixPow_def, matrixPow_def, matrixPow_def, smul_add]
  exact exp_add_of_commute_matrix ((hAB.smul_left (Complex.log z)).smul_right (Complex.log z))

/-- `NormedSpace.exp (c • A)` agrees with `Matrix.analyticCalc (fun μ ↦ exp (c * μ)) A`. -/
theorem exp_smul_eq_analyticCalc (c : ℂ) (A : Matrix n n ℂ) :
    NormedSpace.exp (c • A) = Matrix.analyticCalc (fun μ ↦ Complex.exp (c * μ)) A := by
  by_cases hne : Nonempty n
  · have : Nontrivial (EuclideanSpace ℂ n) := by
      obtain ⟨i₀⟩ := hne
      exact ⟨0, EuclideanSpace.single i₀ 1, fun h ↦ by
        have := congrArg (fun v : EuclideanSpace ℂ n ↦ v i₀) h
        simp at this⟩
    have : NormOneClass (Matrix n n ℂ) := ⟨by
      rw [Matrix.cstar_norm_def, map_one]
      exact ContinuousLinearMap.norm_id⟩
    set R : ℝ := ‖A‖ + 1
    have hspec : spectrum ℂ A ⊆ Metric.ball (0 : ℂ) R := by
      intro μ hμ
      rw [Metric.mem_ball, dist_zero_right]
      have hle : ‖μ‖ ≤ ‖A‖ := spectrum.norm_le_norm_of_mem hμ
      linarith
    have hsum_scalar : ∀ z ∈ Metric.ball (0 : ℂ) R,
        HasSum (fun k : ℕ ↦ ((k.factorial : ℂ)⁻¹ * c ^ k) * z ^ k) (Complex.exp (c * z)) := by
      intro z _
      have h := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (c * z)
      rw [← Complex.exp_eq_exp_ℂ] at h
      convert h using 1
      ext k
      simp only [smul_eq_mul, mul_pow]
      ring
    have hcalc := Matrix.analyticCalc_hasSum_pow hspec hsum_scalar
    have hexp : HasSum (fun k : ℕ ↦ ((k.factorial : ℂ)⁻¹ * c ^ k) • A ^ k)
        (NormedSpace.exp (c • A)) := by
      have h := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (c • A)
      convert h using 1
      ext k
      rw [smul_pow, smul_smul]
    exact hexp.unique hcalc
  · have : IsEmpty n := not_nonempty_iff.mp hne
    exact Subsingleton.elim _ _

theorem matrixPow_smul_one (z c : ℂ) :
    matrixPow z (c • (1 : Matrix n n ℂ)) =
      Complex.exp (Complex.log z * c) • (1 : Matrix n n ℂ) := by
  rw [matrixPow_def, smul_smul, exp_smul_eq_analyticCalc]
  have hU : IsOpen (Set.univ : Set ℂ) := isOpen_univ
  have hdiff : DifferentiableOn ℂ (fun μ ↦ Complex.exp (Complex.log z * c * μ)) Set.univ :=
    (Complex.differentiable_exp.comp
      ((differentiable_const _).mul differentiable_id)).differentiableOn
  rw [Matrix.analyticCalc_eq_holoCalc hU (subset_univ _) hdiff]
  have h1 : (1 : Matrix n n ℂ) = Matrix.diagonal (fun _ : n ↦ (1 : ℂ)) := by
    ext i j; by_cases h : i = j <;> simp [h, Matrix.one_apply]
  rw [h1, Matrix.holoCalc_diagonal hU (fun _ ↦ mem_univ _) hdiff]
  ext i j; by_cases h : i = j <;> simp [h]

theorem matrixPow_smul_one_of_ne_zero {z : ℂ} (hz : z ≠ 0) (c : ℂ) :
    matrixPow z (c • (1 : Matrix n n ℂ)) = (z ^ c) • (1 : Matrix n n ℂ) := by
  rw [matrixPow_smul_one, Complex.cpow_def_of_ne_zero hz]

theorem matrixPow_add_smul_one {z : ℂ} (hz : z ≠ 0) (A : Matrix n n ℂ) (c : ℂ) :
    matrixPow z (A + c • (1 : Matrix n n ℂ)) = (z ^ c) • matrixPow z A := by
  have hcomm : Commute A (c • (1 : Matrix n n ℂ)) :=
    (Commute.one_right A).smul_right c
  rw [matrixPow_add_of_commute hcomm, matrixPow_smul_one_of_ne_zero hz, mul_smul_comm, mul_one]

theorem matrixPow_nat_add {z : ℂ} (hz : z ≠ 0) (A : Matrix n n ℂ) (k : ℕ) :
    matrixPow z (A + (k : ℂ) • (1 : Matrix n n ℂ)) = (z ^ k) • matrixPow z A := by
  rw [matrixPow_add_smul_one hz, Complex.cpow_natCast]

theorem matrixPow_neg (z : ℂ) (A : Matrix n n ℂ) :
    matrixPow z (-A) * matrixPow z A = 1 := by
  rw [matrixPow_def, matrixPow_def, smul_neg, ← exp_add_of_commute_matrix]
  · simp
  · exact (Commute.refl _).neg_left

theorem matrixPow_mul_neg (z : ℂ) (A : Matrix n n ℂ) :
    matrixPow z A * matrixPow z (-A) = 1 := by
  rw [matrixPow_def, matrixPow_def, smul_neg, ← exp_add_of_commute_matrix]
  · simp
  · exact (Commute.refl _).neg_right

/-- For `u > 0` and any `z ≠ 0`, `log (u * z) = log u + log z`. -/
theorem log_ofReal_mul_of_pos {u : ℝ} (hu : 0 < u) {z : ℂ} (hz : z ≠ 0) :
    Complex.log ((u : ℂ) * z) = Complex.log (u : ℂ) + Complex.log z := by
  apply Complex.ext
  · simp only [Complex.add_re, Complex.log_re, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hu.le]
    rw [Real.log_mul hu.ne' (norm_ne_zero_iff.mpr hz)]
  · simp only [Complex.add_im, Complex.log_im, Complex.arg_real_mul _ hu,
      Complex.arg_ofReal_of_nonneg hu.le, zero_add]

/-- For `u > 0` and `z ≠ 0`, `(u * z) ^ A = u ^ A * z ^ A`. -/
theorem matrixPow_mul_pos_real {u : ℝ} (hu : 0 < u) {z : ℂ} (hz : z ≠ 0) (A : Matrix n n ℂ) :
    matrixPow ((u : ℂ) * z) A = matrixPow (u : ℂ) A * matrixPow z A := by
  rw [matrixPow_def, matrixPow_def, matrixPow_def, log_ofReal_mul_of_pos hu hz, add_smul]
  exact exp_add_of_commute_matrix (((Commute.refl A).smul_left _).smul_right _)

/-- For `u > 0` and `z ≠ 0`, `((u : ℂ) * z) ^ w = (u : ℂ) ^ w * z ^ w`. -/
theorem cpow_ofReal_mul_of_pos {u : ℝ} (hu : 0 < u) {z : ℂ} (hz : z ≠ 0) (w : ℂ) :
    ((u : ℂ) * z) ^ w = (u : ℂ) ^ w * z ^ w := by
  have hu' : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hu' hz),
    Complex.cpow_def_of_ne_zero hu', Complex.cpow_def_of_ne_zero hz,
    log_ofReal_mul_of_pos hu hz, add_mul, Complex.exp_add]

/-- For `z, w` in the open right half-plane `Re > 0`, `log (z * w) = log z + log w`. -/
theorem log_mul_of_re_pos {z w : ℂ} (hz : 0 < z.re) (hw : 0 < w.re) :
    Complex.log (z * w) = Complex.log z + Complex.log w := by
  have hz0 : z ≠ 0 := by intro h; rw [h, Complex.zero_re] at hz; exact lt_irrefl _ hz
  have hw0 : w ≠ 0 := by intro h; rw [h, Complex.zero_re] at hw; exact lt_irrefl _ hw
  have harg_z : |z.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz)
  have harg_w : |w.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw)
  have hlo : -Real.pi < z.arg + w.arg := by
    linarith [(abs_lt.mp harg_z).1, (abs_lt.mp harg_w).1]
  have hhi : z.arg + w.arg ≤ Real.pi := by
    linarith [(abs_lt.mp harg_z).2, (abs_lt.mp harg_w).2]
  exact (Complex.log_mul_eq_add_log_iff hz0 hw0).mpr ⟨hlo, hhi⟩

/-- For `z, w` with `Re(z) > 0` and `Re(w) > 0`, `(z * w) ^ A = z ^ A * w ^ A`. -/
theorem matrixPow_mul_of_re_pos {z w : ℂ} (hz : 0 < z.re) (hw : 0 < w.re) (A : Matrix n n ℂ) :
    matrixPow (z * w) A = matrixPow z A * matrixPow w A := by
  rw [matrixPow_def, matrixPow_def, matrixPow_def, log_mul_of_re_pos hz hw, add_smul]
  exact exp_add_of_commute_matrix (((Commute.refl A).smul_left _).smul_right _)

/-- `matrixPow z A` agrees with `Matrix.analyticCalc (fun μ ↦ exp (log z * μ)) A`. -/
theorem matrixPow_eq_analyticCalc (z : ℂ) (A : Matrix n n ℂ) :
    matrixPow z A = Matrix.analyticCalc (fun μ ↦ Complex.exp (Complex.log z * μ)) A := by
  rw [matrixPow_def, exp_smul_eq_analyticCalc]

/-- If `A` commutes with `B`, then `A` commutes with `exp (c • B)`. -/
theorem commute_exp_smul_right {A B : Matrix n n ℂ} (hAB : Commute A B) (c : ℂ) :
    Commute A (NormedSpace.exp (c • B)) := by
  rw [exp_smul_eq_analyticCalc]
  have hU : IsOpen (Set.univ : Set ℂ) := isOpen_univ
  have hdiff : DifferentiableOn ℂ (fun μ ↦ Complex.exp (c * μ)) Set.univ :=
    (Complex.differentiable_exp.comp
      ((differentiable_const c).mul differentiable_id)).differentiableOn
  rw [Matrix.analyticCalc_eq_holoCalc hU (subset_univ _) hdiff]
  exact Matrix.holoCalc_comm hU (subset_univ _) hdiff hAB

/-- If `A` commutes with `B`, then `exp (c • A)` commutes with `B`. -/
theorem commute_exp_smul_left {A B : Matrix n n ℂ} (hAB : Commute A B) (c : ℂ) :
    Commute (NormedSpace.exp (c • A)) B :=
  (commute_exp_smul_right hAB.symm c).symm

/-- If `A` commutes with `B`, then `A` commutes with `matrixPow z B`. -/
theorem commute_matrixPow_right {A B : Matrix n n ℂ} (hAB : Commute A B) (z : ℂ) :
    Commute A (matrixPow z B) := by
  rw [matrixPow_def]
  exact commute_exp_smul_right hAB _

/-- If `A` commutes with `B`, then `matrixPow z A` commutes with `B`. -/
theorem commute_matrixPow_left {A B : Matrix n n ℂ} (hAB : Commute A B) (z : ℂ) :
    Commute (matrixPow z A) B :=
  (commute_matrixPow_right hAB.symm z).symm

/-- If `A` commutes with `B`, then `A` commutes with `(B)_k`. -/
theorem commute_matrixPochhammer_right {A B : Matrix n n ℂ} (hAB : Commute A B) (k : ℕ) :
    Commute A (matrixPochhammer B k) := by
  induction k with
  | zero => simp [Commute.one_right]
  | succ k ih =>
    rw [matrixPochhammer_succ_right]
    exact ih.mul_right (hAB.add_right ((Commute.one_right A).smul_right _))

/-- If `A` commutes with `B`, then `(A)_k` commutes with `B`. -/
theorem commute_matrixPochhammer_left {A B : Matrix n n ℂ} (hAB : Commute A B) (k : ℕ) :
    Commute (matrixPochhammer A k) B :=
  (commute_matrixPochhammer_right hAB.symm k).symm

private lemma differentiableOn_gamma_re_pos :
    DifferentiableOn ℂ Complex.Gamma {z : ℂ | 0 < z.re} := by
  intro z hz
  refine (Complex.differentiableAt_Gamma z fun m hm ↦ ?_).differentiableWithinAt
  have hre : z.re = -(m : ℝ) := by simpa using congrArg Complex.re hm
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  linarith [hz.out]

private lemma differentiableOn_gammaInv_re_pos :
    DifferentiableOn ℂ (fun z ↦ (Complex.Gamma z)⁻¹) {z : ℂ | 0 < z.re} := by
  intro z hz
  exact (differentiableOn_gamma_re_pos z hz).inv (Complex.Gamma_ne_zero_of_re_pos hz.out)

/-- If `B` is positive stable and `A` commutes with `B`, then `A` commutes with `Γ(B)`. -/
theorem commute_matrixGamma_right {A B : Matrix n n ℂ} (hB : IsPositiveStable B)
    (hAB : Commute A B) : Commute A (matrixGamma B) := by
  have hU : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hsub : spectrum ℂ B ⊆ {z : ℂ | 0 < z.re} := isPositiveStable_iff.mp hB
  rw [matrixGamma_def, Matrix.analyticCalc_eq_holoCalc hU hsub differentiableOn_gamma_re_pos]
  exact Matrix.holoCalc_comm hU hsub differentiableOn_gamma_re_pos hAB

/-- If `A` is positive stable and `A` commutes with `B`, then `Γ(A)` commutes with `B`. -/
theorem commute_matrixGamma_left {A B : Matrix n n ℂ} (hA : IsPositiveStable A)
    (hAB : Commute A B) : Commute (matrixGamma A) B :=
  (commute_matrixGamma_right hA hAB.symm).symm

/-- If `B` is positive stable and `A` commutes with `B`, then `A` commutes with `Γ⁻¹(B)`. -/
theorem commute_matrixGammaInv_right {A B : Matrix n n ℂ} (hB : IsPositiveStable B)
    (hAB : Commute A B) : Commute A (matrixGammaInv B) := by
  have hU : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hsub : spectrum ℂ B ⊆ {z : ℂ | 0 < z.re} := isPositiveStable_iff.mp hB
  rw [matrixGammaInv_def, Matrix.analyticCalc_eq_holoCalc hU hsub differentiableOn_gammaInv_re_pos]
  exact Matrix.holoCalc_comm hU hsub differentiableOn_gammaInv_re_pos hAB

/-- If `A` is positive stable and `A` commutes with `B`, then `Γ⁻¹(A)` commutes with `B`. -/
theorem commute_matrixGammaInv_left {A B : Matrix n n ℂ} (hA : IsPositiveStable A)
    (hAB : Commute A B) : Commute (matrixGammaInv A) B :=
  (commute_matrixGammaInv_right hA hAB.symm).symm

end AlgebraAndCommute

/-! ### Positive stability, matrix Gamma identities, and exponential decay -/

section PositiveStableAndGamma

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem IsPositiveStable.smul_one {c : ℂ} (hc : 0 < c.re) :
    IsPositiveStable (c • (1 : Matrix n n ℂ)) := by
  rw [isPositiveStable_iff]
  intro μ hμ
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, ← sub_smul] at hμ
  have hEq : μ = c := by
    by_contra hne
    have hunit : IsUnit ((μ - c) • (1 : Matrix n n ℂ)) := by
      have hinv : IsUnit (μ - c) := isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne)
      rw [← Algebra.algebraMap_eq_smul_one]
      exact hinv.map (algebraMap ℂ (Matrix n n ℂ))
    exact hμ hunit
  rwa [hEq]

theorem IsPositiveStable.add_smul_one {A : Matrix n n ℂ} (hA : IsPositiveStable A)
    {c : ℂ} (hc : 0 ≤ c.re) : IsPositiveStable (A + c • (1 : Matrix n n ℂ)) := by
  rw [isPositiveStable_iff] at hA ⊢
  intro μ hμ
  have hshift : μ - c ∈ spectrum ℂ A := by
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at hμ ⊢
    have hEq : (μ - c) • (1 : Matrix n n ℂ) - A = μ • (1 : Matrix n n ℂ) - (A + c • 1) := by
      rw [sub_smul]; abel
    rwa [hEq]
  have hre := hA (μ - c) hshift
  simp only [Complex.sub_re] at hre
  linarith

theorem IsPositiveStable.matrixGamma_mul_inv {A : Matrix n n ℂ} (hA : IsPositiveStable A) :
    matrixGamma A * matrixGammaInv A = 1 := by
  have hU : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hsub : spectrum ℂ A ⊆ {z : ℂ | 0 < z.re} := isPositiveStable_iff.mp hA
  rw [matrixGamma_def, matrixGammaInv_def,
    Matrix.analyticCalc_eq_holoCalc hU hsub differentiableOn_gamma_re_pos,
    Matrix.analyticCalc_eq_holoCalc hU hsub differentiableOn_gammaInv_re_pos,
    ← Matrix.holoCalc_mul hU hsub differentiableOn_gamma_re_pos differentiableOn_gammaInv_re_pos]
  rw [Matrix.holoCalc_congr hU hsub (ψ := fun _ ↦ 1)]
  · exact Matrix.holoCalc_one hU hsub
  · intro z hz
    exact mul_inv_cancel₀ (Complex.Gamma_ne_zero_of_re_pos hz.out)

theorem IsPositiveStable.matrixGammaInv_mul {A : Matrix n n ℂ} (hA : IsPositiveStable A) :
    matrixGammaInv A * matrixGamma A = 1 := by
  have hU : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hsub : spectrum ℂ A ⊆ {z : ℂ | 0 < z.re} := isPositiveStable_iff.mp hA
  rw [matrixGamma_def, matrixGammaInv_def,
    Matrix.analyticCalc_eq_holoCalc hU hsub differentiableOn_gamma_re_pos,
    Matrix.analyticCalc_eq_holoCalc hU hsub differentiableOn_gammaInv_re_pos,
    ← Matrix.holoCalc_mul hU hsub differentiableOn_gammaInv_re_pos differentiableOn_gamma_re_pos]
  rw [Matrix.holoCalc_congr hU hsub (ψ := fun _ ↦ 1)]
  · exact Matrix.holoCalc_one hU hsub
  · intro z hz
    exact inv_mul_cancel₀ (Complex.Gamma_ne_zero_of_re_pos hz.out)

theorem matrixGamma_smul_one {c : ℂ} (hc : 0 < c.re) :
    matrixGamma (c • (1 : Matrix n n ℂ)) = Complex.Gamma c • (1 : Matrix n n ℂ) := by
  have hU : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hsub : spectrum ℂ (c • (1 : Matrix n n ℂ)) ⊆ {z : ℂ | 0 < z.re} :=
    isPositiveStable_iff.mp (IsPositiveStable.smul_one hc)
  rw [matrixGamma_def, Matrix.analyticCalc_eq_holoCalc hU hsub differentiableOn_gamma_re_pos]
  have hdiag : c • (1 : Matrix n n ℂ) = Matrix.diagonal (fun _ : n ↦ c) := by
    ext i j; by_cases h : i = j <;> simp [h]
  rw [hdiag, Matrix.holoCalc_diagonal hU (fun _ ↦ hc) differentiableOn_gamma_re_pos]
  ext i j; by_cases h : i = j <;> simp [h]

theorem matrixGammaInv_smul_one {c : ℂ} (hc : 0 < c.re) :
    matrixGammaInv (c • (1 : Matrix n n ℂ)) = (Complex.Gamma c)⁻¹ • (1 : Matrix n n ℂ) := by
  have hU : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hsub : spectrum ℂ (c • (1 : Matrix n n ℂ)) ⊆ {z : ℂ | 0 < z.re} :=
    isPositiveStable_iff.mp (IsPositiveStable.smul_one hc)
  rw [matrixGammaInv_def, Matrix.analyticCalc_eq_holoCalc hU hsub differentiableOn_gammaInv_re_pos]
  have hdiag : c • (1 : Matrix n n ℂ) = Matrix.diagonal (fun _ : n ↦ c) := by
    ext i j; by_cases h : i = j <;> simp [h]
  rw [hdiag, Matrix.holoCalc_diagonal hU (fun _ ↦ hc) differentiableOn_gammaInv_re_pos]
  ext i j; by_cases h : i = j <;> simp [h]

/-- For positive stable `A`, `(A)_k = Γ⁻¹(A) Γ(A + k I)` (eq. (2.5)). -/
theorem IsPositiveStable.matrixPochhammer_eq_gamma {A : Matrix n n ℂ}
    (hA : IsPositiveStable A) (k : ℕ) :
    matrixPochhammer A k = matrixGammaInv A * matrixGamma (A + (k : ℂ) • 1) := by
  have hU : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hsub : spectrum ℂ A ⊆ {z : ℂ | 0 < z.re} := isPositiveStable_iff.mp hA
  have hAk : spectrum ℂ (A + (k : ℂ) • 1) ⊆ {z : ℂ | 0 < z.re} :=
    isPositiveStable_iff.mp (hA.add_smul_one (by simp))
  have hshift_diff :
      DifferentiableOn ℂ (fun z ↦ Complex.Gamma (z + (k : ℂ))) {z : ℂ | 0 < z.re} := by
    intro z hz
    have hre : 0 < (z + (k : ℂ)).re := by
      simp only [Complex.add_re, Complex.natCast_re]
      linarith [hz.out, Nat.cast_nonneg (α := ℝ) k]
    exact ((differentiableOn_gamma_re_pos (z + k) hre).differentiableAt
      (hU.mem_nhds hre)).comp z (differentiableAt_id.add (differentiableAt_const _))
      |>.differentiableWithinAt
  have hgamma_shift : matrixGamma (A + (k : ℂ) • 1) =
      Matrix.holoCalc {z : ℂ | 0 < z.re} (fun z ↦ Complex.Gamma (z + (k : ℂ))) A := by
    rw [matrixGamma_def, Matrix.analyticCalc_eq_holoCalc hU hAk differentiableOn_gamma_re_pos]
    let ψ : ℂ → ℂ := fun z ↦ z + (k : ℂ)
    have hψ_diff : DifferentiableOn ℂ ψ {z : ℂ | 0 < z.re} :=
      (differentiable_id.add (differentiable_const (k : ℂ))).differentiableOn
    have hψ_maps : Set.MapsTo ψ {z : ℂ | 0 < z.re} {z : ℂ | 0 < z.re} := by
      intro z hz
      change 0 < (z + (k : ℂ)).re
      simp only [Complex.add_re, Complex.natCast_re]
      linarith [hz.out, Nat.cast_nonneg (α := ℝ) k]
    have hcomp := Matrix.holoCalc_comp hU hU hsub hψ_diff hψ_maps differentiableOn_gamma_re_pos
    have hinner : Matrix.holoCalc {z : ℂ | 0 < z.re} ψ A = A + (k : ℂ) • 1 := by
      change Matrix.holoCalc {z : ℂ | 0 < z.re} (fun z ↦ id z + (k : ℂ)) A = A + (k : ℂ) • 1
      rw [Matrix.holoCalc_add hU hsub differentiableOn_id (differentiableOn_const _),
        Matrix.holoCalc_id hU hsub, Matrix.holoCalc_const _ hU hsub]
    rw [hinner] at hcomp
    exact hcomp.2.symm
  rw [hgamma_shift, matrixGammaInv_def,
    Matrix.analyticCalc_eq_holoCalc hU hsub differentiableOn_gammaInv_re_pos,
    ← Matrix.holoCalc_mul hU hsub differentiableOn_gammaInv_re_pos hshift_diff,
    matrixPochhammer_def, ← Matrix.holoCalc_polynomial hU hsub]
  refine Matrix.holoCalc_congr hU hsub fun z hz ↦ ?_
  have hne_neg : ∀ m : ℕ, z ≠ -(m : ℂ) := fun m hm ↦ by
    have hre : z.re = -(m : ℝ) := by simpa using congrArg Complex.re hm
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith [hz.out]
  have hdiv := Complex.Gamma_add_nat_div_Gamma_eq (n := k) z hne_neg
  rw [← hdiv, div_eq_inv_mul]

/-- **Exponential decay for positive stable complex matrices:** if every eigenvalue of `X` has
strictly positive real part, then there exist `C > 0` and `α > 0` such that
`‖exp (-r • X)‖ ≤ C * Real.exp (-α * r)` for all `r ≥ 0`. -/
theorem IsPositiveStable.exists_exp_neg_decay {X : Matrix n n ℂ} (hX : IsPositiveStable X) :
    ∃ C > 0, ∃ α > 0, ∀ r : ℝ, 0 ≤ r →
      ‖NormedSpace.exp ((-(r : ℂ)) • X)‖ ≤ C * Real.exp (-α * r) := by
  by_cases hne : (spectrum ℂ X).Nonempty
  · have hnt : Nontrivial (Matrix n n ℂ) := by
      obtain ⟨μ, hμ⟩ := hne
      rw [spectrum.mem_iff] at hμ
      refine nontrivial_iff_exists_ne (0 : Matrix n n ℂ) |>.mpr ⟨1, fun h10 ↦ hμ ?_⟩
      refine ⟨⟨_, 0, ?_, ?_⟩, rfl⟩ <;> simp [h10]
    have hcomp : IsCompact (spectrum ℂ X) := spectrum.isCompact X
    obtain ⟨μ₀, hμ₀_mem, hμ₀_min⟩ :=
      hcomp.exists_isMinOn hne Complex.continuous_re.continuousOn
    have hre0 : 0 < μ₀.re := isPositiveStable_iff.mp hX μ₀ hμ₀_mem
    set α : ℝ := μ₀.re / 2
    have hα : 0 < α := by positivity
    set T : Matrix n n ℂ := NormedSpace.exp ((-1 : ℂ) • X)
    have hT_spec : spectrum ℂ T = (fun μ ↦ Complex.exp (-μ)) '' spectrum ℂ X := by
      have hdiff : DifferentiableOn ℂ (fun μ ↦ Complex.exp ((-1 : ℂ) * μ)) Set.univ :=
        (Complex.differentiable_exp.comp
          ((differentiable_const (-1 : ℂ)).mul differentiable_id)).differentiableOn
      have h1 : T = Matrix.holoCalc Set.univ (fun μ ↦ Complex.exp ((-1 : ℂ) * μ)) X := by
        dsimp only [T]
        rw [exp_smul_eq_analyticCalc (-1 : ℂ) X,
          Matrix.analyticCalc_eq_holoCalc isOpen_univ (subset_univ _) hdiff]
      rw [h1, Matrix.spectrum_holoCalc isOpen_univ (subset_univ _) hdiff]
      simp
    set r₀ : NNReal := ⟨Real.exp (-α), (Real.exp_pos _).le⟩
    have hsr_lt : spectralRadius ℂ T < r₀ := by
      refine spectrum.spectralRadius_lt_of_forall_lt T fun z hz ↦ ?_
      rw [hT_spec] at hz
      obtain ⟨μ, hμ, rfl⟩ := hz
      have hμ_ge : μ₀.re ≤ μ.re := hμ₀_min hμ
      change ‖Complex.exp (-μ)‖ < Real.exp (-α)
      rw [Complex.norm_exp, Complex.neg_re]
      exact Real.exp_lt_exp.mpr (by dsimp only [α]; linarith)
    have hev : ∀ᶠ k : ℕ in atTop, ‖T ^ k‖ ≤ (r₀ : ℝ) ^ k := by
      have hlim := spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius T
      have hev1 : ∀ᶠ k : ℕ in atTop,
          ENNReal.ofReal (‖T ^ k‖ ^ (1 / (k : ℝ))) < (r₀ : ENNReal) :=
        hlim.eventually (gt_mem_nhds hsr_lt)
      filter_upwards [hev1, eventually_ge_atTop 1] with k hk hk1
      have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
      have hnonneg : 0 ≤ ‖T ^ k‖ := norm_nonneg _
      have hlt : ‖T ^ k‖ ^ (1 / (k : ℝ)) < (r₀ : ℝ) :=
        (ENNReal.ofReal_lt_coe_iff (Real.rpow_nonneg hnonneg _)).mp hk
      calc ‖T ^ k‖ = (‖T ^ k‖ ^ (1 / (k : ℝ))) ^ (k : ℝ) := by
            rw [← Real.rpow_mul hnonneg, one_div, inv_mul_cancel₀ hkpos.ne', Real.rpow_one]
        _ ≤ (r₀ : ℝ) ^ (k : ℝ) := Real.rpow_le_rpow (Real.rpow_nonneg hnonneg _) hlt.le hkpos.le
        _ = (r₀ : ℝ) ^ k := Real.rpow_natCast _ k
    obtain ⟨K, hK⟩ := eventually_atTop.mp hev
    let C₀ : ℝ := max 1 ((Finset.range (K + 1)).sup' (by simp)
      (fun k ↦ ‖T ^ k‖ / (r₀ : ℝ) ^ k))
    have hC₀_pos : 0 < C₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hpow_le : ∀ k : ℕ, ‖T ^ k‖ ≤ C₀ * Real.exp (-α * (k : ℝ)) := by
      intro k
      have hrk : (r₀ : ℝ) ^ k = Real.exp (-α * (k : ℝ)) := by
        change (Real.exp (-α)) ^ k = _
        rw [← Real.exp_nat_mul]; ring_nf
      rw [← hrk]
      by_cases hk : K ≤ k
      · calc ‖T ^ k‖ ≤ 1 * (r₀ : ℝ) ^ k := by simpa using hK k hk
          _ ≤ C₀ * (r₀ : ℝ) ^ k := by
            gcongr
            exact le_max_left _ _
      · have hmem : k ∈ Finset.range (K + 1) := Finset.mem_range.mpr (by omega)
        have hrpos : 0 < (r₀ : ℝ) ^ k := pow_pos (Real.exp_pos _) k
        have hle : ‖T ^ k‖ / (r₀ : ℝ) ^ k ≤ C₀ :=
          le_trans (Finset.le_sup' (f := fun j ↦ ‖T ^ j‖ / (r₀ : ℝ) ^ j) hmem)
            (le_max_right _ _)
        exact (div_le_iff₀ hrpos).mp hle
    refine ⟨C₀ * Real.exp (α + ‖X‖), by positivity, α, hα, fun r hr ↦ ?_⟩
    set k : ℕ := Nat.floor r
    set θ : ℝ := r - k
    have hθ0 : 0 ≤ θ := sub_nonneg.mpr (Nat.floor_le hr)
    have hθ1 : θ ≤ 1 := by
      have := Nat.lt_floor_add_one r
      linarith
    have hdecomp : (-(r : ℂ)) • X = (-(k : ℂ)) • X + (-(θ : ℂ)) • X := by
      rw [← add_smul]
      congr 1
      have : (r : ℂ) = (k : ℂ) + (θ : ℂ) := by
        have : r = (k : ℝ) + θ := by simp [θ]
        exact_mod_cast this
      rw [this]; ring
    have hcomm : Commute ((-(k : ℂ)) • X) ((-(θ : ℂ)) • X) :=
      ((Commute.refl X).smul_left _).smul_right _
    have hexp_k : NormedSpace.exp ((-(k : ℂ)) • X) = T ^ k := by
      rw [← exp_nsmul_matrix]
      congr 1
      rw [← Nat.cast_smul_eq_nsmul ℂ k, smul_smul]
      simp
    rw [hdecomp, exp_add_of_commute_matrix hcomm, hexp_k]
    have hθ_bound : ‖NormedSpace.exp ((-(θ : ℂ)) • X)‖ ≤ Real.exp ‖X‖ := by
      calc ‖NormedSpace.exp ((-(θ : ℂ)) • X)‖
          ≤ Real.exp ‖(-(θ : ℂ)) • X‖ := norm_exp_le_exp_norm_matrix _
        _ ≤ Real.exp ‖X‖ := by
          apply Real.exp_le_exp.mpr
          rw [norm_smul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hθ0]
          exact mul_le_of_le_one_left (norm_nonneg X) hθ1
    calc ‖T ^ k * NormedSpace.exp ((-(θ : ℂ)) • X)‖
        ≤ ‖T ^ k‖ * ‖NormedSpace.exp ((-(θ : ℂ)) • X)‖ := norm_mul_le _ _
      _ ≤ (C₀ * Real.exp (-α * (k : ℝ))) * Real.exp ‖X‖ :=
        mul_le_mul (hpow_le k) hθ_bound (norm_nonneg _) (by positivity)
      _ = C₀ * Real.exp (-α * (k : ℝ) + ‖X‖) := by rw [mul_assoc, ← Real.exp_add]
      _ ≤ C₀ * Real.exp (α + ‖X‖ + (-α * r)) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC₀_pos.le
        have : (k : ℝ) + 1 ≥ r := by linarith [Nat.lt_floor_add_one r]
        nlinarith
      _ = C₀ * Real.exp (α + ‖X‖) * Real.exp (-α * r) := by rw [Real.exp_add, mul_assoc]
  · have hsub : Subsingleton (Matrix n n ℂ) := by
      by_contra hnt
      have : Nontrivial (Matrix n n ℂ) := not_subsingleton_iff_nontrivial.mp hnt
      exact hne (spectrum.nonempty X)
    refine ⟨1, zero_lt_one, 1, zero_lt_one, fun r _ ↦ ?_⟩
    have h0 : NormedSpace.exp ((-(r : ℂ)) • X) = 0 := Subsingleton.elim _ _
    rw [h0, norm_zero]
    positivity

/-- For any matrices `A, B` and positive stable `X`, `extMatrixBetaIntegrand A B X` is uniformly
bounded on `(0, 1)`. -/
theorem IsPositiveStable.exists_bound_extMatrixBetaIntegrand (A B : Matrix n n ℂ)
    {X : Matrix n n ℂ} (hX : IsPositiveStable X) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Set.Ioo (0 : ℝ) 1, ‖extMatrixBetaIntegrand A B X t‖ ≤ M := by
  obtain ⟨C, hC, α, hα, hdecay⟩ := hX.exists_exp_neg_decay
  set p : ℝ := ‖A - 1‖ + ‖B - 1‖
  set k : ℕ := Nat.ceil p
  have hp_le : p ≤ k := Nat.le_ceil p
  refine ⟨C * ((k.factorial : ℝ) / α ^ k), by positivity, fun t ht ↦ ?_⟩
  have ht0 : 0 < t := ht.1
  have ht1 : 0 < 1 - t := sub_pos.mpr ht.2
  set s : ℝ := (t * (1 - t))⁻¹
  have hs_pos : 0 < s := inv_pos.mpr (mul_pos ht0 ht1)
  have hs_ge1 : 1 ≤ s := by
    have hprod : t * (1 - t) ≤ 1 := by nlinarith
    exact (one_le_inv₀ (mul_pos ht0 ht1)).mpr hprod
  have h1 : ‖matrixPow (t : ℂ) (A - 1)‖ ≤ s ^ ‖A - 1‖ := by
    rw [matrixPow_def]
    calc ‖NormedSpace.exp (Complex.log (t : ℂ) • (A - 1))‖
        ≤ Real.exp ‖Complex.log (t : ℂ) • (A - 1)‖ := norm_exp_le_exp_norm_matrix _
      _ = Real.exp (|Real.log t| * ‖A - 1‖) := by
        rw [norm_smul, ← Complex.ofReal_log ht0.le, Complex.norm_real, Real.norm_eq_abs]
      _ = Real.exp ((-Real.log t) * ‖A - 1‖) := by
        rw [abs_of_nonpos (Real.log_nonpos ht0.le ht.2.le)]
      _ = (t⁻¹) ^ ‖A - 1‖ := by
        rw [← Real.log_inv, Real.rpow_def_of_pos (inv_pos.mpr ht0)]
      _ ≤ s ^ ‖A - 1‖ := by
        refine Real.rpow_le_rpow (inv_nonneg.mpr ht0.le) ?_ (norm_nonneg _)
        rw [inv_le_inv₀ ht0 (mul_pos ht0 ht1)]
        nlinarith
  have h2 : ‖matrixPow ((1 - t : ℝ) : ℂ) (B - 1)‖ ≤ s ^ ‖B - 1‖ := by
    rw [matrixPow_def]
    calc ‖NormedSpace.exp (Complex.log ((1 - t : ℝ) : ℂ) • (B - 1))‖
        ≤ Real.exp ‖Complex.log ((1 - t : ℝ) : ℂ) • (B - 1)‖ := norm_exp_le_exp_norm_matrix _
      _ = Real.exp (|Real.log (1 - t)| * ‖B - 1‖) := by
        rw [norm_smul, ← Complex.ofReal_log ht1.le, Complex.norm_real, Real.norm_eq_abs]
      _ = Real.exp ((-Real.log (1 - t)) * ‖B - 1‖) := by
        rw [abs_of_nonpos (Real.log_nonpos ht1.le (by linarith))]
      _ = ((1 - t)⁻¹) ^ ‖B - 1‖ := by
        rw [← Real.log_inv, Real.rpow_def_of_pos (inv_pos.mpr ht1)]
      _ ≤ s ^ ‖B - 1‖ := by
        refine Real.rpow_le_rpow (inv_nonneg.mpr ht1.le) ?_ (norm_nonneg _)
        rw [inv_le_inv₀ ht1 (mul_pos ht0 ht1)]
        nlinarith
  have h3 : ‖NormedSpace.exp ((-(t * (1 - t) : ℂ)⁻¹) • X)‖ ≤ C * Real.exp (-α * s) := by
    have heq : (-(t * (1 - t) : ℂ)⁻¹) = (-(s : ℂ)) := by
      simp [s]
    rw [heq]
    exact hdecay s hs_pos.le
  have h4 : s ^ p * Real.exp (-α * s) ≤ (k.factorial : ℝ) / α ^ k := by
    have hsp : s ^ p ≤ s ^ k := by
      rw [← Real.rpow_natCast s k]
      exact Real.rpow_le_rpow_of_exponent_le hs_ge1 hp_le
    have hexp_ge : (α * s) ^ k / (k.factorial : ℝ) ≤ Real.exp (α * s) :=
      Real.pow_div_factorial_le_exp (α * s) (mul_nonneg hα.le hs_pos.le) k
    have hsk : s ^ k * Real.exp (-α * s) ≤ (k.factorial : ℝ) / α ^ k := by
      have hmul := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))).mp hexp_ge
      rw [mul_pow] at hmul
      have hneg : -α * s = -(α * s) := by ring
      rw [hneg, Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (pow_pos hα k)]
      linarith
    exact le_trans (mul_le_mul_of_nonneg_right hsp (Real.exp_pos _).le) hsk
  rw [extMatrixBetaIntegrand_def]
  calc ‖matrixPow (t : ℂ) (A - 1) * matrixPow ((1 - t : ℝ) : ℂ) (B - 1) *
          NormedSpace.exp ((-(t * (1 - t) : ℂ)⁻¹) • X)‖
      ≤ ‖matrixPow (t : ℂ) (A - 1)‖ * ‖matrixPow ((1 - t : ℝ) : ℂ) (B - 1)‖ *
          ‖NormedSpace.exp ((-(t * (1 - t) : ℂ)⁻¹) • X)‖ :=
        le_trans (norm_mul_le _ _) (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ s ^ ‖A - 1‖ * s ^ ‖B - 1‖ * (C * Real.exp (-α * s)) :=
        mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)) h3
          (norm_nonneg _) (by positivity)
    _ = C * (s ^ p * Real.exp (-α * s)) := by
        rw [← Real.rpow_add hs_pos]; ring
    _ ≤ C * ((k.factorial : ℝ) / α ^ k) := mul_le_mul_of_nonneg_left h4 hC.le

/-- `extMatrixBetaIntegrand A B X` is continuous on `(0, 1)`. -/
theorem continuousOn_extMatrixBetaIntegrand (A B X : Matrix n n ℂ) :
    ContinuousOn (extMatrixBetaIntegrand A B X) (Set.Ioo (0 : ℝ) 1) := by
  have h1 : ContinuousOn (fun t : ℝ ↦ matrixPow (t : ℂ) (A - 1)) (Set.Ioo 0 1) := by
    intro t ht
    have hlog : ContinuousAt (fun s : ℝ ↦ Complex.log (s : ℂ)) t :=
      ((Complex.hasDerivAt_log (Or.inl (by simpa using ht.1))).continuousAt).comp
        Complex.continuous_ofReal.continuousAt
    have hcomp : ContinuousAt (fun s : ℝ ↦ NormedSpace.exp (Complex.log (s : ℂ) • (A - 1))) t :=
      continuous_exp_matrix.continuousAt.comp (hlog.smul continuousAt_const)
    simpa only [matrixPow_def] using hcomp.continuousWithinAt
  have h2 : ContinuousOn (fun t : ℝ ↦ matrixPow ((1 - t : ℝ) : ℂ) (B - 1)) (Set.Ioo 0 1) := by
    intro t ht
    have hlog : ContinuousAt (fun s : ℝ ↦ Complex.log ((1 - s : ℝ) : ℂ)) t :=
      ((Complex.hasDerivAt_log (Or.inl (by simpa using sub_pos.mpr ht.2))).continuousAt).comp
        (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).continuousAt
    have hcomp : ContinuousAt
        (fun s : ℝ ↦ NormedSpace.exp (Complex.log ((1 - s : ℝ) : ℂ) • (B - 1))) t :=
      continuous_exp_matrix.continuousAt.comp (hlog.smul continuousAt_const)
    simpa only [matrixPow_def] using hcomp.continuousWithinAt
  have h3 : ContinuousOn
      (fun t : ℝ ↦ NormedSpace.exp ((-((t : ℂ) * (1 - (t : ℂ)))⁻¹) • X)) (Set.Ioo 0 1) := by
    intro t ht
    have hne : ((t : ℂ) * (1 - (t : ℂ))) ≠ 0 := by
      apply mul_ne_zero (Complex.ofReal_ne_zero.mpr ht.1.ne')
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
      exact Complex.ofReal_ne_zero.mpr (sub_pos.mpr ht.2).ne'
    have hinv : ContinuousAt (fun s : ℝ ↦ -((s : ℂ) * (1 - (s : ℂ)))⁻¹) t :=
      (((Complex.continuous_ofReal.mul
        (continuous_const.sub Complex.continuous_ofReal)).continuousAt).inv₀ hne).neg
    have hcomp : ContinuousAt
        (fun s : ℝ ↦ NormedSpace.exp ((-((s : ℂ) * (1 - (s : ℂ)))⁻¹) • X)) t :=
      continuous_exp_matrix.continuousAt.comp (hinv.smul continuousAt_const)
    exact hcomp.continuousWithinAt
  have hfun : extMatrixBetaIntegrand A B X = fun t : ℝ ↦
      matrixPow (t : ℂ) (A - 1) * matrixPow ((1 - t : ℝ) : ℂ) (B - 1) *
        NormedSpace.exp ((-((t : ℂ) * (1 - (t : ℂ)))⁻¹) • X) := by
    funext t
    rw [extMatrixBetaIntegrand_def]
  rw [hfun]
  exact (h1.mul h2).mul h3

/-- For positive stable `X`, `extMatrixBetaIntegrand A B X` is interval-integrable on `[0, 1]`. -/
theorem IsPositiveStable.intervalIntegrable_extMatrixBetaIntegrand (A B : Matrix n n ℂ)
    {X : Matrix n n ℂ} (hX : IsPositiveStable X) :
    IntervalIntegrable (extMatrixBetaIntegrand A B X) volume 0 1 := by
  obtain ⟨M, _, hM⟩ := hX.exists_bound_extMatrixBetaIntegrand A B
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  refine IntegrableOn.of_bound (by simp) ?_ M ?_
  · exact (continuousOn_extMatrixBetaIntegrand A B X).aestronglyMeasurable measurableSet_Ioo
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact hM t ht

/-- Uniform shift identity for `extMatrixBetaIntegrand`: shifting `A` by `k • 1` multiplies the
integrand on `(0, 1)` by `t ^ k`. -/
theorem extMatrixBetaIntegrand_add_nat (A B X : Matrix n n ℂ) (k : ℕ) {t : ℝ} (ht : 0 < t) :
    extMatrixBetaIntegrand (A + (k : ℂ) • 1) B X t =
      ((t : ℂ) ^ k) • extMatrixBetaIntegrand A B X t := by
  rw [extMatrixBetaIntegrand_def, extMatrixBetaIntegrand_def]
  have hsub : A + (k : ℂ) • 1 - 1 = (A - 1) + (k : ℂ) • 1 := by abel
  rw [hsub, matrixPow_nat_add (Complex.ofReal_ne_zero.mpr ht.ne'), smul_mul_assoc, smul_mul_assoc]

/-- Shift bound: for `k : ℕ`, `‖extMatrixBeta (A + k • 1) B X‖ ≤ M` with `M` independent of `k`. -/
theorem IsPositiveStable.exists_bound_extMatrixBeta_shift (A B : Matrix n n ℂ)
    {X : Matrix n n ℂ} (hX : IsPositiveStable X) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ k : ℕ, ‖extMatrixBeta (A + (k : ℂ) • 1) B X‖ ≤ M := by
  obtain ⟨M, hM0, hM⟩ := hX.exists_bound_extMatrixBetaIntegrand A B
  refine ⟨M, hM0, fun k ↦ ?_⟩
  rw [extMatrixBeta_def, intervalIntegral.integral_of_le zero_le_one,
    MeasureTheory.integral_Ioc_eq_integral_Ioo]
  calc ‖∫ t in Set.Ioo (0 : ℝ) 1, extMatrixBetaIntegrand (A + (k : ℂ) • 1) B X t‖
      ≤ ∫ t in Set.Ioo (0 : ℝ) 1, ‖extMatrixBetaIntegrand (A + (k : ℂ) • 1) B X t‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _t in Set.Ioo (0 : ℝ) 1, M := by
        refine MeasureTheory.setIntegral_mono_on ?_ (integrableOn_const (by simp))
          measurableSet_Ioo fun t ht ↦ ?_
        · exact ((hX.intervalIntegrable_extMatrixBetaIntegrand (A + (k : ℂ) • 1) B).1.mono_set
            Set.Ioo_subset_Ioc_self).norm
        · rw [extMatrixBetaIntegrand_add_nat A B X k ht.1, norm_smul, norm_pow,
            Complex.norm_real, Real.norm_of_nonneg ht.1.le]
          calc t ^ k * ‖extMatrixBetaIntegrand A B X t‖
              ≤ 1 * M := mul_le_mul (pow_le_one₀ ht.1.le ht.2.le) (hM t ht)
                (norm_nonneg _) zero_le_one
            _ = M := one_mul M
    _ = M := by simp

end PositiveStableAndGamma

/-! ### Matrix binomial series (eq. (3.6)) -/

section BinomialSeries

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Norm bound `‖(A)_k‖ ≤ (‖A‖)_k` for the matrix Pochhammer symbol. -/
theorem norm_matrixPochhammer_le (A : Matrix n n ℂ) (k : ℕ) :
    ‖matrixPochhammer A k‖ ≤ (ascPochhammer ℝ k).eval ‖A‖ := by
  induction k with
  | zero =>
    rw [matrixPochhammer_zero, ascPochhammer_zero, Polynomial.eval_one]
    exact norm_one_le_matrix
  | succ k ih =>
    rw [matrixPochhammer_succ_right, ascPochhammer_succ_right, Polynomial.eval_mul,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_natCast]
    have hstep : ‖A + (k : ℂ) • (1 : Matrix n n ℂ)‖ ≤ ‖A‖ + (k : ℝ) := by
      calc ‖A + (k : ℂ) • (1 : Matrix n n ℂ)‖
          ≤ ‖A‖ + ‖(k : ℂ) • (1 : Matrix n n ℂ)‖ := norm_add_le _ _
        _ ≤ ‖A‖ + (k : ℝ) := by
          gcongr
          rw [norm_smul, Complex.norm_natCast]
          exact mul_le_of_le_one_right (Nat.cast_nonneg k) norm_one_le_matrix
    exact le_trans (norm_mul_le _ _)
      (mul_le_mul ih hstep (norm_nonneg _) (le_trans (norm_nonneg _) ih))

/-- Summability of the scalar majorant `∑ (k!)⁻¹ r^k ‖(A)_k‖` for `0 ≤ r < 1`. -/
theorem summable_norm_matrixPochhammer_mul_pow (A : Matrix n n ℂ) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun k : ℕ ↦ (k.factorial : ℝ)⁻¹ * r ^ k * ‖matrixPochhammer A k‖) := by
  let f : ℕ → ℝ := fun k ↦ (k.factorial : ℝ)⁻¹ * r ^ k * (ascPochhammer ℝ k).eval ‖A‖
  have hf_sum : Summable f := by
    by_cases hr_zero : r = 0
    · refine summable_of_ne_finset_zero (s := {0}) fun k hk ↦ ?_
      have hk0 : k ≠ 0 := by simpa using hk
      simp [f, hr_zero, zero_pow hk0]
    · by_cases hA0 : ‖A‖ = 0
      · refine summable_of_ne_finset_zero (s := {0}) fun k hk ↦ ?_
        have hk0 : k ≠ 0 := by simpa using hk
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
        have hpoch : (ascPochhammer ℝ (m + 1)).eval 0 = 0 := by
          rw [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X, zero_mul]
        simp [f, hA0, hpoch]
      · have hr_pos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr_zero)
        have hA_pos : 0 < ‖A‖ := lt_of_le_of_ne (norm_nonneg A) (Ne.symm hA0)
        have hpoch_pos : ∀ k : ℕ, 0 < (ascPochhammer ℝ k).eval ‖A‖ := fun k ↦ by
          induction k with
          | zero => simp
          | succ k ih =>
            rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add,
              Polynomial.eval_X, Polynomial.eval_natCast]
            exact mul_pos ih (by positivity)
        have hf_pos : ∀ k : ℕ, 0 < f k := fun k ↦
          mul_pos (mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos k)))
            (pow_pos hr_pos k)) (hpoch_pos k)
        let q : ℝ := (r + 1) / 2
        have hq : r < q := by dsimp [q]; linarith
        have hq1 : q < 1 := by dsimp [q]; linarith
        have hratio_eq : ∀ k : ℕ, f (k + 1) / f k = r * ((‖A‖ + k) / (k + 1)) := by
          intro k
          simp only [f, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
            pow_succ, ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add,
            Polynomial.eval_X, Polynomial.eval_natCast]
          field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k), (hpoch_pos k).ne',
            (pow_pos hr_pos k).ne']
        have hratio : Tendsto (fun k : ℕ ↦ f (k + 1) / f k) atTop (𝓝 r) := by
          simp_rw [hratio_eq]
          have hfrac : Tendsto (fun k : ℕ ↦ (‖A‖ + (k : ℝ)) / ((k : ℝ) + 1)) atTop (𝓝 1) := by
            have hrewrite : ∀ k : ℕ, (‖A‖ + (k : ℝ)) / ((k : ℝ) + 1) =
                1 + (‖A‖ - 1) / ((k : ℝ) + 1) := fun k ↦ by
              have hk : (k : ℝ) + 1 ≠ 0 := by positivity
              field_simp [hk]; ring
            simp_rw [hrewrite]
            have h0 : Tendsto (fun k : ℕ ↦ (‖A‖ - 1) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
              tendsto_const_nhds.div_atTop
                (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
            simpa using tendsto_const_nhds.add h0
          simpa using tendsto_const_nhds.mul hfrac
        exact summable_of_ratio_norm_eventually_le hq1
          (by
            filter_upwards [hratio.eventually (gt_mem_nhds hq)] with k hk
            rw [Real.norm_of_nonneg (hf_pos (k + 1)).le, Real.norm_of_nonneg (hf_pos k).le]
            exact (div_le_iff₀ (hf_pos k)).mp hk.le)
  exact Summable.of_nonneg_of_le (fun k ↦ by positivity)
    (fun k ↦ mul_le_mul_of_nonneg_left (norm_matrixPochhammer_le A k) (by positivity)) hf_sum

/-- **Matrix binomial series (eq. (3.6)):** for any complex matrix `A` and any `w : ℂ` with
`‖w‖ < 1`, `∑_{k=0}^∞ (A)_k w^k / k! = (1 - w)^(-A)`. -/
theorem hasSum_matrixPochhammer_mul_pow (A : Matrix n n ℂ) {w : ℂ} (hw : ‖w‖ < 1) :
    HasSum (fun k : ℕ ↦ ((k.factorial : ℂ)⁻¹ * w ^ k) • matrixPochhammer A k)
      (matrixPow (1 - w) (-A)) := by
  let c : ℕ → Matrix n n ℂ := fun k ↦ (k.factorial : ℂ)⁻¹ • matrixPochhammer A k
  let g : ℂ → Matrix n n ℂ := fun z ↦ ∑' k : ℕ, (z ^ k) • c k
  have hc_sum : ∀ z ∈ Metric.ball (0 : ℂ) 1, Summable (fun k : ℕ ↦ (z ^ k) • c k) := by
    intro z hz
    have hz1 : ‖z‖ < 1 := by simpa [Metric.mem_ball] using hz
    refine Summable.of_norm ?_
    have h := summable_norm_matrixPochhammer_mul_pow A (norm_nonneg z) hz1
    convert h using 1
    ext k
    simp only [c, smul_smul, norm_smul, norm_mul, norm_pow, norm_inv, Complex.norm_natCast]
    ring
  have hg_deriv : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt g (((1 - z)⁻¹ • A) * g z) z := by
    intro z hz
    have hz1 : ‖z‖ < 1 := by simpa [Metric.mem_ball] using hz
    let r : ℝ := (‖z‖ + 1) / 2
    have hzr : ‖z‖ < r := by dsimp [r]; linarith
    have hr0 : 0 ≤ r := by dsimp [r]; linarith [norm_nonneg z]
    have hr1 : r < 1 := by dsimp [r]; linarith
    have hbound : Summable (fun k : ℕ ↦ (k : ℝ) * r ^ (k - 1) * ‖c k‖) := by
      rw [← summable_nat_add_iff 1]
      have hA_bound : Summable (fun m : ℕ ↦ (m.factorial : ℝ)⁻¹ * r ^ m *
          ‖matrixPochhammer (A + 1) m‖) :=
        summable_norm_matrixPochhammer_mul_pow (A + 1) hr0 hr1
      refine Summable.of_nonneg_of_le (fun m ↦ by positivity) (fun m ↦ ?_)
        (hA_bound.mul_left ‖A‖)
      have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hcnorm : ‖c (m + 1)‖ =
          ((m.factorial : ℝ)⁻¹ * ((m + 1 : ℕ) : ℝ)⁻¹) * ‖A * matrixPochhammer (A + 1) m‖ := by
        dsimp only [c]
        rw [norm_smul, norm_inv, Complex.norm_natCast, Nat.factorial_succ, Nat.cast_mul,
          mul_inv_rev, matrixPochhammer_succ_left]
      rw [Nat.add_sub_cancel, hcnorm]
      calc ((m + 1 : ℕ) : ℝ) * r ^ m * (((m.factorial : ℝ)⁻¹ * ((m + 1 : ℕ) : ℝ)⁻¹) *
              ‖A * matrixPochhammer (A + 1) m‖)
          = (m.factorial : ℝ)⁻¹ * r ^ m * ‖A * matrixPochhammer (A + 1) m‖ := by
            field_simp [hm1]
        _ ≤ (m.factorial : ℝ)⁻¹ * r ^ m * (‖A‖ * ‖matrixPochhammer (A + 1) m‖) := by
            gcongr; exact norm_mul_le _ _
        _ = ‖A‖ * ((m.factorial : ℝ)⁻¹ * r ^ m * ‖matrixPochhammer (A + 1) m‖) := by ring
    have hderiv_raw : HasDerivAt g (∑' k : ℕ, (((k : ℂ) * z ^ (k - 1)) • c k)) z := by
      have hterm : ∀ (k : ℕ) (y : ℂ), y ∈ Metric.ball (0 : ℂ) r →
          HasDerivAt (fun x : ℂ ↦ (x ^ k) • c k) (((k : ℂ) * y ^ (k - 1)) • c k) y := by
        intro k y _
        exact (hasDerivAt_pow k y).smul_const (c k)
      have hterm_bound : ∀ (k : ℕ) (y : ℂ), y ∈ Metric.ball (0 : ℂ) r →
          ‖(((k : ℂ) * y ^ (k - 1)) • c k)‖ ≤ (k : ℝ) * r ^ (k - 1) * ‖c k‖ := by
        intro k y hy
        have hyr : ‖y‖ ≤ r := le_of_lt (by simpa [Metric.mem_ball] using hy)
        rw [norm_smul, norm_mul, Complex.norm_natCast, norm_pow]
        gcongr
      exact hasDerivAt_tsum_of_isPreconnected hbound Metric.isOpen_ball
        (convex_ball (0 : ℂ) r).isPreconnected hterm hterm_bound
        (by simp [Metric.mem_ball, lt_of_le_of_lt (norm_nonneg z) hzr])
        (hc_sum 0 (by simp))
        (by simpa [Metric.mem_ball] using hzr)
    have h1z_ne : (1 - z) ≠ 0 := by
      intro h
      have : z = 1 := by linear_combination -h
      rw [this, norm_one] at hz1
      exact lt_irrefl _ hz1
    have hderiv_sum_summable : Summable (fun k : ℕ ↦ ((k : ℂ) * z ^ (k - 1)) • c k) := by
      refine Summable.of_norm ?_
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hbound
      rw [norm_smul, norm_mul, Complex.norm_natCast, norm_pow]
      gcongr
    have hshift_eq : (∑' k : ℕ, ((k : ℂ) * z ^ (k - 1)) • c k) =
        ∑' m : ℕ, ((m.factorial : ℂ)⁻¹ * z ^ m) •
          (matrixPochhammer A m * (A + (m : ℂ) • 1)) := by
      rw [hderiv_sum_summable.tsum_eq_zero_add]
      simp only [Nat.cast_zero, zero_mul, zero_smul, zero_add]
      congr 1; funext m
      simp only [c, Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, mul_inv_rev,
        smul_smul, matrixPochhammer_succ_right]
      have hm1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      congr 1
      field_simp [hm1]
    have hsplit : (∑' m : ℕ, ((m.factorial : ℂ)⁻¹ * z ^ m) •
          (matrixPochhammer A m * (A + (m : ℂ) • 1))) =
        A * g z + z • (∑' k : ℕ, ((k : ℂ) * z ^ (k - 1)) • c k) := by
      have hterm1 : Summable (fun m : ℕ ↦
          ((m.factorial : ℂ)⁻¹ * z ^ m) • (matrixPochhammer A m * A)) := by
        have h := (hc_sum z hz).mul_right A
        convert h using 1; funext m
        dsimp only [c]
        rw [smul_smul, smul_mul_assoc, mul_comm]
      have hterm2 : Summable (fun m : ℕ ↦ ((m.factorial : ℂ)⁻¹ * z ^ m) •
          (matrixPochhammer A m * ((m : ℂ) • (1 : Matrix n n ℂ)))) := by
        have h := hderiv_sum_summable.const_smul z
        convert h using 1; funext m
        cases m with
        | zero => simp
        | succ m =>
          dsimp only [c]
          rw [Nat.add_sub_cancel, mul_smul_comm, mul_one, smul_smul, smul_smul, smul_smul]
          congr 1
          rw [pow_succ]; push_cast; ring
      have hadd : (fun m : ℕ ↦ ((m.factorial : ℂ)⁻¹ * z ^ m) •
            (matrixPochhammer A m * (A + (m : ℂ) • 1))) =
          (fun m : ℕ ↦ ((m.factorial : ℂ)⁻¹ * z ^ m) • (matrixPochhammer A m * A) +
            ((m.factorial : ℂ)⁻¹ * z ^ m) • (matrixPochhammer A m * ((m : ℂ) • 1))) := by
        funext m; rw [mul_add, smul_add]
      rw [hadd, hterm1.tsum_add hterm2]
      congr 1
      · have hcomm : ∀ m, matrixPochhammer A m * A = A * matrixPochhammer A m := fun m ↦
          (commute_matrixPochhammer_left (Commute.refl A) m).eq
        simp_rw [hcomm, ← mul_smul_comm]
        have htsum_eq : (fun m : ℕ ↦ ((m.factorial : ℂ)⁻¹ * z ^ m) • matrixPochhammer A m) =
            (fun m : ℕ ↦ (z ^ m) • c m) := by
          funext m; dsimp only [c]; rw [smul_smul, mul_comm]
        rw [Summable.tsum_mul_left A (htsum_eq ▸ hc_sum z hz), htsum_eq]
      · rw [← hderiv_sum_summable.tsum_const_smul z]
        congr 1; funext m
        cases m with
        | zero => simp
        | succ m =>
          dsimp only [c]
          rw [Nat.add_sub_cancel, mul_smul_comm, mul_one, smul_smul, smul_smul, smul_smul]
          congr 1
          rw [pow_succ]; push_cast; ring
    have hode : (∑' k : ℕ, ((k : ℂ) * z ^ (k - 1)) • c k) = ((1 - z)⁻¹ • A) * g z := by
      have h1 : (1 - z) • (∑' k : ℕ, ((k : ℂ) * z ^ (k - 1)) • c k) = A * g z := by
        rw [sub_smul, one_smul]
        have := hshift_eq.trans hsplit
        calc (∑' k : ℕ, ((k : ℂ) * z ^ (k - 1)) • c k) -
              z • (∑' k : ℕ, ((k : ℂ) * z ^ (k - 1)) • c k)
            = A * g z + z • (∑' k : ℕ, ((k : ℂ) * z ^ (k - 1)) • c k) -
              z • (∑' k : ℕ, ((k : ℂ) * z ^ (k - 1)) • c k) := by rw [← this]
          _ = A * g z := add_sub_cancel_right _ _
      rw [smul_mul_assoc, ← h1, inv_smul_smul₀ h1z_ne]
    rwa [hode] at hderiv_raw
  -- Differentiate `H(z) = matrixPow (1 - z) A * g z` on `Metric.ball 0 1` to show `H'(z) = 0`.
  let H : ℂ → Matrix n n ℂ := fun z ↦ matrixPow (1 - z) A * g z
  have hH_deriv : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt H 0 z := by
    intro z hz
    have hz1 : ‖z‖ < 1 := by simpa [Metric.mem_ball] using hz
    have hre : 0 < (1 - z).re := by
      simp only [Complex.sub_re, Complex.one_re]
      linarith [(Complex.abs_re_le_norm z), (le_abs_self z.re)]
    have hlog_deriv : HasDerivAt (fun x : ℂ ↦ Complex.log (1 - x)) (-(1 - z)⁻¹) z := by
      have hsub : HasDerivAt (fun x : ℂ ↦ (1 : ℂ) - x) (-1) z :=
        (hasDerivAt_id z).const_sub (1 : ℂ)
      have hclog : HasDerivAt Complex.log (1 - z)⁻¹ (1 - z) :=
        Complex.hasDerivAt_log (Or.inl hre)
      have hcomp := hclog.comp z hsub
      simpa only [Function.comp_def, mul_neg, mul_one] using hcomp
    have hpow_deriv : HasDerivAt (fun x : ℂ ↦ matrixPow (1 - x) A)
        ((-(1 - z)⁻¹) • (matrixPow (1 - z) A * A)) z := by
      have hexp0 : HasDerivAt (fun u : ℂ ↦ NormedSpace.exp (u • A))
          (NormedSpace.exp (Complex.log (1 - z) • A) * A) (Complex.log (1 - z)) :=
        hasDerivAt_exp_smul_const A (Complex.log (1 - z))
      have hcomp := HasDerivAt.scomp z hexp0 hlog_deriv
      simpa only [Function.comp_def, matrixPow_def] using hcomp
    have hmul := hpow_deriv.mul (hg_deriv z hz)
    have hzero : (-(1 - z)⁻¹) • (matrixPow (1 - z) A * A) * g z +
        matrixPow (1 - z) A * ((1 - z)⁻¹ • A * g z) = 0 := by
      rw [neg_smul, neg_mul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_assoc,
        neg_add_cancel]
    rwa [hzero] at hmul
  have hH_const : H w = H 0 := by
    have hconv : Convex ℝ (Metric.ball (0 : ℂ) 1) := convex_ball 0 1
    exact hconv.is_const_of_fderivWithin_eq_zero
      (fun z hz ↦ ((hH_deriv z hz).differentiableAt.restrictScalars ℝ).differentiableWithinAt)
      (fun z hz ↦ by
        have hfd : HasFDerivAt H (0 : ℂ →L[ℂ] Matrix n n ℂ) z := by
          simpa using (hH_deriv z hz).hasFDerivAt
        have hfdR : HasFDerivAt H (0 : ℂ →L[ℝ] Matrix n n ℂ) z := hfd.restrictScalars ℝ
        exact hfdR.hasFDerivWithinAt.fderivWithin
          (Metric.isOpen_ball.uniqueDiffOn z hz))
      (by simpa [Metric.mem_ball] using hw) (by simp)
  have hH0 : H 0 = 1 := by
    have hg0 : g 0 = 1 := by
      change ∑' k : ℕ, ((0 : ℂ) ^ k) • c k = 1
      have heq0 : (fun k : ℕ ↦ ((0 : ℂ) ^ k) • c k) =
          fun k ↦ if k = 0 then (1 : Matrix n n ℂ) else 0 := by
        ext k; cases k <;> simp [c]
      rw [heq0, tsum_ite_eq]
    simp [H, hg0]
  have hg_eq : g w = matrixPow (1 - w) (-A) := by
    have h1 : matrixPow (1 - w) A * g w = 1 := hH_const.trans hH0
    calc g w = 1 * g w := (one_mul _).symm
      _ = (matrixPow (1 - w) (-A) * matrixPow (1 - w) A) * g w := by rw [matrixPow_neg]
      _ = matrixPow (1 - w) (-A) * (matrixPow (1 - w) A * g w) := mul_assoc _ _ _
      _ = matrixPow (1 - w) (-A) := by rw [h1, mul_one]
  have hsumw : HasSum (fun k : ℕ ↦ (w ^ k) • c k) (g w) :=
    (hc_sum w (by simpa [Metric.mem_ball] using hw)).hasSum
  rw [hg_eq] at hsumw
  convert hsumw using 1
  ext k; dsimp only [c]; rw [smul_smul, mul_comm]

end BinomialSeries

/-! ### Integral representations of extended Gauss and Kummer hypergeometric matrix functions -/

section ExtendedGaussKummer

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Integral representation of `extGaussHyp` (eq. (2.14)):** for positive stable `X` and
`‖z‖ < 1`, `F^(X)(A, B; C; z)` equals the Euler-type matrix integral times `gammaRatio C B`. -/
theorem extGaussHyp_eq_integral (A B C : Matrix n n ℂ) {X : Matrix n n ℂ}
    (hX : IsPositiveStable X) {z : ℂ} (hz : ‖z‖ < 1) :
    extGaussHyp A B C X z =
      (∫ t in (0 : ℝ)..1,
        matrixPow (1 - z * (t : ℂ)) (-A) * extMatrixBetaIntegrand B (C - B) X t) *
      gammaRatio C B := by
  rw [extGaussHyp_def]
  congr 1
  obtain ⟨M, _, hM⟩ := hX.exists_bound_extMatrixBetaIntegrand B (C - B)
  let F : ℕ → ℝ → Matrix n n ℂ := fun m t ↦
    ((m.factorial : ℂ)⁻¹ * (z * (t : ℂ)) ^ m) •
      (matrixPochhammer A m * extMatrixBetaIntegrand B (C - B) X t)
  have hterm_eq : ∀ m : ℕ,
      ((m.factorial : ℂ)⁻¹ * z ^ m) •
        (matrixPochhammer A m * extMatrixBeta (B + (m : ℂ) • 1) (C - B) X) =
      ∫ t in Set.Ioo (0 : ℝ) 1, F m t := by
    intro m
    have hint : Integrable (extMatrixBetaIntegrand (B + (m : ℂ) • 1) (C - B) X)
        (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
      (hX.intervalIntegrable_extMatrixBetaIntegrand (B + (m : ℂ) • 1) (C - B)).1.mono_set
        Set.Ioo_subset_Ioc_self
    rw [extMatrixBeta_def, intervalIntegral.integral_of_le zero_le_one,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, integral_matrix_mul_left _ hint,
      ← MeasureTheory.integral_smul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    simp only [F, extMatrixBetaIntegrand_add_nat B (C - B) X m ht.1, mul_smul_comm, smul_smul,
      mul_pow]
    congr 1; ring
  have hF_int : ∀ m : ℕ, IntegrableOn (F m) (Set.Ioo (0 : ℝ) 1) volume := by
    intro m
    have hint : Integrable (extMatrixBetaIntegrand (B + (m : ℂ) • 1) (C - B) X)
        (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
      (hX.intervalIntegrable_extMatrixBetaIntegrand (B + (m : ℂ) • 1) (C - B)).1.mono_set
        Set.Ioo_subset_Ioc_self
    have hscaled : Integrable (fun t ↦ ((m.factorial : ℂ)⁻¹ * z ^ m) •
        (matrixPochhammer A m * extMatrixBetaIntegrand (B + (m : ℂ) • 1) (C - B) X t))
        (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
      (hint.const_mul (matrixPochhammer A m)).smul ((m.factorial : ℂ)⁻¹ * z ^ m)
    refine Integrable.congr hscaled ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    simp only [F, extMatrixBetaIntegrand_add_nat B (C - B) X m ht.1, mul_smul_comm, smul_smul,
      mul_pow]
    congr 1; ring
  have hbound : Summable (fun m : ℕ ↦ ∫ t in Set.Ioo (0 : ℝ) 1, ‖F m t‖) := by
    have hmaj : Summable (fun m : ℕ ↦
        ((m.factorial : ℝ)⁻¹ * ‖z‖ ^ m * ‖matrixPochhammer A m‖) * M) :=
      (summable_norm_matrixPochhammer_mul_pow A (norm_nonneg z) hz).mul_right M
    refine Summable.of_nonneg_of_le (fun m ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun m ↦ ?_) hmaj
    calc ∫ t in Set.Ioo (0 : ℝ) 1, ‖F m t‖
        ≤ ∫ _t in Set.Ioo (0 : ℝ) 1,
            ((m.factorial : ℝ)⁻¹ * ‖z‖ ^ m * ‖matrixPochhammer A m‖) * M := by
          refine MeasureTheory.setIntegral_mono_on (hF_int m).norm (integrableOn_const (by simp))
            measurableSet_Ioo fun t ht ↦ ?_
          simp only [F, norm_smul, norm_mul, norm_inv, Complex.norm_natCast, norm_pow,
            Complex.norm_real, Real.norm_of_nonneg ht.1.le, mul_pow]
          calc (m.factorial : ℝ)⁻¹ * (‖z‖ ^ m * t ^ m) *
                ‖matrixPochhammer A m * extMatrixBetaIntegrand B (C - B) X t‖
              ≤ (m.factorial : ℝ)⁻¹ * (‖z‖ ^ m * 1) * (‖matrixPochhammer A m‖ * M) := by
                gcongr
                · exact pow_le_one₀ ht.1.le ht.2.le
                · exact le_trans (norm_mul_le _ _)
                    (mul_le_mul_of_nonneg_left (hM t ht) (norm_nonneg _))
            _ = (m.factorial : ℝ)⁻¹ * ‖z‖ ^ m * ‖matrixPochhammer A m‖ * M := by ring
      _ = ((m.factorial : ℝ)⁻¹ * ‖z‖ ^ m * ‖matrixPochhammer A m‖) * M := by simp
  simp_rw [hterm_eq]
  have htsum_ne_top : (∑' m : ℕ, ∫⁻ t in Set.Ioo (0 : ℝ) 1, ‖F m t‖ₑ) ≠ ⊤ := by
    have heq : (∑' m : ℕ, ∫⁻ t in Set.Ioo (0 : ℝ) 1, ‖F m t‖ₑ) =
        ENNReal.ofReal (∑' m : ℕ, ∫ t in Set.Ioo (0 : ℝ) 1, ‖F m t‖) := by
      calc ∑' m : ℕ, ∫⁻ t in Set.Ioo (0 : ℝ) 1, ‖F m t‖ₑ
          = ∑' m : ℕ, ENNReal.ofReal (∫ t in Set.Ioo (0 : ℝ) 1, ‖F m t‖) := by
            congr 1; ext m
            exact (MeasureTheory.ofReal_integral_norm_eq_lintegral_eNorm (hF_int m)).symm
        _ = ENNReal.ofReal (∑' m : ℕ, ∫ t in Set.Ioo (0 : ℝ) 1, ‖F m t‖) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun m ↦ integral_nonneg fun _ ↦ norm_nonneg _)
              hbound).symm
    rw [heq]
    exact ENNReal.ofReal_ne_top
  rw [← MeasureTheory.integral_tsum (fun m ↦ (hF_int m).aestronglyMeasurable) htsum_ne_top]
  rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  have hzt : ‖z * (t : ℂ)‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg z) ht.2.le) hz
  have hsum := (hasSum_matrixPochhammer_mul_pow A hzt).mul_right
    (extMatrixBetaIntegrand B (C - B) X t)
  simpa only [F, smul_mul_assoc] using hsum.tsum_eq

/-- **Integral representation of `extKummerHyp`:** for positive stable `X` and any `z : ℂ`,
`φ^(X)(B; C; z)` equals the confluent Euler-type matrix integral times `gammaRatio C B`. -/
theorem extKummerHyp_eq_integral (B C : Matrix n n ℂ) {X : Matrix n n ℂ}
    (hX : IsPositiveStable X) (z : ℂ) :
    extKummerHyp B C X z =
      (∫ t in (0 : ℝ)..1,
        Complex.exp (z * (t : ℂ)) • extMatrixBetaIntegrand B (C - B) X t) *
      gammaRatio C B := by
  rw [extKummerHyp_def]
  congr 1
  obtain ⟨M, _, hM⟩ := hX.exists_bound_extMatrixBetaIntegrand B (C - B)
  let F : ℕ → ℝ → Matrix n n ℂ := fun m t ↦
    ((m.factorial : ℂ)⁻¹ * (z * (t : ℂ)) ^ m) • extMatrixBetaIntegrand B (C - B) X t
  have hterm_eq : ∀ m : ℕ,
      ((m.factorial : ℂ)⁻¹ * z ^ m) • extMatrixBeta (B + (m : ℂ) • 1) (C - B) X =
      ∫ t in Set.Ioo (0 : ℝ) 1, F m t := by
    intro m
    rw [extMatrixBeta_def, intervalIntegral.integral_of_le zero_le_one,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, ← MeasureTheory.integral_smul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    simp only [F, extMatrixBetaIntegrand_add_nat B (C - B) X m ht.1, smul_smul, mul_pow]
    congr 1; ring
  have hF_int : ∀ m : ℕ, IntegrableOn (F m) (Set.Ioo (0 : ℝ) 1) volume := by
    intro m
    have hint : Integrable (extMatrixBetaIntegrand (B + (m : ℂ) • 1) (C - B) X)
        (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
      (hX.intervalIntegrable_extMatrixBetaIntegrand (B + (m : ℂ) • 1) (C - B)).1.mono_set
        Set.Ioo_subset_Ioc_self
    refine Integrable.congr (hint.smul ((m.factorial : ℂ)⁻¹ * z ^ m)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    change ((m.factorial : ℂ)⁻¹ * z ^ m) • extMatrixBetaIntegrand (B + (m : ℂ) • 1) (C - B) X t =
      F m t
    dsimp only [F]
    rw [extMatrixBetaIntegrand_add_nat B (C - B) X m ht.1, smul_smul, mul_pow]
    congr 1; ring
  have hbound : Summable (fun m : ℕ ↦ ∫ t in Set.Ioo (0 : ℝ) 1, ‖F m t‖) := by
    have hmaj : Summable (fun m : ℕ ↦ ((m.factorial : ℝ)⁻¹ * ‖z‖ ^ m) * M) := by
      have h := (Real.summable_pow_div_factorial ‖z‖).mul_right M
      convert h using 1; ext m; ring
    refine Summable.of_nonneg_of_le (fun m ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun m ↦ ?_) hmaj
    calc ∫ t in Set.Ioo (0 : ℝ) 1, ‖F m t‖
        ≤ ∫ _t in Set.Ioo (0 : ℝ) 1, ((m.factorial : ℝ)⁻¹ * ‖z‖ ^ m) * M := by
          refine MeasureTheory.setIntegral_mono_on (hF_int m).norm (integrableOn_const (by simp))
            measurableSet_Ioo fun t ht ↦ ?_
          simp only [F, norm_smul, norm_mul, norm_inv, Complex.norm_natCast, norm_pow,
            Complex.norm_real, Real.norm_of_nonneg ht.1.le, mul_pow]
          calc (m.factorial : ℝ)⁻¹ * (‖z‖ ^ m * t ^ m) * ‖extMatrixBetaIntegrand B (C - B) X t‖
              ≤ (m.factorial : ℝ)⁻¹ * (‖z‖ ^ m * 1) * M := by
                gcongr
                · exact pow_le_one₀ ht.1.le ht.2.le
                · exact hM t ht
            _ = (m.factorial : ℝ)⁻¹ * ‖z‖ ^ m * M := by ring
      _ = ((m.factorial : ℝ)⁻¹ * ‖z‖ ^ m) * M := by simp
  simp_rw [hterm_eq]
  have htsum_ne_top : (∑' m : ℕ, ∫⁻ t in Set.Ioo (0 : ℝ) 1, ‖F m t‖ₑ) ≠ ⊤ := by
    have heq : (∑' m : ℕ, ∫⁻ t in Set.Ioo (0 : ℝ) 1, ‖F m t‖ₑ) =
        ENNReal.ofReal (∑' m : ℕ, ∫ t in Set.Ioo (0 : ℝ) 1, ‖F m t‖) := by
      calc ∑' m : ℕ, ∫⁻ t in Set.Ioo (0 : ℝ) 1, ‖F m t‖ₑ
          = ∑' m : ℕ, ENNReal.ofReal (∫ t in Set.Ioo (0 : ℝ) 1, ‖F m t‖) := by
            congr 1; ext m
            exact (MeasureTheory.ofReal_integral_norm_eq_lintegral_eNorm (hF_int m)).symm
        _ = ENNReal.ofReal (∑' m : ℕ, ∫ t in Set.Ioo (0 : ℝ) 1, ‖F m t‖) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun m ↦ integral_nonneg fun _ ↦ norm_nonneg _)
              hbound).symm
    rw [heq]
    exact ENNReal.ofReal_ne_top
  rw [← MeasureTheory.integral_tsum (fun m ↦ (hF_int m).aestronglyMeasurable) htsum_ne_top]
  rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
  have hexp : HasSum (fun m : ℕ ↦ (m.factorial : ℂ)⁻¹ * (z * (t : ℂ)) ^ m)
      (Complex.exp (z * (t : ℂ))) := by
    have h := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (z * (t : ℂ))
    rw [← Complex.exp_eq_exp_ℂ] at h
    simpa [smul_eq_mul] using h
  exact (hexp.smul_const (extMatrixBetaIntegrand B (C - B) X t)).tsum_eq

end ExtendedGaussKummer

end Papers.arxiv_2011_00772
